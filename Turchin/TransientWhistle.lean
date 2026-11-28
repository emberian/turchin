/-
# A positive supercompiler for a first-order call-by-name core — transient-whistle variant

`Positive.lean` with the Q2 change: the whistle is also consulted on transient nodes
(those where `drive` made no case split). A transient node that embeds a transient
ancestor is *split* — supercompiled as `h(v₁,…,vₙ)` applied to its arguments — instead
of being generalised by `msg`: on `f(x) = f(S(x))` the msg of `f(x)` and `f(S(x))` is
`f(_)` again, so rollback would loop forever, while the split makes `f(_s)` fold to
the ancestor by renaming and the residual program is `f(x) = f(S(x))` itself.
Everything else is identical; the `#eval`s at the end check that no existing example
changed.
-/
/-
# A positive supercompiler for a first-order call-by-name core

Plain definitions, no dependencies beyond Lean core. The parts, in order:

* `Tm`, `Rule`, `Prog`: the object language (Sørensen, Glück and Jones's language of f- and g-functions,
  plus an equality test on atoms);
* `whnf`, `evalC`, `eval`: its fuel-indexed call-by-name semantics, with a count of unfoldings;
* `drive`: one driving step on a configuration (a term with free variables), with positive information
  propagation (`x := C(ys)` in a case branch, `x := a` in the true branch of an equality test);
* `embed`: the homeomorphic-embedding whistle; `msg`: most specific generalisation;
* `sc`: the process-tree construction and residualisation in one pass. Ancestors are a list (`Entry`),
  a generalisation of an ancestor is an exception caught at that ancestor (`Exn.rollback`);
* `Preserves`: the statement of semantic preservation, as a `Prop`. It is not proved here;
* the naive string matcher specialised to the pattern `AAB`, as `#eval`.

What can go wrong, by construction: `sc` is fuel-bounded and returns `none` when the fuel runs out, so
nothing here says the whistle makes it terminate; residual `let`s are substituted in, which duplicates
residual code when a generalised variable occurs more than once (harmless for the semantics, call-by-name);
identifiers beginning with `_` are reserved for the supercompiler (`Hygienic`).
-/

namespace Turchin

/-! ## Terms -/

inductive Head where
  | con (c : String)
  | fn (f : String)
  | ifEq
  deriving BEq, DecidableEq, Repr

/-- `app .ifEq [a, b, t, e]` is `if a = b then t else e`, where equality holds only between two equal
    nullary constructors. -/
inductive Tm where
  | var (x : String)
  | app (h : Head) (args : List Tm)
  deriving Repr

mutual
  def Tm.beq : Tm → Tm → Bool
    | .var x, .var y => x == y
    | .app h as, .app k bs => h == k && Tm.beqList as bs
    | _, _ => false
  def Tm.beqList : List Tm → List Tm → Bool
    | [], [] => true
    | a :: as, b :: bs => Tm.beq a b && Tm.beqList as bs
    | _, _ => false
end

instance : BEq Tm := ⟨Tm.beq⟩
instance : Inhabited Tm := ⟨.var ""⟩

abbrev Subst := List (String × Tm)

mutual
  /-- Simultaneous substitution. The language has no binders, so there is no capture. -/
  def Tm.subst (σ : Subst) : Tm → Tm
    | .var x => (σ.lookup x).getD (.var x)
    | .app h as => .app h (Tm.substList σ as)
  def Tm.substList (σ : Subst) : List Tm → List Tm
    | [] => []
    | a :: as => Tm.subst σ a :: Tm.substList σ as
end

mutual
  def Tm.size : Tm → Nat
    | .var _ => 1
    | .app _ as => 1 + Tm.sizeList as
  def Tm.sizeList : List Tm → Nat
    | [] => 0
    | a :: as => Tm.size a + Tm.sizeList as
end

mutual
  def Tm.fvAcc : Tm → List String → List String
    | .var x, acc => if acc.contains x then acc else acc ++ [x]
    | .app _ as, acc => Tm.fvAccList as acc
  def Tm.fvAccList : List Tm → List String → List String
    | [], acc => acc
    | a :: as, acc => Tm.fvAccList as (Tm.fvAcc a acc)
end

/-- Free variables, each once, in order of first occurrence. -/
def Tm.fv (t : Tm) : List String := t.fvAcc []

def atom (c : String) : Tm := .app (.con c) []

mutual
  /-- A term built from constructors only. -/
  def Tm.isValue : Tm → Bool
    | .app (.con _) as => Tm.isValueList as
    | _ => false
  def Tm.isValueList : List Tm → Bool
    | [] => true
    | a :: as => Tm.isValue a && Tm.isValueList as
end

/-! ## Programs -/

/-- `pat = none`: an f-function `name(params) = body`.
    `pat = some (c, ys)`: one clause of a g-function, `name(c(ys), params) = body`. -/
structure Rule where
  name : String
  pat : Option (String × List String)
  params : List String
  body : Tm
  deriving Repr

abbrev Prog := List Rule

def Prog.first (p : Prog) (f : String) : Option Rule := p.find? (·.name == f)

def Prog.clause (p : Prog) (f c : String) : Option Rule :=
  p.find? fun r => r.name == f && (r.pat.map (·.1) == some c)

def Prog.clauses (p : Prog) (f : String) : List Rule :=
  p.filter fun r => r.name == f && r.pat.isSome

/-! ## Semantics: call by name, fuel-indexed, counting unfoldings -/

def sameAtom : Tm → Tm → Bool
  | .app (.con c) [], .app (.con d) [] => c == d
  | _, _ => false

def isAtom : Tm → Bool
  | .app (.con _) [] => true
  | _ => false

/-- Weak head normal form of a closed term, with the number of function unfoldings and tests made.
    `ifEq` forces its first argument; only if that is an atom does it force the second. -/
def whnf : Nat → Prog → Tm → Option (Tm × Nat)
  | 0, _, _ => none
  | _ + 1, _, .var _ => none
  | _ + 1, _, .app (.con c) as => some (.app (.con c) as, 0)
  | n + 1, p, .app (.fn f) as =>
    match p.first f with
    | none => none
    | some r0 =>
      match r0.pat with
      | none =>
        if r0.params.length == as.length then
          (whnf n p (r0.body.subst (r0.params.zip as))).map fun (v, k) => (v, k + 1)
        else none
      | some _ =>
        match as with
        | [] => none
        | a :: rest =>
          match whnf n p a with
          | some (.app (.con c) cs, k1) =>
            match p.clause f c with
            | some { pat := some (_, ys), params, body, .. } =>
              if ys.length == cs.length && params.length == rest.length then
                (whnf n p (body.subst (ys.zip cs ++ params.zip rest))).map fun (v, k2) => (v, k1 + k2 + 1)
              else none
            | _ => none
          | _ => none
  | n + 1, p, .app .ifEq [a, b, t, e] =>
    match whnf n p a with
    | none => none
    | some (va, k1) =>
      if isAtom va then
        match whnf n p b with
        | none => none
        | some (vb, k2) =>
          (whnf n p (if sameAtom va vb then t else e)).map fun (v, k3) => (v, k1 + k2 + k3 + 1)
      else (whnf n p e).map fun (v, k3) => (v, k1 + k3 + 1)
  | _ + 1, _, .app .ifEq _ => none

/-- Full evaluation of a closed term to a value, with the total count. -/
def evalC : Nat → Prog → Tm → Option (Tm × Nat)
  | 0, _, _ => none
  | n + 1, p, t =>
    match whnf n p t with
    | some (.app (.con c) as, k) =>
      (as.mapM (evalC n p)).map fun rs => (.app (.con c) (rs.map (·.1)), k + (rs.map (·.2)).sum)
    | _ => none

def eval (n : Nat) (p : Prog) (t : Tm) : Option Tm := (evalC n p t).map (·.1)

/-! ## Driving -/

/-- The result of one driving step on a configuration. In `caseVar x alts` each alternative
    `(c, ys, t)` is the configuration after `x := c(ys)`; in `ifEq x b th el`, `th` is the
    configuration after `x := b`. -/
inductive Step where
  | stop
  | stuck
  | decompose (c : String) (args : List Tm)
  | transient (t : Tm)
  | caseVar (x : String) (alts : List (String × List String × Tm))
  | ifEq (x : String) (b : Tm) (th el : Tm)

/-- Put the result of driving a subterm back into its evaluation context `h(pre, □, post)`. What was
    learned about a variable is substituted into the context as well. -/
def Step.plug (h : Head) (pre post : List Tm) : Step → Step
  | .transient t => .transient (.app h (pre ++ t :: post))
  | .caseVar x alts => .caseVar x <| alts.map fun (c, ys, t) =>
      let σ : Subst := [(x, .app (.con c) (ys.map .var))]
      (c, ys, .app h (Tm.substList σ pre ++ t :: Tm.substList σ post))
  | .ifEq x b th el =>
      let σ : Subst := [(x, b)]
      .ifEq x b (.app h (Tm.substList σ pre ++ th :: Tm.substList σ post)) (.app h (pre ++ el :: post))
  | _ => .stuck

def isCall : Tm → Bool
  | .app (.fn _) _ | .app .ifEq _ => true
  | _ => false

/-- One driving step. `k` makes the pattern variables of this step fresh (`_k.i`); the first `Nat`
    bounds the depth of the evaluation context. -/
def drive (p : Prog) (k : Nat) : Nat → Tm → Step
  | 0, _ => .stuck
  | _ + 1, .var _ => .stop
  | _ + 1, .app (.con c) as => .decompose c as
  | d + 1, .app (.fn f) as =>
    match p.first f with
    | none => .stuck
    | some r0 =>
      match r0.pat with
      | none =>
        if r0.params.length == as.length then .transient (r0.body.subst (r0.params.zip as)) else .stuck
      | some _ =>
        match as with
        | [] => .stuck
        | .app (.con c) cs :: rest =>
          match p.clause f c with
          | some { pat := some (_, ys), params, body, .. } =>
            if ys.length == cs.length && params.length == rest.length then
              .transient (body.subst (ys.zip cs ++ params.zip rest))
            else .stuck
          | _ => .stuck
        | .var x :: rest =>
          .caseVar x <| (p.clauses f).filterMap fun r =>
            match r.pat with
            | some (c, ys) =>
              if r.params.length == rest.length then
                let ys' := (List.range ys.length).map fun i => s!"_{k}.{i}"
                let unfolded := r.body.subst (ys.zip (ys'.map .var) ++ r.params.zip rest)
                some (c, ys', unfolded.subst [(x, .app (.con c) (ys'.map .var))])
              else none
            | none => none
        | a :: rest => (drive p k d a).plug (.fn f) [] rest
  | d + 1, .app .ifEq [a, b, t, e] =>
    if isCall a then (drive p k d a).plug .ifEq [] [b, t, e]
    else match a with
      | .app (.con _) (_ :: _) => .transient e
      | .app (.con _) [] =>
        if isCall b then (drive p k d b).plug .ifEq [a] [t, e]
        else match b with
          | .var y => .ifEq y a (t.subst [(y, a)]) e
          | _ => .transient (if sameAtom a b then t else e)
      | .var x =>
        match b with
        | .var _ | .app (.con _) [] => .ifEq x b (t.subst [(x, b)]) e
        -- `b` can never equal an atom, but `x` is still forced: keep the test, both branches `e`.
        | _ => .ifEq x b e e
      | _ => .stuck
  | _ + 1, .app .ifEq _ => .stuck

/-! ## The whistle: homeomorphic embedding -/

mutual
  /-- `embed a b`: `a` is homeomorphically embedded in `b`. Any variable embeds in any variable. -/
  def embed : Tm → Tm → Bool
    | .var _, .var _ => true
    | .app _ _, .var _ => false
    | a, .app k bs =>
      (match a with
        | .app h as => h == k && embedAll as bs
        | .var _ => false) || embedAny a bs
  def embedAll : List Tm → List Tm → Bool
    | [], [] => true
    | a :: as, b :: bs => embed a b && embedAll as bs
    | _, _ => false
  def embedAny : Tm → List Tm → Bool
    | _, [] => false
    | a, b :: bs => embed a b || embedAny a bs
end

/-! ## Matching and most specific generalisation -/

mutual
  /-- `matchTm pat t σ`: extend `σ` so that `pat.subst σ = t`. -/
  def matchTm : Tm → Tm → Subst → Option Subst
    | .var x, t, σ =>
      match σ.lookup x with
      | some u => if u == t then some σ else none
      | none => some ((x, t) :: σ)
    | .app h as, .app k bs, σ => if h == k then matchList as bs σ else none
    | .app _ _, .var _, _ => none
  def matchList : List Tm → List Tm → Subst → Option Subst
    | [], [], σ => some σ
    | a :: as, b :: bs, σ => (matchTm a b σ).bind (matchList as bs)
    | _, _, _ => none
end

def isVar : Tm → Bool
  | .var _ => true
  | _ => false

/-- A substitution that only renames: variables to distinct variables. -/
def isRenaming (σ : Subst) : Bool :=
  σ.all (fun (_, u) => isVar u) && (σ.map (·.2)).eraseDups.length == σ.length

structure MsgSt where
  fresh : Nat
  /-- `(a, b, v)`: the variable `v` stands for `a` on the left and `b` on the right. -/
  pairs : List (Tm × Tm × String)

def msgVar (a b : Tm) (s : MsgSt) : Tm × MsgSt :=
  match s.pairs.find? (fun (a', b', _) => a' == a && b' == b) with
  | some (_, _, v) => (.var v, s)
  | none =>
    let v := s!"_{s.fresh}"
    (.var v, { fresh := s.fresh + 1, pairs := (a, b, v) :: s.pairs })

mutual
  def msgTm : Tm → Tm → MsgSt → Tm × MsgSt
    | .var x, .var y, s => if x == y then (.var x, s) else msgVar (.var x) (.var y) s
    | .app h as, .app k bs, s =>
      if h == k && as.length == bs.length then
        let (cs, s') := msgList as bs s
        (.app h cs, s')
      else msgVar (.app h as) (.app k bs) s
    | a, b, s => msgVar a b s
  def msgList : List Tm → List Tm → MsgSt → List Tm × MsgSt
    | a :: as, b :: bs, s =>
      let (c, s1) := msgTm a b s
      let (cs, s2) := msgList as bs s1
      (c :: cs, s2)
    | _, _, s => ([], s)
end

/-- `msg a b n = (g, θa, θb, n')` with `g.subst θa = a` and `g.subst θb = b`, `g` as specific as possible. -/
def msg (a b : Tm) (n : Nat) : Tm × Subst × Subst × Nat :=
  let (g, s) := msgTm a b { fresh := n, pairs := [] }
  (g, s.pairs.map (fun (a', _, v) => (v, a')), s.pairs.map (fun (_, b', v) => (v, b')), s.fresh)

/-! ## The process tree and residualisation -/

/-- An ancestor of the current configuration. `fname(params)` is the residual call that a descendant
    folds to. A node is `global` when driving it branched on a variable. -/
structure Entry where
  id : Nat
  term : Tm
  fname : String
  params : List String
  global : Bool

inductive Exn where
  | fuel
  /-- Replace the ancestor `id` by the more general configuration `g`, where `g.subst θ` is its term. -/
  | rollback (id : Nat) (g : Tm) (θ : Subst) (fresh : Nat)

structure St where
  fresh : Nat := 0
  defs : List Rule := []
  /-- Ancestors that some descendant folded to. -/
  used : List Nat := []

abbrev M := StateT St (Except Exn)

def freshNat : M Nat := modifyGet fun s => (s.fresh, { s with fresh := s.fresh + 1 })
def emit (r : Rule) : M Unit := modify fun s => { s with defs := r :: s.defs }

/-- An ancestor that `t` folds to: a global node folds to a global ancestor it is an instance of;
    a transient node folds only to an ancestor it is a renaming of. -/
def findFold (hist : List Entry) (t : Tm) (global : Bool) : Option (Entry × Subst) :=
  hist.findSome? fun e =>
    match matchTm e.term t [] with
    | some θ => if (global && e.global) || isRenaming θ then some (e, θ) else none
    | none => none

def findWhistle (hist : List Entry) (t : Tm) : Option Entry :=
  hist.find? fun e => e.global && embed e.term t

/-- Whistle for transient nodes: a transient ancestor that `t` embeds *through a purely transient
    descent* — no case split on a variable lies between the ancestor and `t`. Only then is the
    growth unconstrained: in the matcher, `loop(AAB, A : h : t, AAB, A : h : t)` also embeds the
    earlier `loop(AAB, s, AAB, s)`, but a `caseVar` node lies between them, and splitting early
    would lose the fold that the global descendant reaches. A transient node may not be rolled back
    (its `msg` with the ancestor could have the same shape again, as on `f(x) = f(S(x))`), so the
    only answer the whistle gets there is a split. -/
def findWhistleT (hist : List Entry) (t : Tm) : Option Entry :=
  (hist.takeWhile fun e => !e.global).find? fun e => embed e.term t

/-- Supercompile the configuration `t` under the ancestors `hist`; returns the residual term and
    leaves the residual definitions in the state. -/
def sc (p : Prog) : Nat → List Entry → Tm → M Tm
  | 0, _, _ => throw .fuel
  | n + 1, hist, t =>
    match t with
    | .var _ => pure t
    | .app (.con c) as => do return .app (.con c) (← as.mapM (sc p n hist))
    | .app h targs => do
      let k ← freshNat
      let step := drive p k t.size t
      let global := match step with
        | .caseVar .. | .ifEq .. => true
        | _ => false
      let live := match step with
        | .transient _ | .caseVar .. | .ifEq .. => true
        | _ => false
      if !live then return t
      if let some (e, θ) := findFold hist t global then
        modify fun s => { s with used := e.id :: s.used }
        let args ← e.params.mapM fun x => sc p n hist ((θ.lookup x).getD (.var x))
        return .app (.fn e.fname) args
      let split : M Tm := do
        -- Nothing in common with the ancestor (or a transient whistle): split `t` into its
        -- head and its arguments.
        let base ← freshNat
        let vs := (List.range targs.length).map fun i => s!"_{base}.s{i}"
        let r ← sc p n hist (.app h (vs.map .var))
        let rs ← targs.mapM (sc p n hist)
        return r.subst (vs.zip rs)
      if let some e := (if global then findWhistle hist t else findWhistleT hist t) then
        if !global then return ← split
        let (g, θa, _, fresh') := msg e.term t (← get).fresh
        if isVar g then return ← split
        else throw (.rollback e.id g θa fresh')
      let id ← freshNat
      let xs := t.fv
      let run : M Tm :=
        match step with
        | .transient t' => do
          let fname := s!"_f{id}"
          let r ← sc p n ({ id, term := t, fname, params := xs, global } :: hist) t'
          if (← get).used.contains id then
            emit { name := fname, pat := none, params := xs, body := r }
            return .app (.fn fname) (xs.map .var)
          else return r
        | .ifEq x b th el => do
          let fname := s!"_f{id}"
          let hist' := { id, term := t, fname, params := xs, global } :: hist
          let r1 ← sc p n hist' th
          let r2 ← sc p n hist' el
          let r := Tm.app .ifEq [.var x, b, r1, r2]
          if (← get).used.contains id then
            emit { name := fname, pat := none, params := xs, body := r }
            return .app (.fn fname) (xs.map .var)
          else return r
        | .caseVar x alts => do
          let gname := s!"_g{id}"
          let others := xs.filter (· != x)
          let hist' := { id, term := t, fname := gname, params := x :: others, global } :: hist
          for (c, ys, ta) in alts do
            let r ← sc p n hist' ta
            emit { name := gname, pat := some (c, ys), params := others, body := r }
          return .app (.fn gname) (.var x :: others.map .var)
        | _ => pure t
      tryCatch run fun
        | .rollback id' g θ fresh' =>
          if id' == id then do
            modify fun s => { s with fresh := fresh' }
            let r ← sc p n hist g
            let θ' ← θ.mapM fun (v, u) => do return (v, ← sc p n hist u)
            return r.subst θ'
          else throw (.rollback id' g θ fresh')
        | e => throw e

/-- The residual program and the residual term for `t`, or `none` if `fuel` did not suffice. -/
def supercompile (fuel : Nat) (p : Prog) (t : Tm) : Option (Prog × Tm) :=
  match (sc p fuel [] t).run {} with
  | .ok (r, st) => some (st.defs.reverse, r)
  | .error _ => none

/-! ## The statement of semantic preservation -/

def reserved (s : String) : Bool := s.startsWith "_"

mutual
  def Tm.names : Tm → List String
    | .var x => [x]
    | .app (.con _) as => Tm.namesList as
    | .app (.fn f) as => f :: Tm.namesList as
    | .app .ifEq as => Tm.namesList as
  def Tm.namesList : List Tm → List String
    | [] => []
    | a :: as => Tm.names a ++ Tm.namesList as
end

/-- No variable or function name of the input begins with `_`. -/
def Hygienic (p : Prog) (t : Tm) : Prop :=
  (∀ x ∈ t.names, reserved x = false) ∧
  ∀ r ∈ p, reserved r.name = false ∧ (∀ x ∈ r.params, reserved x = false) ∧
    (∀ x ∈ r.body.names, reserved x = false) ∧
    ∀ c ys, r.pat = some (c, ys) → ∀ y ∈ ys, reserved y = false

/-- Every rule binds its variables once and its body uses no others; a function is an f-function or a
    g-function, not both, and has at most one clause per constructor. -/
def WellFormed (p : Prog) : Prop :=
  (∀ r ∈ p, (r.params ++ (r.pat.map (·.2)).getD []).Nodup ∧
    ∀ x ∈ r.body.fv, x ∈ r.params ++ (r.pat.map (·.2)).getD []) ∧
  (∀ r ∈ p, ∀ r' ∈ p, r.name = r'.name → (r.pat.isSome = r'.pat.isSome) ∧
    (r.pat.map (·.1) = r'.pat.map (·.1) → r = r'))

def Evaluates (p : Prog) (t v : Tm) : Prop := ∃ n, eval n p t = some v

/-- A substitution of values for all the free variables of `t`. -/
def Closes (σ : Subst) (t : Tm) : Prop :=
  ∀ x ∈ t.fv, ∃ u, σ.lookup x = some u ∧ u.isValue = true

/-- **Semantic preservation**, both directions: on every closing substitution of values, the residual
    term in the residual program evaluates to `v` exactly when the original term in the original
    program does. The right-to-left direction says the residual program does not terminate more often.
    Stated, not proved. -/
def Preserves : Prop :=
  ∀ (fuel : Nat) (p : Prog) (t : Tm) (p' : Prog) (t' : Tm),
    WellFormed p → Hygienic p t → supercompile fuel p t = some (p', t') →
    ∀ (σ : Subst) (v : Tm), Closes σ t →
      (Evaluates p (t.subst σ) v ↔ Evaluates p' (t'.subst σ) v)

/-! ## Printing -/

partial def Tm.pp : Tm → String
  | .var x => x
  | .app (.con c) [] => c
  | .app (.con "Cons") [a, b] => s!"({a.pp} : {b.pp})"
  | .app (.con c) as => s!"{c}({", ".intercalate (as.map Tm.pp)})"
  | .app (.fn f) as => s!"{f}({", ".intercalate (as.map Tm.pp)})"
  | .app .ifEq [a, b, t, e] => s!"if {a.pp} = {b.pp} then {t.pp} else {e.pp}"
  | .app .ifEq as => s!"ifEq?({", ".intercalate (as.map Tm.pp)})"

def Rule.pp (r : Rule) : String :=
  let first := match r.pat with
    | some (c, ys) => [(Tm.app (.con c) (ys.map .var)).pp]
    | none => []
  s!"{r.name}({", ".intercalate (first ++ r.params)}) = {r.body.pp}"

def Prog.pp (p : Prog) : String := "\n".intercalate (p.map Rule.pp)

/-! ## The naive string matcher, and the pattern `AAB` -/

def v (x : String) : Tm := .var x
def call (f : String) (as : List Tm) : Tm := .app (.fn f) as
def cons (a b : Tm) : Tm := .app (.con "Cons") [a, b]
def nil : Tm := atom "Nil"
def strOf (cs : List String) : Tm := cs.foldr (fun c acc => cons (atom c) acc) nil

/-- Sørensen, Glück and Jones's matcher: on a mismatch `next` drops one character of the string and
    starts the whole pattern again. -/
def naive : Prog :=
  [ { name := "match", pat := none, params := ["p", "s"],
      body := call "loop" [v "p", v "s", v "p", v "s"] }
  , { name := "loop", pat := some ("Nil", []), params := ["ss", "op", "os"], body := atom "True" }
  , { name := "loop", pat := some ("Cons", ["p", "pp"]), params := ["ss", "op", "os"],
      body := call "x" [v "ss", v "p", v "pp", v "op", v "os"] }
  , { name := "x", pat := some ("Nil", []), params := ["p", "pp", "op", "os"], body := atom "False" }
  , { name := "x", pat := some ("Cons", ["s", "ss"]), params := ["p", "pp", "op", "os"],
      body := .app .ifEq [v "p", v "s", call "loop" [v "pp", v "ss", v "op", v "os"],
                          call "next" [v "os", v "op"]] }
  , { name := "next", pat := some ("Nil", []), params := ["op"], body := atom "False" }
  , { name := "next", pat := some ("Cons", ["s", "ss"]), params := ["op"],
      body := call "loop" [v "op", v "ss", v "op", v "ss"] } ]

def aab : Tm := strOf ["A", "A", "B"]
def matchAAB : Tm := call "match" [aab, v "s"]

def kmp : Option (Prog × Tm) := supercompile 200 naive matchAAB

#eval IO.println <| match kmp with
  | some (p, t) => s!"{t.pp}\nwhere\n{p.pp}"
  | none => "out of fuel"

/-- All strings over `A`, `B` of length at most `n`. -/
def strings : Nat → List (List String)
  | 0 => [[]]
  | n + 1 => strings n ++ ((strings n).filter (·.length == n)).flatMap fun s => [("A" :: s), ("B" :: s)]

/-- On every string of length at most `n`: do the two programs give the same answer, and how many
    unfoldings does each make in total? -/
def compare (n : Nat) : Option (Bool × Nat × Nat) :=
  kmp.bind fun (p', t') =>
    (strings n).foldlM (init := (true, 0, 0)) fun (ok, c0, c1) s =>
      let σ : Subst := [("s", strOf s)]
      match evalC 2000 naive (matchAAB.subst σ), evalC 2000 p' (t'.subst σ) with
      | some (a, k0), some (b, k1) => some (ok && a == b, c0 + k0, c1 + k1)
      | _, _ => none

#eval compare 10

/-- Unfoldings on `A^n B`: the naive matcher against the residual one. -/
def onRun (n : Nat) : Option (Tm × Nat × Nat) :=
  kmp.bind fun (p', t') =>
    let σ : Subst := [("s", strOf (List.replicate n "A" ++ ["B"]))]
    match evalC 100000 naive (matchAAB.subst σ), evalC 100000 p' (t'.subst σ) with
    | some (a, k0), some (_, k1) => some (a, k0, k1)
    | _, _ => none

#eval [onRun 2, onRun 20, onRun 200]

/-! ## Two more: a fold through a context, and a generalisation -/

def lists : Prog :=
  [ { name := "app", pat := some ("Nil", []), params := ["ys"], body := v "ys" }
  , { name := "app", pat := some ("Cons", ["x", "xs"]), params := ["ys"],
      body := cons (v "x") (call "app" [v "xs", v "ys"]) }
  , { name := "rev", pat := some ("Nil", []), params := ["acc"], body := v "acc" }
  , { name := "rev", pat := some ("Cons", ["x", "xs"]), params := ["acc"],
      body := call "rev" [v "xs", cons (v "x") (v "acc")] } ]

def showSc (p : Prog) (t : Tm) : String :=
  match supercompile 200 p t with
  | some (p', t') => s!"{t.pp}  ==>  {t'.pp}\nwhere\n{p'.pp}"
  | none => "out of fuel"

/-- Double append: the intermediate list disappears (one traversal of `xs`, then `ys`). -/
def appApp : Tm := call "app" [call "app" [v "xs", v "ys"], v "zs"]
#eval IO.println (showSc lists appApp)

/-- Reverse with an accumulator: `rev(xs', x : Nil)` embeds `rev(xs, Nil)`, the whistle blows, and the
    ancestor is generalised to `rev(xs, _a)`. Nothing is gained; the point is that it stops. -/
def revNil : Tm := call "rev" [v "xs", nil]
#eval IO.println (showSc lists revNil)

/-- Agreement of original and residual on all closing substitutions of `A`/`B` strings up to length `n`
    for each of the variables `xs`. -/
def agree (p : Prog) (t : Tm) (xs : List String) (n : Nat) : Option Bool :=
  (supercompile 200 p t).bind fun (p', t') =>
    let rec go : List String → Subst → Option Bool
      | [], σ =>
        match eval 500 p (t.subst σ), eval 500 p' (t'.subst σ) with
        | some a, some b => some (a == b)
        | _, _ => none
      | x :: rest, σ => (strings n).foldlM (init := true) fun ok s => (go rest ((x, strOf s) :: σ)).map (ok && ·)
    go xs []

#eval (agree lists appApp ["xs", "ys", "zs"] 3, agree lists revNil ["xs"] 6)

/-! ## The first Futamura projection, on the smallest interpreter that has one -/

/-- An interpreter for expressions `Lit n | X | Add a b` over unary numbers, with one input `x`. -/
def interp : Prog :=
  [ { name := "int", pat := some ("Lit", ["n"]), params := ["x"], body := v "n" }
  , { name := "int", pat := some ("X", []), params := ["x"], body := v "x" }
  , { name := "int", pat := some ("Add", ["a", "b"]), params := ["x"],
      body := call "add" [call "int" [v "a", v "x"], call "int" [v "b", v "x"]] }
  , { name := "add", pat := some ("Z", []), params := ["y"], body := v "y" }
  , { name := "add", pat := some ("S", ["m"]), params := ["y"],
      body := .app (.con "S") [call "add" [v "m", v "y"]] } ]

/-- The source program `x + (x + 1)`. Supercompiling the interpreter on it leaves no `int`, no `Add`
    and no `Lit`: the residual program is the compiled program. -/
def src : Tm := .app (.con "Add") [atom "X", .app (.con "Add") [atom "X", .app (.con "Lit") [.app (.con "S") [atom "Z"]]]]
#eval IO.println (showSc interp (call "int" [src, v "x"]))

/-! ## The obstacle to self-application, at the size of ten rules

`walk` runs a known three-state machine (`next`) on an unknown input and, like a supercompiler, keeps
the list of states it has been in and stops when the current state is in the list. Everything about
the list is determined by the machine: the best residual program is a three-state automaton with no
list in it. What comes out instead: `walk(bs, next(L0, b), L0 : Nil)` embeds the root
`walk(i, L0, Nil)` (`L0` by diving into `next(L0, b)`, `Nil` by diving into `L0 : Nil`), the root is
generalised to `walk(i, _l, _hist)`, and the residual program carries the state and the list as
unknowns and searches the list at run time. -/

def walker : Prog :=
  [ { name := "mem", pat := some ("Nil", []), params := ["x"], body := atom "False" }
  , { name := "mem", pat := some ("Cons", ["h", "t"]), params := ["x"],
      body := .app .ifEq [v "x", v "h", atom "True", call "mem" [v "t", v "x"]] }
  , { name := "next", pat := some ("L0", []), params := ["b"],
      body := .app .ifEq [v "b", atom "A", atom "L1", atom "L2"] }
  , { name := "next", pat := some ("L1", []), params := ["b"],
      body := .app .ifEq [v "b", atom "A", atom "L2", atom "L0"] }
  , { name := "next", pat := some ("L2", []), params := ["b"], body := atom "L2" }
  , { name := "walk", pat := none, params := ["i", "l", "hist"],
      body := call "seen" [call "mem" [v "hist", v "l"], v "i", v "l", v "hist"] }
  , { name := "seen", pat := some ("True", []), params := ["i", "l", "hist"],
      body := .app (.con "Fold") [v "l"] }
  , { name := "seen", pat := some ("False", []), params := ["i", "l", "hist"],
      body := call "input" [v "i", v "l", v "hist"] }
  , { name := "input", pat := some ("Nil", []), params := ["l", "hist"], body := atom "End" }
  , { name := "input", pat := some ("Cons", ["b", "bs"]), params := ["l", "hist"],
      body := call "walk" [v "bs", call "next" [v "l", v "b"], cons (v "l") (v "hist")] } ]

def walkL0 : Tm := call "walk" [v "i", atom "L0", nil]
#eval IO.println (showSc walker walkL0)
#eval agree walker walkL0 ["i"] 6

-- Number of rules: residual against original.
#eval (supercompile 200 walker walkL0).map fun (p', _) => (p'.length, walker.length)

/-! ### The same walker with the next state forced before it is stored

One g-function with a clause per state (`force`) makes `next(l, b)` a value before `walk` is called
again, so the state and the list in every later configuration are constants, no configuration embeds
an earlier one, and the residual program is the automaton: no list, no `mem`. The whistle is the same
one. What changed is how the program under supercompilation is written; this is "the trick" of
partial evaluation, and it works here because the set of states is finite and known. -/

def walkerForced : Prog :=
  (walker.filter fun r => !(r.name == "input" && r.pat.map (·.1) == some "Cons")) ++
  [ { name := "input", pat := some ("Cons", ["b", "bs"]), params := ["l", "hist"],
      body := call "force" [call "next" [v "l", v "b"], v "bs", v "l", v "hist"] } ] ++
  ["L0", "L1", "L2"].map fun s =>
    { name := "force", pat := some (s, []), params := ["bs", "l", "hist"],
      body := call "walk" [v "bs", atom s, cons (v "l") (v "hist")] }

#eval IO.println (showSc walkerForced walkL0)
#eval agree walkerForced walkL0 ["i"] 6

/-! ## Q2: transient chains

`f(x) = f(S(x))` drives forever in `Positive.lean` (`supercompile` returns `none`), because the
whistle is checked only on global nodes. With the transient whistle the node `f(S(x))` embeds the
transient ancestor `f(x)`, is split into `f(_s)` and `S(x)`, `f(_s)` folds to `f(x)` by renaming,
and the residual program is the loop itself. -/

/-- The transient loop `f(x) = f(S(x))`: `none` in `Positive.lean`, a one-rule program here. -/
def fSucc : Prog :=
  [ { name := "f", pat := none, params := ["x"], body := call "f" [.app (.con "S") [v "x"]] } ]
#eval IO.println (showSc fSucc (call "f" [v "x"]))
-- In Positive.lean this is `none` (out of fuel at 200); here it must terminate:
#eval (Turchin.supercompile 200 fSucc (call "f" [v "x"])).isSome

/-- Two constructors of growth per step: `f(x) = f(S(S(x)))`. -/
def fSucc2 : Prog :=
  [ { name := "f", pat := none, params := ["x"],
      body := call "f" [.app (.con "S") [.app (.con "S") [v "x"]]] } ]
#eval IO.println (showSc fSucc2 (call "f" [v "x"]))

/-- The growth goes through another f-function: `f(x) = g(S(x))`, `g(y) = f(y)`. -/
def fgLoop : Prog :=
  [ { name := "f", pat := none, params := ["x"], body := call "g" [.app (.con "S") [v "x"]] }
  , { name := "g", pat := none, params := ["y"], body := call "f" [v "y"] } ]
#eval IO.println (showSc fgLoop (call "f" [v "x"]))

/-- Growth inside a constructor argument, not at the head: `f(x) = f(Cons(A, x))`. -/
def fCons : Prog :=
  [ { name := "f", pat := none, params := ["x"],
      body := call "f" [.app (.con "Cons") [atom "A", v "x"]] } ]
#eval IO.println (showSc fCons (call "f" [v "x"]))

/-- A transient loop that returns a value on some inputs: `count(x) = if … ` is not needed;
    `d(x) = S(d(S(x)))` never bottoms out but each unfolding wraps a constructor. -/
def dSucc : Prog :=
  [ { name := "d", pat := none, params := ["x"],
      body := .app (.con "S") [call "d" [.app (.con "S") [v "x"]]] } ]
#eval IO.println (showSc dSucc (call "d" [v "x"]))

end Turchin
