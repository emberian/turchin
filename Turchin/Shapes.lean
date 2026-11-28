import Turchin.Positive

/-! # Q8 and Q9 for the call-by-name core

`scWith` changes the ancestor experiment one policy at a time. `compile` is the separate,
total Route D driver. `probe_returns` and `noFiniteKeys_walker` give the obstruction for exact
static history. The executable checks at the end use the original evaluator and its costs.

Neither `scWith` nor `compile` has a preservation theorem. Their outputs are compared with the
source by evaluation on the finite input lists in `examples` (`#guard`s at the end), and the
theorems about `compile` bound the size of its table (`shapes_bound`, `slots_count`).
-/
namespace Turchin.Shapes

inductive Whistle where
  | ordinary | root | normalize | descendant | branchFacts
  deriving Repr, BEq

def couples : Tm → Tm → Bool
  | .app h xs, .app k ys => h == k && embedAll xs ys
  | .var _, .var _ => true
  | _, _ => false

/-- Reduce transients even inside arguments and alternatives. A reduction that needs a
    split stays in place. Exhaustion is reported, including in an undemanded argument. -/
def normalize (p : Prog) : Nat → Tm → Option Tm
  | 0, _ => none
  | _ + 1, .var x => some (.var x)
  | n + 1, .app h as => do
    let t := Tm.app h (← as.mapM (normalize p n))
    match drive p 0 t.size t with
    | .transient u => normalize p n u
    | _ => return t

def Step.tested : Step → Option String
  | .caseVar x _ | .ifEq x .. => some x
  | _ => none

/-- A single unfolding of a rule with call-free RHS is safe under a constructor.
    Once a demanded test has run, rewrite that same test everywhere in its continuation.
    In particular the else arm knows the result even when its input atom stays unknown. -/
def passive : Tm → Bool
  | .var _ => true
  | .app (.fn _) _ => false
  | .app _ as => as.all passive

def simplifyTest (p : Prog) (x : String) (b : Tm) (taken : Bool) : Tm → Tm
  | .var y => v y
  | .app h as =>
    let t := Tm.app h (as.map (simplifyTest p x b taken))
    let t := match h with
      | .fn f =>
        if (p.filter (fun r : Rule => r.name == f)).all (fun r => passive r.body) then
          match drive p 0 t.size t with
          | .transient u => u
          | _ => t
        else t
      | _ => t
    match t with
    | .app .ifEq [a,c,th,el] =>
      if (a == v x && c == b) || (a == b && c == v x) then (if taken then th else el)
      else t
    | _ => t

/-- One bottom-up pass over pre-existing nodes. Contract only a constructor-selected clause
    or a decided atom test, without descending into newly created RHSs in this pass. -/
def knownPass (p : Prog) : Tm → Tm
  | .var x => v x
  | .app h as =>
    let args := as.map (knownPass p)
    let t := Tm.app h args
    match h, args with
    | .fn f, .app (.con c) _ :: _ =>
      if (p.clause f c).isSome then
        match drive p 0 1 t with
        | .transient u => u
        | _ => t
      else t
    | .ifEq, [a,b,th,el] =>
      match a, b with
      | .app (.con _) (_ :: _), _ => el
      | .app (.con _) [], .app (.con _) _ => if sameAtom a b then th else el
      | _, _ => t
    | _, _ => t

def refineStep (p : Prog) : Step → Step
  | .ifEq x b th el =>
    -- Positive.drive has no valid true refinement for an undriven call on the right.
    if isCall b then .stuck
    else if isAtom b then
      .ifEq x b (knownPass p (simplifyTest p x b true th)) (knownPass p (simplifyTest p x b false el))
    else .ifEq x b (knownPass p th) (knownPass p el)
  | .transient u => .transient (knownPass p u)
  | .caseVar x alts => .caseVar x (alts.map fun (c,ys,u) => (c,ys,knownPass p u))
  | s => s

/-- Entries keep the actual split variable. Only constructor fields introduce descendants.
    Fresh MSG parameters have no parent. Refinements are scoped to their case alternative. -/
structure Path where
  entries : List Entry := []
  tests : List (Nat × String) := []
  parents : List (String × String) := []

def Path.push (path : Path) (e : Entry) (test : Option String) : Path :=
  {path with entries := e :: path.entries, tests := (test.map (e.id, ·)).toList ++ path.tests}

def Path.fields (path : Path) (x : String) (ys : List String) : Path :=
  {path with parents := ys.map (·, x) ++ path.parents}

def descends (parents : List (String × String)) (child ancestor : String) : Bool :=
  -- Newest links first. All links to older generations occur strictly further down.
  (parents.foldl (fun (y, found) (v', p) =>
    if y == v' then (p, found || p == ancestor) else (y, found)) (child, child == ancestor)).2

def whistled (mode : Whistle) (path : Path) (t : Tm) (test : Option String) : Option Entry := do
  let x ← test
  path.entries.find? fun e => e.global && match mode with
    | .root => couples e.term t
    | .descendant => (path.tests.lookup e.id).any (descends path.parents x) && embed e.term t
    | _ => embed e.term t

/-- The recursion, folding and rollback of Positive.sc, with the prepass and comparison
    above as the only policy changes. Kept here to leave the reference implementation intact. -/
def scWith (mode : Whistle) (p : Prog) : Nat → Path → Tm → M Tm
  | 0, _, _ => throw .fuel
  | n + 1, path, raw => do
    let t ← if mode == .normalize then
      match normalize p (n + 1) raw with
      | some t => pure t
      | none => throw .fuel
    else pure raw
    match t with
    | .var _ => pure t
    | .app (.con c) as => do return .app (.con c) (← as.mapM (scWith mode p n path))
    | .app h targs => do
      let k ← freshNat
      let driven := drive p k t.size t
      let step := if mode == .branchFacts then refineStep p driven else driven
      let global := match step with
        | .caseVar .. | .ifEq .. => true
        | _ => false
      let live := match step with
        | .transient _ | .caseVar .. | .ifEq .. => true
        | _ => false
      if !live then return t
      if let some (e, θ) := findFold path.entries t global then
        modify fun s => { s with used := e.id :: s.used }
        let args ← e.params.mapM fun x => scWith mode p n path ((θ.lookup x).getD (.var x))
        return .app (.fn e.fname) args
      if let some e := whistled mode path t (Step.tested step) then
        let (g, θa, _, fresh') := msg e.term t (← get).fresh
        if isVar g then
          -- Nothing in common with the ancestor: split `t` into its head and its arguments.
          let base ← freshNat
          let vs := (List.range targs.length).map fun i => s!"_{base}.s{i}"
          let r ← scWith mode p n path (.app h (vs.map .var))
          let rs ← targs.mapM (scWith mode p n path)
          return r.subst (vs.zip rs)
        else throw (.rollback e.id g θa fresh')
      let id ← freshNat
      let xs := t.fv
      let run : M Tm :=
        match step with
        | .transient t' => do
          let fname := s!"_f{id}"
          let r ← scWith mode p n (path.push { id, term := t, fname, params := xs, global } none) t'
          if (← get).used.contains id then
            emit { name := fname, pat := none, params := xs, body := r }
            return .app (.fn fname) (xs.map .var)
          else return r
        | .ifEq x b th el => do
          let fname := s!"_f{id}"
          let child := path.push { id, term := t, fname, params := xs, global } (some x)
          let r1 ← scWith mode p n child th
          let r2 ← scWith mode p n child el
          let r := Tm.app .ifEq [.var x, b, r1, r2]
          if (← get).used.contains id then
            emit { name := fname, pat := none, params := xs, body := r }
            return .app (.fn fname) (xs.map .var)
          else return r
        | .caseVar x alts => do
          let gname := s!"_g{id}"
          let others := xs.filter (· != x)
          let child := path.push { id, term := t, fname := gname, params := x :: others, global } (some x)
          for (c, ys, ta) in alts do
            let r ← scWith mode p n (child.fields x ys) ta
            emit { name := gname, pat := some (c, ys), params := others, body := r }
          return .app (.fn gname) (.var x :: others.map .var)
        | _ => pure t
      tryCatch run fun
        | .rollback id' g θ fresh' =>
          if id' == id then do
            modify fun s => { s with fresh := fresh' }
            let r ← scWith mode p n path g
            let θ' ← θ.mapM fun (v, u) => do return (v, ← scWith mode p n path u)
            return r.subst θ'
          else throw (.rollback id' g θ fresh')
        | e => throw e

def fnNames : Tm → List String
  | .var _ => []
  | .app h as => (if let .fn f := h then [f] else []) ++ as.flatMap fnNames

def reachable (p : Prog) (t : Tm) : Prog := Id.run do
  let mut names := (fnNames t).eraseDups
  for _ in [:p.length] do
    let more := (p.filter fun r => names.contains r.name).flatMap fun r => fnNames r.body
    let names' := (names ++ more).eraseDups
    if names.length == names'.length then break
    names := names'
  return p.filter fun r => names.contains r.name

def specialize (mode : Whistle) (p : Prog) (t : Tm) (fuel : Nat := 200) : Option (Prog × Tm) :=
  match (scWith mode p fuel {} t).run {} with
  | .ok (r, st) =>
    let defs := st.defs.reverse
    -- A test with an undriven RHS can retain source calls in the refined driver.
    some (if mode == .branchFacts then reachable (defs ++ p) r else defs, r)
  | .error _ => none

def clause (f c : String) (ys xs : List String) (b : Tm) : Rule :=
  { name := f, pat := some (c, ys), params := xs, body := b }

def node (c : String) (xs : List Tm) : Tm := .app (.con c) xs

def varTm (x : Tm) := node "Var" [x]
def succTm (x : Tm) := node "S" [x]
def config (tag term : Tm) := node "Cfg" [tag, term]
def test (a b yes no : Tm) : Tm := .app .ifEq [a,b,yes,no]
def yes := atom "True"
def no := atom "False"

/-- States are Cfg(phase, syntax). Var(x) quotes an object variable with atom name x.
    A increases the syntax depth. B changes sides: L → R restarts at Var(X);
    R → L preserves the depth. A repeated state returns Fold(state), also on empty input. -/
def syntaxWalker : Prog :=
  (walker.filter fun r => r.name != "next" && !(r.name == "mem" && r.pat.map (·.1) == some "Cons")) ++
  [ clause "next" "Cfg" ["tag","q"] ["b"]
      (test (v "b") (atom "A") (config (v "tag") (succTm (v "q")))
        (call "turn" [v "tag",v "q"]))
  , clause "turn" "L" [] ["q"] (config (atom "R") (varTm (atom "X")))
  , clause "turn" "R" [] ["q"] (config (atom "L") (v "q"))
  , clause "mem" "Cons" ["h","t"] ["x"]
      (call "or" [call "eqCfg" [v "x",v "h"],call "mem" [v "t",v "x"]])
  , clause "or" "True" [] ["rest"] yes
  , clause "or" "False" [] ["rest"] (v "rest")
  , clause "eqCfg" "Cfg" ["a","q"] ["y"] (call "eqTag" [v "y",v "a",v "q"])
  , clause "eqTag" "Cfg" ["b","r"] ["a","q"]
      (test (v "a") (v "b") (call "eqSyntax" [v "q",v "r"]) no)
  , clause "eqSyntax" "S" ["u"] ["y"] (call "eqS" [v "y",v "u"])
  , clause "eqSyntax" "Var" ["x"] ["y"] (call "eqVar" [v "y",v "x"])
  , clause "eqS" "S" ["v"] ["u"] (call "eqSyntax" [v "u",v "v"])
  , clause "eqS" "Var" ["v"] ["u"] no
  , clause "eqVar" "S" ["v"] ["x"] no
  , clause "eqVar" "Var" ["v"] ["x"] (test (v "x") (v "v") yes no) ]

def walkSyntax := call "walk" [v "i",config (atom "L") (varTm (v "x")),nil]
def runInterp := call "int" [src,v "x"]

/-- The first ordinary rollback on walker is at an input split; walk itself is transient.
    The next input is a constructor field of the previous one. -/
example :
    let older := call "input" [v "i", atom "L0", nil]
    let newer := call "input" [v "bs", call "next" [atom "L0", atom "A"], cons (atom "L0") nil]
    couples older newer && descends [("bs","i")] "bs" "i" = true := by decide

def counts (m : Whistle) : List (Option Nat) := [ (naive, matchAAB), (lists, appApp), (lists, revNil),
  (interp, runInterp), (walker, walkL0), (walkerForced, walkL0), (syntaxWalker, walkSyntax)
  ].map fun (p,t) => (specialize m p t 200).map (fun pair : Prog × Tm => pair.1.length)

#eval counts .ordinary
-- Residual rule counts on the seven examples: `walker` goes from 21 rules to 8 with branch facts.
#guard counts .ordinary == [some 9, some 4, some 2, some 4, some 21, some 8, some 69]
#guard counts .branchFacts == [some 8, some 4, some 2, some 6, some 8, some 8, some 90]
#eval counts .root
#eval counts .normalize
#eval counts .descendant
#eval counts .branchFacts

/-! ## Route D

A finite dictionary of rooted tree patterns, including a flat pattern for each call signature.
Before residualisation, survey one-step successors breadth first up to a program/initial-data
budget. This is a bounded static analysis, even on an infinite transient chain. It changes no
entry afterwards. Every cut binds the omitted pieces as residual arguments. Prefixes are
ordered by number of retained heads, then by repeated-variable constraints; ties between
incomparable maxima use dictionary order. A table hit needs no path or rollback. -/

def rigid : Tm → Nat
  | .var _ => 0
  | .app _ as => 1 + (as.map rigid).sum

def constructors : Tm → Nat
  | .var _ => 0
  | .app h as => (if let .con _ := h then 1 else 0) + (as.map constructors).sum

def vars (n : Nat) := (List.range n).map fun i => v s!"_v{i}"
def canon (t : Tm) := t.subst (t.fv.zip (vars t.fv.length))

def roots : Tm → List Tm
  | .var _ => []
  | .app (.con _) as => as.flatMap roots
  | t => [canon t]

def oneStep (p : Prog) (t : Tm) := refineStep p (drive p 0 t.size t)

def successors (p : Prog) (t : Tm) : List Tm :=
  match oneStep p t with
  | .transient u => roots u
  | .caseVar _ alts => alts.flatMap fun (_, _, u) => roots u
  | .ifEq _ _ th el => roots th ++ roots el
  | _ => []

/-- Limit open constructor chains by the longest constructor path present in the static
    syntax. A chain ending at a variable or a delayed call describes dynamic data. Entirely
    closed constructor data (e.g. a finite walker's resolved history) uses the size limit. -/
def fitsSpines (bound run : Nat) : Tm → Bool
  | .var _ => run ≤ bound
  | .app (.con _) as => as.all (fitsSpines bound (run + 1))
  | .app _ as => run ≤ bound && as.all (fitsSpines bound 0)

def dataDepth (run : Nat) : Tm → Nat
  | .var _ => run
  | .app (.con _) as => (as.map (dataDepth (run+1))).foldl max (run+1)
  | .app _ as => (as.map (dataDepth 0)).foldl max run

def spineLimit (p : Prog) (t : Tm) :=
  (p.map fun r => dataDepth 0 r.body).foldl max (dataDepth 0 t)

def survey (p : Prog) (limit spine : Nat) : Nat → List Tm → List Tm → List Tm
  | 0, _, _ | _ + 1, _, [] => []
  | n + 1, seen, key :: todo =>
    let seen := key :: seen
    let us := (successors p key).eraseDups.filter fun u =>
      u.size ≤ limit && fitsSpines spine 0 u && !seen.contains u && !todo.contains u
    key :: survey p limit spine n seen (todo ++ us)

theorem survey_bound (p : Prog) (limit spine n : Nat) (seen todo : List Tm) :
    (survey p limit spine n seen todo).length ≤ n := by
  induction n generalizing seen todo with
  | zero => simp [survey]
  | succ n ih =>
    cases todo with
    | nil => simp [survey]
    | cons a as => exact Nat.succ_le_succ (ih _ _)

def budget (p : Prog) (t : Tm) := (1 + p.length) * (t.size + constructors t)
def sizeLimit (p : Prog) (t : Tm) :=
  t.size + (1 + constructors t) * (1 + (p.map (·.body.size)).foldl max 0)

def flat (p : Prog) : List Tm :=
  .app .ifEq (vars 4) :: p.map fun r =>
    call r.name (vars (r.params.length + (if r.pat.isSome then 1 else 0)))

/-- Order by specificity; the final tie-break is stable. The rigid count alone cannot tell
    f(x,x) and f(x,y) apart. -/
def rank (t : Tm) :=
  let heads := rigid t
  (heads, t.size - heads - t.fv.length)

def Shapes (p : Prog) (t : Tm) : List Tm :=
  let keys := survey p (sizeLimit p t) (spineLimit p t) (budget p t) [] (roots t).eraseDups
  (keys ++ flat p).eraseDups.mergeSort fun a b =>
    let (ha, va) := rank a
    let (hb, vb) := rank b
    ha > hb || (ha == hb && va ≥ vb)

private theorem dedup_bound (xs : List Tm) : xs.eraseDups.length ≤ xs.length := by
  match xs with
  | [] => exact Nat.le_refl 0
  | x :: xs =>
    rw [List.eraseDups_cons]
    exact Nat.succ_le_succ (Nat.le_trans (dedup_bound _) (List.length_filter_le ..))
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem shapes_bound (p : Prog) (t : Tm) : (Shapes p t).length ≤ budget p t + (p.length+1) := by
  unfold Shapes
  rw [List.length_mergeSort]
  apply Nat.le_trans (dedup_bound _)
  rw [List.length_append]
  exact Nat.add_le_add (survey_bound ..) (by simp [flat])

structure Slot where
  key : Tm
  name : String
  params : List String
  step : Step

def slots (p : Prog) (keys : List Tm) : List Slot :=
  keys.zipIdx.map fun (k, i) =>
    let s := oneStep p k
    let xs := k.fv
    let params := match s with
      | .caseVar x _ => x :: xs.filter (· != x)
      | _ => xs
    ⟨k, s!"_k{i}", params, s⟩

/-- One slot, and so one cached driving step, per key: `slots` is a `map`. The content is in
    `shapes_bound`, which bounds the number of keys by the program and the initial term. -/
theorem slots_count (p : Prog) (keys : List Tm) : (slots p keys).length = keys.length := by
  simp [slots]

/-- Bind cut pieces in the residual call. Each binding of a rooted pattern is a proper
    subterm, so the input term's own size covers all nested cuts. Original calls in a
    stuck equation are backed by the reachable source clauses. -/
def link (ss : List Slot) : Nat → Tm → Tm
  | 0, t => t
  | _ + 1, .var x => v x
  | n + 1, .app (.con c) as => node c (as.map (link ss n))
  | n + 1, t@(.app h as) =>
    match ss.findSome? (fun s => (matchTm s.key t []).map fun σ => (s.name, s.params, σ)) with
    | some (name, xs, σ) => call name (xs.map fun x => link ss n ((σ.lookup x).getD (v x)))
    | none => .app h (as.map (link ss n))

def equations (ss : List Slot) (s : Slot) : Prog :=
  let wire t := link ss t.size t
  let f (b : Tm) : Prog := [⟨s.name, none, s.params, b⟩]
  match s.step with
  | .transient u => f (wire u)
  | .ifEq x b th el => f (test (v x) b (wire th) (wire el))
  | .caseVar _ alts => alts.map fun (c,ys,u) => clause s.name c ys s.params.tail (wire u)
  | _ => f s.key

def inlineRule (r : Rule) : Tm → Tm
  | .var x => v x
  | .app h as =>
    let args := as.map (inlineRule r)
    if h == .fn r.name then r.body.subst (r.params.zip args) else .app h args

/-- Eliminate nonrecursive generated f-equations. Substitution preserves call-by-name;
    a cycle retains at least its last equation. Never inline source clauses. -/
def contract (names : List String) (p : Prog) (t : Tm) : Prog × Tm := Id.run do
  let mut rs := reachable p t
  let mut entry := t
  for name in names do
    if let some r := rs.first name then
      if r.pat.isNone && !(fnNames r.body).contains name then
        rs := (rs.filter (·.name != name)).map fun a => {a with body := inlineRule r a.body}
        entry := inlineRule r entry
  return (reachable rs entry, entry)

/-- Total. The finite dictionary is computed before residualisation, then traversed once.
    Linking, reachability, and the optional equation contraction use bounded/structural recursion. -/
def compile (p : Prog) (t : Tm) : Prog × Tm :=
  let ss := slots p (Shapes p t)
  contract (ss.map (·.name)) (ss.flatMap (equations ss) ++ p) (link ss t.size t)


/-! ## What a finite static memo key would have to distinguish

All the separating words use just A and B and the closing substitution x := X.
Returns refers directly to Positive.whnf, with arbitrary larger fuel and existential cost. -/
def Returns (t u : Tm) : Prop :=
  ∃ k, ∀ n ≥ k, ∃ cost, whnf n syntaxWalker t = some (u, cost)

theorem returnsCon (c : String) (cs : List Tm) : Returns (node c cs) (node c cs) := by
  refine ⟨1, ?_⟩
  intro n h
  cases n with
  | zero => contradiction
  | succ n => exact ⟨0, rfl⟩

/-- Compute the body selected by a known constructor, exactly as in whnf. -/
def selectG (f c : String) (fields args : List Tm) : Option Tm := do
  let r ← syntaxWalker.clause f c
  let (_, ys) ← r.pat
  if ys.length == fields.length && r.params.length == args.length then
    some (r.body.subst (ys.zip fields ++ r.params.zip args))
  else none

theorem returnsG {f c : String} {fields args : List Tm} {a u w : Tm}
    (hg : ((syntaxWalker.first f).bind Rule.pat).isSome = true)
    (hs : selectG f c fields args = some u)
    (ha : Returns a (node c fields)) (hu : Returns u w) :
    Returns (call f (a :: args)) w := by
  obtain ⟨ka, ha⟩ := ha
  obtain ⟨ku, hu⟩ := hu
  refine ⟨max ka ku + 1, ?_⟩
  intro n hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨ia, ea⟩ := ha n (by omega)
  obtain ⟨iu, eu⟩ := hu n (by omega)
  refine ⟨ia + iu + 1, ?_⟩
  cases hf : syntaxWalker.first f with
  | none => simp [hf] at hg
  | some r =>
    cases hp : r.pat with
    | none => simp [hf, hp] at hg
    | some pair =>
      cases hc : syntaxWalker.clause f c with
      | none => simp [selectG, hc] at hs
      | some r' =>
        obtain ⟨name, pat, params, body⟩ := r'
        cases pat with
        | none => simp [selectG, hc] at hs
        | some pat =>
          obtain ⟨tag, ys⟩ := pat
          by_cases hl : ys.length = fields.length
          · by_cases hr : params.length = args.length
            · simp [selectG, hc, hl, hr] at hs
              simp [call, whnf, hf, hp, ea, node, hc, hl, hr, hs, eu]
            · simp [selectG, hc, hr] at hs
          · simp [selectG, hc, hl] at hs

def quoted : Nat → Tm
  | 0 => varTm (atom "X")
  | n+1 => succTm (quoted n)

structure Key where
  right : Bool
  depth : Nat
  deriving BEq, DecidableEq, Repr

def Key.term (k : Key) := config (atom (if k.right then "R" else "L")) (quoted k.depth)
def truth (b : Bool) := if b then yes else no

theorem returnsBool (b : Bool) : Returns (truth b) (truth b) := by
  cases b <;> exact returnsCon _ _

theorem syntaxEq (i j : Nat) :
    Returns (call "eqSyntax" [quoted i, quoted j]) (truth (i == j)) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨6, fun n hn => by
                      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
                      exact ⟨3, by rw [Nat.add_comm]; rfl⟩⟩
    | succ j =>
      apply returnsG rfl rfl (returnsCon _ _)
      exact returnsG rfl rfl (returnsCon _ _) (returnsBool false)
  | succ i ih =>
    cases j with
    | zero =>
      apply returnsG rfl rfl (returnsCon _ _)
      exact returnsG rfl rfl (returnsCon _ _) (returnsBool false)
    | succ j =>
      apply returnsG rfl rfl (returnsCon _ _)
      exact returnsG rfl rfl (returnsCon _ _) (ih j)

theorem ifAtoms (a b : String) (th el w : Tm)
    (h : Returns (if a == b then th else el) w) :
    Returns (test (atom a) (atom b) th el) w := by
  obtain ⟨k, h⟩ := h
  refine ⟨k+2, ?_⟩
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ n)
  rw [Nat.add_comm]
  obtain ⟨cost, he⟩ := h (d+1) (by omega)
  refine ⟨0 + 0 + cost + 1, ?_⟩
  change (whnf (d+1) syntaxWalker (if a == b then th else el)).map _ = _
  rw [he]
  rfl

def sameKey (a b : Key) := if a.right == b.right then a.depth == b.depth else false
def hit (q : Key) (hs : List Key) := hs.any (sameKey q)

theorem cfgEq {a b : Tm} (q r : Key) (ha : Returns a q.term) (hb : Returns b r.term) :
    Returns (call "eqCfg" [a,b]) (truth (sameKey q r)) := by
  obtain ⟨s,i⟩ := q
  obtain ⟨t,j⟩ := r
  apply returnsG rfl rfl ha
  apply returnsG rfl rfl hb
  apply ifAtoms
  cases s <;> cases t
  all_goals first | exact syntaxEq i j | exact returnsBool false

inductive Hist : Tm → List Key → Prop where
  | empty : Hist nil []
  | push {a q h hs} : Returns a q.term → Hist h hs → Hist (cons a h) (q :: hs)

theorem membership {h hs a} (q : Key) (ha : Returns a q.term) (hh : Hist h hs) :
    Returns (call "mem" [h,a]) (truth (hit q hs)) := by
  induction hh with
  | empty => exact returnsG rfl rfl (returnsCon _ _) (returnsBool false)
  | @push b r t ts hb _ ih =>
    apply returnsG rfl rfl (returnsCon _ _)
    change Returns (call "or" [call "eqCfg" [a,b], call "mem" [t,a]]) (truth (hit q (r :: ts)))
    have he := cfgEq q r ha hb
    cases e : sameKey q r with
    | false =>
      rw [e] at he
      simpa [hit, e] using (returnsG (f := "or") (args := [call "mem" [t,a]]) rfl rfl he ih)
    | true =>
      rw [e] at he
      simpa [hit, e] using
        (returnsG (f := "or") (args := [call "mem" [t,a]]) rfl rfl he (returnsBool true))

def Key.move (q : Key) (letterA : Bool) : Key :=
  if letterA then {q with depth := q.depth+1}
  else if q.right then ⟨false,q.depth⟩ else ⟨true,0⟩

def letter (a : Bool) := atom (if a then "A" else "B")

theorem nextKey {state : Tm} (q : Key) (a : Bool) (h : Returns state q.term) :
    Returns (call "next" [state,letter a]) (q.move a).term := by
  obtain ⟨s,i⟩ := q
  apply returnsG rfl rfl h
  apply ifAtoms
  cases a <;> cases s
  all_goals first
    | exact returnsCon _ _
    | exact returnsG rfl rfl (returnsCon _ _) (returnsCon _ _)

def word : List Bool → Tm
  | [] => nil
  | a :: as => cons (letter a) (word as)

def repeats (q : Key) (hs : List Key) : List Bool → Bool
  | [] => hit q hs
  | a :: as => hit q hs || repeats (q.move a) (q :: hs) as

def resultTag (folds : Bool) := if folds then "Fold" else "End"

theorem enterWalk {i a h w : Tm}
    (he : Returns (call "seen" [call "mem" [h,a],i,a,h]) w) :
    Returns (call "walk" [i,a,h]) w := by
  obtain ⟨k, hk⟩ := he
  refine ⟨k+1, ?_⟩
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨cost,e⟩ := hk d (by omega)
  refine ⟨cost+1, ?_⟩
  change (whnf d syntaxWalker (call "seen" [call "mem" [h,a],i,a,h])).map _ = _
  rw [e]
  rfl

/-- Simulation for every binary input, allowing the actual state and the states in the
    actual history to be unevaluated thunks. Only the observable result tag is needed. -/
theorem walkTag (is : List Bool) {a h : Tm} (q : Key) {hs : List Key}
    (ha : Returns a q.term) (hh : Hist h hs) :
    ∃ cs, Returns (call "walk" [word is,a,h]) (node (resultTag (repeats q hs is)) cs) := by
  induction is generalizing a h q hs with
  | nil =>
    have hm := membership q ha hh
    cases e : hit q hs with
    | true =>
      rw [e] at hm
      refine ⟨[a], enterWalk (returnsG rfl rfl hm ?_)⟩
      simp only [repeats, e]
      exact returnsCon _ _
    | false =>
      rw [e] at hm
      refine ⟨[], enterWalk (returnsG rfl rfl hm ?_)⟩
      change Returns (call "input" [nil,a,h]) _
      apply returnsG rfl rfl (returnsCon _ _)
      simp only [repeats,e]
      exact returnsCon _ _
  | cons b bs ih =>
    have hm := membership q ha hh
    cases e : hit q hs with
    | true =>
      rw [e] at hm
      refine ⟨[a], enterWalk (returnsG rfl rfl hm ?_)⟩
      change Returns (node "Fold" [a]) _
      simp only [repeats,e,Bool.true_or]
      exact returnsCon _ _
    | false =>
      rw [e] at hm
      obtain ⟨cs,rec⟩ := ih (q.move b) (nextKey q b ha) (.push ha hh)
      refine ⟨cs,enterWalk (returnsG rfl rfl hm ?_)⟩
      change Returns (call "input" [word (b :: bs),a,h]) _
      apply returnsG rfl rfl (returnsCon _ _)
      change Returns (call "walk" [word bs,call "next" [a,letter b],cons a h]) _
      simpa [repeats,e] using rec

def segment (r : Bool) : Nat → List Key
  | 0 => []
  | n+1 => ⟨r,n⟩ :: segment r n

theorem hit_append (q : Key) (s t : List Key) :
    hit q (s ++ t) = (hit q s || hit q t) := List.any_append

theorem hit_segment (s r : Bool) (m n : Nat) :
    hit ⟨s,m⟩ (segment r n) = (s == r && decide (m < n)) := by
  induction n with
  | zero => simp [hit,segment]
  | succ n ih =>
    change (sameKey ⟨s,m⟩ ⟨r,n⟩ || hit ⟨s,m⟩ (segment r n)) = _
    rw [ih]
    have eq : ((m == n) || decide (m < n)) = decide (m < n+1) := by
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    cases s <;> cases r <;> simp [sameKey,eq]

theorem advanceA (s : Bool) (n i : Nat) (hs : List Key) (tail : List Bool)
    (outside : ∀ m, hit ⟨s,m⟩ hs = false) :
    repeats ⟨s,i⟩ (segment s i ++ hs) (List.replicate n true ++ tail) =
    repeats ⟨s,i+n⟩ (segment s (i+n) ++ hs) tail := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, repeats, hit_append, hit_segment, outside]
    simpa [Key.move, segment, Nat.add_assoc, Nat.add_comm 1] using ih (i+1)

def probeWord (n m : Nat) := List.replicate n true ++ false :: (List.replicate m true ++ [false])

theorem probe_observation (n m : Nat) :
    repeats ⟨false,0⟩ [] (probeWord n m) = decide (m ≤ n) := by
  unfold probeWord
  rw [show ([] : List Key) = segment false 0 ++ [] from rfl, advanceA false n 0 _ _ (fun _ => rfl)]
  simp only [Nat.zero_add, List.append_nil]
  rw [repeats, hit_segment]
  simp only [beq_self_eq_true, Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_or]
  change repeats ⟨true,0⟩ (segment true 0 ++ segment false (n+1)) _ = _
  rw [advanceA true m 0 _ _ (fun j => by simp [hit_segment])]
  simp only [Nat.zero_add, repeats, hit_append, hit_segment]
  simp only [Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_or]
  simp only [show (true == false) = false from rfl, Bool.false_and, Bool.false_or]
  change (hit ⟨false,m⟩ (segment true (m+1) ++ segment false (n+1))) = _
  simp [hit_append, hit_segment, Nat.lt_succ_iff]

/-- Directly about the source walk call under Positive.whnf. -/
theorem probe_returns (n m : Nat) :
    ∃ cs, Returns (walkSyntax.subst [("i",word (probeWord n m)), ("x",atom "X")])
      (node (if m ≤ n then "Fold" else "End") cs) := by
  have h := walkTag (probeWord n m) ⟨false,0⟩ (returnsCon _ _) .empty
  rw [probe_observation] at h
  change ∃ cs, Returns (call "walk" [word (probeWord n m),Key.term ⟨false,0⟩,nil]) _
  simp [resultTag] at h
  exact h

/-- Any representation of the complete post-separator memory that answers every common
    continuation must distinguish all n. Querying at each of the two prefix lengths suffices. -/
theorem distinguish {α : Type} (key : Nat → α) (query : α → Nat → Bool)
    (correct : ∀ n m, query (key n) m = repeats ⟨false,0⟩ [] (probeWord n m))
    {i j : Nat} (same : key i = key j) : i = j := by
  have eqAt (m : Nat) : decide (m ≤ i) = decide (m ≤ j) := by
    simpa [correct, probe_observation] using congrArg (fun a => query a m) same
  have a := eqAt i
  have b := eqAt j
  simp at a b
  omega

theorem noFiniteKeys (k : Nat) (key : Nat → Fin k) (query : Fin k → Nat → Bool) :
    ¬ (∀ n m, query (key n) m = repeats ⟨false,0⟩ [] (probeWord n m)) := by
  intro h
  let val (i : Nat) := (key i).val
  have inj {i j} (he : val i = val j) : i = j := distinguish key query h (Fin.ext he)
  have nd : ((List.range (k+1)).map val).Nodup := by
    apply List.Pairwise.map _ _ List.nodup_range
    exact fun _ _ ne he => ne (inj he)
  have bound := nd.length_le_of_subset (l₂ := List.range k) (by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact List.mem_range.mpr (key i).isLt)
  simp at bound
  omega

/-- `Returns` determines the returned term. -/
theorem returns_unique {t u w : Tm} (a : Returns t u) (b : Returns t w) : u = w := by
  obtain ⟨k,hk⟩ := a
  obtain ⟨j,hj⟩ := b
  obtain ⟨c,hc⟩ := hk (max k j) (Nat.le_max_left ..)
  obtain ⟨d,hd⟩ := hj (max k j) (Nat.le_max_right ..)
  rw [hc] at hd
  exact (Prod.mk.inj (Option.some.inj hd)).1

/-- The same obstruction on the source program under `Positive.whnf`: no map from the length
    `n` of the first block into a finite set determines, for every length `m` of the second
    block, whether `walkSyntax` on `probeWord n m` returns `Fold` or `End`. The counting part
    is the pigeonhole argument of `noFiniteKeys`; `probe_returns` supplies the program. -/
theorem noFiniteKeys_walker (k : Nat) (key : Nat → Fin k) (query : Fin k → Nat → Bool) :
    ¬ (∀ n m, ∃ cs, Returns (walkSyntax.subst [("i",word (probeWord n m)), ("x",atom "X")])
        (node (if query (key n) m then "Fold" else "End") cs)) := by
  intro h
  apply noFiniteKeys k key query
  intro n m
  obtain ⟨cs,a⟩ := h n m
  obtain ⟨ds,b⟩ := probe_returns n m
  have eq := returns_unique a b
  rw [probe_observation]
  cases q : query (key n) m <;> by_cases le : m ≤ n <;> simp [q,le,node] at eq ⊢

#print axioms noFiniteKeys_walker

/-! ## A hand-derived separation for syntaxWalker

In the first L phase the visited depths form [0,n]. During the first R phase a pointer into
that original unary term counts the unmatched suffix. Crossing its Var leaf establishes
m > n permanently. Returning to L above that interval (or with a different variable name)
has no more comparisons to make: the next B goes back to the previously visited R0.
The four input functions below are static control; the remaining depth and syntax are data. -/
def separated : Prog :=
  let foldLeft := node "Fold" [config (atom "L") (v "q")]
  let foldRight := node "Fold" [config (atom "R") (varTm (atom "X"))]
  let input (name : String) (xs : List String) (onA onB : Tm) :=
    [clause name "Nil" [] xs (atom "End"),
     clause name "Cons" ["b","bs"] xs (test (v "b") (atom "A") onA onB)]
  input "left" ["q","x"] (call "left" [v "bs",succTm (v "q"),v "x"])
      (call "right" [v "bs",varTm (atom "X"),v "q",v "x"]) ++
    input "right" ["q","remaining","x"]
      (call "consume" [v "remaining",v "bs",succTm (v "q"),v "x"])
      (test (v "x") (atom "X") foldLeft (call "lastL" [v "bs",v "q"])) ++
    [clause "consume" "S" ["rest"] ["bs","q","x"] (call "right" [v "bs",v "q",v "rest",v "x"]),
     clause "consume" "Var" ["name"] ["bs","q","x"] (call "over" [v "bs",v "q"])] ++
    input "over" ["q"] (call "over" [v "bs",succTm (v "q")]) (call "lastL" [v "bs",v "q"]) ++
    input "lastL" ["q"] (call "lastL" [v "bs",succTm (v "q")]) foldRight

def separatedEntry := call "left" [v "i",varTm (v "x"),v "x"]

/-! ## Executable checks with the original evaluator -/

def modeList := [Whistle.ordinary, .root, .normalize, .descendant, .branchFacts]

def matcherCosts (r : Prog × Tm) (words : List (List String)) : Option (Bool × Nat × Nat) :=
  words.foldlM (init := (true,0,0)) fun (ok, left, right) word => do
    let σ := [("s", strOf word)]
    let (a,i) ← evalC 4000 naive (matchAAB.subst σ)
    let (b,j) ← evalC 4000 r.1 (r.2.subst σ)
    return (ok && a == b, left+i, right+j)

def matcherCheck (r : Prog × Tm) :=
  (matcherCosts r (strings 10), matcherCosts r [List.replicate 200 "A" ++ ["B"]])

#eval modeList.map fun m => (specialize m naive matchAAB).map matcherCheck
#eval matcherCheck (compile naive matchAAB)

def onInputs (p : Prog) (t : Tm) (r : Prog × Tm) (inputs : List Subst) : Bool :=
  inputs.all fun σ =>
    match eval 1500 p (t.subst σ), eval 1500 r.1 (r.2.subst σ) with
    | some a, some b => a == b
    | _, _ => false

def numer : Nat → Tm
  | 0 => atom "Z"
  | n+1 => succTm (numer n)

def wordInputs (varName : String) (n : Nat) :=
  (strings n).map fun w => [(varName,strOf w)]

def appInputs : List Subst := Id.run do
  let mut inputs := []
  for x in strings 3 do
    for y in strings 3 do
      for z in strings 3 do
        inputs := [("xs",strOf x),("ys",strOf y),("zs",strOf z)] :: inputs
  return inputs

def syntaxInputs := (wordInputs "i" 6).flatMap fun σ => ["X","Y"].map fun x => ("x",atom x) :: σ

def examples : List (Prog × Tm × List Subst) :=
  [(lists,appApp,appInputs), (lists,revNil,wordInputs "xs" 6),
   (interp,runInterp,(List.range 24).map fun i => [("x",numer i)]),
   (walker,walkL0,wordInputs "i" 6), (walkerForced,walkL0,wordInputs "i" 6),
   (syntaxWalker,walkSyntax,syntaxInputs)]

#guard modeList.all fun m => examples.all fun (p,t,inputs) =>
  (specialize m p t).any fun r => onInputs p t r inputs
#guard examples.all fun (p,t,inputs) => onInputs p t (compile p t) inputs

#guard onInputs syntaxWalker walkSyntax (separated,separatedEntry) syntaxInputs

def probeCosts (p : Prog) (t : Tm) (n m : Nat) : Option (String × Nat) := do
  let (value,cost) ← evalC 4000 p (t.subst [("i",word (probeWord n m)),("x",atom "X")])
  return (value.pp,cost)

#eval ([(syntaxWalker,walkSyntax)] ++ (modeList.filterMap fun m => specialize m syntaxWalker walkSyntax)
  ++ [compile syntaxWalker walkSyntax,(separated,separatedEntry)]).map fun (p,t) =>
    (probeCosts p t 8 8, probeCosts p t 8 9)

def shapeSizes := [(naive, matchAAB), (interp, runInterp), (walker, walkL0),
  (walkerForced, walkL0), (syntaxWalker, walkSyntax)].map fun (p,t) =>
    ((Shapes p t).length, (compile p t).1.length)

#eval shapeSizes
#guard shapeSizes == [(15,6),(10,14),(21,8),(28,8),(22,25)]

def display (r : Prog × Tm) := s!"{r.2.pp}\n{r.1.pp}"
#eval IO.println (display (compile naive matchAAB))
#eval IO.println (display (compile interp runInterp))
#eval IO.println (display (compile walker walkL0))

/-- A syntactic certificate of single-pass consumption: calls may pass only the fresh tail.
    Tests may inspect only the fresh head. Each terminal branch returns a closed constructor value. -/
def streamBody (names : List String) (hd tl : Option String) : Tm → Bool
  | .app (.fn f) [.var x] => names.contains f && some x == tl
  | .app .ifEq [.var x, .app (.con _) [], th, el] =>
    some x == hd && streamBody names hd tl th && streamBody names hd tl el
  | t@(.app (.con _) _) => t.isValue
  | _ => false

def streamAutomaton (r : Prog × Tm) (input : String) : Bool :=
  let names := r.1.map (·.name)
  match r.2 with
  | .app (.fn start) [.var x] => names.contains start && x == input && r.1.all fun rule =>
    rule.params.isEmpty && match rule.pat with
    | some ("Cons", [hd,tl]) => streamBody names (some hd) (some tl) rule.body
    | some ("Nil", []) => streamBody names none none rule.body
    | _ => false
  | _ => false

def sourceFree : Tm → Bool
  | .var _ => true
  | .app h as => !(h == .fn "int" || h == .con "Add" || h == .con "Lit" || h == .con "X")
    && as.all sourceFree

#guard streamAutomaton (compile naive matchAAB) "s"
#guard (specialize .branchFacts walker walkL0).any (streamAutomaton · "i")
#guard streamAutomaton (compile walker walkL0) "i"
#guard streamAutomaton (compile walkerForced walkL0) "i"
#guard let (p,t) := compile interp runInterp
       sourceFree t && p.all fun r => r.name != "int" && sourceFree r.body &&
         !(r.pat.any fun (tag,_) => ["Add","Lit","X"].contains tag)

-- Even the all-transient example of Q2 gets a finite, recursive residual equation.
def growing : Prog := [⟨"grow",none,["x"],call "grow" [succTm (v "x")]⟩]
#eval IO.println (display (compile growing (call "grow" [v "x"])))

end Turchin.Shapes
