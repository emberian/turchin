import Turchin.Positive
import Turchin.Check

/-!
# Q4: Negative information (disequality restrictions)

Positive supercompilation propagates `x := a` down the `then`-branch of `if x = a`,
while the `else`-branch learns nothing (`Positive.lean`). Consequently, the residual
`AAB` matcher re-tests `_10.0 = A` in `_f7` immediately after `_f13` found it false,
and `Scp(scCore, fab(Cons(a, xs)))` (`SelfApp.lean`) emits three consecutive `if a = A`
tests.

This module (core algorithm by Devin; the certificate at the end goes through
`Check.checkGraph_sound`) threads `Restrictions := List (String × String)` — pairs `(x, c)` recording that `x`
cannot evaluate to the nullary atom `c`:

- **`drive`**: an equality test `x = c` (or `c = x`) with `(x, c) ∈ res` reduces
  immediately to `.transient e`; in `caseVar x`, atom clauses `(c, [])` with
  `(x, c) ∈ res` are pruned before driving.
- **`findFold`**: requires `resEq e.res res` so a more restricted configuration keeps
  specialising instead of folding to a weaker ancestor, and a weaker configuration
  never folds unsoundly to a stronger ancestor.
- **`findWhistle` and `rollback`**: whistles only when `res ⊆ e.res`, and on rollback
  retains the intersection `e.res ∩ res`.

On `matchAAB`, `_f7` and `_f13` disappear: the residual program is the textbook
three-state KMP automaton (`_g5`, `_g11`, `_g17`, plus two forwarding f-rules: 8 rules),
reducing total unfoldings on all 2,047 binary strings of length `≤ 10` from `50,806`
(`Positive.compare 10`) to `38,816` (`compareNeg 10`, a `#guard` below).

`negative_matcher_preserves` is about this one run: the residual program `kmpNeg` evaluates
to `v` exactly when `naive` does, on every closing substitution of values. It is obtained by
running `Check.checkGraph` in the kernel on the driver's own node equations. The checker
accepts because it records a failed test in the `no` branch (`Graph.testF`) and contracts
the repeated test on the source side alone (`Graph.decideL`). There is no theorem about
`Negative.sc` on other inputs: `drive`'s pruning of atom clauses, `propRes` and the
restricted fold and whistle are validated per run or not at all.
-/

namespace Turchin.Negative

/-- `(x, c)` means `x` cannot evaluate to the nullary constructor `c`. -/
abbrev Restrictions := List (String × String)

/-- Propagate restrictions across `σ`: `var ↦ var` re-targets, `var ↦ other` drops. -/
def propRes (σ : Subst) (res : Restrictions) : Restrictions :=
  res.filterMap fun (v, c) =>
    match σ.lookup v with
    | some (.var y) => some (y, c)
    | some _ => none
    | none => some (v, c)

def resEq (a b : Restrictions) : Bool :=
  a.all (b.contains ·) && b.all (a.contains ·)

def atomName : Tm → Option String
  | .app (.con c) [] => some c
  | _ => none

/-- One driving step under disequality restrictions `res`. -/
def drive (p : Prog) (k : Nat) (res : Restrictions) : Nat → Tm → Step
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
              if ys.isEmpty && res.any (· == (x, c)) then none
              else if r.params.length == rest.length then
                let ys' := (List.range ys.length).map fun i => s!"_{k}.{i}"
                let unfolded := r.body.subst (ys.zip (ys'.map .var) ++ r.params.zip rest)
                some (c, ys', unfolded.subst [(x, .app (.con c) (ys'.map .var))])
              else none
            | none => none
        | a :: rest => (drive p k res d a).plug (.fn f) [] rest
  | d + 1, .app .ifEq [a, b, t, e] =>
    if isCall a then (drive p k res d a).plug .ifEq [] [b, t, e]
    else match a with
      | .app (.con _) (_ :: _) => .transient e
      | .app (.con _) [] =>
        if isCall b then (drive p k res d b).plug .ifEq [a] [t, e]
        else match b with
          | .var y =>
            if res.any (· == (y, atomName a |>.getD "")) then .transient e
            else .ifEq y a (t.subst [(y, a)]) e
          | _ => .transient (if sameAtom a b then t else e)
      | .var x =>
        match b with
        | .var _ | .app (.con _) [] =>
          if res.any (· == (x, atomName b |>.getD "")) then .transient e
          else .ifEq x b (t.subst [(x, b)]) e
        | .app (.con _) (_ :: _) => .ifEq x b e e
        | _ => .ifEq x b t e
      | _ => .stuck
  | _ + 1, .app .ifEq _ => .stuck

structure EntryN where
  id : Nat
  term : Tm
  fname : String
  params : List String
  global : Bool
  res : Restrictions

inductive ExnN where
  | fuel
  | rollback (id : Nat) (g : Tm) (θ : Subst) (fresh : Nat) (res : Restrictions)

structure StN where
  fresh : Nat := 0
  defs : List Rule := []
  used : List Nat := []
  entries : List Turchin.Entry := []

abbrev MN := StateT StN (Except ExnN)

def freshNat : MN Nat := modifyGet fun s => (s.fresh, { s with fresh := s.fresh + 1 })
def emit (r : Rule) : MN Unit := modify fun s => { s with defs := r :: s.defs }

def findFold (hist : List EntryN) (t : Tm) (global : Bool) (res : Restrictions)
    : Option (EntryN × Subst) :=
  hist.findSome? fun e =>
    match matchTm e.term t [] with
    | some θ =>
      if ((global && e.global) || isRenaming θ) && resEq e.res res then some (e, θ) else none
    | none => none

def findWhistle (hist : List EntryN) (t : Tm) (res : Restrictions) : Option EntryN :=
  hist.find? fun e => e.global && res.all (e.res.contains ·) && embed e.term t

def sc (p : Prog) : Nat → List EntryN → Restrictions → Tm → MN Tm
  | 0, _, _, _ => throw .fuel
  | n + 1, hist, res, t =>
    match t with
    | .var _ => pure t
    | .app (.con c) as => do return .app (.con c) (← as.mapM (sc p n hist res))
    | .app h targs => do
      let k ← freshNat
      let step := drive p k res t.size t
      let global := match step with
        | .caseVar .. | .ifEq .. => true
        | _ => false
      let live := match step with
        | .transient _ | .caseVar .. | .ifEq .. => true
        | _ => false
      if !live then return t
      if let some (e, θ) := findFold hist t global res then
        modify fun s => { s with used := e.id :: s.used }
        let args ← e.params.mapM fun x => sc p n hist res ((θ.lookup x).getD (.var x))
        return .app (.fn e.fname) args
      if let some e := (if global then findWhistle hist t res else none) then
        let (g, θa, _, fresh') := msg e.term t (← get).fresh
        if isVar g then
          let base ← freshNat
          let vs := (List.range targs.length).map fun i => s!"_{base}.s{i}"
          let r ← sc p n hist res (.app h (vs.map .var))
          let rs ← targs.mapM (sc p n hist res)
          return r.subst (vs.zip rs)
        else
          throw (.rollback e.id g θa fresh' (e.res.filter (res.contains ·)))
      let id ← freshNat
      let xs := t.fv
      let run : MN Tm :=
        match step with
        | .transient t' => do
          let fname := s!"_f{id}"
          let r ← sc p n ({ id, term := t, fname, params := xs, global, res } :: hist)
              (res.filter fun (v, _) => t'.fv.contains v) t'
          if (← get).used.contains id then
            modify fun s => { s with entries := ⟨id, t, fname, xs, global⟩ :: s.entries }
            emit { name := fname, pat := none, params := xs, body := r }
            return .app (.fn fname) (xs.map .var)
          else return r
        | .ifEq x b th el => do
          let fname := s!"_f{id}"
          let hist' := { id, term := t, fname, params := xs, global, res } :: hist
          let resE := match atomName b with
            | some c => (x, c) :: res
            | none => res
          let r1 ← sc p n hist' (propRes [(x, b)] res) th
          let r2 ← sc p n hist' resE el
          let guard ← if isCall b then sc p n hist res b else pure b
          let r := Tm.app .ifEq [.var x, guard, r1, r2]
          if (← get).used.contains id then
            modify fun s => { s with entries := ⟨id, t, fname, xs, global⟩ :: s.entries }
            emit { name := fname, pat := none, params := xs, body := r }
            return .app (.fn fname) (xs.map .var)
          else return r
        | .caseVar x alts => do
          let gname := s!"_g{id}"
          let others := xs.filter (· != x)
          let res' := res.filter (·.1 != x)
          let hist' := { id, term := t, fname := gname, params := x :: others, global, res := res' } :: hist
          modify fun s => { s with entries := ⟨id, t, gname, x :: others, global⟩ :: s.entries }
          for (c, ys, ta) in alts do
            let r ← sc p n hist' res' ta
            emit { name := gname, pat := some (c, ys), params := others, body := r }
          return .app (.fn gname) (.var x :: others.map .var)
        | _ => pure t
      tryCatch run fun
        | .rollback id' g θ fresh' res' =>
          if id' == id then do
            modify fun s => { s with fresh := fresh' }
            let r ← sc p n hist res' g
            let θ' ← θ.mapM fun (v, u) => do return (v, ← sc p n hist res' u)
            return r.subst θ'
          else throw (.rollback id' g θ fresh' res')
        | e => throw e

def supercompile (fuel : Nat) (p : Prog) (t : Tm) : Option (Prog × Tm) :=
  match (sc p fuel [] [] t).run {} with
  | .ok (r, st) => some (st.defs.reverse, r)
  | .error _ => none

def kmpNeg : Option (Prog × Tm) := supercompile 4000 Turchin.naive Turchin.matchAAB

#eval IO.println <| match kmpNeg with
  | some (p, t) => s!"{t.pp}\nwhere\n{p.pp}"
  | none => "out of fuel"

def compareNeg (n : Nat) : Option (Bool × Nat × Nat) :=
  kmpNeg.bind fun (p', t') =>
    (strings n).foldlM (init := (true, 0, 0)) fun (ok, c0, c1) s =>
      let σ : Subst := [("s", strOf s)]
      match evalC 2000 naive (matchAAB.subst σ), evalC 2000 p' (t'.subst σ) with
      | some (a, k0), some (b, k1) => some (ok && a == b, c0 + k0, c1 + k1)
      | _, _ => none

#eval compareNeg 10
#guard compareNeg 10 == some (true, 66354, 38816)

/-- The run of `supercompile` together with the node equations it conjectured. -/
def compileWithGraph (fuel : Nat) (p : Prog) (t : Tm) : Option (Prog × Tm × List GoalPair) :=
  match (sc p fuel [] [] t).run {} with
  | .ok (r, st) => some (st.defs.reverse, r, st.entries.map Entry.goal)
  | .error _ => none

theorem compileWithGraph_eq (fuel p t) :
    (compileWithGraph fuel p t).map (fun (q, t, _) => (q, t)) = supercompile fuel p t := by
  unfold compileWithGraph supercompile
  cases (sc p fuel [] [] t).run {} <;> rfl

/-- The residual matcher has eight rules and the validator accepts it with the driver's own
    node equations as hints. -/
def matcherAccepted : Bool :=
  match compileWithGraph 4000 naive matchAAB with
  | none => false
  | some (q, t, g) => q.length == 8 && checkGraph 100 naive matchAAB q t g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem matcher_accepted : matcherAccepted = true := by decide +kernel

/-- **Q4, for the pattern `AAB`.** The program that negative driving produces from the naive
    matcher is equivalent to it in both directions, on every closing substitution. -/
theorem negative_matcher_preserves :
    ∃ q t, kmpNeg = some (q, t) ∧ q.length = 8 ∧
      ∀ σ v, Closes σ matchAAB →
        (Evaluates naive (matchAAB.subst σ) v ↔ Evaluates q (t.subst σ) v) := by
  have ok := matcher_accepted
  unfold matcherAccepted at ok
  cases out : compileWithGraph 4000 naive matchAAB with
  | none => simp [out] at ok
  | some a =>
    obtain ⟨q, t, g⟩ := a
    simp only [out, Bool.and_eq_true, beq_iff_eq] at ok
    refine ⟨q, t, ?_, ok.1, fun σ v cl => checkGraph_sound ok.2 σ v cl⟩
    unfold kmpNeg
    rw [← compileWithGraph_eq, out]
    rfl

#print axioms negative_matcher_preserves

end Turchin.Negative
