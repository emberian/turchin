import Turchin.Self

/-!
# Self-application measurements and canonical fixed-point equality (Q6, Q8, Q11)

With `scCore : Prog` in the object language (`Turchin/Self.lean`), self-application
is no longer a thought experiment. This module provides:

1. **Q11 (`canonOut`)**: a canonical alpha-renaming and clause-order normalization
   for `(Prog × Tm)` pairs so that "equal up to residual function and parameter names
   and definition/clause emission order" becomes plain structural equality (`==`),
   together with idempotence and permutation/renaming invariance checks.
2. **Baseline bounded-spine self-application (SCP3 1994 `Fab` without manual
   translation)**: outer `supercompile` applied to `scCore` on `int(X, x)`, on
   `fab(xs)` (nothing elevated), and on `fab(Cons(a, xs))` (first symbol `a` elevated
   to the outer level, tail `xs` kept as a lower-level `QVar`). Because `fab` and
   `QVar("xs")` are ground data to the outer supercompiler and only the single atom `a`
   is unknown, this baseline is mostly compile-time evaluation plus one atom split: all
   **543 rules** of `scCore` disappear (`0` residual rules), and evaluating the residual
   term at `a = A` and `a = B` yields bit-for-bit `quoteOut` of the direct first-level
   supercompilations. The residual term tests `if a = A` three times in succession —
   a concrete witness of missing negative information (Q4, addressed in `Negative.lean`).
3. **Step-budgeted X-ray of `Scp(scCore, interp)`**: a linear-budgeted diagnostic tracer
   (`SelfApp.Xray`, threading a total node-visit budget through state rather than
   `Positive.sc`'s per-branch tree depth) that records the exact subterm diffs (`θa`,
   `θb` from `msg`) at each outer whistle hit when specializing `scCore` with respect
   to `interp`:
   - **Layer 1 (`tmSize` scan)**: with elevated `encAddX(src)` (or `encExpr(src)`), the
     outer whistle fires *before `int` unfolds a single `Add`*, inside `tmSize`
     (`sizeAcc` traversing the unknown-size static AST `src` to compute `t.size`, at
     tracer step `323` on `encAddX` and `638` on `encExpr`).
   - **Layer 2 (`fv` scan)**: after bounding `tmSize` by a constant context depth
     (`scNoSizeScan`), the outer whistle fires at tracer step `513` on `encExpr` inside
     `fvRev` scanning `encNat(n)` for lower-level `QVar`s (an instance of Nemytykh 2007
     Ch. 15's partial-identity scan over unknown-size static data).
   - **Beyond Layer 2**: after patching both scans (`scNoScan`), a 3,500-node tracer
     budget finishes with zero whistle hits (`[]`) before reaching a second `Add`; what
     fires next requires continuing the binding-time improvements of `scCore` rather than
     assuming the classical `hist`/`fresh` rollback unseen.
-/

namespace Turchin

instance : BEq Rule := ⟨ruleBeq⟩

/-! ## 1. Canonical naming for textual fixed-point checks (Q11) -/

/-- Reachable residual (`_`-prefixed) function names in deterministic pre-order from `t`. -/
def reachableResFns (p : Prog) (t : Tm) : List String := Id.run do
  let rec tmFns : Tm → List String
    | .var _ => []
    | .app (.fn f) as => (if reserved f then [f] else []) ++ as.flatMap tmFns
    | .app _ as => as.flatMap tmFns
  let mut order : List String := []
  let mut queue : List String := (tmFns t).eraseDups
  for _ in [:p.length + 1] do
    match queue with
    | [] => break
    | f :: rest =>
      queue := rest
      if !order.contains f then
        order := order ++ [f]
        -- Visit clauses of `f` in canonical constructor-tag order so clause emission order cannot perturb numbering.
        let fRules := (p.filter fun r => r.name == f).mergeSort fun a b =>
          match a.pat, b.pat with
          | none, _ => true
          | some _, none => false
          | some (ca, _), some (cb, _) => decide (ca ≤ cb)
        let bodyFns := (fRules.flatMap fun r => tmFns r.body).eraseDups
        let freshFns := bodyFns.filter fun g => !order.contains g && !queue.contains g
        queue := freshFns ++ queue
  return order

mutual
  def renameFnsTm (fnMap : List (String × String)) : Tm → Tm
    | .var x => .var x
    | .app (.fn f) as =>
      let f' := (fnMap.lookup f).getD f
      .app (.fn f') (renameFnsList fnMap as)
    | .app h as => .app h (renameFnsList fnMap as)
  def renameFnsList (fnMap : List (String × String)) : List Tm → List Tm
    | [] => []
    | a :: as => renameFnsTm fnMap a :: renameFnsList fnMap as
end

/-- Canonicalize one rule's bound variables (`pat` fields then `params`) to `_v0, _v1, ...`
    and apply `fnMap` to all function calls in its body. -/
def canonRule (fnMap : List (String × String)) (r : Rule) : Rule :=
  let patVars := (r.pat.map Prod.snd).getD []
  let allBound := patVars ++ r.params
  let vMap : Subst := allBound.zipIdx.map fun (x, i) => (x, .var s!"_v{i}")
  let pat' := r.pat.map fun (c, ys) =>
    (c, (List.range ys.length).map fun i => s!"_v{i}")
  let params' := (List.range r.params.length).map fun j => s!"_v{patVars.length + j}"
  let name' := (fnMap.lookup r.name).getD r.name
  { name := name'
  , pat := pat'
  , params := params'
  , body := (renameFnsTm fnMap r.body).subst vMap }

/-- Canonicalize a `(Prog × Tm)` pair:
    - keeps non-reserved (source/public) names intact;
    - drops unreachable residual functions and numbers reachable `_`-functions `_c0, _c1, ...`
      by first occurrence in a deterministic pre-order walk from `t` (with g-clauses sorted by tag);
    - renames reserved free variables in `t` to `_r0, _r1, ...` in `t.fv` order;
    - renames bound variables inside each rule locally to `_v0, _v1, ...`. -/
def canonOut (out : Prog × Tm) : Prog × Tm :=
  let (p, t) := out
  let resOrder := reachableResFns p t
  let fnMap : List (String × String) := resOrder.zipIdx.map fun (f, i) => (f, s!"_c{i}")
  let nonResRules := p.filter fun r => !reserved r.name
  let canonResRules : Prog := resOrder.flatMap fun f =>
    let fRules := (p.filter fun r => r.name == f).mergeSort fun a b =>
      match a.pat, b.pat with
      | none, _ => true
      | some _, none => false
      | some (ca, _), some (cb, _) => decide (ca ≤ cb)
    fRules.map (canonRule fnMap)
  let rootResFv := t.fv.filter reserved
  let rootMap : Subst := rootResFv.zipIdx.map fun (x, i) => (x, .var s!"_r{i}")
  let t' := (renameFnsTm fnMap t).subst rootMap
  (nonResRules.map (canonRule fnMap) ++ canonResRules, t')

theorem canonRule_params_length (fnMap : List (String × String)) (r : Rule) :
    (canonRule fnMap r).params.length = r.params.length := by
  simp [canonRule]

/-- Perturb a residual output by reversing all emitted rules, appending a dead residual rule,
    and shifting every `_`-prefixed function and variable name by a prefix `_ren_`. -/
private def perturbOut (out : Prog × Tm) : Prog × Tm :=
  let (p, t) := out
  let allFns := ((p.map (·.name)).filter reserved).eraseDups
  let shiftMap := allFns.map fun f => (f, "_ren" ++ f)
  let shiftRule (r : Rule) : Rule :=
    let patVars := (r.pat.map Prod.snd).getD []
    let allB := patVars ++ r.params
    let bMap : Subst := allB.map fun x => (x, .var ("_loc_" ++ x))
    { name := (shiftMap.lookup r.name).getD r.name
    , pat := r.pat.map fun (c, ys) => (c, ys.map ("_loc_" ++ ·))
    , params := r.params.map ("_loc_" ++ ·)
    , body := (renameFnsTm shiftMap r.body).subst bMap }
  let deadRule : Rule := { name := "_dead999", pat := none, params := ["_z"], body := .var "_z" }
  (deadRule :: (p.reverse.map shiftRule), renameFnsTm shiftMap t)

-- Q11 checks: idempotence and invariance under clause/rule reversal, dead rules, and alpha-renaming.
#guard match kmp with
  | some out =>
    let c1 := canonOut out
    let c2 := canonOut c1
    let cp := canonOut (perturbOut out)
    c1 == c2 && c1 == cp
  | none => false

#guard [(lists, appApp), (lists, revNil), (interp, call "int" [src, v "x"]),
        (walker, walkL0), (walkerForced, walkL0)].all fun (p, t) =>
  match supercompile 200 p t with
  | some out => canonOut out == canonOut (perturbOut out) && canonOut (canonOut out) == canonOut out
  | none => false

/-! ## 2. Automatic self-application on bounded-spine targets (SCP3 1994 `Fab`) -/

/-- The `Fab` program from Turchin & Nemytykh (1994) and Nemytykh, Pinchuk & Turchin (1996):
    replaces every `A` in a list by `B`. -/
def fab : Prog :=
  [ { name := "fab", pat := some ("Nil", []), params := [], body := atom "Nil" }
  , { name := "fab", pat := some ("Cons", ["c", "cs"]), params := [],
      body := cons (.app .ifEq [v "c", atom "A", atom "B", v "c"]) (call "fab" [v "cs"]) }
  ]

private def qCon (tag : String) (as : List Tm := []) : Tm := .app (.con tag) as
private def qDynAtom (x : String) : Tm :=
  qCon "QApp" [qCon "HCon" [qCon "Sym" [v x]], qCon "Nil"]
private def qConsTm (h t : Tm) : Tm :=
  qCon "QApp" [qCon "HCon" [qCon "Sym" [atom "Cons"]],
    qCon "Cons" [h, qCon "Cons" [t, qCon "Nil"]]]

/-- SCP3 Test 3 analog: `fab(Cons(a, xs))` where `a` is an elevated outer variable (level 1)
    and `xs` is a quoted lower-level variable `QVar(Sym(xs))` (level 0). -/
def fabElevatedHeadGoal : Tm :=
  call "scSupercompile"
    [ natToTm 20
    , quoteProg fab
    , qCon "QApp" [qCon "HFn" [qCon "Sym" [atom "fab"]],
        qCon "Cons" [qConsTm (qDynAtom "a") (quoteTm (v "xs")), qCon "Nil"]]
    ]

-- Supervisor check 1: outer `supercompile` on `scCore` for ground `int(X, x)` -> 0 residual rules.
#guard match supercompile 500 scCore (scCoreCall 10 interp (call "int" [atom "X", v "x"])) with
  | some (p', t') => p'.isEmpty && t' == quoteOut (supercompile 10 interp (call "int" [atom "X", v "x"]))
  | none => false

-- Supervisor check 2 (SCP3 Test 2 analog, nothing elevated): `scCore` on `fab(xs)` -> 0 residual rules.
#guard match supercompile 2000 scCore (scCoreCall 20 fab (call "fab" [v "xs"])) with
  | some (p', t') => p'.isEmpty && t' == quoteOut (supercompile 20 fab (call "fab" [v "xs"]))
  | none => false

-- Automatic self-application with elevated head atom `a` (SCP3 Test 3 analog):
-- all 543 rules of `scCore` vanish (`p'.isEmpty`), and evaluating `t'` at `a = A` and `a = B`
-- gives the exact quoted residual programs of `supercompile 20 fab (fab(Cons(A, xs)))` and `Cons(B, xs)`.
#eval match supercompile 2500 scCore fabElevatedHeadGoal with
  | none => ("NONE", 0, false, false)
  | some (p', t') =>
    let okA := eval 1000 p' (t'.subst [("a", atom "A")]) ==
      some (quoteOut (supercompile 20 fab (call "fab" [cons (atom "A") (v "xs")])))
    let okB := eval 1000 p' (t'.subst [("a", atom "B")]) ==
      some (quoteOut (supercompile 20 fab (call "fab" [cons (atom "B") (v "xs")])))
    ("OK_ZERO_RULES", p'.length + t'.size, okA, okB)

/-! ## 3. Three-layer X-ray of `Scp(scCore, interp)` -/

private def mkGRule (fn tag : String) (ys ps : List String) (b : Tm) : Rule :=
  { name := fn, pat := some (tag, ys), params := ps, body := b }

/-- Object-language encoder lifting an outer `Add`/`X` AST `src` to its quoted `Tm` representation. -/
def encAddXRules : Prog :=
  [ mkGRule "encAddX" "X" [] []
      (qCon "QApp" [qCon "HCon" [qCon "Sym" [atom "X"]], qCon "Nil"])
  , mkGRule "encAddX" "Add" ["a", "b"] []
      (qCon "QApp" [qCon "HCon" [qCon "Sym" [atom "Add"]],
        qCon "Cons" [call "encAddX" [v "a"], qCon "Cons" [call "encAddX" [v "b"], qCon "Nil"]]])
  ]

def interpElevatedAddXGoal (innerFuel : Nat) : Tm :=
  call "scSupercompile"
    [ natToTm innerFuel
    , quoteProg interp
    , qCon "QApp" [qCon "HFn" [qCon "Sym" [atom "int"]],
        qCon "Cons" [call "encAddX" [v "src"], qCon "Cons" [quoteTm (v "x"), qCon "Nil"]]]
    ]

/-- Layer-1 removal: replace `tmSize` scan by a fixed evaluation-context depth bound (`16`). -/
def scNoSizeScan : Prog :=
  { name := "tmSize", pat := none, params := ["t"], body := natToTm 16 } ::
  (scCore.filter fun r => r.name != "tmSize")

/-- Layer-2 removal: subtype-aware `fvRev` that does not scan inside static source AST constructors
    `Lit`, `X`, `Add` (which carry no lower-level `QVar`s). -/
def fvSkipSourceAst : Prog :=
  [ mkGRule "fvRev" "QVar" ["x"] ["acc"]
      (call "fvAddVar" [call "containsName" [v "acc", v "x"], v "x", v "acc"])
  , mkGRule "fvRev" "QApp" ["h", "as"] ["acc"]
      (call "fvRevHead" [v "h", v "as", v "acc"])
  , mkGRule "fvRevHead" "HCon" ["nm"] ["as", "acc"]
      (call "fvRevConSym" [v "nm", v "as", v "acc"])
  , mkGRule "fvRevHead" "HFn" ["nm"] ["as", "acc"] (call "fvRevList" [v "as", v "acc"])
  , mkGRule "fvRevHead" "HIf" [] ["as", "acc"] (call "fvRevList" [v "as", v "acc"])
  , mkGRule "fvRevConSym" "Sym" ["tag"] ["as", "acc"]
      (.app .ifEq [v "tag", atom "Add", v "acc",
        .app .ifEq [v "tag", atom "X", v "acc",
          .app .ifEq [v "tag", atom "Lit", v "acc",
            call "fvRevList" [v "as", v "acc"]]]])
  ]

def scNoScan : Prog :=
  fvSkipSourceAst ++ (scNoSizeScan.filter fun r => r.name != "fvRev")

-- `scNoScan` still produces bit-for-bit identical output to `supercompile` on ground `int(src, x)`.
#guard eval 50000 scNoScan (scCoreCall 20 interp (call "int" [src, v "x"])) ==
       some (quoteOut (supercompile 20 interp (call "int" [src, v "x"])))

namespace Xray

structure Hit where
  stepNo : Nat
  kind : String
  focus : String
  diffs : List (String × String × String)
  deriving Repr

structure Trace where
  budget : Nat
  steps : Nat := 0
  folds : Nat := 0
  splits : Nat := 0
  rollbacks : Nat := 0
  hits : List Hit := []
  deriving Repr

structure M (α : Type) where
  run : St → Trace → Except Exn (α × St) × Trace

instance : Monad M where
  pure a := ⟨fun s d => (.ok (a, s), d)⟩
  bind m f := ⟨fun s d =>
    let (r, d1) := m.run s d
    match r with | .error e => (.error e, d1) | .ok (a, s1) => (f a).run s1 d1⟩

private def throwE (e : Exn) : M α := ⟨fun _ d => (.error e, d)⟩
private def catchE (m : M α) (h : Exn → M α) : M α := ⟨fun s d =>
  let (r, d1) := m.run s d
  match r with | .ok v => (.ok v, d1) | .error e => (h e).run s d1⟩
private def getSt : M St := ⟨fun s d => (.ok (s, s), d)⟩
private def modSt (f : St → St) : M Unit := ⟨fun s d => (.ok ((), f s), d)⟩
private def fresh : M Nat := ⟨fun s d => (.ok (s.fresh, { s with fresh := s.fresh + 1 }), d)⟩
private def getTr : M Trace := ⟨fun s d => (.ok (d, s), d)⟩
private def modTr (f : Trace → Trace) : M Unit := ⟨fun s d => (.ok ((), s), f d)⟩

private def tick : M Unit := do
  let d ← getTr
  if d.budget == 0 then throwE .fuel
  else modTr fun d => { d with budget := d.budget - 1, steps := d.steps + 1 }

private def short (n : Nat) (t : Tm) : String :=
  let s := t.pp
  if s.length ≤ n then s else (s.take n).toString ++ "..."

private def spineTag : Tm → String
  | .var x => x
  | .app (.fn f) [x] => s!"{f}({spineTag x})"
  | .app (.fn f) as => s!"{f}/{as.length}"
  | .app (.con c) as => s!"{c}/{as.length}"
  | .app .ifEq _ => "ifEq"

def scXray (p : Prog) : Nat → List Entry → Tm → M Tm
  | 0, _, _ => throwE .fuel
  | n + 1, hist, t => do
    tick
    match t with
    | .var _ => pure t
    | .app (.con c) as => return .app (.con c) (← as.mapM (scXray p n hist))
    | .app h targs => do
      let k ← fresh
      let step := drive p k t.size t
      let global := match step with | .caseVar .. | .ifEq .. => true | _ => false
      let live := match step with | .transient _ | .caseVar .. | .ifEq .. => true | _ => false
      if !live then return t
      if let some (e, θ) := findFold hist t global then
        modTr fun d => { d with folds := d.folds + 1 }
        modSt fun s => { s with used := e.id :: s.used }
        let args ← e.params.mapM fun x => scXray p n hist ((θ.lookup x).getD (.var x))
        return .app (.fn e.fname) args
      if let some e := (if global then findWhistle hist t else none) then
        let stNow ← getSt
        let dNow ← getTr
        let (g, θa, θb, fresh') := msg e.term t stNow.fresh
        if isVar g then
          let hit := Hit.mk dNow.steps "SPLIT" (s!"{spineTag e.term} vs {spineTag t}")
            [("_", short 80 e.term, short 80 t)]
          modTr fun d => { d with splits := d.splits + 1, hits := if d.hits.length < 4 then d.hits ++ [hit] else d.hits }
          let base ← fresh
          let vs := (List.range targs.length).map fun i => s!"_{base}.s{i}"
          let r ← scXray p n hist (.app h (vs.map .var))
          let rs ← targs.mapM (scXray p n hist)
          return r.subst (vs.zip rs)
        else
          let ds := θa.map fun (v, ta) => (v, short 80 ta, short 80 ((θb.lookup v).getD (.var "?")))
          let hit := Hit.mk dNow.steps "ROLLBACK" (spineTag g) ds
          modTr fun d => { d with rollbacks := d.rollbacks + 1, hits := if d.hits.length < 4 then d.hits ++ [hit] else d.hits }
          throwE (.rollback e.id g θa fresh')
      let id ← fresh
      let xs := t.fv
      let emitR (r : Rule) : M Unit := modSt fun s => { s with defs := r :: s.defs }
      let run : M Tm :=
        match step with
        | .transient t' => do
          let fname := s!"_f{id}"
          let r ← scXray p n (Entry.mk id t fname xs global :: hist) t'
          if (← getSt).used.contains id then
            emitR { name := fname, pat := none, params := xs, body := r }
            return .app (.fn fname) (xs.map .var)
          else return r
        | .ifEq x b th el => do
          let fname := s!"_f{id}"
          let hist' := Entry.mk id t fname xs global :: hist
          let r1 ← scXray p n hist' th
          let r2 ← scXray p n hist' el
          let r := Tm.app .ifEq [.var x, b, r1, r2]
          if (← getSt).used.contains id then
            emitR { name := fname, pat := none, params := xs, body := r }
            return .app (.fn fname) (xs.map .var)
          else return r
        | .caseVar x alts => do
          let gname := s!"_g{id}"
          let others := xs.filter (· != x)
          let hist' := Entry.mk id t gname (x :: others) global :: hist
          for (c, ys, ta) in alts do
            let r ← scXray p n hist' ta
            emitR { name := gname, pat := some (c, ys), params := others, body := r }
          return .app (.fn gname) (.var x :: others.map .var)
        | _ => pure t
      catchE run fun
        | .rollback id' g θ fresh' =>
          if id' == id then do
            modSt fun s => { s with fresh := fresh' }
            let r ← scXray p n hist g
            let θ' ← θ.mapM fun (v, u) => do return (v, ← scXray p n hist u)
            return r.subst θ'
          else throwE (.rollback id' g θ fresh')
        | e => throwE e

def inspectFirstHits (budget fuel : Nat) (p : Prog) (t : Tm) : List Hit :=
  ((scXray p fuel [] t).run {} { budget }).2.hits

end Xray

/-- Object-language encoder lifting an outer `Lit`/`X`/`Add` AST `src` to quoted `Tm`. -/
def encExprRules : Prog :=
  [ mkGRule "encNat" "Z" [] []
      (qCon "QApp" [qCon "HCon" [qCon "Sym" [atom "Z"]], qCon "Nil"])
  , mkGRule "encNat" "S" ["n"] []
      (qCon "QApp" [qCon "HCon" [qCon "Sym" [atom "S"]],
        qCon "Cons" [call "encNat" [v "n"], qCon "Nil"]])
  , mkGRule "encExpr" "Lit" ["n"] []
      (qCon "QApp" [qCon "HCon" [qCon "Sym" [atom "Lit"]],
        qCon "Cons" [call "encNat" [v "n"], qCon "Nil"]])
  , mkGRule "encExpr" "X" [] []
      (qCon "QApp" [qCon "HCon" [qCon "Sym" [atom "X"]], qCon "Nil"])
  , mkGRule "encExpr" "Add" ["a", "b"] []
      (qCon "QApp" [qCon "HCon" [qCon "Sym" [atom "Add"]],
        qCon "Cons" [call "encExpr" [v "a"], qCon "Cons" [call "encExpr" [v "b"], qCon "Nil"]]])
  ]

def interpElevatedExprGoal (innerFuel : Nat) : Tm :=
  call "scSupercompile"
    [ natToTm innerFuel
    , quoteProg interp
    , qCon "QApp" [qCon "HFn" [qCon "Sym" [atom "int"]],
        qCon "Cons" [call "encExpr" [v "src"], qCon "Cons" [quoteTm (v "x"), qCon "Nil"]]]
    ]

-- Note: `stepNo` below is the linear node-visit count of `SelfApp.Xray.scXray`, not `Positive.sc` tree depth.
-- Layer 1 (`scCore` on `encAddX`): first outer rollback hits `sizeAcc` at tracer step 323.
-- Layer 2 (`scNoSizeScan` on `encExpr`): with `tmSize` bounded by 16, first outer rollback hits `fvRev` at tracer step 513.
-- After both patches (`scNoScan` on `encAddX`), 3,500 tracer steps produce `[]` (no whistle hit yet within budget).
#eval ("Layer1_tmSize_encAddX", Xray.inspectFirstHits 800 800 (scCore ++ encAddXRules) (interpElevatedAddXGoal 8))
#eval ("Layer2_fvScan_encExpr", Xray.inspectFirstHits 1500 1200 (scNoSizeScan ++ encExprRules) (interpElevatedExprGoal 8))
#eval ("AfterScanPatches_3500nodes", Xray.inspectFirstHits 3500 3000 (scNoScan ++ encAddXRules) (interpElevatedAddXGoal 8))

end Turchin
