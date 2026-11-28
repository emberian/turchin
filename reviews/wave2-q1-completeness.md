# Wave 2 Report — `compileInterp` Soundness and `Check.checkGraph` Completeness Audit (GPT-6.2 Astra)

Mechanised in [`Turchin/CompilerSound.lean`](../Turchin/CompilerSound.lean) and
[`Turchin/Completeness.lean`](../Turchin/Completeness.lean) with zero `sorry` and only Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## 1. Bidirectional Semantic Equivalence of `compileInterp` (`Turchin/CompilerSound.lean`)

Wave 1's `compileInterp_sourceFree` (`Turchin/Compiler.lean`) proved syntactic elimination of
`int`, `Lit`, `X`, and `Add`, not semantic preservation. `Turchin/CompilerSound.lean` closes the
semantic gap:

- **`compileInterp_related`**: for every `he : IsExpr e`, every source term `x`, and every
  substitution `σ` whose `"x"` binding evaluates to the same values as `x` (`∀ u, Evaluates interp
  x u ↔ Evaluates (compileInterp e).1 (σ.read "x") u`),
  $$\text{Evaluates interp }(\text{int}(e, x))\; w \iff \text{Evaluates }(\text{compileInterp }e).1\; ((\text{compileInterp }e).2.\text{subst }\sigma)\; w.$$
  This covers arbitrary suspended computations in `"x"`, including computations that diverge or get
  stuck beneath an `S(...)` constructor, via a shared unary-spine relation `Copy` / `Sum` and
  disjoint emitted function-index intervals (`Layout`).
- **`compileInterp_preserves`**: specializes `compileInterp_related` to the standard `Closes σ
  (call "int" [e, v "x"])` contract (`σ` binds `"x"` to a constructor value).
- **`closed_thunk_counterexample`**: proves that dropping the value/equivalence side condition to
  mere syntactic closedness (`x.fv = []`) is **false**: taking `e = X` and `x = int(Lit(Z), A)`
  evaluates to `Z` under `interp` (`fuel = 5`), whereas `(compileInterp X).1 = []` has eliminated
  `"int"` so `x` gets stuck at every fuel.
- **`compilerCore_literal` & `compilerCore_names`**: proves that `compilerCore` (`51` rules) emits
  the exact `quoteOut (some (compileInterp (Lit n)))` on every numeral `IsNum n`, and proves on
  `Add(X, Lit(Z))` that `compilerCore` emits `FnG(BZ)` / `GenV(BZ)` (`_g0` / `_0`) whereas Lean's
  `compileInterp` emits `Sym("_c0")` / `Sym("_m0")` — identical after renaming `[("_g0", "_c0")]`
  and `canonRule`, and provably distinct as raw uncanonicalised quotations (`¬ Evaluates
  compilerCore ... (quoteOut (some (compileInterp dynamicExpr)))`).

## 2. Incompleteness of `Check.checkGraph` and Context-Hoisting Soundness (`Turchin/Completeness.lean`)

Wave 1 asked whether `Check.checkGraph` accepts **every** output of `supercompileFixed` on
`WellFormed`, `Hygienic` inputs (which, combined with `checkGraph_sound`, would immediately prove
`PreservesFixed`).

### 2.1 Refutation of `checkGraph` completeness (`not_checkGraph_complete`)
Take the three-rule `WellFormed`, `Hygienic` program `guardProg`:
```text
f()  = A
g(T) = Y
g(E) = N
```
and source term `guardSource = g(if x = f() then T else E)`.

- `supercompileFixed` (`compileWithGraph 6 guardProg guardSource`) hoists the dynamic equality test
  out of the strict `g`-frame, drives `f() ↦ A` in the guard and `g(T) ↦ Y`, `g(E) ↦ N` in the
  branches, and returns `([], if x = A then Y else N, [])`.
- **`guard_rejected` & `not_checkGraph_complete`**: for **every** checker `fuel : Nat` and **every**
  conjecture list `hints : List GoalPair`,
  $$\text{checkGraph fuel guardProg guardSource } []\; (\text{if } x = A \text{ then } Y \text{ else } N)\; \text{hints} = \text{false}.$$
  At the unpaid root, `guardSource` has outer head `g`, no static redex (`x` blocks the `ifEq`), and
  no variable pattern-match directly under `g`; meanwhile `guardResidual` has outer head `ifEq`, so
  structural congruence in `checkGraph` also rejects.

### 2.2 Proof-carrying context hoisting and paid folding (`driveSound`, `guard_preserves`)
The rejection in §2.1 is an incompleteness of `checkGraph`, **not** unsoundness of `supercompileFixed`
on `guardSource`:

- **`hoist_head`**: proves exact `HeadEval` equivalence (at the **identical contraction count `k`**)
  between `fs.fill (if a = b then t else e)` and `if a = b then fs.fill t else fs.fill e` for every
  valid strict demand context `fs : Context`.
- **`driveSound` & `rewriteRules_preserves`**: defines a total, intrinsically verified positive
  driver `driveSound : Prog → Prog → Nat → List Tm → (s : Tm) → Improved p s` combining demand-
  context redex contraction, `hoist` (`hoist_head`), `paidFold` (folding after a contraction step),
  and homeomorphic-embedding whistle stopping, and proves that simultaneous body rewriting preserves
  bidirectional `Evaluates` on every term and substitution.
- **`guard_preserves`**: proves `Evaluates guardProg (guardSource.subst σ) w ↔ Evaluates []
  (guardResidual.subst σ) w` for all closing `σ`, certifying the exact run `checkGraph` rejected.

Universal `PreservesFixed` for the full rollback-and-MSG `supercompileFixed` remains open: closing
it via translation validation requires adding `hoist_head` (strict context hoisting across `ifEq`)
to `Graph.lean` / `Check.lean`.
