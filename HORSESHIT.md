# What still smells like horseshit

Candid notes on where `Positive.lean`'s shortcuts, the Route A–D sketches, and our own Wave 1
constructions cut corners, pay avoidable taxes, or misstated what had actually been observed.
Every claim below points to a file and a measurement in this repository.

## 1. `Positive.lean`'s headline `Preserves` statement is literally false

`Turchin/Positive.lean` states `Preserves` as a clean biconditional (`Evaluates p (t.subst σ) v
↔ Evaluates p' (t'.subst σ) v`) for every `WellFormed p` and `Hygienic p t`. It fails on a
four-node term (`Turchin/Audit.lean`, by GPT-6.2 Astra):

- For `p = [f() = A]` and `t = if x = f() then T else E`, `supercompile 2 p t` returns
  `([], if x = f() then E else E)`.
- Two bugs fire at once:
  1. `drive` on `if x = b` checks `isAtom b` syntactically before `b` has been driven; because
     `f()` is a call rather than an atom constructor, `drive` replaces the `then` branch with `e`
     (`E`), changing the meaning from `T` to `E` at `x := A` even if `f`'s definition is kept.
  2. `sc` emits `if x = b then r1 else r2` without residualising `b` and returns stuck calls
     unchanged while dropping `p`'s rules from `p'`, so `f()` is undefined in `[]` and the
     residual term gets stuck (`none`).

`supercompileFixed` repairs both defects for this witness (`Check.lean`, `Examples.lean`), but
universal `Preserves` for *ungated* `supercompileFixed` is not yet proved (either `checkGraph`
completeness relative to `supercompileFixed` holds, or a second defect class is still hiding).
Moreover, `sc`'s rollback handler (`r.subst θ'`) substitutes residual expressions directly into
call-by-name positions because the object language has no `let`. That preserves extensional
`Evaluates` (`Check.lean`), **not** evaluation cost: if a generalised parameter `_v` is used
twice, the residual program re-evaluates its subterm twice.

## 2. Tree-depth `fuel` is an exponential trap masquerading as a step bound

Both `evalC` and `sc` in `Positive.lean` pass `n` unchanged into every child branch (`as.mapM
(sc p n hist)`, both branches of `ifEq`, all `caseVar` alternatives, and — on rollback — `g`
plus every binding in `θ`). Tree depth `fuel = 600` is not "600 steps": on a 3-way split with
rollbacks it permits up to $3^{600}$ recursive visits. Honest measurement requires either a
linear node-visit budget threaded through state (`SelfApp.Xray.scXray`) or a shared heap
evaluator (`Need.lean`).

## 3. Writing `sc` in an ANF-less, rigid-head core (`Self.lean`) pays a 2.7× plumbing tax

`QUESTIONS.md` estimated 150–250 rules for `sc` in the core; `scCore` in `Turchin/Self.lean`
is **543 rules**. None of that bloat is algorithmic:

- Because `Positive.lean` has no `let` and matches constructors only at argument 1 of a
  g-function, every intermediate call that could duplicate work under call-by-name — and every
  monadic check for `ROk | RRollback | RFuel` — must be lifted into its own auxiliary g-function
  dragging 7–9 live variables in its parameter list.
- When `scCore` is fed to an outer transformer (`SelfApp.lean`, `Shapes.lean`), every one of
  those 300+ continuation helper functions becomes another control point, another flat fallback
  shape in `Shapes(scCore, ...)`, and another layer of spine steps before anything real happens.

The Sørensen–Glück–Jones core was chosen for simplicity on ten-line examples, not for hosting a
self-applicable supercompiler. An object language designed for metacomputation needs explicit
sharing (`let`), generic constructor/spine decomposition, and level-indexed variables as first-
class primitives (`Route C` / `Q14`).

## 4. What the `Scp(scCore, interp)` X-ray actually observed — and where Wave 1 stopped short

`README.md`'s original paragraph and `DESIGNS.md` blame `hist` (the ancestor list) for why
`Scp(sc, int)` loses specialisation. Running `Scp(scCore, interp)` under the linear-budgeted
tracer `SelfApp.Xray` (where step counts are total `scXray` node visits, not `Positive.sc` tree
depth) showed that `scCore` trips over **two whole-term inspection scans** before it ever
reaches a second `Add`:

1. **Layer 1 (`tmSize` / `sizeAcc`)**: `Positive.lean` line 391 calls `drive p k t.size t`,
   traversing the entire quoted configuration — *including static elevated source ASTs of
   unknown size* — just to compute an upper bound on evaluation-context depth (which for
   `interp` is static and at most 2). On `encAddX(src)` (`X | Add`), the outer whistle rolls
   `scCore` back at tracer step **323** on `sizeAcc(encAddX(src), ...)`; on `encExpr(src)`
   (`Lit | X | Add`), it rolls back at tracer step **638** on `sizeAcc(encNat(...), ...)`.
   Note that hash-consing or caching term sizes at runtime does **not** fix this: the size of
   an unknown `src` is still dynamic, so passing it as `drive`'s depth bound still branches on
   an unknown integer. The real fix is binding-time: bound evaluation-context depth statically
   from `p`'s rule bodies.
2. **Layer 2 (`fv` / `fvRev`)**: on `scCore + encExpr`, a second outer rollback fires at tracer
   step **1159** inside `fvRev(encNat(...), Nil)`; when Layer 1 is patched out (`scNoSizeScan`,
   fixing `tmSize := 16`), that `fvRev` scan becomes the first outer rollback at tracer step
   **513**. `scCore` scans the entire static numeral `encNat(n)` to check whether any lower-
   level `QVar` hides inside it, even though elevated level-1 data contains zero level-0
   variables by construction — a live miniature of Nemytykh's 2007 Chapter 15 partial-identity
   scan loop.
3. **Correction to Wave 1's earlier prose**: after patching out both scans (`scNoScan`, which
   hard-codes `Lit`/`X`/`Add` in `fvSkipSourceAst`), a 3,500-node tracer run returned **zero
   whistle hits (`[]`)** — it ran out of node budget in wide branching before reaching the next
   whistle. Wave 1's earlier claim to have observed the `hist`/`fresh` rollback in `scNoScan`
   was premature. Observing what actually fires next — and rewriting `scCore` with degree-
   indexed metacode, path-derived static names, and head-keyed static history — is the next
   step of the experiment, not something already completed.

Likewise, the bounded-spine self-application `Scp(scCore, fab(Cons(a, xs)))` (`SelfApp.lean`,
where all 543 rules of `scCore` vanish) is a baseline sanity check rather than full compiler
generation: `fab` is ground, `xs` is a lower-level `QVar` (hence ground data to the outer
supercompiler), and only the single atom `a` is unknown. Its real diagnostic value is the
emitted term, which tests `if a = A` three times in a row because `Positive.lean` discards
`a ≠ A` on `else` branches (fixed for first-level supercompilation in `Turchin/Negative.lean`).

## 5. Route D (`Shapes.lean`) cannot turn `Scp(sc, int)` into a literal-peeling compiler

`Turchin/Shapes.lean` (by GPT-6.2 Astra) makes Route D concrete and total: `Shapes p t`
terminates by an axiom-free counting bound, turns `AAB` into a 6-rule single-pass matcher (600
steps vs. 801 on `A^200 B`), and turns unmodified `walker` into the 8-rule automaton. Its limit
shows up on compiler generation:

- At compiler-generation time (`Scp(Scp, interp)`), `src` in `int(src, x)` is a **variable**,
  not a concrete depth-8 `Add` tree.
- Any finite table `Shapes(interp, int(src, x))` computed once from `interp` has ~10 shapes
  (`int(•, x)`, `add(•, •)`), which yields the 5-rule residual interpreter rather than peeling
  `Add(Lit(2), X) ↦ S(S(x))` or emitting `2d` per-node rules for depth-`d` `Add(X, ...)`.
- On `syntaxWalker`, `noFiniteKeys` proves unconditionally that no `Fin k` static key can
  answer membership queries against an unbounded-depth symbolic history.

## 6. Degree-indexed metacode (`c = 1`) is not yet wired into `scCore`

`Turchin/Metacode.lean` proves round-trip correctness for both uniform AST metacode (`matchAAB`
sizes `[9, 51, 305, 1829]`, asymptotic factor $c = 6$ per level) and Turchin–Nemytykh degree-
indexed metacode (`[9, 15, 17, 17]`, asymptotic factor $c = 1$). `scCore` still uses the $c = 6$
encoding, which is *why* `fvSkipSourceAst` in `SelfApp.lean` had to hard-code `Lit`, `X`, and
`Add`: in the uniform encoding, elevated data and runtime constructors look identical until
their symbol tags are inspected. Joining degree-indexed metacode with generic constructor
decomposition removes the `fv` scan for every interpreter at once, not just `interp`.

## 7. Why `compilerCore` is a yardstick, and why `Lit`/`X`/`Add` is too small an interpreter

`Turchin/Compiler.lean` (core design by Grok, core-language rules and syntax-elimination proof
by Gemini 4 Carbon) writes out the expected compiler for `interp` as `compileInterp` and as the
51-rule core program `compilerCore` (173 unfoldings vs. `scCore`'s 14,528 on `x + (x + 1)`, no
`embed`, no `msg`, no dead parameter). Note two limits of what Wave 1 proved and concluded:

1. `compileInterp_sourceFree` proves **syntax elimination** (no residual `int`, `Lit`, `X`, or
   `Add`), not semantic equivalence with `interp` (which was checked by `#guard` on 10 samples
   and needs a full `Evaluates` `iff` theorem).
2. `compilerCore` is the **target yardstick** Q10 asked for — what a binding-time-improved
   `Scp(sc', interp)` should be diffed against rule by rule — *not* an excuse to abandon
   `Scp(sc', interp)` in favour of offline `mix`.
3. `interp` (`Lit`, `X`, `Add`) and `interpLoop` (`Down`, `Spin`, whose loops have zero
   program-varying parameters) are far too impoverished to test whether a supercompiler-
   generated compiler should retain a whistle. To answer Q10 in Turchin's strong sense, `interp`
   must be replaced by a **self-interpreter for the recursive core language itself**, where
   source programs define arbitrary recursive functions and unfolding termination is genuinely
   program-dependent.
