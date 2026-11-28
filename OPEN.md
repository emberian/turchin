# Open

Hard things that are not done. Each has the evidence that it is open.

1. **`Scp(sc, selfInterp)`.** `scSepCore` gives separate configurations a fresh history, which
   terminates only when elevated data shrink (`reviews/wave3-self-application.md`, limit 2).
   With a recursive source language the inner whistle has to compare pieces of unknown source at
   compile time. The measured failure of exactly that comparison is the `matchApp(viewExpr(a), …)`
   rollback in `reviews/wave3-logs/online-no-templates.log`. Needed: elevated data referred to
   by handles (names bound in an environment) so that the inner whistle compares names, and a
   history for separate configurations keyed by those handles. The expected residual program is
   a supercompiler without the interpretive layer; `scCore` (543 rules) is the yardstick.
2. **`Scp(sc, sc)`.** The outer supercompiler that terminates (`Trace.sc` with the stack cut) is
   Lean code; the object-language `scSepCore` has no stack cut. One object program needs both.
3. **Driving through the results of separate configurations** (`Add(Lit(2), X) ↦ S(S(x))` from a
   generated compiler). Requires the outer supercompiler to know that a variable holding
   residual code cannot hold a call of the interpreter: a type on residual code, the role
   Turchin and Nemytykh give to elevation.
4. **Soundness of the stack cut and of folding to finished non-ancestors**, as extensions of
   `Check.checkGraph` (which is itself incomplete: `Completeness.not_checkGraph_complete`).
5. **`PreservesFixed`, `CheckerCovers`, `ScTotalPreserves`** (stated as `Prop`s in
   `Completeness.lean` and `Termination.lean`): no supercompiler here has a correctness theorem
   for all inputs; `scTotal` has a termination proof and no semantic one.
6. **Route C in its own language.** `RouteC.scC` now builds residual functions with a whistle and
   generalisation in Lean; `scCCore`, the object-language version, is still the unfolder, and the
   Route C second projection runs on the unfolder.
7. **`OnionWF.lean`** (`scBtCore_wellFormed`, a `decide +kernel` over 644 rules) needs about
   5.5 GB. It checked once on its own (49 s) and has been killed by the build box's memory guard
   in every full build, so the full tree is 33 modules of 34. Splitting the check by rule range
   would lower the peak.
