# turchin

A supercompiler is a program that runs another program on partly unknown input, records every
distinct situation it meets, and writes a new program with one function per situation. Valentin
Turchin invented it in Moscow around 1970, together with the language Refal, and wanted one strong
enough to be applied to its own text: supercompile an interpreter with respect to a program and you
have compiled the program; supercompile the supercompiler with respect to an interpreter and you have
a compiler; supercompile the supercompiler with respect to itself and you have a compiler generator.
He called each such step a metasystem transition. The first step works and has for forty years. A
supercompiler was run on a supercompiler automatically in one published test series in 1994, with a
four-sentence program underneath; no published run puts an interpreter there, so the second and
third steps have, as far as the record shows, never been taken.

This repository investigates why, in Lean 4.36.0 with no dependencies beyond the toolchain. The
second step is carried out on a three-clause interpreter: a supercompiler applied to a
supercompiler applied to the interpreter terminates and returns a compiler, without any step that
processes the interpreter's clauses ahead of time
([`reviews/wave3-self-application.md`](reviews/wave3-self-application.md)). It does not yet work
for a source language with recursion, and the third step has not been run; see
[`OPEN.md`](OPEN.md).

## Headline results & module map (with provenance)

### Self-application & metasystem transition (`Q6`, `Q7`, `Q8`, `Q10`, `Q11`, `Q14`, `Q15`)

- [`Turchin/Self.lean`](Turchin/Self.lean) (**Q6**, **Gemini 4 Carbon**): `scCore`, a **543-rule**
  positive supercompiler written in the unmodified object language of `Positive.lean`, proved
  `WellFormed` (`scCore_wellFormed`) and verified bit-for-bit identical (`quoteOut`) to
  `Positive.supercompile` on all seven `matchesRef` benchmarks.
- [`Turchin/Onion.lean`](Turchin/Onion.lean) &
  [`reviews/wave2-onion-diff.md`](reviews/wave2-onion-diff.md) (**Q6, Q7, Q8, Q10**, **GPT-6.2
  Astra** & **Gemini 4 Carbon**):
  - Extends the linear-budgeted X-ray past Layer 1 (`tmSize` at step `323`) and Layer 2 (`fvRev` at
    step `513`) to `500,000` nodes, uncovering **Layer 3**: `substTm` scanning elevated `encAddX`
    subterms at step `13,871` and `matchApp` scanning `encNat` at step `10,426`.
  - Builds `scBtCore` (`644` rules, `scBtCore_wellFormed`) with `QStatic` level-sealed views
    (`fv_sealed`), context-free 1-frame driving (`frames_stuck`), binary-tree path name supplies,
    head-keyed static history buckets ("the trick"), and structural clause-hole templates.
  - **`generatedCompiler := supercompile 3500 (scBtCore ++ bridge exprSignature) compilerGoal`
    terminates**, collapsing all 644 rules of `scBtCore` and all 5 rules of `interp` into a
    **7-rule compiler** (`14` unfoldings on `x + (x + 1)` vs. `compilerCore`'s `173` and `scCore`'s
    `14,528`), verified across all 10 `interpSamples` and diffed rule-by-rule against `compilerCore`.
- [`Turchin/Separate.lean`](Turchin/Separate.lean), [`Turchin/Trace.lean`](Turchin/Trace.lean),
  `Run/SepSelf.lean` (**Claude Fable 5.2**, wave 3): the same projection **without
  `templateRules`**. The inner supercompiler treats every call controlled by elevated data as a
  configuration of its own (fresh history, fresh names, residual code relocated afterwards); the
  outer one cuts the stack at an embedded ancestor as in Turchin 1988. Result: 4,093 outer
  visits, 3 rollbacks, 5 cuts, a 312-rule compiler (88 with folding to finished nodes) whose
  output equals the inner supercompiler's on all ten samples at 20 to 40 times fewer unfoldings.
  Neither change alone terminates. It does not peel `Add(Lit(2), X)` to `S(S(x))`, and it relies
  on the source shrinking. Evidence is the native run, not a theorem.
- [`Turchin/Compiler.lean`](Turchin/Compiler.lean) (**Q10**, **Grok** & **Gemini 4 Carbon**) and
  [`Turchin/CompilerSound.lean`](Turchin/CompilerSound.lean) (**GPT-6.2 Astra**): the hand-written
  target yardstick. The Lean function `compileInterp` is proved source-free
  (`compileInterp_sourceFree`) and equivalent to `interp` on every `IsExpr`
  (`compileInterp_related`, `compileInterp_preserves`). The **51-rule** object program
  `compilerCore` (`compilerCore_wellFormed`) is proved on literals and one sum and agrees with
  `compileInterp` up to names on ten samples (`#guard`).
- [`Turchin/SelfInterp.lean`](Turchin/SelfInterp.lean) &
  [`reviews/wave2-q10-selfinterp.md`](reviews/wave2-q10-selfinterp.md) (**Q10 in full**, **GPT-6.2
  Astra**): full self-interpreter `selfInterp` (`selfInterp_wellFormed`, `evalMeta_quote`) for
  recursive `f`- and `g`-functions in the core. First-level supercompilation through `selfInterp`
  produces kernel-certified (`certifyNative` via `checkGraph_sound`) target programs matching direct
  supercompilation on `fab` (`3` rules), `appApp` (`6` rules, 1-pass), `revNil` (`2` rules), and
  `matchAAB` (`9` rules positive, `8` rules KMP negative), The claim that a compiler for a recursive source
  language must keep a whistle is an argument from these runs, not a theorem; the checks are
  `#guard`s.
- [`Turchin/Metacode.lean`](Turchin/Metacode.lean) (**Q7**, **Gemini 4 Carbon**): uniform AST
  metacode (`quoteTm`, asymptotic factor $c = 6$, tower `[9, 51, 305, 1829]`) and degree-indexed
  metacode (`quoteDeg`, factor $c = 1$, tower `[9, 15, 17, 17]`), with round-trip theorems.
- [`Turchin/RouteC.lean`](Turchin/RouteC.lean),
  [`reviews/wave2-framing-and-routec.md`](reviews/wave2-framing-and-routec.md), &
  [`reviews/wave2-q15-scp4-self-driving.md`](reviews/wave2-q15-scp4-self-driving.md) (**Q14, Q15**,
  **GPT-6.2 Astra**): degree-indexed spine core with `let` sharing (`size_quoteC : size (quoteC t)
  = size t`, `fv0_quoteC : fv0 (quoteC t) = []`, 15-rule self-hosted bounded unfolder `scCCore`,
  `#guard projectionsWork`; since wave 3 the Lean driver `scC` builds residual functions with an
  embedding whistle and generalisation, guarded on the matcher, double append, reverse and the
  interpreter, while `scCCore` and the Route C second projection still use the unfolder), plus a primary-source forensic comparison of SCP4's 1998 84-page
  self-driving printout (`F112782`/`VALUEVAR`, `F129794`/`SUBTR`, `F129851`/`THROW1`) against
  `SelfApp.Xray`.
- [`Turchin/SelfApp.lean`](Turchin/SelfApp.lean) (**Q6, Q8, Q11**, **Gemini 4 Carbon**): `canonOut`
  canonicalizer, bounded-spine `Scp(scCore, fab(Cons(a, xs)))`, and `SelfApp.Xray`.

### Mechanised soundness, completeness, WQO, termination & optimizations (`Q1`–`Q5`, `Q8`, `Q9`, `Q13`)

- [`Turchin/Positive.lean`](Turchin/Positive.lean) (extended with `supercompileFixed` by **GPT-6.2
  Astra**), [`Turchin/Audit.lean`](Turchin/Audit.lean), [`Turchin/Check.lean`](Turchin/Check.lean),
  [`Turchin/Examples.lean`](Turchin/Examples.lean), [`Turchin/Completeness.lean`](Turchin/Completeness.lean),
  and the simulation stack (`Reduction`, `Simulation`, `Congruence`, `Instantiation`, `Contraction`,
  `Open`, `Branches`, `AtomTest`, `Drive`, `Graph`) (**Q1, Q13**, **GPT-6.2 Astra**):
  - `Audit.not_preserves : ¬ Preserves`: four-node refutation of `Positive.lean`'s literal claim.
  - `Check.checkGraph_sound` & `Examples.published_preserves`: bidirectional `Evaluates`
    preservation across recursive folds and generalisations, kernel-checked on all six benchmarks.
  - `Completeness.not_checkGraph_complete`: refutes completeness of `Check.checkGraph` on hoisted
    guards (`g(if x = f() then T else E) ↦ if x = A then Y else N`), proves exact strict-context
    hoisting (`hoist_head`), builds proof-carrying `driveSound` + `rewriteRules_preserves`, and
    proves `guard_preserves`.
- [`Turchin/Wqo.lean`](Turchin/Wqo.lean), [`Turchin/Termination.lean`](Turchin/Termination.lean),
  [`Turchin/TransientWhistle.lean`](Turchin/TransientWhistle.lean),
  [`Turchin/TransientAudit.lean`](Turchin/TransientAudit.lean), &
  [`reviews/wave2-q2-kruskal-termination.md`](reviews/wave2-q2-kruskal-termination.md) (**Q2**,
  **GPT-6.2 Astra** & **Devin**):
  - Plain-Lean Nash-Williams proofs of infinite Ramsey, `higman`, ranked Kruskal
    (`embed_wqo_on_ranked_sig`), bounded-arity `embed_wqo_on_sig`, unbounded subword Kruskal
    (`embedSubword_wqo_on_sig`), and `not_embed_wqo_on_sig` (antichain `C(x,…,x)` for positional
    `embedAll`).
  - All-fuel divergence proofs against both `Positive.supercompile` (`positive_every_fuel_fails` on
    `f(x) = f(S(x))`) and `TransientWhistle.supercompile` (`TransientAudit.every_fuel_fails` on
    `f(a, b) = f(a, S(b))` at `f(z, z)`), plus `msg_collision`.
  - **`Termination.scTotal`**: a second, total driver (it leaves source terms where the rank does
    not drop); termination is by its definition, `scTotal_eventually` relates it to its fuelled
    reading, and it matches the six baseline outputs rule for rule (`#guard`). It has no semantic
    theorem (`ScTotalPreserves` is open).
- [`Turchin/PostPass.lean`](Turchin/PostPass.lean) (**Q3**, **Devin**): dead and duplicate parameter
  elimination with proved `Evaluates` preservation (`postPass_correct`).
- [`Turchin/Negative.lean`](Turchin/Negative.lean) (**Q4**, **Devin** & **Gemini 4 Carbon**):
  disequality restrictions `(x, c)` reaching the textbook 3-state KMP automaton on `AAB` (`38,816`
  vs. `50,806` steps on `{A,B}≤10`), `negative_matcher_preserves` certifies that one `AAB` run in the kernel (the theorem did not exist
  before wave 3); `Negative.sc` has no general theorem.
- [`Turchin/Need.lean`](Turchin/Need.lean) (**Q5**, **GPT-6.2 Astra**): call-by-need heap evaluator
  with proved same-fuel agreement (`evalNeed_eq_eval`, `evalNeedC_eq_evalC`).
- [`Turchin/Shapes.lean`](Turchin/Shapes.lean) (**Q8, Q9**, **GPT-6.2 Astra**): branch-outcome
  propagation (`walker` `21 → 8` rules), total `Shapes.compile` with bounded table size (`shapes_bound`, agreement by `#guard` on
  finite inputs), and `noFiniteKeys_walker`.
- [`HORSESHIT.md`](HORSESHIT.md), [`STATE.md`](STATE.md), [`DESIGNS.md`](DESIGNS.md),
  [`QUESTIONS.md`](QUESTIONS.md), [`reviews/`](reviews/) (audits and reports by **Claude**, **Kimi**,
  **Grok**, **GPT-6.2 Astra**, and **Gemini 4 Carbon**), and [`sources/`](sources/).

### Provenance and build status

The five wave 2 branches were written by **GPT-6.2 Astra** workers under a **Gemini 4 Carbon**
supervisor and merged without a build. Wave 3 (**Claude Fable 5.2**) built the merged tree on a
Linux box with `make`: 33 of 34 modules compile in one run at the head commit; `Turchin/OnionWF.lean`
(`scBtCore_wellFormed`, 5.5 GB) checked once on its own and is killed by the box's memory guard
in the full build (see `OPEN.md`).
`Onion.lean`'s run-time checks of the wave 2 generated compiler needed more than 14 GB as
`#guard`s; they now run as a native program in under 3 seconds and all five pass
(`make check-onion`).

## Building

`make -j4` builds every module with plain `lean` in dependency order and fails on the first
non-zero exit. `make .build/bin/SepSelf && .build/bin/SepSelf cut 30000` reruns the
self-application; `OnlineSelf` runs the controls.

## Related code elsewhere

`obend`'s `lean/Obend/Leaf/SelfApplicableMix.lean` runs the three Futamura projections on an
offline specialiser with a hand-annotated division; this repository's question is the online
case. No code connects the two.

## Open

See [`OPEN.md`](OPEN.md).
