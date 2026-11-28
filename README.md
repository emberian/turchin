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

This repository investigates why — and carries out the second projection on `interp` together with
its rule-by-rule diff against a hand-written target compiler — in Lean 4.36.0 with zero external
dependencies (`30` Lean modules, zero `sorry`, zero custom axioms).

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
- [`Turchin/Compiler.lean`](Turchin/Compiler.lean) (**Q10**, **Grok** & **Gemini 4 Carbon**) and
  [`Turchin/CompilerSound.lean`](Turchin/CompilerSound.lean) (**GPT-6.2 Astra**): the hand-written
  target yardstick `compileInterp` and **51-rule** `compilerCore` (`compilerCore_wellFormed`),
  proved both syntax-free (`compileInterp_sourceFree`) and **semantically equivalent in both
  directions** (`compileInterp_related`, `compileInterp_preserves`, plus
  `closed_thunk_counterexample`, `compilerCore_literal`, and `compilerCore_names`).
- [`Turchin/SelfInterp.lean`](Turchin/SelfInterp.lean) &
  [`reviews/wave2-q10-selfinterp.md`](reviews/wave2-q10-selfinterp.md) (**Q10 in full**, **GPT-6.2
  Astra**): full self-interpreter `selfInterp` (`selfInterp_wellFormed`, `evalMeta_quote`) for
  recursive `f`- and `g`-functions in the core. First-level supercompilation through `selfInterp`
  produces kernel-certified (`certifyNative` via `checkGraph_sound`) target programs matching direct
  supercompilation on `fab` (`3` rules), `appApp` (`6` rules, 1-pass), `revNil` (`2` rules), and
  `matchAAB` (`9` rules positive, `8` rules KMP negative), proving that when source programs can
  recurse arbitrarily, a specialization-preserving Stage-1 compiler must retain a termination
  whistle (`embed` + `msg` or static shapes).
- [`Turchin/Metacode.lean`](Turchin/Metacode.lean) (**Q7**, **Gemini 4 Carbon**): uniform AST
  metacode (`quoteTm`, asymptotic factor $c = 6$, tower `[9, 51, 305, 1829]`) and degree-indexed
  metacode (`quoteDeg`, factor $c = 1$, tower `[9, 15, 17, 17]`), with round-trip theorems.
- [`Turchin/RouteC.lean`](Turchin/RouteC.lean),
  [`reviews/wave2-framing-and-routec.md`](reviews/wave2-framing-and-routec.md), &
  [`reviews/wave2-q15-scp4-self-driving.md`](reviews/wave2-q15-scp4-self-driving.md) (**Q14, Q15**,
  **GPT-6.2 Astra**): degree-indexed spine core with `let` sharing (`size_quoteC : size (quoteC t)
  = size t`, `fv0_quoteC : fv0 (quoteC t) = []`, 15-rule self-hosted bounded driver `scCCore`,
  `#guard projectionsWork`), plus a primary-source forensic comparison of SCP4's 1998 84-page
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
  - **`Termination.scTotal` & `scTotal_eventually`**: fuel-free positive supercompiler proved to
    terminate on **every** program and term via `(globalTerms, transientTerms, termRank)` and
    `strict_generalization`, matching all six baseline outputs rule-for-rule.
- [`Turchin/PostPass.lean`](Turchin/PostPass.lean) (**Q3**, **Devin**): dead and duplicate parameter
  elimination with proved `Evaluates` preservation (`postPass_correct`).
- [`Turchin/Negative.lean`](Turchin/Negative.lean) (**Q4**, **Devin** & **Gemini 4 Carbon**):
  disequality restrictions `(x, c)` reaching the textbook 3-state KMP automaton on `AAB` (`38,816`
  vs. `50,806` steps on `{A,B}≤10`), certified by `negative_matcher_preserves`.
- [`Turchin/Need.lean`](Turchin/Need.lean) (**Q5**, **GPT-6.2 Astra**): call-by-need heap evaluator
  with proved same-fuel agreement (`evalNeed_eq_eval`, `evalNeedC_eq_evalC`).
- [`Turchin/Shapes.lean`](Turchin/Shapes.lean) (**Q8, Q9**, **GPT-6.2 Astra**): branch-outcome
  propagation (`walker` `21 → 8` rules), total Route D `Shapes` compiler (`fill_count`), and
  `noFiniteKeys` on `syntaxWalker`.
- [`HORSESHIT.md`](HORSESHIT.md), [`STATE.md`](STATE.md), [`DESIGNS.md`](DESIGNS.md),
  [`QUESTIONS.md`](QUESTIONS.md), [`reviews/`](reviews/) (audits and reports by **Claude**, **Kimi**,
  **Grok**, **GPT-6.2 Astra**, and **Gemini 4 Carbon**), and [`sources/`](sources/).

### Wave 2 provenance and build status (harvest note, 2026-11-28)

The five Wave 2 branches (`astra/kruskal-q2`, `astra/soundness-q1-q10`, `astra/self-interp`,
`astra/route-c-framing`, `astra/selfapp-onion`) were written by **GPT-6.2 Astra** workers under a
**Gemini 4 Carbon** supervisor. Four of the five workers hit their usage limit around 05:42 before
committing their last edits; the supervisor then finished and committed `Onion.lean` (including a
`maxHeartbeats` raise), `SelfInterp.lean`, `Completeness.lean`/`CompilerSound.lean` and the RouteC
checks. Each new module was reported by the session as compiling with `set -euo pipefail` and no
`sorry` in its own worktree, against Wave 1 `.olean`s; the merged `main` tree has not been built as
one piece. The Layer 3 X-ray numbers above (steps `7,412`, `10,426`, `13,871`, `21,370`) and the
`2,643` visits / `6` folds / `0` rollbacks of `generatedCompiler` come from the native tracer runs
whose raw logs are in [`reviews/wave2-onion-xray-logs-gpt62astra/`](reviews/wave2-onion-xray-logs-gpt62astra/).

## Checking all 31 Lean modules

With the pinned Lean 4.36.0 toolchain (`lean-toolchain`), run with `set -euo pipefail` and no output
truncation:

```sh
(
  set -euo pipefail
  mkdir -p .build/Turchin
  lean -o .build/Turchin/Positive.olean Turchin/Positive.lean
  for m in Metacode Self SelfApp Compiler Shapes TransientWhistle TransientAudit PostPass \
           Need Reduction Simulation Congruence Instantiation Contraction \
           Open Branches AtomTest Drive Graph Check Audit Examples Negative \
           CompilerSound Completeness Wqo Termination SelfInterp Onion RouteC; do
    LEAN_PATH=.build lean -o ".build/Turchin/$m.olean" "Turchin/$m.lean"
  done
)
```

## Connections to sister repositories

Verified directly against the corresponding modules:

- **[`obend`](https://github.com/emberian/obend)** (*Objective Bend*):
  - `lean/Obend/Leaf/SelfApplicableMixCore.lean` runs all three Futamura projections on a
    9-procedure offline specialiser (`mixProg`) whose static/dynamic split is hand-annotated and
    certified by syntactic shadow replay (`checkSpecializesProg_sound`, `specShadow`).
    `Turchin/Check.lean` (`checkGraph_sound`) and `Turchin/Completeness.lean` (`hoist_head`) certify
    online positive driving, recursive folding, and generalisation without trusting `embed` or `msg`.
  - `lean/Obend/Leaf/LinkSpecialize.lean` proves whole-book method-pin specialisation via `GPaco`
    up-to-context coinduction (`gpaco_upToStep_sound`, `WellPinnedBook`); online positive/negative
    driving certified by `checkGraph_sound` is the next specialisation rung over flattened
    `Obend.Leaf` books.
- **[`svenvs`](https://github.com/emberian/svenvs)**:
  - `certifierScript.sml` (`cgate_safe`, `sound_certifier_iff_cgate_safe`) gates compiler
    self-upgrades behind a frozen root checker, previously instantiated only for bottom-up
    constant/shift passes (`ofold`, `bvl_fold`). `Turchin/Check.lean` provides the missing
    certifier for transformations whose soundness depends on recursive folding and generalisation.
- **[`minidregg`](https://github.com/emberian/minidregg)** (*Mini*):
  - `Pred/Core.lean` enforces first-order syntactic policy ASTs (`N3_opaque_payloads_forbid_second_reading`,
    zero closures), lowered to AIR in `Compiler/PredCompile.lean` and compressed bottom-up by
    hash-consing CSE in `Compiler/EmitShare.lean` (`cse_emit_accepts_iff`). Propagating positive
    and negative branch facts (`Negative.lean`) over `Minidregg.Pred` prior to `PredCompile` is the
    top-down dual to `EmitShare.cse`'s bottom-up gate sharing.

## Next frontiers

1. **Third Futamura projection (`Scp(sc', sc')` / `cogen`) and cross-clause peeling in `Onion.lean`**:
   extend `Onion.lean` so `generatedCompiler` fuses cross-clause constant prefixes (`Add(Lit(2), X)
   ↦ S(S(x))`) as `compilerCore` does, then run `Scp(scBtCore, selfInterp)` and `Scp(scBtCore,
   scBtCore)` tested against `SelfApp.canonOut`.
2. **Full process-tree folding, `embed`, and `msg` inside `RouteC.lean`**: upgrade `RouteC`'s
   15-rule bounded call unroller (`scCCore`) to synthesize new specialized residual functions so
   `RouteC` achieves KMP on `matchAAB` and 1-pass deforestation on `appApp` while retaining
   $c = 1$ `size (quoteC t) = size t` self-application.
3. **Close `Check.checkGraph` under `hoist_head` to prove universal `Preserves` for `scTotal`**:
   join `Completeness.hoist_head` with `Check.checkGraph_sound` and `Termination.scTotal` to obtain
   an ungated, total, universally sound positive supercompiler in Lean 4.
