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

This repository investigates why, in Lean 4.36.0 with zero external dependencies, combining an
object-language positive supercompiler (`scCore`), machine-checked soundness and counterexample
theorems, and empirical self-application traces.

## What is here (with provenance)

- [`Turchin/Positive.lean`](Turchin/Positive.lean): positive supercompiler for a first-order
  call-by-name language (`Tm`, `Rule`, `Prog`, `whnf`, `eval`, `drive`, `embed`, `msg`, `sc`), plus
  the `AAB` matcher, `appApp`, `revNil`, `interp`, and `walker` / `walkerForced`. Extended by
  **GPT-6.2 Astra** with `driveWith` / `supercompileFixed` repairing the dynamic equality defect
  refuted in `Audit.lean`.
- [`Turchin/Metacode.lean`](Turchin/Metacode.lean) (**Q7**, **Gemini 4 Carbon**): bijective base-2
  naturals, structured names, uniform AST metacode (`quoteTm`/`unquoteTm`; sizes `[9, 51, 305, 1829]`
  across levels `0..3` on `matchAAB`, asymptotic factor `6`), and Turchin–Nemytykh degree-indexed
  metacode (`quoteDeg`/`unquoteDeg`; sizes `[9, 15, 17, 17]`, asymptotic factor `1`), with
  round-trip and `isValue` theorems.
- [`Turchin/Self.lean`](Turchin/Self.lean) (**Q6**, **Gemini 4 Carbon**): `scCore`, a **543-rule**
  implementation of `sc` in the unmodified object language of `Positive.lean` using g-function
  A-normal form so call-by-name `eval` never duplicates thunks. Proved `WellFormed` (`scCore_wellFormed`)
  and verified to produce bit-for-bit identical quoted output (`quoteOut (supercompile ...)`) on
  all six `Positive.lean` benchmarks plus diverging `f(x) = f(S(x))`.
- [`Turchin/SelfApp.lean`](Turchin/SelfApp.lean) (**Q6, Q8, Q11**, **Gemini 4 Carbon**):
  - `canonOut`: canonical alpha-renaming and clause-order normalisation for fixed-point tests.
  - Baseline bounded-spine self-application `Scp(scCore, ...)` on `int(X, x)`, `fab(xs)`, and SCP3's
    elevated-head `fab(Cons(a, xs))` (0 residual rules; repeated `if a = A` tests witness missing
    negative information).
  - Linear-budgeted X-ray tracer (`SelfApp.Xray.scXray`) on `Scp(scCore, interp)`: catches two
    whole-term inspection scans over static data (`tmSize` at tracer step 323 on `encAddX` / 638 on
    `encExpr`, and `fvRev` at tracer step 513 on `scNoSizeScan + encExpr` / 1159 on `scCore +
    encExpr`) before `scCore` ever reaches a second `Add`.
- [`Turchin/Shapes.lean`](Turchin/Shapes.lean) (**Q8, Q9**, **GPT-6.2 Astra**): tests the three Q8
  whistle changes plus branch-outcome propagation (reducing unmodified `walker` from 21 rules to the
  8-rule automaton); builds the total Route D `Shapes` compiler (`fill_count` axiom-free: 6-rule
  single-pass `AAB` matcher cutting unfoldings `66,354 → 30,159` on `{A,B}≤10` and `801 → 600` on
  `A^200 B`; 8-rule `walker`); and proves `probe_returns` and `noFiniteKeys` on a 20-rule symbolic
  walker (`syntaxWalker`).
- [`Turchin/Compiler.lean`](Turchin/Compiler.lean) (**Q10**, core design and `interpLoop` analysis by
  **Grok**; core-language `compilerCore` and syntax-elimination proof by **Gemini 4 Carbon**): the
  target yardstick compiler for `interp`, as `compileInterp` (`compileInterp_sourceFree` proves
  elimination of `int`/`Lit`/`X`/`Add`) and as the **51-rule** core program `compilerCore` (173
  unfoldings vs. `scCore`'s 14,528 on `x + (x + 1)`, no `embed` or `msg`, no dead parameter).
- [`Turchin/Audit.lean`](Turchin/Audit.lean), [`Turchin/Check.lean`](Turchin/Check.lean),
  [`Turchin/Examples.lean`](Turchin/Examples.lean), and the simulation stack (`Reduction`,
  `Simulation`, `Congruence`, `Instantiation`, `Contraction`, `Open`, `Branches`, `AtomTest`,
  `Drive`, `Graph`) (**Q1, Q13**, **GPT-6.2 Astra**): `not_preserves : ¬ Preserves` refutes the
  literal `Positive.lean` statement on a four-node term; `checkGraph_sound` and
  `checkedCompile_preserves` prove bidirectional `Evaluates` preservation across recursive folds and
  generalisations via clocked simulations and finite `PartialData` factorisation;
  `Examples.published_preserves` proves kernel-checked (`decide +kernel`) preservation on all six
  baseline benchmarks for every closing substitution.
- [`Turchin/Need.lean`](Turchin/Need.lean) (**Q5**, **GPT-6.2 Astra**): call-by-need heap evaluator
  with proved same-fuel agreement (`evalNeed_eq_eval`, `evalNeedC_eq_evalC`) for every program and
  term, including exact reconstruction of the call-by-name unfolding count.
- [`Turchin/TransientWhistle.lean`](Turchin/TransientWhistle.lean) (**Q2**, **Devin**): whistling on
  purely transient history prefixes (`hist.takeWhile (!e.global)`) folds `f(x) = f(S(x))` and
  `d(x) = S(d(S(x)))` while keeping all six baseline residuals identical.
- [`Turchin/PostPass.lean`](Turchin/PostPass.lean) (**Q3**, **Devin**): monotone liveness fixpoint
  and call-vector argument merging eliminating dead and duplicate residual parameters, with proved
  bidirectional `Evaluates` preservation (`postPass_correct`).
- [`Turchin/Negative.lean`](Turchin/Negative.lean) (**Q4**, core algorithm by **Devin**, adapted to
  import `Positive.lean` by **Gemini 4 Carbon**): disequality restrictions `(x, c)` turning the
  `AAB` residual into the state-for-state three-state KMP automaton (`38,816` vs. `50,806` steps on
  `{A,B}≤10`).
- [`HORSESHIT.md`](HORSESHIT.md), [`STATE.md`](STATE.md), [`DESIGNS.md`](DESIGNS.md),
  [`QUESTIONS.md`](QUESTIONS.md), [`reviews/`](reviews/) (primary-source audit by **Kimi**, Q10
  analysis by **Grok**, Wave 1 architectural review by **Claude**), and [`sources/`](sources/).

## Checking the Lean code

With the pinned Lean 4.36.0 toolchain (`lean-toolchain`), run with `set -euo pipefail` and no output
truncation:

```sh
(
  set -euo pipefail
  mkdir -p .build/Turchin
  lean -o .build/Turchin/Positive.olean Turchin/Positive.lean
  for m in Metacode Self SelfApp Compiler Shapes TransientWhistle PostPass \
           Need Reduction Simulation Congruence Instantiation Contraction \
           Open Branches AtomTest Drive Graph Check Audit Examples Negative; do
    LEAN_PATH=.build lean -o ".build/Turchin/$m.olean" "Turchin/$m.lean"
  done
)
```

## Connections to sister repositories

Verified directly against the corresponding modules:

- **[`obend`](https://github.com/emberian/obend)** (*Objective Bend*):
  - `lean/Obend/Leaf/SelfApplicableMixCore.lean` runs all three Futamura projections on a
    9-procedure offline specialiser (`mixProg`) whose static/dynamic split is hand-annotated and
    certified by re-running a syntactic shadow specialiser (`checkSpecializesProg_sound`,
    `specShadow`). `Turchin/Check.lean` (`checkGraph_sound`) replaces syntactic shadow replay with
    relational bisimulation across recursive folds and generalisations — certifying transformations
    that an offline specialiser cannot express, without trusting the whistle or `msg`.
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

## Next directions (centred on the metasystem transition)

1. **Continue peeling `Scp(sc', interp)` and diff against `compilerCore`**: apply four binding-time
   improvements to the inner supercompiler — (a) a static context-depth bound computed from `p`'s
   rule bodies, (b) degree-indexed metacode (`Metacode.quoteDeg`) so `fv` of elevated data is
   statically empty for *every* interpreter, (c) static path-derived residual names in place of the
   growing `fresh` counter, and (d) head-keyed static history dispatch ("the trick") — run
   `Scp(sc', interp)` to termination, and diff the generated compiler rule-by-rule against
   `compilerCore`.
2. **Self-interpreter for the recursive core language (`Q10` in full)**: replace `Lit`/`X`/`Add`
   with an interpreter for first-order recursive `f`- and `g`-functions in the core, write its
   target compiler, and test whether `embed` and `msg` genuinely survive when source programs can
   recurse arbitrarily.
3. **Metacomputation-native core language (`Route C` / `Q14`)**: design a small core with explicit
   `let` sharing, generic spine decomposition, and native level-indexed variables so `sc` loses its
   543-rule continuation tax and $c = 6$ quoting blowup, then re-run self-application on it.
4. **Universal `Preserves` and finite-signature Kruskal (`Q1`, `Q2`, `Q15`)**: prove `checkGraph`
   completeness (or find the next counterexample) for `supercompileFixed`, prove bounded-arity
   Kruskal/Higman WQO + `TransientWhistle` termination in plain Lean 4, and compare the 42 residual
   functions of SCP4's 1998 self-driving listing against `SelfApp.Xray`'s scan loops.
