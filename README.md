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

This repository tests why, in Lean 4 with zero external dependencies, and proves the transformations
correct rather than inspecting their output by eye.

## What is here

- [`Turchin/Positive.lean`](Turchin/Positive.lean): a positive supercompiler for a first-order
  call-by-name language (`Tm`, `Rule`, `Prog`, `whnf`, `eval`, `drive`, `embed`, `msg`, `sc`). Its
  `#eval`s turn the naive `AAB` string matcher into a matcher that never backs up, fuse a double
  `append`, generalise an accumulating `reverse`, compile `x + (x + 1)` through a three-clause
  interpreter, and show on a ten-rule state-machine walker (`walker` vs. `walkerForced`) how a
  growing history triggers over-generalisation. `supercompileFixed` repairs the two bugs in the
  original equality driver exposed by `Turchin/Audit.lean`.
- [`Turchin/Metacode.lean`](Turchin/Metacode.lean) (**Q7**): bijective base-2 naturals, structured
  names, uniform AST metacode (`quoteTm`/`unquoteTm`; sizes `[9, 51, 305, 1829]` across levels
  `0..3` on `matchAAB`, asymptotic factor `6`), and Turchin–Nemytykh degree-indexed metacode
  (`quoteDeg`/`unquoteDeg`; sizes `[9, 15, 17, 17]`, asymptotic factor `1`), with round-trip and
  `isValue` theorems proved without axioms or `sorry`.
- [`Turchin/Self.lean`](Turchin/Self.lean) (**Q6**): `scCore`, a **543-rule** implementation of `sc`
  in the unmodified object language of `Positive.lean` using g-function A-normal form so plain
  call-by-name `eval` never duplicates thunks. Proved `WellFormed` and `Hygienic`, and verified to
  produce bit-for-bit identical quoted output (`quoteOut (supercompile ...)`) on all six
  `Positive.lean` examples plus diverging `f(x) = f(S(x))`.
- [`Turchin/SelfApp.lean`](Turchin/SelfApp.lean) (**Q6, Q8, Q11**):
  - `canonOut`: canonical alpha-renaming and clause-order normalisation for fixed-point tests.
  - Automatic self-application `Scp(scCore, ...)` on `int(X, x)`, `fab(xs)`, and SCP3's elevated-head
    `fab(Cons(a, xs))`: all **543 rules** of `scCore` vanish (`0` residual rules), and evaluating the
    residual term at `a = A, B` yields exact `quoteOut`.
  - Step-budgeted X-ray of `Scp(scCore, interp)`: isolates two pre-history inspection loops in
    `Positive.lean` (`tmSize` at step 323 and `fv` over elevated source ASTs) before `scCore`'s
    `hist` and `fresh` counter blow the outer whistle.
- [`Turchin/Shapes.lean`](Turchin/Shapes.lean) (**Q8, Q9**): tests all three Q8 whistle changes plus
  branch-outcome propagation (reducing unmodified `walker` from 21 rules to the 8-rule automaton);
  builds the total, history-free Route D `Shapes` compiler (`fill_count` axiom-free: 6-rule
  single-pass `AAB` matcher cutting cost `66,354 → 30,159` on `{A,B}≤10` and `801 → 600` on
  `A^200 B`; 8-rule `walker`); and proves `probe_returns` and `noFiniteKeys` on a 20-rule symbolic
  walker (`syntaxWalker`).
- [`Turchin/Compiler.lean`](Turchin/Compiler.lean) (**Q10**): the ideal compiler for `interp`, both
  as a total Lean function (`compileInterp`, proved free of interpreter syntax in
  `compileInterp_sourceFree`) and as a **51-rule** core-language program (`compilerCore`), containing
  neither `embed` nor `msg` and compiling `x + (x + 1)` in **173** unfoldings against `scCore`'s
  **14,528** (~84× fewer) with no dead parameter; plus `interpLoop` (`Down`, `Spin`).
- [`Turchin/Audit.lean`](Turchin/Audit.lean), [`Turchin/Check.lean`](Turchin/Check.lean),
  [`Turchin/Examples.lean`](Turchin/Examples.lean), and the simulation stack (`Reduction`,
  `Simulation`, `Congruence`, `Instantiation`, `Contraction`, `Open`, `Branches`, `AtomTest`,
  `Drive`, `Graph`) (**Q1, Q13**): `not_preserves : ¬ Preserves` refutes the literal `Positive.lean`
  statement in 41 lines; `checkGraph_sound` and `checkedCompile_preserves` prove bidirectional
  `Evaluates` preservation across recursive folds and generalisations via step-indexed improvement
  and finite `PartialData` factorisation; `Examples.published_preserves` proves kernel-checked
  (`decide +kernel`) preservation on all six published benchmarks for every closing substitution.
- [`Turchin/Need.lean`](Turchin/Need.lean) (**Q5**): call-by-need evaluator with proved same-fuel
  agreement (`evalNeed_eq_eval`, `evalNeedC_eq_evalC`) for every program and term.
- [`Turchin/TransientWhistle.lean`](Turchin/TransientWhistle.lean) (**Q2**): whistling on purely
  transient history prefixes (`hist.takeWhile (!e.global)`) folds `f(x) = f(S(x))` while leaving
  all six baseline residuals unchanged.
- [`HORSESHIT.md`](HORSESHIT.md): candid critique of what was false, over-promised, or syntactically
  taxed in `Positive.lean`, the Route A–D sketches, and `scCore` itself.
- [`STATE.md`](STATE.md), [`DESIGNS.md`](DESIGNS.md), [`QUESTIONS.md`](QUESTIONS.md), and
  [`sources/`](sources/): literature history, four design routes, open questions, and primary-source
  notes with quotations.

## Checking the Lean code

With the pinned Lean 4.36.0 toolchain (`lean-toolchain`), no external packages are needed:

```sh
(
  set -e
  mkdir -p .build/Turchin
  lean -o .build/Turchin/Positive.olean Turchin/Positive.lean
  for m in Metacode Self SelfApp Compiler Shapes TransientWhistle \
           Need Reduction Simulation Congruence Instantiation Contraction \
           Open Branches AtomTest Drive Graph Check Audit Examples; do
    LEAN_PATH=.build lean -o ".build/Turchin/$m.olean" "Turchin/$m.lean"
  done
)
```

## Connections and directions across sister repositories

The experiments and proofs here sit alongside four neighbouring public repositories:

- **[`obend`](https://github.com/emberian/obend)** (*Objective Bend*):
  - `Obend/Leaf/SelfApplicableMixCore.lean` runs all three Futamura projections on a 9-procedure
    offline specialiser (`mixProg`) certified by replaying a shadow specialiser
    (`checkSpecializesProg_sound`). `turchin` removes the hand-placed static/dynamic marks and
    replaces syntactic shadow replay with `Check.checkGraph_sound` — relational bisimulation across
    arbitrary folds and generalisations — so an untrusted online driver or external equality-saturation
    engine (`egglog`) can propose fused programs without entering the trusted kernel.
  - `Obend/Leaf/LinkSpecialize.lean` proves whole-book method-pin specialisation via `GPaco`
    up-to-context coinduction; positive driving with negative branch facts (`Q4`) is the next
    specialisation rung over flattened `Obend.Leaf` books.
  - `Obend/Lower/SiliconElabFabric.lean` (`HwExprCAM`, 128-bit hash-consed handles) solves at the
    representation layer what blew `scCore`'s whistle at step 323: $O(1)$ handle identity and
    cached free-variable/size bitmasks eliminate whole-term `tmSize` and `fv` scans over static ASTs.
- **[`minidregg`](https://github.com/emberian/minidregg)** (*Mini*):
  - `Pred/Core.lean` enforces first-order syntactic predicate ASTs (`N3_opaque_payloads_forbid_second_reading`,
    zero function closures) lowered by `Compiler/PredCompile.lean` to AIR constraints and compressed
    bottom-up by hash-consing CSE in `Compiler/EmitShare.lean` (`cse_emit_accepts_iff`).
  - Bottom-up `EmitShare.cse` merges identical gates *after* lowering but propagates no branch facts.
    Positive + negative supercompilation over `Minidregg.Pred` is its top-down dual *before*
    `PredCompile`: propagating `slot = c` and `slot ≠ c` across composed resource laws, capability
    caveats, and footprints to prune unreachable order/range checks before bit-decomposition gates
    are emitted.
- **[`dregg`](https://github.com/emberian/dregg)** (*Dragon's Egg / breadstuffs*):
  - In `turn/src/collapse.rs`, local turns execute symbolically and `collapse` materialises witnesses
    over turn cohorts for Plonky3 STARK proving. Fusing sequential cell turns (`write → move → write`)
    to eliminate intermediate slot states and redundant caveat checks is deforestation (`appApp`)
    applied to EffectVM turn forests, gated by a `checkGraph_sound` witness.
  - `metatheory/Dregg2/Crypto/Deriv` builds verified DFAs via Brzozowski derivatives; `Positive.lean`
    and `Shapes.lean` obtain single-pass automata directly by supercompiling naive matchers and
    certifying the emitted graph.
- **[`svenvs`](https://github.com/emberian/svenvs)**:
  - `certifierScript.sml` (`cgate_safe`, `sound_certifier_iff_cgate_safe`) gates compiler self-upgrades
    behind a frozen root checker, previously instantiated only for bottom-up constant/shift folding
    (`ofold`, `bvl_fold`). `Turchin/Check.lean` supplies the missing certifier for transformations
    whose soundness depends on recursive folding and generalisation.

### Concrete next directions

1. **Untrusted Rust + `egglog` supercompiler behind Lean's `checkGraph_sound` gate**: run driving,
   antichain WQO whistling, negative disequality propagation, and `egglog` equality saturation over
   interned/hash-consed DAG arenas in Rust, emitting compact `List GoalPair` hints checked by Lean.
2. **ANF/handle core (`let` + subtyped elevated values)**: replace `Positive.lean`'s `let`-free tree
   syntax with explicit sharing and $O(1)$ metadata on elevated ground values, cutting `scCore`'s
   2.7× continuation tax and removing the `tmSize`/`fv` scan obstructions in `Scp(sc, int)`.
3. **Top-down `Pred` specialiser before `PredCompile` / `EmitShare`**: fuse composed capability and
   resource-law ASTs with proved `Pred.eval` equivalence prior to AIR lowering.
4. **Constructive finite-signature Kruskal/Higman WQO in dependency-free Lean 4**: mechanise
   termination of the homeomorphic-embedding whistle (coupled with `TransientWhistle.lean` on pure
   transient chains) without axioms.
