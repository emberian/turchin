# Wave 1 Architectural & Verification Review (Claude)

Review of commits `e167e63`..`e59d00b` on `main`.

## What stands as ground truth

- **`scCore` (`Turchin/Self.lean`)**: 543 rules in the unmodified first-order core language,
  producing bit-for-bit identical quoted output to `Positive.supercompile` on all seven tests
  (`matchesRef`). First self-hosting positive supercompiler in the record without a manual
  translation gap.
- **`checkGraph_sound` (`Turchin/Check.lean`, by GPT-6.2 Astra)**: relational validator proving
  the two-way `Evaluates` biconditional across recursive folds and generalisations for every
  closing substitution, with kernel-checked (`decide +kernel`) proofs on all six published
  examples in `Turchin/Examples.lean`.
- **`not_preserves` (`Turchin/Audit.lean`, by GPT-6.2 Astra)**: four-node refutation of
  `Positive.lean`'s original `Preserves` statement (`if x = f() then T else E` with `f() = A`).

## Key critiques addressed in Wave 2

1. **Stopped one layer before the central self-application result**: after `SelfApp.Xray` found
   `tmSize` and `fvRev` scanning unknown-size static data on `Scp(scCore, interp)`, Wave 1
   built `compilerCore` (`Turchin/Compiler.lean`) and used its 84× speedup to declare
   `Scp(Scp, interp)` "the wrong north star" (`HORSESHIT.md` §7). In fact `compilerCore` is the
   *target yardstick* Q10 asked for; the real experiment is applying binding-time improvements
   to `scCore` until `Scp(sc', interp)` terminates and diffing the generated compiler rule-by-rule
   against `compilerCore`.
2. **Unobserved Layer 3 claim**: Wave 1's prose claimed that after patching `tmSize` and `fvRev`
   (`scNoScan`), `scCore` blew the whistle on `hist` and `fresh`. In fact the 3,500-node tracer
   run returned `[]` (budget exhausted before the next whistle), and `HORSESHIT.md` mixed step
   counts across `encAddX` (323) and `encExpr` (513 / 638 / 1159). Fixed in `SelfApp.lean` and
   `HORSESHIT.md`, with Layer 3 targeted directly in Wave 2.
3. **Concrete binding-time rewrites for Layer 3**:
   - replace the growing binary `fresh` counter with static path/structure-derived names;
   - key `hist` statically by head function symbol ("the trick") over `p`'s static function list;
   - replace `c = 6` uniform AST quoting in `scCore` with the `c = 1` degree-indexed metacode
     already proved in `Metacode.lean` so `fv` on elevated data is statically empty for every
     interpreter rather than hard-coding `Lit`/`X`/`Add`.
4. **Representation vs. binding time (`HwExprCAM`)**: caching `size` in a hash-consed handle makes
   reading `src`'s size $O(1)$ at run time, *not* static at specialisation time — `drive` would
   still branch on an unknown depth integer. Fixing step 323 requires a static evaluation-context
   depth bound computed once from `p`'s rule bodies.
5. **Toy `interp` (`Lit`/`X`/`Add`) and `interpLoop` (`Down`/`Spin`)**: neither has recursive
   user functions or parameterized source loops, so "the ideal compiler keeps no whistle" does
   not generalise. Testing Turchin's claim in full requires a **self-interpreter for the core
   language** (`eval(prog, term)` over recursive `f`- and `g`-functions).
6. **Core language fixity**: `Positive.lean`'s `let`-free, first-argument-only language costs a
   2.7× continuation tax and blocks $c = 1$ metacode inside `scCore`. Designing a small
   metacomputation core with explicit sharing, generic spine decomposition, and native
   level-indexed variables (`Route C` / `Q14`) directly addresses both.
7. **Baseline status of `Scp(scCore, fab(Cons(a, xs)))`**: because `fab` and `QVar("xs")` are
   ground to the outer supercompiler and only atom `a` is unknown, all 543 rules vanishing is
   compile-time evaluation plus one atom split (whose triple `if a = A` witnesses Q4).
8. **Statement precision**:
   - `compileInterp_sourceFree` proves syntax elimination (`noInterpSyntax`), not semantic
     equivalence with `interp` (targeted in Wave 2);
   - `WellFormed scCore` promoted from `#eval` to `theorem scCore_wellFormed`;
   - `Examples.published_preserves` validates six concrete runs, leaving universal `Preserves`
     for `supercompileFixed` (via `checkGraph` completeness or a second counterexample) open.
9. **Dropped threads restored**: `PostPass.lean` (Q3) and `Negative.lean` (Q4) integrated; Kimi's
   11 primary-source fixes and the 1998 SCP4 42-function inventory integrated into `STATE.md`.
10. **Sister-repository grounding**: unverified `dregg` `collapse.rs` turn-fusion claim removed
    (`collapse.rs` re-runs recorded turns individually under `Full` to match per-turn post-root
    hashes; it does not fuse turns).
11. **Build & provenance discipline**: build commands now run under `set -euo pipefail` with zero
    `| tail` truncation (which caught a split-case tactic bug in `Compiler.lean`), and all
    contributing models (`GPT-6.2 Astra`, `Grok`, `Devin`, `Kimi`, `Claude`, `Gemini 4 Carbon`)
    are credited in `README.md`, `STATE.md`, and commit messages.
