# What still smells like horseshit

Candid notes on where `Positive.lean`'s shortcuts, the Route A–D sketches, and our own Wave 1 &
Wave 2 constructions cut corners, trade specialization power for termination, or leave open seams.
Every claim below points to a file and a measurement or theorem in this repository.

## 1. `Positive.lean`'s `Preserves` is false, and `Check.checkGraph` is sound but incomplete

- `Turchin/Audit.lean` (`not_preserves`, by GPT-6.2 Astra) refutes `Positive.lean`'s literal
  `Preserves` on `p = [f() = A]`, `t = if x = f() then T else E` (`supercompile` drops the true
  branch and leaves `f()` undefined in `[]`).
- `Turchin/Completeness.lean` (`not_checkGraph_complete`, by GPT-6.2 Astra) proves that even on
  `supercompileFixed`, `Check.checkGraph` is **incomplete**: on `guardProg` (`f() = A`, `g(T) = Y`,
  `g(E) = N`) and `g(if x = f() then T else E)`, `supercompileFixed` hoists the dynamic `ifEq` out
  of `g` to emit `if x = A then Y else N`, which `checkGraph` rejects at **every** fuel and hint set
  because `g` vanishes at the unpaid root before any static contraction occurs.
- `Completeness.hoist_head` and `guard_preserves` prove that strict-context `ifEq` hoisting is
  exact (same contraction count), so adding `hoist_head` into `Check.lean` is the exact missing step
  between translation validation and universal `PreservesFixed` / `scTotal` soundness.
- Because `Positive.lean` has no `let`, `sc`'s rollback handler (`r.subst θ'`) substitutes residual
  terms into call-by-name positions: semantically sound (`Check.lean`), **not** work-preserving.

## 2. Both fuel-bounded drivers (`Positive.sc` and `TransientWhistle.sc`) fail Q2 on concrete inputs

- Tree-depth `fuel` in `Positive.lean` passes `n` unchanged into every branch, permitting exponential
  node visits.
- Worse, `Termination.Original.positive_every_fuel_fails` proves `Positive.supercompile` fails at
  **every** finite fuel on `f(x) = f(S(x))` at `f(Z)`.
- And `Turchin/TransientAudit.lean` (`every_fuel_fails`, by GPT-6.2 Astra) proves Wave 1's
  `TransientWhistle.supercompile` **also fails at every finite fuel** on `f(a, b) = f(a, S(b))` at
  `f(z, z)`: splitting `f(z, S(z))` produces `f(_k.s0, _k.s1)` with distinct fresh variables, which
  embeds `f(z, z)` (`embed` equates all variables) while failing `matchTm` against `f(z, z)`!
- Also, `Termination.msg_collision` proves `Positive.msg a b n` can return `a` unchanged after a
  failed `matchTm` when the input violates `Hygienic` with variable `_n`.
- `Turchin/Wqo.lean` and `Turchin/Termination.lean` (`scTotal`, `scTotal_eventually`) close all
  three leaks in Lean, **and** `not_embed_wqo_on_sig` proves `Positive.embedAll` is only a WQO on
  *ranked* `(head, arity)` signatures (`C(x,…,x)` is an infinite antichain if arity is unbounded).

## 3. What `Onion.lean`'s 7-rule generated compiler actually trades off against `compilerCore`

`Turchin/Onion.lean` (by GPT-6.2 Astra) runs `Scp(scBtCore ++ bridge exprSignature, interpGoal)` to
termination, collapsing 644 inner supercompiler rules + 5 `interp` rules into a **7-rule compiler**
(`14` unfoldings on `x + (x + 1)` vs. `compilerCore`'s `173` and `scCore`'s `14,528`). Three candid
facts about how it got there (`reviews/wave2-onion-diff.md`):

1. **Layer 3 was two more syntax scans (`substTm` and `matchApp`), not `hist`/`fresh`**:
   Extending the linear X-ray to `500,000` nodes showed `scNoScan` rolling back at step `13,871`
   inside `substTm(encAddX(...), [(x, Z)])` and at steps `7,412` / `10,426` inside `fvRev(encNat)` /
   `matchApp(encNat)` — cured cleanly for all signatures by `Onion.lean`'s `QStatic` level seal.
2. **Pure online `btOnline` (the 4 binding-time improvements alone) still exhausts finite inner fuel**:
   With `QStatic`, context-free 1-frame `driveTm`, binary-tree `B1`/`B2` fresh seeds, and head-keyed
   `btSlots` history — *without* `templateRules` — outer supercompilation hits `0` whistles in
   `7,135` visits at inner fuel `16` because `int(QStatic(src), x)` eagerly explores exponential
   `Add(Add(...))` branch trees (`add(add(..., tb2), tb1)`) until inner fuel runs out.
3. **`templateRules` makes `Scp(scBtCore, interp)` terminate in 7 rules by splitting recursive
   `QStatic` subcalls into holes — losing cross-node constant peeling**:
   Abstracting `int(a, x)` and `int(b, x)` to holes `SplV_0`, `SplV_1` inside `Add(a, b)` means the
   generated 7-rule compiler emits `_g55(S(S(Z)), x)` on `Add(Lit(2), X)` (2 runtime steps) instead
   of peeling `S(S(x))` (`0` runtime steps) as `scCore` and `compilerCore`'s `peelS` do, while
   emitting only `2` shared target rules instead of `compilerCore`'s `2k` rules on depth-`k` dynamic
   sums. Getting a generated compiler that *both* terminates via online `msg` generalisation *and*
   peels `Add(Lit(2), X) ↦ S(S(x))` without `templateRules` remains open.

## 4. `RouteC.lean` nails $c = 1$ syntax in 15 rules, but its `scC` is not yet a folding supercompiler

`Turchin/RouteC.lean` proves `size_quoteC : size (quoteC t) = size t` (exact factor `1`, constant
`0`) and `fv0_quoteC : fv0 (quoteC t) = []`, and self-hosts `scCCore` in **15 rules** (vs. `543` in
`Self.lean`) with `second = scC 200000 scCCore compilerGoal` passing `#guard projectionsWork`.
**However**, `RouteC.scC` (`lines 262–293`) currently returns `(p, r)` without emitting new
specialized residual function definitions, without `embed`, and without `msg`: when a recursive call
has a dynamic focus already in `hist` or a non-ready projection argument (`prim "right" (v "s")`),
it folds back to the unspecialized function in `p`. Thus `RouteC.scC` strips static interpreter
dispatch, **not** KMP backup on `matchAAB` or 2-pass allocation on `appApp`. Putting real
process-tree residual synthesis + `embed` + `msg` into `RouteC`'s 15-rule substrate is still ahead.

## 5. `SelfInterp.lean` proves Q10 needs a whistle — and exposes an interpreter boundary leak on `growLoop`

`Turchin/SelfInterp.lean` proves that supercompiling `selfInterp` on `fab`, `appApp`, `revNil`, and
`matchAAB` eliminates the interpreter completely (kernel-certified via `checkGraph_sound`), so any
Stage-1 compiler matching `Scp(selfInterp, (p, t))` over arbitrary recursive programs `p` **must**
retain a whistle (`embed` + `msg` or static shapes). Yet on `growLoop` (`f(x) = f(S(x))`), even
`Transient.supercompile` fails (`none`) through `selfInterp` unless direct tail self-calls are
short-circuited (`selfInterpTail`), because `selfInterp`'s internal `g`-clause dispatch steps reset
or obscure the source-level transient chain.
