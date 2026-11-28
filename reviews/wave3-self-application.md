# Wave 3: self-application without the clause-template step (Claude Fable 5.2)

Files: `Turchin/Separate.lean` (the inner supercompiler `scSepCore`), `Turchin/Trace.lean` (the
outer supercompiler with counters and two optional rules), `Run/SepSelf.lean`,
`Run/OnlineSelf.lean`, `Run/OnionCheck.lean` (native programs; `make .build/bin/<Name>`).
Raw output: `reviews/wave3-logs/`.

## What wave 2 left

`Scp(scBtCore, interp)` terminated only because `templateRules` supercompiled every clause of
the interpreter once, with its recursive calls replaced by holes, and then instantiated those
templates along the source expression. That is a compiler generator's step, done before any
source is seen. Without it wave 2 reported "0 whistles in 7,135 visits" at inner fuel 16.

## What was measured here (all runs native, on the build box)

Outer supercompiler `Trace.sc`: the decisions of `Positive.supercompileFixed`, plus two rules
that can be switched on. Inner supercompilers: `scOnline` (wave 2's `scBtCore` without
`templateRules`) and `scSepCore` (below). The goal is `int(src, x)` with `src` unknown.

| outer | inner | result |
|---|---|---|
| plain | `scOnline`, inner fuel 16 | no result in 20,000 visits (191 s); 3 rollbacks, each inside `matchApp(viewExpr(a), …)`: the inner fold test comparing two unknown pieces of source |
| plain | `scOnline`, no inner fuel | no result in 3,000,000 visits (300 s limit); first rollback at visit 1,956 generalises the root to a term of size 5 |
| stack cut | `scOnline`, no inner fuel | no result within 120 s |
| plain | `scSepCore` | no result in 200,000 visits; 3,806 splits, 4,701 rollbacks |
| **stack cut** | **`scSepCore`** | **terminates: 4,093 visits, 3 rollbacks, 5 cuts, 0 splits, 1.6 s. 312 rules** |
| stack cut + fold to finished nodes | `scSepCore` | terminates: 3,964 visits, **88 rules** |

Wave 2's "0 whistles in 7,135 visits" did not reproduce: at inner fuel 16 the outer whistle
blows at visits 6,437, 12,742 and 19,788.

For both terminating rows, on all ten `interpSamples` the generated compiler returns exactly the
term that the inner supercompiler returns (equality of the quoted residual programs), in 7 to
395 unfoldings against 277 to 8,069. The residual programs agree with `interp` on inputs 0..6
and contain no `int`, `Lit`, `X` or `Add`.

## The two changes, and why each is needed

**Inner: calls controlled by elevated data are configurations of their own.** A call
`g(QStatic(d), …)` is supercompiled with a fresh history and a fresh name supply, and its
residual code is relocated afterwards (function identifiers are binary paths; relocation grafts
them onto the user's seed). Any other configuration first has such calls replaced by variables.
The decision is taken while driving, from the level mark on the data, for each configuration;
no clause is processed ahead of time and no rule mentions the interpreter. Effect under
self-application: every separate configuration starts in the same state up to the name of the
source piece, so the outer supercompiler can fold it by renaming; the name supply and the
history never depend on how deep in the source the inner supercompiler is.

**Outer: cut the stack at an embedded ancestor (Turchin 1988).** The inner supercompiler is
written in direct style, so the outer configuration is the whole inner call stack. When an
ancestor is embedded in a subterm on the evaluation path, the outer supercompiler supercompiles
that subterm separately and the context with a variable in the hole. The context keeps its own
arguments. `Positive.sc` instead replaces every argument of the outer call by a variable, which
turns the inner program text `p` into an unknown and leaves a general supercompiler in the
residual program. Turchin 1988 §5: "We shall refer to such decompositions as stacks"; the naive
rule "does not draw a line between the part of stack that is recurrent, and the part that … is
a passive context". Nemytykh, Pinchuk and Turchin 1996 §2 reached the same place from the other
side by making the stack "just one of the parameters".

Neither change alone gives a result (rows 3 and 4).

## The generated compiler, rule by rule (88-rule version, `reviews/wave3-logs/sep-cutmemo.log`)

| generated | hand-written `compilerCore` (51 rules) | wave 2 template compiler (7 rules) |
|---|---|---|
| `_g2387(Lit(n)) = ROk(_f2849(n), St0)`; `_g2851(Z)`, `_g2851(S(m))`, `_f2849`: quote the numeral | the same three rules | the same three rules |
| `_g2387(X) = ROk(QVar(x), St0)` | `x` | `QVar(x)` |
| `_g2387(Add(a, b))`: compile `b`, compile `a`, return a call of a new two-clause `add` with the two results as arguments; the two clauses are constants in the compiler text; 4 rules to sequence the two results | walks the left operand: peels a literal prefix (`Add(Lit(2), X) ↦ S(S(x))`, no rules), otherwise one two-clause function with the right operand compiled into its `Z` clause | one shared two-clause `add` for the whole program |
| 3 copies of the relocation loop (17 rules each); the remaining rules append, reverse and relocate definition lists and pass `RFuel`/`RRollback` through | a counter threaded through | nothing: one shared function needs no fresh names |
| no `embed`, `msg`, history, driving, or interpreter text | none | none |

Target code: for `Add(Lit(2), X)` the generated compiler emits `_g(S(S(Z)), x)` with two rules
where `compilerCore` and the plain supercompiler emit `S(S(x))`. For `x + (x + 1)` it emits
4 rules, as `compilerCore` does, but the right operand is passed as an argument instead of
being compiled into the `Z` clause. Cost of compiling `x + (x + 1)`: 241 unfoldings; `compilerCore`
173; wave 2's template compiler 14; the inner supercompiler run directly 5,443.

## What is given up, and the limits

1. **No driving through the result of a separate configuration.** The inner supercompiler never
   inspects the residual code it gets back, so `add(int(Lit(2)), …)` is not peeled. This is the
   same loss as with `templateRules`. Recovering it means letting the consumer look at residual
   code; under self-application that code is unknown to the outer supercompiler, which then
   explores every shape a term can have, including calls of `int` that can never occur there.
   Turchin and Nemytykh 1995 §4.7 name this: "it is assumed in program transformation that a
   variable can take values which in reality it cannot take". The missing piece is a type for
   residual code that the outer supercompiler respects.
2. **The fresh history is sound for termination only when elevated data shrink along every
   chain of separate configurations.** That holds for `interp`. It fails for any source language
   with recursion, where the inner supercompiler needs its whistle on the source program's own
   configurations; `scSepCore` then loops. This is what stands between this result and
   `Scp(sc, selfInterp)`.
3. **The outer supercompiler is not the inner one.** The outer is Lean code with the stack cut;
   `scSepCore` does not have it. `Scp(sc, sc)` needs one program with both rules.
4. **The stack cut and the non-ancestor fold are unproved.** `Check.checkGraph` has not been run
   on these residual programs; correctness here is the equality test on ten samples.

## Is an offline step necessary?

For an interpreter whose recursion is structural on the source: no. The run above has none; what
it has is a division of the inner supercompiler's input into levels, given in the goal
(`QStatic`), which is the elevation that Turchin's own schemes require the user to write.
What is necessary is weaker and different from what wave 2 concluded: the inner supercompiler
must not let the results of supercompiling pieces of source flow into decisions (names, history,
whistle), and the outer one must generalise by cutting the stack and not by forgetting the
arguments of the context. For the three-clause interpreter this still costs the peeling in
limit 1.

For a source language with recursion the question changes. The second projection applied to a
self-interpreter must return a program that does to any source program what the supercompiler
does, so it must contain a whistle working on source configurations at compile time. The ideal
residual program there is the supercompiler itself with the interpretive layer removed, and its
size, not zero, is the yardstick.
