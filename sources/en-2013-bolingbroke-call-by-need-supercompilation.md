# Bolingbroke 2013: Call-by-need supercompilation (PhD thesis); Bolingbroke and Peyton Jones 2010: Supercompilation by evaluation

STATUS: obtained, both.

**Citations.**
- (T) Maximilian C. Bolingbroke. *Call-by-need supercompilation.* University of Cambridge Computer Laboratory Technical Report UCAM-CL-TR-835, ISSN 1476-2986, based on a PhD dissertation submitted April 2013. Fetched from https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-835.pdf . On disk: `paperbin/bolingbroke2013-call-by-need-supercompilation.pdf` / `.txt` (14387 lines).
- (H) Maximilian Bolingbroke, Simon Peyton Jones. "Supercompilation by evaluation." *Haskell Symposium 2010*, ACM, pp. 135-146 (pages from memory, unverified). Fetched from https://www.microsoft.com/en-us/research/wp-content/uploads/2016/07/supercomp-by-eval.pdf . On disk: `paperbin/bolingbroke-peytonjones2010-supercompilation-by-evaluation.pdf` / `.txt`.

## What it says that matters

- **Object language**: GHC Core-like higher-order lazy language with full recursive `let`; the thesis implementation is a GHC plugin pass run with `-O2`.
- **Configuration**: a *state of the Sestoft abstract machine*, a triple `<Heap | Term | Stack>` (heap bindings, focus term, evaluation stack), every component tagged with an integer identifying the source-program subexpression it came from. Call-by-need sharing is represented directly by heap bindings, which is what lets work duplication be avoided by construction.
- **Process graph**: not materialised. `sc hist S` is a recursive function in a monad (`ScpM`) carrying (i) the *history* for the whistle and (ii) a *memo table* of `(state, h-function name)` promises. Tieback = the current state matches (up to renaming, via `match`) a memoised state: emit a call to its `h`-function. Residual program = the set of `h`-function definitions.
- **Four modules with stated contracts**: `terminate` (whistle), `match`/memoiser, `reduce` (evaluator on open states, itself bounded by a whistle), `split` (when reduction is stuck or stopped, cut the state into a residual shell and sub-states to recurse on).
- **Whistle**: Mitchell's *tag-bag* ordering, not homeomorphic embedding. A state is abstracted to the multiset of its tags; the whistle blows on `s1`, `s2` when they have the same *set* of tags and the bag size has not decreased. Theorem 3.2.1: with finitely many tags this is a well-quasi-order. Cost is linear in state size per comparison, versus the embedding's worst case; the weakness is that it ignores binding structure and blows early on some loops (the thesis's `SumSquare` example: the whistle blows on the second iteration of a `foldl'` loop it could have evaluated).
- **Generalisation**: when the whistle blows, `split`; later chapters add *MSG-based generalisation* on states, "growing-tags" generalisation, type generalisation, and **rollback** (on whistle, return to the earlier embedded state and generalise there, discarding work in between: the functional rendering of upward generalisation).
- **Termination argument** (T Section 3.7): by contradiction from the wqo, assuming the property "split-recursion shrinks" for non-recursive `let` (Theorem 3.7.1), extended to recursive `let` (Theorems 3.7.2, 3.7.3: "sc always recurses a finite number of times").
- **Correctness argument** (T Section 3.8): improvement theory in the call-by-need form of Moran and Sands. Theorem 3.8.3 (correctness of `sc`) and Corollary 3.8.4: "If e terminates in some context, then supercompile e terminates in that same context." The definition of correctness adopted explicitly allows turning a non-terminating program into a terminating one.
- **Status of the proofs**: by hand, modular in the four contracts. T says outright that it is not a completely formal proof; that `split` (Chapter 4) and `msg` (Chapter 5) are only *argued informally* to meet their contracts and are the acute gap; conjectures are marked. Nothing is mechanised (T Section 9.1 lists formal verification as future work). The thesis also records an actual wrong-code result from the implementation: in the run with sc-rollback disabled, "due to an issue with name handling", `queens` "terminated, but incorrect results are generated at runtime by the output program".
- **Benchmarks** (T Chapter 7, Figure 7.1; 2x 2.8 GHz Xeon quad-core, 8 GB; baseline is GHC `-O2` including shortcut fusion). Columns are change in compile time / run time / allocation / object-file size.
  - Geometric mean: compile time **+1865.5%**, run time -42.2%, allocation -33.7%, object size **+37.1%**.
  - Compile-time extremes: `x2n1` +132002.0%, `bernouilli` +49961.7%, `integrate` +48022.9%, `paraffins` +42320.0% (with run time +7.7%, i.e. slower), `queens` +35627.5%.
  - Size extremes: `exp3_8` +188.9%, `AckermannPeano-2` +180.7%, `bernouilli` +167.9%.
  - Allocation regressions: `tak` +8226.9%, `SumSquare` +109.0%, `queens` +40.9%.
  - Non-termination in practice: `tak` did not finish with positive information propagation on (reported with it off); `wheel-sieve` did not finish in either mode and is reported under a work bound of at most 10 beta-reductions per AST node of input. Only part of Nofib was attempted because the rest "generally suffer from extremely long supercompilation times".
  - Where the time goes (T Section 7.8): 75% matching and MSG (matching is implemented via MSG), 18% name management (free-variable sets, binder lookup), 4% `split`, 3% heap speculation.
  - (H) 2010 number, as relayed by the Mazeppa README: 42% of time on names and renaming for one example (see `en-2024-mazeppa.md`; I did not locate the sentence in the (H) text on disk, so treat it as second-hand).
- **Why GHC never adopted it**: I found no sentence in (T) of the form "GHC did not merge this because ...". What the thesis documents is the set of reasons anyone would give: average 20x compile time with three-orders-of-magnitude outliers, inherent code explosion with only ad hoc bounding, results that are hard to predict even for experts, non-termination within hours on tiny programs, and one observed miscompilation (a name-handling bug) under a flag combination. The statement that it was never merged into GHC is (from memory, unverified).
- **Self-application**: not mentioned in either document.

## Verbatim quotes (all from (T); line numbers of the .txt)

Section 3 (lines 2182-2184; grep `not to provide a completely formal proof`):
> "The focus of this thesis is not to provide a completely formal proof that the supercompiler we define is terminating or correct. However, we will lay out the properties we expect to hold, will formally prove substantial theorems, and clearly mark conjectures where they are necessary (principally in Chapter 4 and Chapter 5)."

Section 3.8 (lines 2431-2439; grep `willing to accept`):
> "This theorem is sufficient to prove that supercompilation is correct, as long as you are willing to accept that a supercompiler may sometimes turn a non-terminating program into a terminating one."

Corollary 3.8.4 (line 2852; grep `Corollary 3.8.4`):
> "Corollary 3.8.4 (Correctness of supercompile). If e terminates in some context, then supercompile e terminates in that same context."

Chapter 7 (lines 8785-8787; grep `failed to terminate after several hours`):
> "In our experiments, supercompilation of some benchmarks (including some very small ones) failed to terminate after several hours, and we resorted to hand-tuning supercompiler flags to incorporate their results."

Chapter 7 (lines 8797-8803; grep `code explosion problems inherent to supercompilation`):
> "We believe that this non-termination arises not because an error in our implementation or proofs means that the supercompiler is diverging, but rather because these programs suffer from the code explosion problems inherent to supercompilation."

Section 7.1 (lines 8864-8867; grep `average factor of 20 times`):
> "Code size increases are moderate in most cases, but the compilation time penalty is severe: enabling supercompilation increases compilation time by an average factor of 20 times, with the penalty being much more pronounced on the Nofib benchmarks."

Section 7.8 (lines 9501, 9507; grep `extremely slow compared to the existing optimisation techniques`, `is spent matching and MSGing terms`):
> "The supercompiler is extremely slow compared to the existing optimisation techniques implemented by GHC."
> "75% of supercompilation time is spent matching and MSGing terms (since matching is implemented in terms of MSG, these timings are conflated)."

Section 9.1 (lines 9797-9800; grep `we have only been able to`):
> "However, in some cases we have only been able to make informal arguments as to why our implementations of the modules obey the stated properties: this problem is particularly acute in case of the split function (Chapter 4), but also applies to the msg function (Chapter 5)."

Section 9.3 (lines 9857-9858, 9869; grep `exponentially increase the size of the supercompiled version`, `distinctly ad-hoc`):
> "as we increase n we linearly increase the size of the rootn term and exponentially increase the size of the supercompiled version of rootn."
> "Our implementation incorporates some mechanisms to avoid the worst excesses of code explosion (Section E.4), but they are distinctly ad-hoc."

Section 9.4 (lines 9890-9894; grep `non-intuitive nature of the well-quasi-order based termination condition`):
> "It is very difficult even for those with considerable experience with supercompilation implementations to predict what the result of supercompiling a program will be. This problem fundamentally arises not only from the large state space that supercompilation explores, but also the non-intuitive nature of the well-quasi-order based termination condition that is applied to bound that search."

Section 7 feature study (line 9210; grep `incorrect results are generated at runtime by the output program`):
> "queens terminated, but incorrect results are generated at runtime by the output program."

## Notes for the design

- The numbers are the best published evidence for what a supercompiler costs when pointed at ordinary programs it was not tuned for: 20x compile time on average, 100x-1000x on real benchmarks, with the matcher (renaming-equivalence and msg of configurations) taking three quarters of it. A supercompiler applied to a supercompiler is the extreme case of "ordinary program not designed for it": its hot loops are exactly match/msg/embedding over growing structures.
- The modular contract structure (`terminate`, `match`, `reduce`, `split`) with the main theorem proved *assuming* the contracts is a workable decomposition for Lean; the thesis tells you which two contracts are the hard ones to discharge (`split`, `msg`).
- Section 9.4 suggests revisiting *offline* termination tests (binding-time-analysis style) for predictability. That is the same direction the JGS argument points for self-application.
