# Mazeppa (2024): a call-by-value supercompiler in OCaml

STATUS: obtained (project README and one example file; no paper exists that I could find).

**Citation.** Mazeppa project, "Mazeppa: A modern supercompiler for call-by-value functional languages", software repository, 2024 onward (author: hirrolot; year from memory of the repository history, unverified).
Fetched: https://raw.githubusercontent.com/mazeppa-dev/mazeppa/master/README.md (1100+ lines) and https://raw.githubusercontent.com/mazeppa-dev/mazeppa/master/examples/self-interpreter/main.mz (177 lines). Copies are in the lane's scratch directory only (not in paperbin, since they are not papers); quotes below can be checked against the URLs. README line numbers refer to the copy fetched on 2026-11-27.

## What it says that matters

- **Object language**: first-order, untyped, call-by-value functions with **lazy constructors** (constructor arguments are not evaluated), primitive integers and strings, pattern matching. Implementation in OCaml; residual programs can be translated to C11.
- **Why lazy constructors**: deforestation in a strict language needs extra analyses (Jonsson-Nordlander's strictness); with lazy constructors "deforestation just works" and, unlike Turchin's normal-order transformation of a strict language, the residual program has the same termination behaviour.
- **Why first-order**: avoids binder management; they cite Bolingbroke and Peyton Jones as reporting 42% of time on names and renaming for one example.
- **Whistle**: homeomorphic embedding, with three refinements.
  - *Smart histories*: nodes are classified global (analyse a neutral value: a branching point), local (reduce in one step), trivial (decompose a term). Global nodes are compared only with global ancestors; local nodes only with local ancestors back to the latest global node; trivial nodes with nothing. (This is the classification from Sørensen-Glück's later work; the README cites the metric-space paper's sections 4.6-4.7.)
  - *Redex signatures*: the whistle is tested only between terms with the same redex function symbol and the same list of argument "value categories" (`VConst`, `VNeutral`, `VCCall(c)`). Soundness argument given: any infinite sequence has an infinite subsequence with one signature.
  - *Extended embedding on primitives*: integers `x` embedded in `y` iff `x <= y`; strings by character set and length.
- **Cost of the whistle, and the engineering answer**: the README says homeomorphic embedding "can be inexcusably expensive to compute" because diving and coupling both apply (non-linear control flow), and that it is re-run against all qualifying ancestors for every new node, at one point "consuming most" of the supercompilation time. Mitigation: hash-consing of terms; a global ephemeron cache from term address to size (if sizes are equal only coupling is possible; if the first is larger, no embedding); and a per-comparison hash table from address pairs to results, giving `O(size(t1) * size(t2))` worst case.
- **Generalisation**: msg-based, upward and downward (from the README's technical decisions list; not extracted in detail).
- **Correctness/termination**: no proofs, mechanised or otherwise. Termination is asserted from the wqo. The FAQ says it is not production-ready.
- **Usage limits stated**: "Supercompiling a whole user program is not a good idea"; CPU-intensive computations at supercompile time are "extremely slow" because of termination checking; users are given an `@extract` annotation to *manually* stop supercompilation of a call (a hand-placed generalisation, the same device as Glück's `GEN`). Long-term goal: profitable supercompilation of any source file "under 10'000 LoC".
- **"Metasystem transition" and "self-interpreter" in the README**: both are *first Futamura projection* demonstrations. The metasystem-transition section supercompiles a lambda-calculus normaliser applied to a fixed term and shows the interpreter disappears. `examples/self-interpreter/main.mz` is an interpreter for (a subset of) Mazeppa's own language written in Mazeppa, applied to an encoded `sum` program; Mazeppa (the OCaml program) supercompiles interpreter+program. The supercompiler itself is written in OCaml, not in the Mazeppa language, so it cannot be given to itself as an object program. Nothing in the README claims or attempts the second or third projection.

## Verbatim quotes (README)

Technical decisions, lazy constructors (README line 797; search for `Turchin made it work by normal-order transformation`):
> "Turchin made it work by normal-order transformation of a call-by-value language, but the result is that residual code may terminate more often. In Mazeppa, we have call-by-value functions and call-by-name (call-by-need) constructors, which 1) makes deforestation possible and 2) preserves the original semantics of code."

Technical decisions, embedding (line 814; search for `inexcusably expensive`):
> "Unfortunately, mainly due to the non-linear control flow when coupling and diving apply at the same time, it can be inexcusably expensive to compute. What is even worse, is that it is re-executed for all qualifying parent nodes whenever a new term is added to the history, which progressively slows down supercompilation as the history grows"

Technical decisions, redex signatures (line 810; search for `any infinite sequence must contain at least one infinite subsequence`):
> "The whistle is still tested on all potentially infinite sequences of terms, because any infinite sequence must contain at least one infinite subsequence of terms with the same redex signature."

Usage considerations (lines 780-781; search for `Supercompiling a whole user program is not a good idea`):
> "Refrain from CPU-intensive computations: termination checking makes them extremely slow."
> "Supercompiling a whole user program is not a good idea."

Metasystem transition section (line 386; search for `two-level _metasystem stairway_`):
> "on level 0, we have Mazeppa transforming the object program, while on level 1, we have the object program normalizing lambda calculus terms. In principle, there can be an arbitrary number of interpretation levels, and Mazeppa can be used to collapse them all."

FAQ (line 1025; search for `Not yet, we need to battle-test Mazeppa`):
> "Not yet, we need to battle-test Mazeppa on some actual programming language."

## Notes for the design

- Mazeppa is the most recent engineering account of what makes the whistle expensive and how to make it cheap (hash-consing plus size and pair caches). Hash-consed terms with address-keyed caches are natural in Rust and awkward to reason about in Lean; a Lean specification with a naive embedding and a Rust implementation with caches would need an equivalence argument for the caches.
- The redex-signature and node-classification refinements both *restrict which ancestors are compared*. For self-application they matter because they make part of the whistle's decision depend on the syntactic kind of the node (static, a function of the inner program point) before any comparison of term contents happens.
- A first-order strict language with lazy constructors is a plausible object language for a self-applicable supercompiler written in its own language: it removes binders (no alpha-equivalence in match/msg) and keeps the semantics-preservation theorem unconditional.
