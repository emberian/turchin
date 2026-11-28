# Krustev 2016: A supercompiler assisting its own formal verification

STATUS: obtained.

**Citation.** Dimitur Nikolaev Krustev. "A Supercompiler Assisting Its Own Formal Verification." In A. V. Klimov, S. A. Romanenko (eds.), *Proceedings of the Fifth International Valentin Turchin Workshop on Metacomputation (META 2016)*, Pereslavl-Zalessky, University of Pereslavl, 2016, pp. 105-124 (first page from running heads; end page approximate, unverified).
Fetched from http://meta2016.pereslavl.ru/papers/2016_Krustev__A_Supercompiler_Assisting_Its_Own_Formal_Verification.pdf
On disk: `paperbin/krustev2016-supercompiler-assisting-its-own-formal-verification.pdf` / `.txt` (1155 lines; the `fi` ligature is dropped in the text, restored in quotes).

## What it says that matters

The only source found in this lane where a supercompiler is actually *run on its own source text* after 1996, and it is explicit that this is not Futamura-style self-application.

- **Setting**: J-Bob, the small ACL2-like proof assistant from "The Little Prover" (first-order total Lisp subset; every new function needs a termination proof; proofs are explicit lists of rewrite steps, each naming a path into the term and an axiom/theorem instance).
- **Object language = implementation language**: the J-Bob Lisp dialect. The supercompiler is written in it, so it "can process programs in the same language it is written in".
- **What the supercompiler does**: given an expression, it performs driving-like simplification (normalisation of nested `if`s, positive information propagation through `if` conditions, unfolding of calls) and returns a **certificate**: the list of J-Bob rewrite steps that transforms the input expression into the output. J-Bob replays the steps. The output expression is reconstructed from the certificate (two-phase certifying design, after Klyuchnikov et al.'s certifying supercompilation for Martin-Löf type theory).
- **No folding.** Three reasons are given: a J-Bob proof wants to reach the constant `'t`, and introducing new function definitions by folding gives that up; J-Bob cannot introduce new definitions inside a proof; and omitting folding simplifies the supercompiler's own correctness proof. Without folding there is no process graph, no whistle-driven generalisation in the usual sense, and no residual recursive program.
- **Self-use**: the correctness proof of the supercompiler (stated in J-Bob: the steps it returns are valid and lead to an equivalent expression) is built interactively; the supercompiler is invoked on goals that mention *its own function definitions* to generate parts of those proofs automatically. Not a fully automatic self-verification.
- **What is mechanically proved**:
  - A **Coq prototype** (`Coq/JBobScp.v`) of the same design: implementations of the basic transformations and unfolding plus a re-implementation of J-Bob's rewriter; its correctness proofs are "almost complete" (grep `supercompiler components are almost complete`). So even the Coq proof is not finished in the paper.
  - The **J-Bob proof is incomplete**: lemmas are listed by category with status in Table 3; proof rechecking time grew to the edge of usability and the author "decided to postpone the work towards completing the proof". Finished sub-lemmas are "shunted" by replacing their proof with a single step using a fake axiom to keep rechecking fast.
- **Unsafe step noted**: one of the transformations is semantics-preserving only for total programs ("it can make a program less terminating", line 462), acceptable in J-Bob where all functions are total.
- **Benchmarks**: lemma counts and proof-checking times in Table 3 (not extracted). No residual-size data.

### On Futamura-style self-application

Section 5 (related work) states the general position: optimising self-application was shown for offline PE, then online PE (citing Glück's Flowchart work), and for supercompilation "there is a single description of successful experiments" (the Refal supercompiler paper of Nemytykh, Pinchuk, Turchin 1996; sibling note `ru-1996-nemytykh-pinchuk-turchin-self-applicable-supercompiler.md`). His own supercompiler "cannot hope to achieve Futamura-projection-like self-application, mostly because it currently lacks folding."

That is a stated reason of the form "no fold, therefore no Futamura projections": without fold the supercompiler cannot produce a residual program containing a loop, and a compiler obtained by `scp(scp, int)` necessarily contains loops (it must traverse source programs of unbounded size).

## Verbatim quotes

Abstract (grep `even a simple supercompiler`; ligature-free fragment `working in cooperation with a traditional proof assistant`):
> "We show that even a simple supercompiler - treating a small first-order subset of Lisp, and working in cooperation with a traditional proof assistant (J-Bob) - can provide a lot of help for checking its own correctness."

Section 1 (lines 43-48; grep `do not speak of fully automatic self-veri`):
> "We take this idea a step further by showing that a supercompiler - which is both self-applicable and certifying - can be used successfully as a proof automation tool during the creation of its own correctness proof. Note that we do not speak of fully automatic self-verification: the supercompiler automatically generates only parts of its correctness proof."

Section 3 (lines 505-513; grep `It is not obvious how to integrate arbitrary folding inside a J-Bob proof`, `The lack of folding simpli`):
> "It is not obvious how to integrate arbitrary folding inside a J-Bob proof."
> "The lack of folding simplifies a lot the correctness proof of the supercompiler."

Section 4 (lines 908-910; grep `postpone the work towards completing the proof`):
> "Given the current performance of the system, we decided to postpone the work towards completing the proof until we can achieve more improvements in its reactivity."

Section 5 (lines 1000-1012; grep `Self-application has long been a desirable`, `single description of successful experiments of self-application`, `It cannot hope to achieve Futamura-projection-like self-application, mostly`):
> "Self-application has long been a desirable - but also somewhat elusive - goal in the context of supercompilation and partial evaluation in general."
> "It appears harder to achieve in the context of supercompilation - there is a single description of successful experiments of self-application with a version of the Refal supercompiler [20]. The supercompiler we describe is self-applicable - in a sense that it can process programs in the same language it is written in. It cannot hope to achieve Futamura-projection-like self-application, mostly because it currently lacks folding."

Section 5 (grep `no attempt is made to use a supercompiler as a proof`):
> "In all these cases a general proof assistant is used (Coq, Agda), and no attempt is made to use a supercompiler as a proof automation tool for its own verification."

## Notes for the design

- Certifying design: "return the rewrite steps, let a small trusted checker replay them" is the translation-validation alternative to proving the supercompiler correct. It fits a Lean setting directly (the supercompiler returns a proof term or a tactic script for `e = e'`), and it needs no termination or whistle reasoning in the trusted base. Its limit is the one hit here: fold needs an induction principle (a new recursive definition and an equivalence proof by induction or bisimulation), which a step-list certificate does not express.
- The observation that proof-replay time, not supercompilation time, became the bottleneck is worth planning for.
