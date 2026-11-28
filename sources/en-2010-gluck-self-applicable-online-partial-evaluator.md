# Glück 2010: Preliminary report on a self-applicable online partial evaluator for Flowchart

STATUS: obtained (inside the META 2010 proceedings volume).

**Citation.** Robert Glück. "Preliminary Report on a Self-Applicable Online Partial Evaluator for Flowchart." In A. P. Nemytykh (ed.), *Proceedings of the Second International Valentin Turchin Memorial Workshop on Metacomputation in Russia (META 2010)*, Pereslavl-Zalessky, 2010, pp. 30-44 (page range from memory of the running heads, unverified).
Fetched from http://meta2010.pereslavl.ru/accepted-papers/meta2010_issue.pdf
On disk: `paperbin/meta2010-proceedings-second-turchin-workshop-metacomputation.txt`, lines 1097-1830 approximately.

Not a supercompiler. Included because it is the one place in this line where an *online* specialiser is fully self-applied (all three Futamura projections) with good results, and it says exactly which structural change made that possible.

## What it says that matters

- **Object language**: Flowchart (the JGS Chapter 4 language: labelled blocks, assignments, `goto`, `if`) extended with a recursive `call`. Programs are S-expressions; the specialiser `onmix` is written in the same language.
- **What "online" means here**: the division (set of static variable names) is not precomputed by a BTA. It is an *updatable set threaded through specialisation*: at each assignment `x := e`, if `e` reduces to a value under the current static store, `x` is added to the division, otherwise removed (Fig. 6). Code generation for control flow is otherwise the same as offline mix.
- **The obstacle**, stated in JGS terms: the classic polyvariant block specialisation loop keeps a *pending set* of `(pp, vs)` pairs. Under self-application `vs` (the static store of the inner specialiser) is unknown, so the whole pending set becomes dynamic, and with it the program point `pp`: control information of the subject program is lost. Offline mix rescues `pp` with The Trick, which needs the finite set of `(pp, names-in-vs)` precomputed by BTA.
- **The fix**: *recursive (depth-first) polyvariant specialisation*. There is no pending set; specialising a block recursively calls the specialiser on its successors. `pp`, `program`, and `division` are then ordinary parameters that stay static when `onmix` is specialised with respect to a known program and initial division; only `vs` and the code accumulator are dynamic. The staticness tests (`static?`) depend on `division`, not on `vs`, so they are evaluated away at generator-generation time.
- **Results**: `tar = [[onmix]](int, p)`, `comp = [[onmix]](onmix, int)`, `cogen = [[onmix]](onmix, onmix)`, and `cogen = [[cogen]] onmix` holds textually (self-generation check). Timings (ms, Dr. Scheme 4.1.3, AMD Athlon, Turing-machine interpreter): `tar` 172; `comp` by self-application 938; `cogen` by double self-application 3016; `[[cogen]] onmix` 907.
- **What it does not have** (this is why it does not transfer to a supercompiler as is):
  - No whistle and no history. Termination of specialisation relies on the finiteness of static stores, exactly as in offline mix.
  - Generalisation is *by hand*: a `GEN` operator inserted in the subject program forces a variable dynamic. The Turing interpreter needs one (`Left := (GEN '())`).
  - Static values are fully known first-order values; there are no configurations with free variables, no unification, no positive/negative information.
  - "Preliminary report": no correctness proof.
- So the "online" decision that became static under self-application is "is this variable currently static", which is a function of the static *names*, kept in a set whose evolution along a program path is determined by the program text and initial division. A supercompiler's online decisions (whistle, msg) are functions of *values* in the history. The paper does not claim the technique extends to them; it "is believed" to carry over to other recursive languages.

## Verbatim quotes

Abstract (lines 1107-1115; grep `partial evaluation folklore has indicated`):
> "Self-application of the partial evaluator yields generating extensions that are as efficient as those reported in the literature for offline partial evaluation. This result is remarkable because partial evaluation folklore has indicated that online partial evaluation techniques unavoidably lead to overgeneralized generating extensions."

Section 3.3 (lines 1467-1472; grep `The challenge of self-application is the specialization`, `As a result, pend becomes dynamic`):
> "The challenge of self-application is the specialization of the partial evaluation algorithm by itself with respect to a known subject program and a known division, but unknown values for the static store."
> "The set pend contains pairs of the form (pp,vs) where pp is part of the subject program to which the partial evaluator is specialized and vs is unknown. As a result, pend becomes dynamic."

Section 3.3 (lines 1479-1483; grep `there is no set pend in which the program points pp`):
> "The problem of losing the control information does not arise because there is no set pend in which the program points pp get dynamized. This depth-first specialization method enables the information to be propagated statically and accurately, even in the case of self-application."

Section 4.2 (grep `providing the key to successful self-application`):
> "The recursive method of polyvariant block specialization keeps this essential information static (pp, division, program), providing the key to successful self-application."

Footnote 1, Section 5 (grep `A generalization operator was inserted`):
> "A generalization operator was inserted to change the classification of the variable representing the left-hand side of the tape from static to dynamic at Left := (GEN '())."

Section 6 (lines 1725-1731; grep `overly`, `A notable exception on the self-application of online specializers is V-Mix`):
> "The self-application of an online partial evaluator for the lambda-calculus without polyvariant specialization was reported, but the compilers were of the 'overly general' kind [15]."
> "A notable exception on the self-application of online specializers is V-Mix [5] and [9]. A weaker online specializer was specialized by a stronger one [18]."

Section 7 (grep `only a restructuring of the partial evaluator`, `Several attempts have been made previously, including work`):
> "It is noteworthy that this did not require partial evaluation techniques that are stronger than those already known today, only a restructuring of the partial evaluator."
> "Several attempts have been made previously, including work by the author."

## Notes for the design

- The transferable idea: under self-application, keep everything that identifies *where the inner specialiser is in the subject program* in the outer level's control (recursion structure, static parameters), never in a data structure whose contents depend on inner-dynamic values. For a supercompiler, the process tree and the history are such data structures. A depth-first supercompiler whose "history" is the call stack of the specialiser function gets the same benefit for the *positions*; the *labels* on the stack (inner configurations) are still partially unknown.
- References [5], [9] (V-Mix), [15] (Mogensen's online PE for lambda calculus), [18] (Ruf and Weise) are the prior online self-application results; all are partial evaluators, none is a supercompiler.
