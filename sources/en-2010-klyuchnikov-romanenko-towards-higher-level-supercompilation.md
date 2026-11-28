# Klyuchnikov, Romanenko 2010: Towards higher-level supercompilation

STATUS: obtained (inside the META 2010 proceedings volume).

**Citation.** Ilya Klyuchnikov, Sergei Romanenko. "Towards Higher-Level Supercompilation." In A. P. Nemytykh (ed.), *Proceedings of the Second International Valentin Turchin Memorial Workshop on Metacomputation in Russia (META 2010)*, Pereslavl-Zalessky, 2010, pp. 82-101 (page range inferred from running heads 89-97 seen in the text; unverified).
Fetched from http://meta2010.pereslavl.ru/accepted-papers/meta2010_issue.pdf
On disk: `paperbin/meta2010-proceedings-second-turchin-workshop-metacomputation.txt`, lines 3780-4620 approximately.

(The brief lists this as Klyuchnikov alone; the running heads in the proceedings give both authors.)

## What it says that matters

- **Idea**: when the whistle blows on configurations `alpha` (ancestor) and `beta` and ordinary supercompilation would generalise, first try to *rewrite* the configuration using a **lemma** `e1 = e2` and continue driving without generalising. Lemmas are found by searching over candidate expressions (by size) and checking equivalence by supercompiling both sides with the ordinary ("zero-level") supercompiler HOSC and comparing residual programs syntactically.
- **Soundness condition**: the lemma must be an **improvement lemma** (Definition 4: equivalent, and the right side not more expensive in function-call count), otherwise applying it inside a fold can create a loop (Sands's problem). The improvement check is itself done via zero-level supercompilation.
- **Tower**: "construct a tower of supercompilers, the higher-level ones running the lower-level ones in order to obtain useful lemmas", realised by adding a level parameter `n` to the supercompiler function. The implemented system HLSC has exactly **two levels**.
- **What the upper level does to the lower level**: it *calls* it as an oracle on pairs of expressions. It does not take the lower supercompiler's program as an object program, does not drive it, and produces no residual version of it. This is "metasystem transition" in the sense of a controlling system, and it is not self-application in the Futamura sense. The paper does invoke the principle of metasystem transition by name for this construction.
- **Stated open points**: how to generate useful lemmas; how to ensure termination of higher-level supercompilation. These are named as "the least elaborated points".
- **Results**: HLSC proves equivalences that HOSC cannot (examples with accumulating parameters such as `even (double x Z)`); lemma search by enumeration; the first lemma found for one example has size 5 and is rejected because it is not an improvement. No timings.
- **Correctness**: by appeal to improvement theory (lemmas are improvement lemmas). No termination proof. Nothing mechanised.

## Verbatim quotes

Section 2.5 (lines 3941-3946; grep `let us construct a tower of supercompilers`):
> "Hence, recalling the principle of metasystem transition [26,28], we come to the following idea: let us construct a tower of supercompilers, the higher-level ones running the lower-level ones in order to obtain useful lemmas."

Section 4 (lines 4156-4163; grep `plements only a two-level hierarchy of supercompilers`, `The least elaborated points are the search for useful lemmas`):
> "The correctness of the transformations is guaranteed, since HLSC uses lemmas that are improvement ones. Note, however, that the check for improvement is based on 'zero-level' supercompilation, for which reason HLSC currently implements only a two-level hierarchy of supercompilers, rather than a multi-level one"
> "The least elaborated points are the search for useful lemmas and ensuring the termination of higher-level supercompilation."

Section 3 (lines 4145-4146; grep `How to ensure the termination of higher-level supercompilation`):
> "How to generate useful lemmas? How to ensure the termination of higher-level supercompilation?"

## Notes for the design

- A dated data point for the ledger: the Keldysh group's 2010 answer to "more power through another level" is a supercompiler *calling* a supercompiler, with two levels, by people who knew the Refal self-application work first-hand. The choice not to attempt `scp(scp, ...)` is not explained in this text.
- Lemma checking by "supercompile both sides and compare syntactically" is the same mechanism Lisitsa and Nemytykh use for verification (cited only; see `en-2008-lisitsa-nemytykh-verification-by-supercompilation.md`).
