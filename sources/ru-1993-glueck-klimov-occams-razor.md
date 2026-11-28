# Glück, Klimov 1993: Occam's razor in metacomputation: the notion of a perfect process tree

STATUS: obtained (author preprint, 12 pages; abstract and sec. 5 read)

## Citation

Robert Glück, Andrei V. Klimov. "Occam's Razor in Metacomputation: the Notion of a Perfect Process Tree".
In: P. Cousot et al. (eds.), Static Analysis (WSA '93), LNCS 724, Springer, 1993, pp. 112-123.

- Fetched from: http://pat.keldysh.ru/~anklimov/papers/1993-Glueck_Klimov--Occam's_Razor_in_Metacompuation.pdf
- On disk: `paperbin/glueck-klimov1993-occams-razor-in-metacomputation-perfect-process-tree.pdf` and `.txt`
- The text layer breaks some words with spaces ("prop agation"); closed up in quotes.

## What it says that matters

- (This description of S-Graph is partly from memory, unverified against the full text.) Object language S-Graph: first-order, tree-structured programs over Lisp-like data (atoms and CONS),
  with tests `EQA?` and `CONS?` as the only branching. Configurations carry positive bindings and negative
  information (restrictions); "perfect" driving propagates both, so that no branch of the process tree is
  explored that the accumulated tests already exclude.
- The supercompiler built on it has only the simplest folding (loop back to an identical or renamed
  ancestor). It has no generalisation, so it does not terminate in general. Nemytykh 2008 says so explicitly.
- It contains no self-application. It is relevant as the minimal exact definition of driving in the Russian
  line outside Refal, and as the base language of Abramov's later work.

## Quotes

Abstract (grep: `The concept`, next line `of a simple super compil er`):

> "We introduce the notion of a perfect process tree as a model for the full propagation of information in metacomputation. Starting with constant propagation we construct step-by-step the driving mechanism used in supercompilation which ensures the perfect propagation of information. The concept of a simple supercompiler based on perfect driving coupled with a simple folding strategy is explained."

Sec. 5.1 (grep: `may be`, next line `approximated in a separate pre-processing phase`):

> "Remark. It was noticed [12] that the test const? does not require the values proper and may be approximated in a separate pre-processing phase, called binding-time analysis. This granted the first self-application of a partial evaluator."

Nemytykh 2008 on this system (`paperbin/meta2008-proceedings-first-workshop-metacomputation-russia.txt`,
grep: `also a priory assumes termination`):

> "This simple supercompiler also a priory assumes termination of the supercompilation process and does not use the principal generalization algorithm approximating the algorithmic undecidability of the specialization task per se."
