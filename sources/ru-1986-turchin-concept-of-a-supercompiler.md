# Turchin 1986: The concept of a supercompiler

STATUS: obtained

## Citation

Valentin F. Turchin. "The Concept of a Supercompiler". ACM Transactions on Programming Languages and
Systems 8(3), July 1986, pp. 292-325. DOI 10.1145/5956.5957.

- Fetched from: https://mazdaywik.github.io/direct-link/The%20Concept%20of%20a%20Supercompiler.pdf (scan of the journal pages)
- On disk: `paperbin/turchin1986-the-concept-of-a-supercompiler.pdf` and `.txt`
- Quotes join line breaks; the scan's extra spaces are collapsed.

## What it says that matters

- System described: SCP-2 (the paper does not use the name), written in Refal, run on an IBM/370 under an
  interpretive Refal implementation. Object language: strict Refal (L-expression left sides, nested calls
  allowed on the right), lazy (outside-in) driving.
- Configuration = a Refal expression with free variables and activation brackets (a set of ground states
  of the Refal machine). Graph of states: nodes are configurations, arcs carry contractions. A graph is
  "self-sufficient" when every configuration is passive or reduced to a basic one, with no cycle of
  reduction arcs only.
- Metacode is defined abstractly (homomorphic over concatenation, injective) with a three-line proof that
  no metacode can leave all object expressions fixed. This is the origin of metacode overhead: every level
  of self-application must re-encode even ground data.
- "Strategy" is the name for whistle plus generalisation plus ordering; the paper does not give the
  algorithm formally. In the EXSEQ example the supercompiler tried 44 candidate basic configurations to
  end with 10 after repeated generalisations.
- Numbers: supercompiling the small EXSEQ-language program took "slightly less than two minutes on an
  IBM/370"; the supercompiled program ran about 40 times faster than interpreting it; same factor for a
  small Lisp program through a Lisp interpreter written in Refal.
- Self-application: explicitly NOT done. Stated reason: size and speed. Planned route: bootstrapping in
  parts. Turchin also concedes Jones's point that annotation shrinks the specialiser and that the CCNY
  group had "overemphasized the automatism", and states the engine/weight trade-off.

## Quotes

Sec. 1, p. 297 (grep: `repeated automatically as many times as necessary`):

> "The philosophy behind the design of Refal was to have a language which would facilitate the formalization of metasystem transitions (i.e., transitions from a system to a metasystem) to be performed in the computer and repeated automatically as many times as necessary. The idea of a supercompiler is an outgrowth of that philosophy."

Sec. 1, p. 297 (grep: `requirement that the algorithms of supercompilation`):

> "An important aspect of the philosophy of metasystem transition is the requirement that the algorithms of supercompilation be written in the same language in which the programs to be transformed are written."

Sec. 3, p. 299 (grep: `there`, next line `is no metacode that transforms all object expressions into themselves`):

> "It would be ideal if the metacode, while transforming nonground and active expressions into object expressions, did not change object expressions at all. Unfortunately, this is impossible, owing to the following simple theorem: there is no metacode that transforms all object expressions into themselves."

Sec. 7, p. 323 (grep: `44 configurations`):

> "Note that there are ten basic configurations in the final program, but in order to find them the supercompiler had to consider 44 configurations as possibly basic, and then to discard the majority in repeated generalizations."

Sec. 7, p. 323 (grep: `too big and too slow to be applied to itself`):

> "Even though supercompiled programs may be quite fast, the process of supercompilation itself is performed in the interpretation mode, and is very slow. The supercompilation of program (1) took slightly less than two minutes on an IBM/370. For the semantic definition of programming languages in Refal to be useful in practice, the process of supercompilation itself must be supercompiled. We have kept this in mind from the start of the supercompiler project. In [22], one can find a more detailed discussion, as well as the Refal expressions for the automatic creation of compilers and compiler generators. The present supercompiler model is too big and too slow to be applied to itself as a whole. We are now developing the techniques of bootstrapping a supercompiler in parts."

Sec. 7, p. 324 (grep: `overemphasized the automatism`):

> "The operation of MIX can be described as a very simple form of supercompilation where only one-function-call configurations are allowed and no generalization is made. In addition, MIX requires a hand-made annotation of the original program, which makes a distinction between eliminable and residual calls; this corresponds to a supercompilation with the whole set of basic configurations (residual calls) supplied by the user. Jones has shown that the annotation dramatically reduces the volume of the partial evaluator, which, in fact, makes self-application possible. This idea should also be tried with a supercompiler. In our work at CCNY we have probably overemphasized the automatism of supercompilation, which blew up the size of the programs and caused a delay in self-application."

Sec. 7, p. 324 (grep: `a hard technical`):

> "The self-application of such a supercompiler is a hard technical problem. To perform sophisticated program transformation on its own, the supercompiler must be big enough. But the bigger it is, the more time and space is needed for the supercompiler to apply itself to itself. The problem is similar to that of constructing a flying machine: we must give it a powerful engine, but by trying to increase the power of the engine we also increase its weight."

## Reading for the lane

The 1986 remark "supercompilation with the whole set of basic configurations supplied by the user" is
exactly what Glück and Turchin then did with SCP-2 in 1989 (see
`ru-1989-glueck-turchin-experiments-self-applicable-supercompiler.md`): hand-made basic sets, generalisation switched off.
