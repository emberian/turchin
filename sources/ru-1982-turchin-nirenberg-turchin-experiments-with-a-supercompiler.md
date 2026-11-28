# Turchin, Nirenberg, Turchin 1982: Experiments with a supercompiler

STATUS: obtained (scan; text layer is letter-spaced, so grep needs care)

## Citation

Valentin F. Turchin, Robert M. Nirenberg, Dimitri V. Turchin. "Experiments with a Supercompiler". In:
Conference Record of the 1982 ACM Symposium on LISP and Functional Programming, Pittsburgh, ACM, 1982,
pp. 47-55. DOI 10.1145/800068.802134.

- Fetched from: https://citeseerx.ist.psu.edu/viewdoc/download?doi=10.1.1.136.3011&rep=rep1&type=pdf
- On disk: `paperbin/turchin-nirenberg-turchin1982-experiments-with-a-supercompiler.pdf` and `.txt`
- The text layer spaces out many words letter by letter ("s u p e r c o m p i l e r"). Quotes below
  close up those spaces and join lines; nothing else changed. Grep phrases are given as they stand in the file.

## What it says that matters

- System: SCP-1, written in Refal, run under the Refal implementation at the CUNY University Computer
  Center on an IBM System/370. Input per "exhibit": a Refal program plus an initial configuration; output:
  an optimised configuration/function.
- Exhibits cover specialisation, optimisation, compiling through an interpretive language definition,
  problem solving and small inductive proofs. No timings in the conclusion.
- Self-application: not attempted in the paper. The conclusion says in so many words that the metasystem
  transition had not yet been used with the supercompiler. Turchin's 1996 recollection adds that when he
  tried it he "met a dozen of technical difficulties" (see `ru-1996-turchin-metacomputation-mst-plus-supercompilation.md`).

## Quotes

Sec. 1 (grep: `i m p l e m e n t a t i o n at the C U N Y`):

> "The supercompiler itself is written also in REFAL. It has been run under the REFAL implementation at the CUNY/University Computer Center, on an IBM System/370 machine."

Conclusion, item 1, p. 54 (grep: `still rather rough`):

> "Our program is the first, and still rather rough, working model of a supercompiler."

Conclusion, item 5, p. 55 (grep: `we have not yet used the concept`):

> "The straightforward design of our first model leaves a vast field open to improvement and specialization. First and foremost, we have not yet used the concept of metasystem transition with a supercompiler, which must, as has been shown in [3], crucially enhance its power."
