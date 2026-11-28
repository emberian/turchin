# Turchin 1983: The Cybernetic Foundation of Mathematics (CCNY preprint)

STATUS: obtained (scan, 190 PDF pages, usable text layer; only the passages on metasystem levels were read)

## Citations

1. Valentin F. Turchin. "The Cybernetic Foundation of Mathematics". Preprint of a book, The City College of the
   City University of New York, School of Engineering, Department of Computer Sciences, 1983.
   - Fetched from: http://pat.keldysh.ru/~roman/refal/1983_Turchin__The_Cybernetic_Foundation_of_Mathematics.pdf
   - On disk: `paperbin/turchin1983-cybernetic-foundation-of-mathematics.pdf` and `.txt`
2. The condensed journal version, "A constructive interpretation of the full set theory", Journal of Symbolic
   Logic 52(1), 1987, pp. 172-201 (from memory, unverified) was not fetched.
3. A later introduction exists and was not fetched: R. Glück, A. Klimov, "Introduction to Valentin Turchin's
   Cybernetic Foundation of Mathematics", META 2016
   (http://meta2016.pereslavl.ru/papers/2016_Glueck_Klimov__Introduction_to_Valentin_Turchin's_Cybernetic_Foundation_of_Mathematics.pdf).

Quotes join line breaks; scan slips corrected in square brackets.

## What it says that matters

- Here the metasystem transition does become a formal device. Objects are Refal machines and processes;
  every functional symbol carries a superscript, its **metasystem level**, defined as the number of times the
  metacode transformation has been applied to the original Refal object; superscript 0 marks an active
  (running) expression.
- Three ways to combine a machine F with a machine G are distinguished; the third, "metasystem reduction",
  substitutes F's process into G for each argument and yields a new machine. This is the same move as
  raising a variable one level in an MST scheme.
- Binding rule: in a function of level n, variables of level n are free and variables of level n+1 are
  bound. Variables at different levels may share a name without capture. This is the 1983 form of the
  "rule of two levels" of the 1995-96 papers.
- The whole set-theory interpretation is built inside one fixed metasystem, "the Refal machine, together
  with a number of" auxiliary definitions. Nothing here is about program optimisation or self-application
  of a transformer; it is the same notation used for semantics of propositions.
- Klimov 2011 says the theory "in effect demonstrated what formalised metasystem transitions are in action"
  and that the 1983 preprint is the readable version, the journal article being over-compressed.

## Quotes

Ch. 1 (grep: `Metasystem transition is the quantum of evolution`):

> "My approach is centered around the idea of metasystem transition, by which I mean a transition from a cybernetic system to a metasystem, which includes a set of systems of the initial type integrated and controlled in some manner. Each metasystem transition creates a new level in the hierarchy of control inherent in the system. Metasystem transition is the quantum of evolution"

Ch. 3 (grep: `the metasystem level of the object, i.e. the number of times the`):

> "The superscript [a]t a functional symbol indicates the metasystem level of the object, i.e. the number of times the metacode transformation has been applied to the original Refal object."

Ch. 3 (grep: `Generally, in a function Fn of a metasystem level n`):

> "Generally, in a function F^n of a metasystem level n, variables v^n of the same level are free, while variables v^{n+1} of the next level are bound. Note that variables of different metasystem levels can be denoted by the same letters without any risk of confusion; on this account our formalism compares favorably with the conventional formalism of logic with its necessity of renaming bound variables to avoid conflict."

Klimov 2011 (`paperbin/klimov2011-o-rabotax-turchina-sorucom.txt`, grep: `формализованные метасистемные переходы в действии`):

> «Колесики его теории, названной кибернетическими основаниями математики (Cybernetic Foundation of Mathematics), моделируют многократное применение метасистемных переходов. В этой теории он фактически продемонстрировал, что такое формализованные метасистемные переходы в действии.»

[The gears of his theory, called the Cybernetic Foundation of Mathematics, model repeated application of
metasystem transitions. In this theory he in effect demonstrated what formalised metasystem transitions are in action.]
