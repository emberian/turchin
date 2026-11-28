# Start

Read `README.md`, `STATE.md`, `DESIGNS.md` and `QUESTIONS.md` first, then the notes under `sources/` that they cite.

## Where things stand

`Turchin/Positive.lean` is a working positive supercompiler for a first-order core (checked with plain `lean`, no
dependencies). On the record, the second and third Futamura projections by supercompilation have never been run:
the one automatic success (SCP3, 1994) specialised over a four-sentence program, not an interpreter.

## The first hard problems

- **Q6:** the supercompiler written in its own object language, producing identical output. No system in the record
  achieved this without a manual translation step. Nothing about self-application can be measured before it.
- **Q9:** can the inner supercompiler's configurations be confined to a finite set computable from its program?
  This is what Glück and Turchin supplied by hand in 1989. The `walker` and `walkerForced` examples in
  `Positive.lean` show both halves of the problem in two seconds.
- **Q10:** if not, a compiler that keeps the whistle as residual code.
