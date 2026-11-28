# turchin

A supercompiler is a program that runs another program on partly unknown input, records every
distinct situation it meets, and writes a new program with one function per situation. Valentin
Turchin invented it in Moscow around 1970, together with the language Refal, and wanted one strong
enough to be applied to its own text: supercompile an interpreter with respect to a program and you
have compiled the program; supercompile the supercompiler with respect to an interpreter and you have
a compiler; supercompile the supercompiler with respect to itself and you have a compiler generator.
He called each such step a metasystem transition. The first step works and has for forty years. A
supercompiler was run on a supercompiler with a good result once, in 1994, with a four-line program
underneath; no published run puts an interpreter there, so the second and third steps have, as far
as the record shows, never been taken.

This repository is the start of an attempt at the second and third, with the transformations proved
correct rather than inspected. No machine-checked proof of a supercompiler with folding and
generalisation exists yet in any prover.

## What is here

- `Turchin/Positive.lean` is a working positive supercompiler for a first-order call-by-name language,
  in Lean 4 with no dependencies: driving, the homeomorphic-embedding whistle, most specific
  generalisation, residualisation. It is about 350 lines of definitions. Its `#eval`s turn the naive
  string matcher with the pattern `AAB` into a matcher that never backs up, fuse a double `append`,
  generalise an accumulating `reverse`, compile a small expression through its interpreter, and
  reproduce in ten rules the reason self-application is hard (and one way round it). The
  statement that the output program computes what the input did (`Turchin.Preserves`) is written
  down and tested on small inputs; it is not proved.
- `STATE.md`: what has been built since 1970, by whom, what each system could not do, and for every
  reported self-application what was applied to what and where it stopped.
- `DESIGNS.md`: four different routes to a supercompiler that can take itself as input, each with its
  data structures, what would be proved, and how it is expected to fail. No route is chosen.
- `QUESTIONS.md`: the open questions, each stated so that someone could start on it.
- `sources/`: one note per primary source, with the citation, what the source says, and quotations
  (Russian in the original with an English gloss).

## Checking the Lean file

    lean Turchin/Positive.lean

with the toolchain in `lean-toolchain` (Lean 4.36.0). It takes about two seconds and prints the
residual programs. There is no build system and nothing to download.

## The difficulty, in one paragraph

A supercompiler stops by noticing that the situation in front of it resembles one it has already
seen, and it knows what it has seen by keeping a list. When a supercompiler is the *input*, that list
is one more piece of data that grows as the inner program runs. The outer supercompiler notices the
growth, treats it as a loop, and replaces the list by an unknown. Every decision the inner
supercompiler made from its list is then unknown too, so they are all copied into the output. The
`walker` example in `Turchin/Positive.lean` shows this happening to a ten-rule program, and
`walkerForced` shows it not happening when the program is written so that what goes into the list is
already a known value. `DESIGNS.md` is about where else the list could live.
