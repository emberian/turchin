# Turchin, Nemytykh 1995: Metavariables: their implementation and use in program transformation

STATUS: obtained (scanned report, 34 pages; text is our own tesseract OCR)

## Citation

Valentin F. Turchin, Andrei P. Nemytykh. "Metavariables: Their Implementation and Use in Program
Transformation". Technical Report CSc TR 95-012, The City College of the City University of New York, 1995. 34 pp.

- Fetched from: http://refal.botik.ru/library/ (file `Turchin-Nemytykh-Metavariables_their_Implementation_and_Use_in_Program_Transformation_(...1995).pdf`)
- On disk: `paperbin/turchin-nemytykh1995-metavariables-implementation-use-program-transformation.pdf`; OCR text in the `.txt` beside it, with `=== PDF PAGE n ===` markers.
- Quotes join line breaks; obvious OCR slips are corrected in square brackets.

## What it says that matters

- This is the technical companion to the 1996 "Self-Applicable Supercompiler" paper: it defines
  metacode, MST schemes, the degree of a metavariable (how many levels below or above the current one
  it lives) and its **elevation** h (difference between the level where a variable is defined and the
  level where it is used). An elevated variable ranges only over h-times-metacoded object expressions.
- Stated experimental fact: with the elevation of one key variable set to 0 instead of 1, an otherwise
  successful self-application run does not terminate. So the domain restriction carried by elevation is
  what lets the upper supercompiler prune branches of the lower one.
- Implementation: Refal-5's view field is a doubly linked list of "pieces"; a new piece type `unknown`
  carries (type, index, elevation, degree) and stands for a metavariable of negative degree. The built-in
  `Freezer` (user-visible as `Ev-met`) runs a demetacoded call directly and reports one of three outcomes
  (finished; stuck on an unknown; abnormal stop), returning the metacoded state of the last possible stage.
- Cost: with an internal metacode each jump demetacodes the call and re-metacodes the result, linear
  in the size of the expression, even when no step can be made. With flat Refal and an external metacode
  with relative degrees, the report says the jump can be made constant-cost.
- Numbers (Table 3, PC/486, seconds, without / with jumps / speed-up): Pat 7 / 5 / 1.4;
  Spas 17 / 2.5 / 6.8; Metfab 13 / 3 / 4.3; Metpat 112 / 14 / 8; Metpat1 (OCR reads the first number
  as "TAT", presumably 747) / 33 / 23. None of these five problems is a self-application; they are
  one- and two-level interpreter specialisations.
- Self-application is only mentioned as done and deferred to another paper.

## Quotes

Sec. 4.7, p. 25 (grep: `apparently infinite loop`):

> "In our experience, self-application of a program transformer (supercompiler) is impossible without the correct usage of elevated variables. We have done this simple experiment. In a successful self-application of the supercompiler we changed the elevation of a key variable from 1 to 0. Then instead of giving out the correct result, the program went into an apparently infinite loop."

Sec. 4.7, p. 25 (grep: `treating them all as if they were of`):

> "Ignoring elevation of variables, i.e. treating them all as if they were of elevation 0, is an error, because it is assumed in program transformation that a variable can take values which in reality it cannot take."

Sec. 5.1, p. 28 (grep: `Both procedures are linear`):

> "The described method of doing partial evaluation at every metasystem level has one drawback: before treating each of the function calls, demetacoding is necessary, and it is followed by metacoding after the end of evaluation. Both procedures are linear with the size of the processed expressions, and this work is done even in those cases when it turns out that not a single step of computation can be made."

Sec. 5.2, p. 29 (grep: `this will be described elsewhere`):

> "We have also tested our system in a successful self-application of the supercompiler, but this will be described elsewhere."

Sec. 5.3, p. 31 (grep: `constant and negligeable`):

> "The cost of a metasystem transition is constant and negligeable."

Sec. 5.3, p. 31 (grep: `without the restriction to flat BFL`):

> "It should be noted that without the restriction to flat BFL, it is, apparently, impossible to completely avoid the examination of the expression in the freezer. This is due to the fact that when a function call <F E> is demetacoded, E may include nested function calls."
