# Turchin 1996: On generalization of lists and strings in supercompilation

STATUS: obtained (scan with usable text layer; introduction read, rest skimmed)

## Citation

Valentin F. Turchin. "On Generalization of Lists and Strings in Supercompilation". Technical Report CSc. TR
96-002, The City College of the City University of New York, 1996. 28 pp.

- Fetched from: http://pat.keldysh.ru/~roman/refal/1996-Turchin--On_generalization_of_lists_and_strings_in_supercompilation.pdf
- On disk: `paperbin/turchin1996-on-generalization-of-lists-and-strings-in-supercompilation.pdf` and `.txt`
- Quotes join line breaks; scan slips in citation brackets are normalised.

## What it says that matters

- It states plainly what the **1988 algorithm does for flat configurations**: same-function pairs always
  whistle; a variable keeps its value in the generalisation only if the value is identical in both
  configurations, otherwise it becomes free. That terminates (finitely many functions) but
  over-generalises whenever the structure of an argument matters. This is the precise form of "whistle too
  coarse" for a supercompiler whose object programs are flat, which is the SCP3 self-application setting.
- It then develops the homeomorphic-embedding whistle for Refal "R-expressions" (variadic concatenation),
  compares the embedding algorithms on R-expressions and on lists (different algorithms, different time
  complexity) and compares generalisation proper on the two data domains.
- No self-application content; the reference list cites the 1996 self-applicable supercompiler paper.

## Quotes

Sec. 1, p. 1-2 (grep: `it leads to over-generalization`):

> "With regard to generalization of flat configurations, i.e. ones without nested function calls, the algorithm of [27] used a very simple strategy: if a variable has the same value in both configurations, then it has the same value in the generalization. Otherwise, the variable in the generalization remains free. This strategy guarantees termination (the whistle is given for any pair of configurations with the same function, and the number of functions is finite), but for problems where a non-trivial structure of arguments is essential it leads to over-generalization, hence the supercompilation would not do the transformation that could be expected. Thus, the problem of generalization of flat configurations, or just data structures, remains."

Sec. 1, p. 2 (grep: `even are of different time complexity`):

> "We show that although in a written form lists and R-expressions are similar, the algorithms for them are different, and even are of different time complexity."
