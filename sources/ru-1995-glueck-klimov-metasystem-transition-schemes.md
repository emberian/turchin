# Glück, Klimov 1995: Metasystem transition schemes in computer science and mathematics

STATUS: obtained (scan with usable text layer; sec. 4 read around the cited passage, rest skimmed)

## Citations

1. Robert Glück, Andrei V. Klimov. "Metasystem Transition Schemes in Computer Science and Mathematics".
   World Futures 45 (1995), pp. 213-243. (Journal details from memory, unverified.)
   - Fetched from: http://pat.keldysh.ru/~anklimov/papers/1995-Glueck_Klimov--Metasystem_Transition_Schemes_in_Computer_Science_and_Mathematics.pdf
   - On disk: `paperbin/glueck-klimov1995-metasystem-transition-schemes-computer-science-mathematics.pdf` and `.txt`
2. Also saved, not read beyond a grep (they concern generating extensions and program composition, not
   supercompiler self-application):
   - `paperbin/glueck-klimov1998-degeneration-of-program-generators-by-program-composition.pdf` (New Generation Computing, 1998; from memory, unverified)
   - `paperbin/glueck-klimov1999-reduction-of-language-hierarchies-by-metacomputation.pdf`

## What it says that matters

- A catalogue of MST schemes: the Futamura projections, multi-level and incremental self-application,
  specialiser generation, each written in the two-dimensional notation with elevated variables.
- For this lane the useful item is a pointer: the authors state that the difficulty *in principle* of
  self-applying metaevaluators was identified as a consequence of Ashby's law of requisite variety, citing
  Glück, "The Requirement of Identical Variety", Proc. 13th International Congress on Cybernetics, Namur,
  1992, pp. 524-529. That paper was not obtained. The argument as we understand it (from memory, unverified):
  a specialiser strong enough to remove a layer must have as much "variety" as the layer; when the layer is
  the specialiser itself the requirement is circular, so either the upper copy is given extra information
  (annotations, binding-time analysis) or the lower copy must be simple.
- No experiments are reported.

## Quote

Sec. 4.2 (grep: `metaevaluators was identified as a consequence of Ashby`):

> "Related work also includes MST-schemes for multiple and incremental metasystem transition (Glück, 1991) and an MST-scheme for generating program specializers from interpreters (Glück, 1994). The difficulty in pri[nc]iple of self-applying metaevaluators was identified as a consequence of Ashby's law of requisite variety in (Glück, 1992)."
