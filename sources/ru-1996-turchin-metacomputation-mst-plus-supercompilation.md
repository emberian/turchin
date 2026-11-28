# Turchin 1996: Metacomputation: metasystem transitions plus supercompilation

STATUS: obtained (author preprint; page numbers below are the preprint's)

## Citation

Valentin F. Turchin. "Metacomputation: Metasystem Transitions plus Supercompilation". In: O. Danvy,
R. Glück, P. Thiemann (eds.), Partial Evaluation (Dagstuhl 1996), LNCS 1110, Springer, 1996, pp. 481-509.

- Fetched from: http://refal.botik.ru/library/Turchin-Metacomputation_Metasystem_transitions_plus_supercompilation_(LNCS_vol_1110,_1996,_pp_481-509).pdf
- On disk: `paperbin/turchin1996-metacomputation-metasystem-transitions-plus-supercompilation.pdf` and `.txt`
- The `.txt` lost fi/fl ligatures, some semicolons and the opening bracket of citations; they are restored in the quotes. Line breaks joined.

## What it says that matters

- Sec. 1 is Turchin's own history and is the best single primary account of the self-application
  attempts up to 1996:
  - SCP-1 (1981-82): tried the second metasystem transition, "met a dozen of technical difficulties".
  - SCP-2 with Glück (1988-89): self-application "in some simple cases", then judged to need an overhaul.
  - SCP-3 with Nemytykh (1993-94): object language cut down to flat Refal on purpose, self-applicable in spring 1994.
- Sec. 2.2 states that SCP-2's proven whistle (the 1988 stack algorithm) "gave nothing for generalization
  of flat configurations", and that SCP-2 and SCP-3 used empirical generalisation of flat expressions
  with no termination theorem. Since SCP-3's object language is flat Refal (stack turned into a
  parameter), the proven stack whistle no longer applies to it directly. So the 1994 self-application ran
  on unproven heuristics.
- It then defines a homeomorphic-embedding whistle for Refal expressions (variadic concatenation), gives
  the Refal program `Emb`, and says it was "not yet tested in the computer".
- Sec. 2.4 restates metacode, MST schemes, elevation, the rule of two levels, and the freezer; speed-up
  from jumps "sometimes by a factor of more than twenty".
- Sec. 2.5 argues for Refal strings over Lisp lists for generalisation: with lists the common part
  survives generalisation only on one side, and iterative programs grow their accumulators on the other.

## Quotes

Sec. 1, pp. 5-6 (grep: `a dozen of technical`):

> "I wrote the first supercompiler (SCP-1) in 1981-82 [40] with the help of Bob Nirenberg and my son Dimitri in carrying over the implementation of Refal from Russia to the US and upgrading it. From the examples in [40] one could see that supercompilation includes, but is much stronger as a transformation technique than partial evaluation (which takes place automatically in driving). The examples in [40] included program specializa[ti]on, but when I tried self-application (2nd MST), I met a dozen of technical difficulties."

Sec. 1, p. 6 (grep: `of SCP-2 in some simple cases`):

> "In 1988-89 Robert Glück, then at the Vienna Technical University, joined the MST-SCP Project. He spent a year and a half at the City College working with me on its various aspects. We managed to achieve self-application of SCP-2 in some simple cases, but it became clear that a thorough overhaul of the supercompiler is needed."

Sec. 1, p. 7 (grep: `last, self-applicable`):

> "In 1993 I decided to restrict Refal as the object language of SCP to its flat subset where the right side of a sentence cannot in[cl]ude nested function calls: it is either a passive expression, or a single function call. The purpose, of course, was to simplify the supercom[p]iler, for self-application to become possible. I started writing such a supercompiler, SCP-3. In September 1993 Andrei Nemytykh from the Programming Systems Institute (Per[e]slavl, Russia), came to CCNY for an academic year under a grant from the National Research Council. Working together, we have made SCP-3, at long last, self-applicable. That was in the spring of 1994"

Sec. 1, p. 5 (grep: `Turchin's theorem of double driving`):

> "The first confirmation of this belief came when I figured out that supercompilation of an interpreter is compilation, and supercompilation of the supercompiler that does compilation (second MST) yields a compiled (efficient) compiler. Moreover, making the third MST we can obtain a compiled compiler generator. [...] In his big paper [6] he referred to my result as "Turchin's theorem of double driving". That was in 1976."

Sec. 2.2, p. 10 (grep: `empirically found algorithms`):

> "In [42] I defined an algorithm of whistling for lazy supercompilation of nested function calls, and proved its termination. This algorithm was implemented in SCP-2 and worked very well, but only within its domain of applicability. It gave nothing for generalization of flat configurations, i.e. ones without nested function calls. In SCP-2 and SCP-3 we used several empirically found algorithms of generalizing flat expressions, but no termination theorems were proven."

Sec. 2.2, p. 10 (grep: `a too`, next line `willing generalization`):

> "A good generalization algorithm must find a balance between two extreme cases: a too willing generalization, which makes the resulting program interpretive and leaves it unoptimized; and a generalization postponed for too long so that the supercompilation process never ends."

Sec. 2.2, p. 12 (grep: `not yet tested in the computer`):

> "This algorithm was not yet tested in the computer, but I believe it will work well."

Sec. 2.4, p. 21 (grep: `by a factor of more than twenty`):

> "To make this system work, it was necessary to modify the implementation of Refal by adding a feature which was called a freezer, see [43]. In tests we could see that the use of metasystem jumping can lead to a very considerable speedups, sometimes by a factor of more than twenty."
