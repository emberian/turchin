# Nemytykh, Pinchuk, Turchin 1996: A Self-Applicable Supercompiler

STATUS: obtained (author preprint, 20 pages; not the LNCS pagination)

## Citation

Andrei P. Nemytykh, Victoria A. Pinchuk, Valentin F. Turchin. "A Self-Applicable Supercompiler".
In: O. Danvy, R. Glück, P. Thiemann (eds.), Partial Evaluation (Dagstuhl seminar, February 1996),
LNCS 1110, Springer, 1996, pp. 322-337.

- Fetched from: http://refal.botik.ru/library/Nemytykh-Pinchuk-Turchin_A_Self-Applicable_Supercompiler_(LNCS_vol_1110,_1996,_pp_322-337).pdf
  (same text also at http://ftp.botik.ru/pub/local/APP/self-appl.ps.gz)
- On disk: `paperbin/nemytykh-pinchuk-turchin1996-a-self-applicable-supercompiler.pdf` and `.txt`
- Page numbers below are the preprint's own (1-20).
- The `.txt` lost the fi/fl ligatures ("at Refal" = "flat Refal", "rst" = "first", "di cult" = "difficult").
  The extraction also dropped some semicolons and bracket characters. In the quotes ligatures and
  that punctuation are restored; line breaks and end-of-line hyphens are joined; nothing else is changed.
  Grep phrases are chosen from stretches without ligatures.

## What it says that matters

- The system is SCP3 (the paper just says "Scp"). Object language: **flat Refal**, a first-order
  subset of Refal in which the right side of a sentence is either a passive expression or exactly
  one function call with a passive argument (no nested calls). Left sides are rigid patterns
  (no two e-variables on one bracket level, no repeated e-variable). Data are Refal expressions:
  sequences with associative concatenation plus parenthesised subtrees.
- The supercompiler itself is NOT written in flat Refal. It is 302 sentences of extended Refal,
  translated by hand to strict Refal (347 sentences), then automatically flattened (499 sentences).
  Flattening is a CPS-like transformation: each function gets an extra first argument holding the
  stack of deferred calls as data, and a function `Pop` unwinds it. So the call stack of the
  object program becomes an ordinary parameter of a flat configuration.
- Configurations and programs are transformed as **pattern-matching graphs**: trees whose edges
  carry contractions (`v -> P`, variable narrowed to a pattern), assignments (`E <- v`) and
  restrictions (negative contractions, which make sibling branches independent of sentence order).
- Metacode (Table 2): symbols map to themselves, `s.i` to `('s' i)`, `e.i` to `('e' i)`,
  `(E)` to `('*' {E})`, `<E>` to `('!' {E})`, homomorphic over concatenation. Variables that
  must be supplied one level higher are "elevated" and are written with a bullet in the MST scheme.
- Metasystem jumps (from the companion report, Turchin-Nemytykh 1995): whenever the upper level
  would have to interpret a ground lower-level call, control is passed down for direct evaluation
  (the Refal-5 "freezer"), and passed back up when an unknown blocks the step.
- What was actually run under self-application (Tests 2-4) is always the three-level scheme
  `<Scp2 ... <Scp1 ... <Fab ...>>>` where `Fab` is the two-function, four-sentence program that
  replaces `a` by `b` in a string. Scp2 is the extended-Refal source; Scp1 is the 499-sentence
  flat version of the same algorithm. Test 2: no free variable anywhere (Scp2 produces a program
  that prints Scp1's output). Test 3: the first symbol of Fab's argument is elevated to Scp1's
  level, so the residual of Scp2 is a function of one symbol that returns one of two programs.
  Test 4: the whole argument of Fab is elevated; Scp1 is then a function of the input string and
  the residual program is a 4-sentence copy of `Fab1` that returns a metacoded "program that
  outputs the answer", plus one extra sentence producing `Z` (failure) for inputs with parentheses.
- **No interpreter was put at the bottom of a self-application scheme.** There is no
  `Scp(Scp, Int)` (second Futamura projection, a compiler) and no `Scp(Scp, Scp)` in this paper.
  The first projection is exercised separately (Test 1: `Scp(Int, Fab)` gives back Fab;
  Tests 5-6: lazy interpreter and inverse interpreter).
- No timings and no residual-program sizes are given in the paper (timings are in the 1994
  "Friends" letter: 1 s, 3 s, 23 s; see `ru-1994-turchin-nemytykh-friends-to-letter.md`).
- Stated limits: the system "is still under debugging"; the level-0 programs are small; the
  authors name generalisation as the part needing tuning. The generalisation algorithm of this
  system is not described in the paper at all.

## Quotes

Abstract, p. 1 (grep: `Three features distinguish it`):

> "Supercompilers that have been in existence up to now (see [12], [13]) were not self-applicable: this is a more difficult problem than self-application of a partial evaluator, because of the more intricate logic of supercompilation. In the present paper we describe the first self-applicable model of a supercompiler and present some tests. Three features distinguish it from the previous models and make self-application possible: (1) The input language is a subset of Refal which we refer to as flat Refal. (2) The process of driving is performed as a transformation of pattern-matching graphs. (3) Metasystem jumps are implemented, which allows the supercompiler to avoid interpretation whenever direct computation is possible."

Footnote 1, p. 2 (grep: `Some steps in this direction`):

> "Some steps in this direction, though, were reported in [8]."

([8] is Glück and Turchin, "Experiments with a Self-applicable Supercompiler", CCNY Technical Report, 1989.)

Sec. 2, p. 3 (grep: `partly manual`):

> "We wrote the programs constituting the supercompiler in extended Refal. For self-application we first translate the supercompiler from extended Refal into strict Refal; this translation can be fully automatic, but in our tests it was partly manual. Then the text in strict Refal is automatically converted into flat Refal: first in the sentential form (for debugging), and then, finally, in the graph form, in which it becomes an object program for the higher level supercompiler."

Sec. 2, p. 6 (grep: `not a separate structure`):

> "The advantage of our present approach is that the stack is not a separate structure, but just one of the parameters. It can be treated as other parameters, which is causes considerable simplification."

Sec. 4, p. 8 (grep: `speed-up factor of more than 20`):

> "Thus, whenever f_{n+1} is to evaluate (partially) f_n, control is first passed to f_n for a direct evaluation, as far as possible. When no step can be made because of unknown values of variables, control is passed back to f_{n+1} for driving. Examples in [15] show that metasystem jumping may result in a speed-up factor of more than 20."

Sec. 5.2, pp. 11-12 (grep: `its volume: 302`; in the txt the number is split as `302 sen-` / `tences`):

> "The supercompiler Scp at the top level of the MST-schemes in self-application is denoted as Scp2. It was written in extended Refal; its volume: 302 sentences. It was manually translated into strict Refal; the volume became 347 sentences. Then it was automatically translated into a flat form (499 sentences), which then was used as Scp1, to which Scp was applied. Thus, Scp1 and Scp2 represent the same algorithm written in two versions of Refal. We could use Scp1 in the place of Scp2 to have "very strict" self-application, but we used Scp2 for the convenience of testing."

Sec. 5.2, p. 12 (grep: `This is a correctness check`):

> "This is a correctness check. All work is done by Scp1, with Scp2 as a simple supervisor."

Sec. 5.4, p. 15 (grep: `hardly manageable by a human user`):

> "Here Conf is one of the configurations in the supercompilation of Scp1 by Scp2. It is big and hardly manageable by a human user. When Scp2 works on Scp1 it finds recurrent configurations, which become new recursive functions. Conf is such (and the only) configuration."

Sec. 5.4, p. 15 (grep: `much more`, near `ideally, as`):

> "As for Scp2, it outputs a program which is equivalent to Scp1, i.e. it does the same thing, but much more efficiently; ideally, as efficient as the function Fab itself outputs i[t]s value."

Sec. 5.7 Conclusion, p. 18 (grep: `Sure`, next line `enough, the zero-level programs`):

> "Our tests show that a supercompiler can be self-applicable. The important thing here is not, of course, just to apply it to itself and obtain some target program; this program must be a good, efficient program. We gave examples of such non-trivial transformations. A big program (Scp) is applied to a big program (Scp itself or a non-standard interpreter) and produces a small residue, which is the desired solution to the problem. Sure enough, the zero-level programs in these tests are still small, not big, but we believe that this is a matter of some technical details: eliminating bugs and fine-tuning some of the algor[i]thms, such as generalization."

Sec. 5 opening, p. 11 (grep: `still under debugging`):

> "Our system is still under debugging, but we can, already, show a few interesting tests."

## Reading for the lane

The self-application achieved here is `Scp(Scp(Fab, ·))` with different binding-time splits of
Fab's argument. In Futamura terms it is the specialisation of the supercompiler with respect to
a fixed tiny object program, not with respect to an interpreter. The residual in Test 4 is good
(a loop of the same shape as Fab1), which shows that Scp2 removed the whole of Scp1's driving and
folding machinery for this input. Nothing in the paper shows that the same happens when Scp1's
static input is a real interpreter, and the paper says so itself ("zero-level programs ... are
still small").
