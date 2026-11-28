# Nemytykh, Pinchuk 1996: Program transformation with metasystem transitions: experiments with a supercompiler

STATUS: obtained (author PostScript, 12 pages; abstract, sec. 3 and the test headings read)

## Citation

Andrei P. Nemytykh, Victoria A. Pinchuk. "Program Transformation with Metasystem Transitions: Experiments
with a Supercompiler". In: Perspectives of System Informatics (PSI '96), LNCS 1181, Springer, 1996, pp. 249-260.
(Pages from memory, unverified; the DOI suffix is 3-540-62064-8_21.)

- Fetched from: http://ftp.botik.ru/pub/local/APP/meta-trans.ps.gz
- On disk: `paperbin/nemytykh-pinchuk1996-program-transformation-with-metasystem-transitions-experiments.pdf` and `.txt`
- The `.txt` lost fi/fl/ff ligatures; restored in quotes. Line breaks joined.

## What it says that matters

- Same supercompiler as the self-application paper (SCP3, flat Refal), used the other way round: not
  `Scp(Scp, ...)` but `Scp(Int, P)` with a deliberately "clever" interpreter in the middle (Turchin's 1993
  JFP idea): an unfolding interpreter, a lazy interpreter of strict Refal, an inverse interpreter.
- The one technical fact that matters for self-application: between the Dagstuhl paper and this one the
  **whistle and generalisation were replaced**, and the new whistle is stated to have **no termination
  guarantee**. So in 1996 the group was still changing the generaliser of the self-applicable system, and
  had traded termination for better residual programs.
- All tests are stated to be fully automatic with one fixed whistle/generalisation setting.
- No self-application test in this paper.

## Quotes

Sec. 1 (grep: `in one point. This point is a`):

> "The present version of Scp differs from the one presented before [22], [23] in one point. This point is a whistle and generalization. Whistle is a method to stop the unfolding looking for a possible cycle. Generalization is a method to find the most specific generalization of terms seen in the unfolding with the purpose to manage the cycle. In contrast with [22], [23], our whistle has no a termination property for all programs to be transformed."

Sec. 3.1 (grep: `no adjustments have been done. All the tests`):

> "We want to stress that our tests were run in a completely automatic fashion; no adjustments have been done. All the tests were run with the same whistle and generalization."
