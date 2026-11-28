# Glück, Turchin 1989/1990: Experiments with a self-applicable supercompiler (SCP-2)

STATUS: not obtained

## Citations

1. Robert Glück, Valentin F. Turchin. "Experiments with a Self-applicable Supercompiler". Technical Report,
   City College of the City University of New York, 1989. (Cited in this form as reference [8] of
   Nemytykh-Pinchuk-Turchin 1996 and reference [6] of Nemytykh-Pinchuk PSI 1996.)
2. Robert Glück, Valentin F. Turchin. "Application of metasystem transition to function inversion and
   transformation". In: Proc. ISSAC '90, ACM Press, 1990, pp. 286-287. (This two-page abstract is what
   Nemytykh 2008 cites for the SCP-2 self-application experiments.)

## What was tried

- One Kagi query for the report title returned only citations of it (Springer reference lists, Google
  Scholar entry with no file, Ruf's 1993 JFP paper citing it). No copy on refal.botik.ru/library,
  pat.keldysh.ru/~roman/refal, pat.keldysh.ru/~anklimov, or ftp.botik.ru/pub/local/APP.
- The ISSAC '90 abstract is on the ACM Digital Library, which returned HTTP 403 to a plain fetch.
- Not tried: writing to the authors; a CCNY library request.

## What is known about it from texts on disk

Three first- or second-hand statements, all quoted from files in paperbin.

Turchin 1996 (`paperbin/turchin1996-metacomputation-metasystem-transitions-plus-supercompilation.txt`,
grep: `of SCP-2 in some simple cases`):

> "We managed to achieve self-application of SCP-2 in some simple cases, but it became clear that a thorough overhaul of the supercompiler is needed."

Nemytykh-Pinchuk-Turchin 1996, footnote 1 (`paperbin/nemytykh-pinchuk-turchin1996-a-self-applicable-supercompiler.txt`,
grep: `Some steps in this direction`):

> "Some steps in this direction, though, were reported in [8]."

Nemytykh 2008 (`paperbin/meta2008-proceedings-first-workshop-metacomputation-russia.txt`, p. 139,
grep: `The generalization algo-`, continuing `rithm was withdrawn from the SCP2`):

> "Finite sets of the basics configurations for a number of concrete simple tasks of self-application were manually constructed as a result of studying the trace of looping SCP2 self-application. These basic configurations' sets guaranteed termination of the supercompiler SCP2 running on the given tasks and not using any generalization algorithm. The generalization algorithm was withdrawn from the SCP2 with the goal to achieve self-application."

So, as far as the on-disk evidence goes: SCP-2 applied to SCP-2 on a few simple tasks; the automatic run did
not terminate; termination was obtained by supplying hand-made basic configurations and disabling
generalisation. Which object programs were at the bottom, sizes and times are unknown to us. Everything
beyond the three quotes is (from memory, unverified).
