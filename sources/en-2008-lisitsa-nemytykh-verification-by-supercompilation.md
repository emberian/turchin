# Cited only: supercompilation as verification (Lisitsa, Nemytykh), SPSC, Glück 1991, and other items not fetched

STATUS: not obtained / cite only. This note records items the brief asked to be cited, plus pointers found while reading. Nothing here is quoted from the cited works themselves.

## Lisitsa and Nemytykh: verification by supercompilation

- Alexei P. Lisitsa, Andrei P. Nemytykh. "Verification as a parameterized testing (experiments with the SCP4 supercompiler)." *Programming and Computer Software* 33(1):14-23, 2007 (from memory, unverified).
- Alexei P. Lisitsa, Andrei P. Nemytykh. "Reachability analysis in verification via supercompilation." *International Journal of Foundations of Computer Science* 19(4):953-969, 2008 (from memory, unverified).
- Found on arXiv during this session and not fetched: "Verifying Programs via Intermediate Interpretation" (arXiv:1705.06738, 2017) and "Verification of Programs via Intermediate Interpretation" (arXiv:1708.09002, 2017); "Finite Countermodel Based Verification for Program Transformation (A Case Study)" (arXiv:1512.03859, 2015). Titles from the arXiv listing; authors (Lisitsa and Nemytykh) from memory, unverified.

Relevance to this lane: the "intermediate interpretation" papers supercompile an *interpreter* applied to an encoded program in order to verify the program, i.e. the first Futamura projection used for analysis, with SCP4. They are the nearest recent work to a two-level tower with a real supercompiler; they belong to the sibling (Refal/SCP4) lane.

## SPSC

Ilya Klyuchnikov, Sergei Romanenko. "SPSC: a simple supercompiler in Scala." PU'09 (International Workshop on Program Understanding), 2009 (from memory, unverified). Repository https://github.com/sergei-romanenko/spsc . Not fetched. See `en-2011-klyuchnikov-romanenko-mrsc.md`.

## Glück 1991

Robert Glück. "Towards multiple self-application." In *Proceedings of the Symposium on Partial Evaluation and Semantics-Based Program Manipulation (PEPM'91)*, ACM, 1991, pp. 309-320 (pages from memory, unverified). Covered by the sibling note `ru-1991-glueck-towards-multiple-self-application.md`; not fetched here. Cited in this lane's sources as the origin of the specializer projections (Glück-Jørgensen 1994) and for the role of metacode/metavariables in self-application (Glück-Sørensen 1996, reference [27]).

## Other pointers met while reading (not fetched)

- Erik Ruf, Daniel Weise. "On the specialization of online program specializers." *Journal of Functional Programming* 3(3), 1993 (from memory, unverified). JGS 1993 cites the technical-report form as [230] for "used a strong and large online specializer to specialize a weaker and simpler online specializer with respect to an interpreter". The prior art for quasi self-application of online specialisers.
- Torben Æ. Mogensen. "Self-applicable online partial evaluation of the pure lambda calculus." PEPM 1995 (from memory, unverified). Glück 2010 cites it as reference [15]: self-application succeeded but "the compilers were of the 'overly general' kind".
- Michael Sperber. "Self-applicable online partial evaluation." In *Partial Evaluation*, LNCS 1110, 1996 (from memory, unverified); cited by Glück 2010 as [19] for the "mixline" compromise.
- V-Mix (Glück 2010's references [5] and [9]; authors not visible in the text read; (from memory, unverified) M. A. Bulyonkov and D. V. Kochetov, and Glück's "A self-applicable online partial evaluator for recursive flowchart languages", 2012). Described by Glück 2010 as "a notable exception on the self-application of online specializers".
- Gavin Mendel-Gleason, Geoff Hamilton. Supercompilation for a variant of System F "proved to be correct using bisimulation" (as described by Klyuchnikov 2010, references [15] and [3] there); and Mendel-Gleason's PhD thesis "Types and verification for infinite state systems" (Dublin City University; listed in Krustev 2014's references). (from memory, unverified): the thesis contains a Coq development of cyclic proofs and their soundness, which would make it a fourth mechanised artefact in this area; it was not fetched and is not in the report's table of proved results except as a pointer.
- Ilya Klyuchnikov, Sergei Romanenko. "Certifying supercompilation for Martin-Löf's type theory." PSI 2014 (from memory, unverified). Krustev 2016 describes it: "a supercompiler producing not only a transformed program, but also a certificate proving the result is semantically equivalent to the input", implemented in Scala for a version of Martin-Löf type theory (see `en-2016-krustev-supercompiler-assisting-own-verification.md`). This is the translation-validation entry: the certificate is a proof term checked by a type checker (from memory: Agda). Not fetched.
- Robert Glück, Andrei Klimov, Antonina Nepeivoda. "Nonlinear Configurations for Superlinear Speedup by Supercompilation." META 2016. Fetched (`paperbin/gluck-klimov-nepeivoda2016-non-linear-configurations-superlinear-speedup.pdf` / `.txt`) but not analysed in this lane: it concerns speedup beyond the linear bound by allowing repeated variables in configurations (equality restrictions), not verification or self-application.
