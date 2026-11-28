# Nemytykh 2008: On the place of supercompilation inside program specialization

STATUS: obtained (in the META 2008 proceedings volume)

## Citation

Andrei P. Nemytykh. "On the Place of Supercompilation inside Program Specialization". In: Proceedings of
the First International Workshop on Metacomputation in Russia (META 2008), Pereslavl-Zalessky,
July 2-5, 2008, pp. 131-144. ISBN 978-5-901795-12-5.

- Fetched from: http://meta2008.pereslavl.ru/accepted-papers/meta2008_issue.pdf (whole proceedings, 180 pp.)
- On disk: `paperbin/meta2008-proceedings-first-workshop-metacomputation-russia.pdf` and `.txt`
- Quotes join line breaks; the English is the author's.

## What it says that matters

This is the most explicit account, by a participant, of every self-application attempt in the Refal line
and where each one stopped. Section 4 is a system-by-system survey (SCP1 to SCP4).

- **SCP2, 1989 (Glück and Turchin).** A straight run of SCP2 on itself looped. They read the trace of the
  looping run, wrote by hand a finite set of basic configurations for each of a few simple tasks,
  **removed the generalisation algorithm from SCP2**, and fed the basic sets in as input. With that, SCP2
  completed the tasks. Nemytykh's summary: only the decidable part of the problem (no approximating
  generalisation) was solved. His reference for this is the two-page ISSAC'90 abstract by Glück and Turchin.
- **Abramov and Gurin, 1992.** Unfinished supercompiler for a Lisp-data model language; the obstacle named
  is the construction of output formats of intermediate functions.
- **Glück-Klimov 1993 supercompiler** (S-Graph): assumes termination, has no generalisation.
- **SCP3, 1993-94.** Object language restricted to flat Refal precisely to get automatic self-application;
  SCP3 itself written in full Refal and translated to flat Refal before self-application; crucial addition
  was the extended parameter typing (elevation). Result: fully automatic self-application "on a number of
  simple self-application tasks". The flat-configuration generaliser "did not have a firm theoretical basis".
- **SCP4, 1999-2003.** Full Refal-5. The survey lists its new algorithms (on-line output formats) and does
  NOT claim self-application of SCP4.
- Sec. 3 gives his diagnosis of why on-line self-application is hard: the upper copy sees every pass the
  lower copy makes over its data trying to tell static from dynamic; each such pass is a loop that in
  general cannot be recognised as doing nothing, so it stays in the residual program and can raise its
  time complexity. He also notes that Jones-style and Romanenko-style self-application solved
  `mix(mix_ann(p_ann, x, y))`, with binding-time analysis done beforehand, not the "classical" task.
- He cites Jones (MIX ten years later, 1995) for the size of the first on-line `mix(mix(p0))` residual:
  five hundred pages for a three-line `p0`. (Secondary report; check Jones 1995 before relying on it.)

## Quotes

Sec. 4, p. 138 (grep: `works ad hoc`):

> "The generalization algorithm implemented in the SCP2 works ad hoc and, as a consequence, a human help is needed for the algorithm, if one wants to obtain more or less interesting transformations."

Sec. 4, p. 139 (grep: `looping SCP2 self-application`):

> "The first actual attempt of self-application of a supercompiler was done in the 1989-th. A set of parameterized configurations of a program p being specialized is said to be a basic configurations' set if the p can be described in terms of the parameterized configurations. Finite sets of the basics configurations for a number of concrete simple tasks of self-application were manually constructed as a result of studying the trace of looping SCP2 self-application. These basic configurations' sets guaranteed termination of the supercompiler SCP2 running on the given tasks and not using any generalization algorithm. The generalization algorithm was withdrawn from the SCP2 with the goal to achieve self-application. The basic configurations' sets corresponding to the chosen simple self-application tasks were given as inputs to the SCP2. As a consequence, the SCP2 succeed in the self-application tasks. A paper describing these experiments saw light in the 1990-th [8]. Thus, the algorithmic decidable part (i.e. without the approximating generalization algorithm) of the simple specialization tasks per se was solved."

Sec. 4, p. 139 (grep: `constructing output formats of the`):

> "In the 1992-nd S. M. Abramov and R. F. Gurin (other Turchin's students) made a similar unfinished attempt for a simple model programming language working with the LISP data. The main hindrance, which they were not able to overcome, was development of an algorithm constructing output formats of the intermediate functions being constructed during supercompilation."

Sec. 4, pp. 139-140 (grep: `completely automatic SCP3 self-application`):

> "The experience of manual constructing the basic configuration's set in the experiments on self-application of the SCP2 made it clear that on the way of completely automatic self-application of supercompilers we are facing with many difficult problems. In the 1993-rd, V. F. Turchin decided to restrict the subject language of his supercompiler to a "flat" algorithmic complete fragment of REFAL-5. [...] The main goal in developing such a supercompiler transforming "flat" programs was achievement of its completely automatic self-application. Here the SCP3 itself was developed in the terms of the whole REFAL. It was supposed that before self-application the SCP3's sources have to be translated in the flat REFAL. [...] In the 1994-th, it became possible to achieve completely automatic SCP3 self-application on a number of simple self-application tasks. Thus the long standing open question on the principal possibility of self-application of a specializer constructed on the base of the supercompilation methods was positively closed."

Sec. 4, p. 140 (grep: `did not have a firm theoretical basis`):

> "The algorithm generalizing the flat configurations still did not have a firm theoretical basis, although it did work completely automatically."

Sec. 3, p. 134 (grep: `rather than the original classical self-application task`):

> "The Jones' group, as well as S. A. Romanenko, solved the following task mix(mix_ann(p_ann_0, x, y)) rather than the original classical self-application task. The solved task is substantially simpler as compared with the classical one: both copies of mix perform only the second stage of transformation and do nothing concerning the bi[n]ding time analysis."

Sec. 3, pp. 134-135 (grep: `will be observed by the transforming copy`):

> "Each such a processing gives a loop, which, in general case, can not be automatically recognized even if it works without any consequences, not doing transformations, but only looking for a property such that the program p does not satisfy the property. Hence, in general case, this loop will be presented in the residual program and will increasing the time complexity of the residual program. In any attempt of such self-application the data processings trying to separate (recognize) the static data from the dynamic ones will be observed by the transforming copy of the specializer. That essentially complicates its logic (as compared with the offline approach). Algorithmically undecidable and decidable parts of the logic are not separated at all."

Sec. 3, p. 133 (grep: `was five hundred`):

> "In the 1995-th [11] N. D. Jones wrote that the length of the residual program obtained as a result of a simplest task of self-application mix(mix(p0, x, y)) of mix with respect to a given three-line program p0(x,y) was five hundred pages."

Sec. 4, p. 140 (grep: `without any restriction imposed on the language`):

> "A long-continued research (under supervision by V. F. Turchin) of the author (of this paper) resulted in development and implementation of an experimental supercompiler SCP4 (1999-2003) for a real programming language REFAL-5. In other words, without any restriction imposed on the language."

## Reading for the lane

The failure mode Nemytykh names is specific and checkable: "identity passes" of the lower supercompiler
over data of unknown size survive as loops in the residual program. His later work (output formats,
recognition of "syntactic monomials", i.e. partial identity functions) is aimed at exactly that; see
`ru-1998-nemytykh-superkompilyatsiya-progonki.md` and `ru-2007-nemytykh-superkompilyator-scp4-kniga.md`.
