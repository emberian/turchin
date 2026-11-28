# Klimov 2008/2009: The Java supercompiler JScp

STATUS: obtained (two papers; introductions and design sections read)

## Citations

1. Andrei V. Klimov. "An Approach to Supercompilation for Object-oriented Languages: the Java Supercompiler
   Case Study". In: Proc. First International Workshop on Metacomputation in Russia (META 2008),
   Pereslavl-Zalessky, 2008, pp. 43-53 (page range approximate, read off the proceedings headers).
   - Fetched from: http://meta2008.pereslavl.ru/accepted-papers/meta2008_issue.pdf
   - On disk: `paperbin/meta2008-proceedings-first-workshop-metacomputation-russia.pdf` and `.txt`
2. Andrei V. Klimov. "A Java Supercompiler and its Application to Verification of Cache-Coherence Protocols".
   PSI 2009, LNCS 5947, Springer, 2010, pp. 185-192 (volume and pages from memory, unverified).
   - Fetched from: http://pat.keldysh.ru/~anklimov/papers/2009-Klimov--A_Java_Supercompiler_and_its_Application_to_Verification_of_Cache-Coherence_Protocols.pdf
   - On disk: `paperbin/klimov2009-java-supercompiler-verification-cache-coherence-protocols.pdf` and `.txt`
3. Background essay, also saved: Анд. В. Климов, «Введение в метавычисления и суперкомпиляцию» (2008),
   `paperbin/klimov2008-introduction-to-supercompilation.pdf` and `.txt`.

## What it says that matters

- JScp (Andrei Klimov, Arkady Klimov, Artem Shvorin) supercompiles Java source to Java source. Design choices:
  residualise all operations on objects during supercompilation and clean up in a post-pass; "limited
  configuration analysis" that processes Java control statements one at a time with breadth-first unfolding;
  and, deliberately, **user control instead of an automatic whistle**: the user gives options and annotations.
- **No self-application of JScp is reported** in either paper. A grep of both texts for "itself",
  "bootstrap" and "Futamura" finds only a reference-list entry. JScp is used for verification (cache
  coherence protocols) and specialisation of small numeric code.
- The 2008 paper gives the hardware explanation of the whole history: memory sizes that sufficed for
  self-application of partial evaluators in the 1980s were "totally insufficient" for supercompilation.
- The 2008 Russian essay states the opposite expectation from Turchin 1986: that once the tools exist,
  self-application of metaprograms is "an easy process compared with the act of creating them". This is a
  statement of intent, not a report.

## Quotes

META 2008 abstract (grep: `based on the principle of user control`):

> "The construction of JScp is based on the principle of user control of the process of supercompilation rather than building a black-box automatic supercompiler."

META 2008, sec. 1 (grep: `were totally insufficient to do what we`):

> "The few megabytes of memory that were not available in the 70s and were enough in the mid to late 80s to achieve self-application of specializers based on the method of partial evaluation [5,11], were totally insufficient to do what we do now."

Klimov 2008 essay (`paperbin/klimov2008-introduction-to-supercompilation.txt`, grep: `это уже легкий процесс по сравнению с`):

> «Один раз создав достаточно универсальные инструменты, их можно применять к самим себе в различных комбинациях, получая новые эффекты. Самоприменение метапрограмм — это уже легкий процесс по сравнению с актом их создания.»

[Having once created sufficiently universal tools, one can apply them to themselves in various combinations,
obtaining new effects. Self-application of metaprograms is already an easy process compared with the act of creating them.]

Klimov 2008 essay, footnote 5 (grep: `была впервые найдена В.Ф. Турчиным`):

> «Формула порождения компилятора компиляторов путем двойного самоприменения специализатора была впервые найдена В.Ф. Турчиным, но так сложилось исторически, что она также причисляется к проекциям Футамуры, поскольку является их естественным продолжением.»

[The formula for generating a compiler of compilers by double self-application of a specialiser was first found
by V. F. Turchin, but historically it too is counted among the Futamura projections, being their natural continuation.]

(Klimov and Romanenko 2018 contradict this priority claim: Futamura gave s(s,s) in a 1973 report. See
`ru-2018-klimov-romanenko-superkompilyatsiya-osnovnye-printsipy.md`.)
