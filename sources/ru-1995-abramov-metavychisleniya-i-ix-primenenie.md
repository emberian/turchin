# Abramov 1995: Метавычисления и их применение (book and dissertation)

STATUS: book not obtained; the dissertation's author abstract (автореферат) obtained and read in part

## Citations

1. С. М. Абрамов. «Метавычисления и их применение». М.: Наука. Физматлит, 1995. (Publisher from memory, unverified.) Not obtained.
2. С. М. Абрамов. «Метавычисления и их применения». Автореферат диссертации на соискание учёной степени
   доктора физико-математических наук, ИПС РАН, Переславль-Залесский (defended April 1996 according to the
   author's home page http://www.botik.ru/~abram/). 34 pp. Title page not on disk (it is in a separate file); the text starts at "I. Общая характеристика проблемы".
   - Fetched from: http://ftp.botik.ru/pub/local/Sergei.Abramov/book.appndx/auto-review/a-ps.zip (one PostScript file)
   - On disk: `paperbin/abramov1995-avtoreferat-metavychisleniya-i-ix-primeneniya.pdf` (converted with ps2pdf),
     `.ocr.txt` (tesseract; the PS fonts are bitmaps, so OCR was needed). Formulas are garbled in the OCR.
3. Also saved: С. М. Абрамов, «Метавычисления и логическое программирование» (1988),
   `paperbin/abramov1988-metavychisleniya-i-logicheskoe-programmirovanie.pdf`, `.ocr.txt` (not read).

## What was tried for the book

- The author's page links only the dissertation directory
  (http://ftp.botik.ru/pub/local/Sergei.Abramov/book.appndx/dissertation/), which holds the 287-page
  dissertation as emTeX DVI with PCX figures and as HP LaserJet printer files. Not downloaded: converting it
  needs the CyrTUG LH fonts. The directory `book.appndx/mc_and_appls.zip` holds the book's program
  appendix (files `scp.gs`, `SCP2.GS`, `mp.gs`, ...; Gofer sources, as far as we can tell from the extension, unverified), listed but not unpacked into paperbin.

## What the abstract says that matters

- Object language TSG ("a simple, compact, algorithmically complete" flat functional language over
  S-expression-like data, derived from the S-Graph of Glück and Klimov 1993). All constructions are done
  for TSG and are stated to depend on a short list of its properties.
- Content by chapter: (1) TSG and its interpreter; (2) representation of sets of data (classes, with
  restrictions); (3) process trees and driving; (4) neighbourhood analysis; (5) neighbourhood testing;
  (6) the universal resolving algorithm (inversion by driving); (7) inverse programming; (8) non-standard
  semantics and their efficient implementation by specialisation.
- Chapter 8 derives "projections" for a semantics modifier `m`: generator of non-standard interpreters,
  generator of such generators, and the corresponding compiler-side tools, by repeatedly applying the
  defining property of a specialiser `s` written in its own language. These are schemes (equations).
  The abstract does not report running a self-applied supercompiler for them.
- The abstract dates the first practical Futamura-Turchin specialisation to the Jones group and treats
  partial evaluation as a deliberate simplification of Turchin's approach.
- Nemytykh 2008 adds two facts about Abramov's work: an unfinished 1992 supercompiler with Gurin for a
  Lisp-data language (stopped at output formats), and that the 1995 book gives a generalisation algorithm
  for the negative part of configurations in unit-size terms. See `ru-2008-nemytykh-place-of-supercompilation.md`.

## Quotes

p. 1 (grep: `в последнее время появились первые реализации су-`):

> «Главные усилия большинства работ по метавычислениям были направлены на разработку суперкомпилятора. Эти усилия оказались плодотворными — в последнее время появились первые реализации суперкомпилятора, демонстрирующие на практике нетривиальные примеры метавычислений, принципиальная осуществимость которых была показана еще в первых работах по метавычислениям.»

[The main effort of most work on metacomputation was directed at developing a supercompiler. This effort has
proved fruitful: recently the first implementations of a supercompiler have appeared that demonstrate in
practice non-trivial examples of metacomputation whose feasibility in principle was shown in the earliest work.]

p. 2 (grep: `ализацию программ по схемам Футамуры-Турчина`):

> «Во многих случаях методы, развиваемые в данных работах, являлись осознанными и, как правило, значительными (качественными) упро[щ]ениями подхода В.Ф.Турчина. Это позволило авторам данных работ первыми выполнить на практике специализацию программ по схемам Футамуры-Турчина (результат группы Нила Джонса, DIKU, Дания, 1987 г.).»

[In many cases the methods developed in those works were conscious and, as a rule, significant (qualitative)
simplifications of Turchin's approach. This allowed their authors to be the first to carry out in practice
program specialisation by the Futamura-Turchin schemes (the result of Neil Jones's group, DIKU, Denmark, 1987).]
