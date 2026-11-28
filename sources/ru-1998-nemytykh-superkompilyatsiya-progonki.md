# Nemytykh 1998 (annotated 2013): Суперкомпиляция прогонки (эксперимент с суперкомпилятором SCP4)

STATUS: obtained (84-page scan of an annotated printout; only the cover note is prose)

## Citation

А. П. Немытых. «Суперкомпиляция прогонки (эксперимент с суперкомпилятором SCP4)» / A. P. Nemytykh.
"Supercompilation of the Driving (An Experiment with the Supercompiler SCP4)". Printout dated 6-7 September 1998,
Program Systems Institute RAS, with a cover note in Russian and English dated 03.12.2013. Unpublished; listed
on the SCP4 literature page as "Supercompilation of the Driving (An Experiment with the Supercompiler SCP4), 1998".

- Fetched from: http://refal.botik.ru/library/Nemytykh_SCP4-self-driving-06-09-1998.djvu
- On disk: `paperbin/nemytykh1998-scp4-self-driving.djvu`, converted `paperbin/nemytykh1998-scp4-self-driving.pdf`,
  OCR text `paperbin/nemytykh1998-scp4-self-driving.ocr.txt` (page markers `=== PDF PAGE n ===`).
- Pages 4-84 are a line-printer listing of the residual program with handwritten marginal notes. The OCR of
  those pages is mostly noise and is not quoted. Only the cover note (PDF pages 1-3) is quoted.
- Quotes join line breaks; OCR slips corrected in square brackets.

## What it says that matters

- This is the only documented self-application experiment with **SCP4**, and its author calls it
  "partial self-application" (in quotation marks, his own).
- What was applied to what: a working intermediate release of SCP4 supercompiled **one subprogram of
  SCP4**, the one implementing driving (the meta-extension of a Refal-5 interpreter), in "general position":
  all arguments of the driving routine were parameters (unknown). So it is `SCP4(Drive_SCP4(x, ...))` with
  nothing static: not a Futamura projection, no interpreter or program was fixed. It measures what SCP4 does
  to its own inner loop when it knows nothing.
- Duration: started 09:38:40 on 6 September 1998, ended 06:31:30 on 7 September 1998 (Moscow time),
  that is 20 h 53 min. The machine is not stated.
- Output: a residual program P whose listing fills about 80 printed pages. The log lines that the OCR
  reads cleanly (PDF page 4) show generated function names up to `F25250` ("Function F25250 was built from
  DECMPEXP") and running counters in the tens of millions. These are read off the listing, not figures
  stated by the author, and the later pages are not legible in OCR.
- Consequence, in the author's words: analysing P forced the design of new algorithms, two named:
  (1) on-line construction of **output formats** of the folded components of the tree; (2) recognition of
  a class of **partial identity functions**. Both became core SCP4 features (book chapters on output
  formats and "syntactic monomials").
- It does not report that P was run or how fast it was.
- The same note asserts that SCP4 is the only supercompiler for unrestricted Refal-5, written in Refal-5,
  and that no model supercompiler implements Turchin's stack-loop algorithm.

## Quotes

Russian cover note, PDF p. 1 (grep: `частичному самоприменению`):

> «SCP4 был разработан и реализован автором данной заметки под руководством В.Ф. Турчина в конце 1990-х — в начале 2000-х годов. В процессе активной работы над реализацией суперкомпилятора SCP4 автором был произведен эксперимент "по частичному самоприменению" рабочей версии [SCP4]. В этом эксперименте ре[ш]алась задача суперкомпиляции подпрограммы суперкомпилятора SCP4, реализующей алгоритм прогонки (метарас[ш]ирения интерпретатора рефала-5) в об[щ]ем положении, когда вхо[д]ные аргументы прогонки полностью параметризованы (неизвестны).»

[SCP4 was designed and implemented by the author of this note under V. F. Turchin's supervision in the late
1990s and early 2000s. During active work on the implementation the author carried out an experiment "in
partial self-application" of a working version of SCP4. The task was to supercompile the subprogram of SCP4
that implements the driving algorithm (a meta-extension of the Refal-5 interpreter) in general position,
with the input arguments of driving fully parameterised (unknown).]

Russian cover note, PDF p. 1 (grep: `выходных форматов компонент факторизации`):

> «Анализ результата (остаточной программы Р), построенного суперкомпилятором SCP4, привел автора к необходимости разработки нескольких принципиально новых (на момент разработки SCP4) алгоритмов суперкомпиляции. Отметим два из них: построение по ходу (on-line) основного алгоритма суперкомпиляции выходных форматов компонент факторизации дерева развертки преобразуемой программы и распознавания некоторого класса частично тождественных функций.»

[Analysis of the result (the residual program P) built by SCP4 led the author to the need to develop several
supercompilation algorithms that were new in principle at the time. Two of them: on-line construction, during
the main algorithm, of the output formats of the factorisation components of the unfolding tree of the
program being transformed; and recognition of a certain class of partial identity functions.]

English cover note, PDF p. 3 (grep: `a partial selfapplication`):

> "In the course of active development of the implementation this author experimented with "a partial selfapplication" of an intermediate SCP4 release. In the experiment the supercompiler SCP4 was supercompiling a selfsubprogram encoding the driving algorithm (i.e. a meta-extension of an interpreter of refal-5). The subprogram was being supercompiled when its arguments were completely unknown (parameterized)."

English cover note, PDF p. 3 (grep: `was started at 09:38:40`):

> "Below we give the complete version of the residual program P. It includes original author remarks/com[m]ents, which were the source of the necessity of developing the new algorithms. The experiment being discussed was started at 09:38:40 September 6 and ended at 06:31:30 September 7, 1998 (Moscow time)."

English cover note, PDF p. 3 (grep: `is not realized`):

> "The fundamental Turchin's algorithm approximating the concept of a loop during the unfolding of function stacks, the sizes of which are not uniformly bounded on the size of the input data of the program being transformed, is not realized at all in all of the model supercompilers."

Russian cover note, PDF p. 1 (grep: `без`, next line `каких бы то ни было ограничений`):

> «SCP4 — первый и единственный (на данный момент — 03.12.2013) экспериментальный суперкомпилятор для реального языка программирования рефал-5 (без каких бы то ни было ограничений [на] язык). Рефал-5 также является языком реализации суперкомпилятора SCP4.»

[SCP4 is the first and (as of 03.12.2013) the only experimental supercompiler for the real programming
language Refal-5, with no restrictions on the language whatsoever. Refal-5 is also the implementation
language of SCP4.]
