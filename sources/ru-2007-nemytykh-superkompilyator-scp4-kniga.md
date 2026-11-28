# Nemytykh 2007: Суперкомпилятор SCP4: общая структура (book), and the 2008 thesis abstract

STATUS: obtained (scanned book, 151 PDF pages; text is our own tesseract OCR)

## Citations

1. А. П. Немытых. «Суперкомпилятор SCP4: общая структура». М.: Издательство ЛКИ (URSS), 2007. 152 с.
   - Fetched from: http://refal.botik.ru/library/Nemytykh_Supercompiler-SCP4-General-Structure_in-Russian_2007_151-pages.pdf
   - On disk: `paperbin/nemytykh2007-superkompilyator-scp4-obshchaya-struktura.pdf`. Use the `.ocr.txt`
     (rus+eng OCR, markers `=== PDF PAGE n ===`; printed page = PDF page - 1). The `.txt` beside it is the
     scan's embedded text layer and is too corrupt to grep.
2. А. П. Немытых. «Специализация функциональных программ методами суперкомпиляции». Автореферат диссертации
   на соискание учёной степени кандидата физико-математических наук, 05.13.17. Переславль-Залесский (2008, date from the directory listing; unverified).
   - Fetched from: http://www.botik.ru/pub/local/scp/nemytykh/referat_phd.pdf
   - On disk: `paperbin/nemytykh2008-avtoreferat-superkompilyator-scp4.pdf` and `.txt` (born-digital, clean text)

Quotes join line breaks; OCR slips corrected in square brackets.

## What it says that matters

- SCP4: object language is full Refal-5; implementation language is Refal-5 (about 19,500 lines / 800 KB
  according to the English paper, see `ru-2003-nemytykh-scp4-general-structure.md`).
- Whistle on stacks: the "Obninsk condition" (book sec. 5.3.1.1), Turchin's stack relation
  `Previous = PrevTop; Context`, `Current = CurrTop; Middle; Context` with `PrevTop` and `CurrTop` equal as
  sequences of function names modulo creation times. On arguments: generalisation of parameterised
  expressions plus negative restrictions.
- Chapter 15 ("Поднятие параметра. О синтаксисе входных точек") is where self-application is discussed.
  It restates Turchin's MST schemes as a two-dimensional input language for SCP4, with `!` marking where
  an elevated parameter's value lands, and introduces **parameter subtypes** `type_i.n` (the i-th subtype has
  as its domain the i-fold metacode image of the base domain; this is SCP3's elevation made part of the
  parameter language). Driving and folding are refined to respect subtypes; when generalising, the subtype of
  the result is the minimum of the subtypes.
- Scheme (II) on p. 89 writes down "one of the many self-application tasks":
  `<SCP4 ... <SCP4 e.Prog ... <Int e.data ...>>>` with sources `SourceSCP4` and `SourceInt`, i.e. the second
  Futamura projection by SCP4. **The book only poses it; no run of scheme (II) is reported.**
- Section 15.3 works through "the simplest self-application task" on paper: specialising an interpreter
  function `IntLC` that scans a configuration for the leftmost innermost call. For an elevated `e.data` the
  scan is a loop over data of unknown size that changes nothing (a partial identity). Without subtypes plus
  recognition of syntactic monomials, that loop stays in the residual program. The claim is conditional:
  without these two tools acceptable residual programs cannot be expected in self-application tasks.
- Chapter 16 specialises a self-interpreter of a Refal subset with SCP4 (first projection) and calls this
  "a step toward self-application of our supercompiler (in one form or another)".
- The thesis abstract's claims about self-application are of the same kind: the algorithms "may be useful"
  for the classical self-application tasks and "can be used" to lower the time complexity of the result of
  self-application. It claims that SCP4 is the first fully automatic supercompilation-based specialiser.
  It does not claim that SCP4 was self-applied.

## Quotes (book)

p. 76 (grep: `задачи самоприменения суперкомпилятора (см. 15.3)`):

> «Удаление синтаксических мономов является частью интересной задачи самоприменения суперкомпилятора (см. 15.3).»

[Removal of syntactic monomials is part of the interesting task of self-application of the supercompiler (see 15.3).]

p. 89 (grep: `Одна из многочисленных задач самоприменения`):

> «Одна из многочисленных задач самоприменения может быть описана так: [схема (II)] Схема (II) описывает задачу преобразования суперкомпилятором SourceSCP4 (вторая строка) языка, семантика которого описана интерпретатором SourceInt, в РЕФАЛ-5.»

[One of the many self-application tasks can be described as follows: [scheme (II)]. Scheme (II) describes the
task of translating, by the supercompiler SourceSCP4 (second line), a language whose semantics is given by
the interpreter SourceInt, into Refal-5.]

pp. 89-90 (grep: `не смогли бы корректно поставить эту задачу`):

> «Заметим, что без «поднятия» параметра (посредством !) мы не смогли бы корректно поставить эту задачу, ибо с точки зрения преобразуемого SourceSCP4, e.Prog есть фиксированная константа, по которой ведётся специализация; а e.data — параметр, который изменяется.»

[Note that without "raising" the parameter (by means of !) we could not pose this task correctly, because
from the point of view of the SourceSCP4 being transformed, e.Prog is a fixed constant with respect to which
specialisation is done, while e.data is a parameter that varies.]

p. 93 (grep: `невозможно ожи`):

> «Рассмотрим на простейшей задаче самоприменения каким образом работает описанная нами подтипизация в паре с механизмом распознавания синтаксических мономов. Пример, который мы собираемся рассмотреть здесь, показывает, что без использования этих двух инструментов невозможно ожидать приемлемых по оптимальности свойств остаточных программ в столь притягательных задачах самоприменения»

[Let us see on the simplest self-application task how the subtyping we described works together with the
mechanism for recognising syntactic monomials. The example shows that without these two tools one cannot
expect acceptably optimal residual programs in such attractive self-application tasks.]

pp. 93-94 (grep: `останутся в соответствующих компонентах факторизации`):

> «С точки зрения SCP4 (т.е. в момент специализации), параметры e.data и e.data1 представляют собой фиксированные, но неизвестные данные, размер которых также неизвестен. Следовательно, оба указанных выше цикла останутся в соответствующих компонентах факторизации»

[From SCP4's point of view (at specialisation time) the parameters e.data and e.data1 are fixed but unknown
data of unknown size. Hence both loops mentioned above will remain in the corresponding factorisation components.]

p. 95 (grep: `была реализована в суперкомпиляторе SCP3`):

> «Описанная нами подтипизация параметров была реализована в суперкомпиляторе SCP3 [57, 74], как элемент внутреннего языка преобразований. В суперкомпиляторе SCP4 сделана первая попытка построить на базе идей Турчина формальный язык постановки задач на специализацию и реализовать компилятор этого языка во внутренний язык конфигураций.»

[The parameter subtyping described here was implemented in SCP3 as an element of the internal transformation
language. In SCP4 a first attempt is made to build, on Turchin's ideas, a formal language for stating
specialisation tasks, and to implement a compiler from it into the internal language of configurations.]

p. 112 (grep: `шаг к самоприменению`):

> «специализацию самоописания подмножества РЕФАЛа можно рассматривать как шаг к самоприменению нашего суперкомпилятора (в том или ином виде)»

[specialisation of a self-description of a subset of Refal can be regarded as a step toward self-application
of our supercompiler (in one form or another)]

## Quotes (thesis abstract, file `paperbin/nemytykh2008-avtoreferat-superkompilyator-scp4.txt`)

(grep: `классических задач самоприменения специализаторов`):

> «Представленные в диссертации алгоритмы распознавания синтаксической мономиальности программ и вычисления выходных форматов компонент факторизации дерева потенциальных вычислений могут быть полезны для решения классических задач самоприменения специализаторов, поставленных А. П. Ершовым [8], Ё. Футамурой [9] и В. Ф. Турчиным [14], [16].»

[The algorithms presented in the dissertation for recognising syntactic monomiality of programs and for
computing output formats of factorisation components of the tree of potential computations may be useful for
solving the classical self-application tasks for specialisers posed by Ershov, Futamura and Turchin.]

(grep: `первым`, next line `полностью автоматическим специализатором`):

> «реализован экспериментальный специализатор SCP4, который является первым полностью автоматическим специализатором программ, основанным на методах суперкомпиляции.»

[an experimental specialiser SCP4 has been implemented, which is the first fully automatic program specialiser
based on supercompilation methods.]
