# [Turchin] 1977: Базисный Рефал и его реализация на вычислительных машинах, pp. 92-95

STATUS: obtained (scan of title pages and pp. 92-95; text is our own tesseract OCR)

## Citation

«Базисный РЕФАЛ и его реализация на вычислительных машинах (методические рекомендации)». М.: ЦНИПИАСС Госстроя
СССР, 1977. 258 с. (Фонд алгоритмов и программ для ЭВМ в отрасли «Строительство», вып. V-40). Published without
an author list. Pages 92-95, at the end of the section on translation tasks, are by V. F. Turchin according
to Turchin 1996 and Klimov 2011 (see below).

- Fetched from: http://pat.keldysh.ru/~roman/refal/1977-Turchin--Bazisnyj_Refal_i_ego_realizacija_na_vychislitel'nyx_mashinax--CNIPIASS--ru--pp92-95.pdf
- On disk: `paperbin/turchin1977-bazisnyj-refal-pp92-95-avtomaticheskoe-poluchenie-kompilyatorov.pdf`, `.ocr.txt`
  (PDF pages 3-6 are printed pages 92-95). The Refal formulas (IC), (CC) are badly garbled by OCR and are not quoted.
- Quotes join line breaks; OCR slips corrected in square brackets.

## What it says that matters

- The first printed statement, in the Refal line, of the three "Futamura" formulas in terms of a compiling
  function `CP` written in Refal: (C) `CP` applied to the metacode of the interpreter call with a fixed program gives a
  compiled program; (IC) with the program left free gives a compiled interpreter; (CC) `CP` applied to the
  metacode of a `CP` call gives "a compiled compiler"; and one more metasystem transition gives (CCC), a
  compiled compiler of compilers. (CCC) is announced, not written out.
- The mechanism named is configuration analysis by driving (прогонка) producing a graph of configurations,
  followed by mapping the graph onto a target machine. Configuration is defined here as a generalised state of
  the Refal machine: an expression with free variables in the view field.
- The metacode is introduced only by a key ("близкий к метакоду-А") because `CP` has to take Refal
  sentences as arguments. No implementation of `CP` existed; these are formulas.

## Quotes

p. 93 (grep: `Конфигурацией мы называем обобщенное состояние`):

> «Конфигурацией мы называем обобщенное состояние рефал-машины, описываемое находящимся в ее поле зрения рефал-выражением со свободными переменными.»

[By a configuration we mean a generalised state of the Refal machine, described by the Refal expression with free variables in its view field.]

p. 94 (grep: `он становится одним из`):

> «В частном случае, когда машина M_0 представляет собой рефал-машину, применение изложенных методов приводит к оптимизации программы на рефале. Если же алгоритм, осуществляющий процесс компиляции, также описан на рефале, то он становится одним из объектов своей работы, в результате чего мы автоматически получаем важнейшие системные программы.»

[In the special case when the machine M_0 is itself the Refal machine, the methods described optimise a Refal
program. And if the algorithm that performs compilation is itself written in Refal, it becomes one of the
objects of its own work, as a result of which we obtain the most important system programs automatically.]

p. 95 (grep: `скомпилированный компилятор`):

> «Совершая еще один метасистемный переход, т.е. компилируя процесс конкретизации (IC) для произвольного [программы], получаем: [формула (CC)] что представляет собой скомпилированный компилятор.»

[Making one more metasystem transition, i.e. compiling the process of concretisation (IC) for an arbitrary
program, we obtain [formula (CC)], which is a compiled compiler.]

p. 95 (grep: `компилятор компиляторов`):

> «Сделав еще один метасистемный переход, можно написать выражение (ССС в нашей системе обозначений)[,] конкретизация которого дает скомпилированный для машины компилятор компиляторов.»

[Making one more metasystem transition, one can write an expression (CCC in our notation) whose concretisation
gives a compiler of compilers compiled for the machine.]

## Attribution, from texts on disk

Turchin 1996 (`paperbin/turchin1996-metacomputation-metasystem-transitions-plus-supercompilation.txt`, grep: `smuggled into it`):

> "The book was published anonymously. But I smuggled into it a page or so about my results on automatic production of compilers."

Klimov 2011 (`paperbin/klimov2011-o-rabotax-turchina-sorucom.txt`, grep: `три страницы (92–95)`):

> «Лишь в сборнике трудов 1977 года [37], изданном в ЦНИПИАСС без указания авторов, чтобы не упоминать имя В.Ф. Турчина, удалось вставить в главе «Техника использования Рефала» в конце раздела «Трансляционные задачи» три страницы (92–95) с изложением формул, порождающих компилятор и компилятор компиляторов.»

[Only in the 1977 collection, published at TsNIPIASS without authors so as not to mention Turchin's name, was
it possible to insert, in the chapter "Techniques of using Refal" at the end of the section "Translation
tasks", three pages (92-95) setting out the formulas that generate a compiler and a compiler of compilers.]
