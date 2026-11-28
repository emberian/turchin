# Nemytykh et al. 2016-2023: The model supercompiler MSCP-A

STATUS: obtained (project page, 39-page description, readme, examples page; source archive located but not downloaded)

## Citation

«Модельный суперкомпилятор MSCP-A. Неформальное описание структур и алгоритмов». Институт программных систем
РАН, Лаборатория «Автоматизации программирования», Переславль-Залесский, декабрь 2016. 39 с. No personal
author on the title page; the project page is maintained from Nemytykh's SCP4 site.

- Project page: http://refal.botik.ru/mscp/ (English: http://refal.botik.ru/mscp/mscp-a_eng.html)
- Description fetched from: http://refal.botik.ru/mscp/Model-supercompiler-MSCP-A_Informal-description-of-methods-and-algorithms_12122016.pdf
- Readme: http://refal.botik.ru/mscp/readme.txt ; examples: http://refal.botik.ru/mscp/tests_readme.html
- Sources (Refal-5), not downloaded: http://refal.botik.ru/mscp/MSCP-A_version-27122023.zip (about 0.54 MB)
- On disk: `paperbin/nemytykh2016-model-supercompiler-mscp-a-informal-description-methods-algorithms.pdf` and `.txt`;
  `paperbin/nemytykh2023-mscp-a-readme.txt`; `paperbin/nemytykh2023-mscp-a-tests-readme.html`
- Quotes join line breaks.

## What it says that matters

- **Correction to the brief.** We found no primary text that calls MSCP-A a "self-applicable" supercompiler
  or reports a self-application of it. The 39-page description does not contain the word «самоприменение»
  at all (grep of the `.txt` for `самопримен`, `self-appl`, `Футамур`, `Futamura` returns nothing). "Model"
  in the name means a research model of algorithms, not a model of self-application. If a self-application
  paper for MSCP-A exists, we did not find it; the 2015 Refal collection saved as
  `paperbin/refal-sbornik2015-trudy-po-refalu-vypusk-2.txt` also has no hit for `самопримен`.
- What MSCP-A is: a supercompiler written in Refal-5 whose object language L is an algorithmically complete
  subset of **basic Refal** (associative concatenation essential). Its distinguishing feature is that
  parameterised states carry **word equations** over the free monoid of Refal data as constraints on
  parameters; driving, the inclusion test and generalisation are extended to handle them, using solvers
  for quadratic word equations, Levi's lemma and Diophantine equations on lengths.
- Stack representation: a "layered stack" (слоистый стек), described as the linear case of a functional
  scheme; the Turchin relation is generalised to sequences of layered stacks along a trace, and a rule based
  on it picks an unambiguous decomposition of a stack when folding a path into a loop.
- Modules (readme): `Unfold_SCP.ref` (main), `Drive.ref`, `Generalize.ref` (generalisation and embedding),
  `Stack.ref` (layered stack), `WordEquations.ref`, `WordEqsCases.ref`, `DiofEqs.ref`, `residual.ref`,
  `analyzeFunDef.ref`, `Ambiguity.ref`, `basics.ref`, `accessMSCP.ref`.
- Examples page (41 examples): verification-style tasks, KMP from naive matching, and first-projection
  tasks ("Interpreter of Zip function", "Word equation interpreter specialized w.r.t. xAy=yBx" and three more).
  No example applies MSCP-A to MSCP-A or to SCP4.
- Since object language (a subset of basic Refal) is smaller than implementation language (Refal-5), MSCP-A
  could not be applied to its own source without a translation step, as with SCP3. (Our inference; the
  documents do not discuss it.)

## Quotes

Аннотация, p. 2 (grep: `единственным суперкомпилятором, использующим для анализа программ`):

> «Данный документ содержит неформальное описание некоторых структур и алгоритмов модельного суперкомпилятора MSCP-A для алгоритмически полного подмножества базисного Рефала, синтаксис и семантика которого существенно используют ассоциативный конструктор построения данных. В MSCP-A для описания параметризованных состояний преобразуемой программы используются уравнения в словах. Модельный суперкомпилятор MSCP-A является единственным суперкомпилятором, использующим для анализа программ алгоритмы решения уравнений в свободном моноиде.»

[This document informally describes some structures and algorithms of the model supercompiler MSCP-A for an
algorithmically complete subset of basic Refal whose syntax and semantics make essential use of the
associative data constructor. MSCP-A uses word equations to describe parameterised states of the program
being transformed. MSCP-A is the only supercompiler that uses algorithms for solving equations in a free
monoid for program analysis.]

Введение, p. 5 (grep: `Оригинальное отношение Турчина`):

> «Оригинальное отношение Турчина, определенное на элементах последовательности параметризованных стеков вызовов функций вдоль потенциального пути (следа) вычисления программы, обобщено на понятие элементов последовательности параметризованного «слоистого стека» вызовов функций вдоль следа вычислений. В результате отношение Турчина стало возможно использовать для построения более точных обобщений конфигураций «слоистого стека».»

[The original Turchin relation, defined on elements of a sequence of parameterised call stacks along a
potential computation path (trace), is generalised to elements of a sequence of parameterised "layered
stacks" along a trace. As a result the Turchin relation can be used to build more precise generalisations of
layered-stack configurations.]

Readme (`paperbin/nemytykh2023-mscp-a-readme.txt`, grep: `алгоритмически полное подмножество языка Рефал-5`):

> «Объектным языком модельного суперкомпилятора MSCP-A является алгоритмически полное подмножество языка Рефал-5.»

[The object language of the model supercompiler MSCP-A is an algorithmically complete subset of Refal-5.]
