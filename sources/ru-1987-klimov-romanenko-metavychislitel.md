# Klimov, Romanenko 1987: Метавычислитель для языка Рефал. Основные понятия и примеры

STATUS: obtained (scan, 35 pages; text is our own tesseract OCR; introduction and sections 1-4 read)

## Citation

Анд. В. Климов, С. А. Романенко. «Метавычислитель для языка Рефал. Основные понятия и примеры».
Препринт ИПМ им. М. В. Келдыша АН СССР № 71, Москва, 1987.

- Fetched from: http://pat.keldysh.ru/~roman/publications/1987-Klimov_Romanenko--Metavychislitel'_dlya_yazyka_Refal.pdf
- On disk: `paperbin/klimov-romanenko1987-metavychislitel-dlya-yazyka-refal.pdf`, `.ocr.txt` (page markers `=== PDF PAGE n ===`)
- Quotes join line breaks; OCR slips corrected in square brackets.

## What it says that matters

- A design (a "project", not a finished system) for a **user-controlled** specialiser of Refal programs:
  a small base of driving-like methods, with the human supplying hints where non-trivial decisions
  (what to generalise, where to stop) are needed.
- It positions itself against Turchin's supercompiler on exactly the automation axis: the supercompiler
  authors push work onto the machine; the metaevaluator keeps the methods simple and lets a person steer.
- It states the three Futamura equations in `SPEC` notation, including the bootstrapping identity
  `CO-GEN(SPEC') = ... = CO-GEN'`, and then explicitly sets self-application aside: the aim is a single
  application of the specialiser.
- It records (in 1987) that the first machine experiment computing `SPEC(SPEC, SPEC)` with a meaningful
  result had only just been reported (their reference [8], the Copenhagen group).
- So the Keldysh group in 1987 had two answers to "why is self-application hard": Romanenko's (go off-line,
  see `ru-1988-romanenko-compiler-generator-self-applicable-specializer.md`) and this one (do not automate the
  generalisation decisions at all).

## Quotes

Введение, PDF p. 4 (grep: `автомати-`, next line `ческое решение задачи`):

> «В чем же дело? Нам кажется, что помимо общих проблем превращения экспериментальных программ в программный продукт здесь сказалась установка авторов на автоматическое решение задачи, т.е. по[л]ностью машинное, алгоритмическое, а не на автоматизированное, т.е. выполняемое под управлением человека. Ситуация здесь осложнилась тем, что сразу не удалось найти компактную совокупность алгоритмических методов, которая покрывала бы основные нужды практики.»

[What is the matter? It seems to us that, besides the usual problems of turning experimental programs into
a product, the authors' orientation toward an automatic solution, i.e. fully machine, algorithmic, played a
part, as opposed to an automated one, i.e. carried out under human control. Matters were made worse by the
failure to find at once a compact set of algorithmic methods covering the main practical needs.]

PDF p. 8 (grep: `штурмовать крепости`):

> «Для любителей "штурмовать крепости" самая увлекательная задача - это вычисление SPEC(SPEC,SPEC) для различных специализаторов. Совсем недавно появилось сообщение [8] о первом таком машинном эксперименте с содержательным результатом вычисления. Но наша цель - выяснить, что можно внедрить в практику хоть каким-то решением первой задачи: PROG-M = SPEC(L-INT,PROG-L). Т.е. пока нас интересует только однократное применение специализатора - без самоприменения.»

[For those who like "storming fortresses" the most exciting task is computing SPEC(SPEC,SPEC) for various
specialisers. A report [8] of the first such machine experiment with a meaningful result appeared only
recently. But our aim is to find out what can be put into practice with at least some solution of the first
task: PROG-M = SPEC(L-INT, PROG-L). That is, for now we are interested only in a single application of the
specialiser, without self-application.]

Footnote, PDF p. 9 (grep: `должен управляться человеком`):

> «В работах [6, 7] оптимизатор такого рода называется суперкомпилятором. Подход его авторов отличается от нашего следующим образом: метавычислитель работает по несложным методам и должен управляться человеком там, где требуется принятие нетривиальных решений, а авторы суперкомпилятора стремятся как можно больше работы возложить на машину, поднимая "интеллектуальность" системы.»

[In [6, 7] an optimiser of this kind is called a supercompiler. Its authors' approach differs from ours as
follows: the metaevaluator works by simple methods and must be controlled by a human where non-trivial
decisions are required, while the authors of the supercompiler try to put as much work as possible on the
machine, raising the "intelligence" of the system.]
