# Klimov, Romanenko 2018, and two related retrospectives (Klyuchnikov 2011; Klimov, Romanenko 2017)

STATUS: obtained (all three; searched for self-application content, relevant passages read)

## Citations

1. Анд. В. Климов, С. А. Романенко. «Суперкомпиляция: основные принципы и базовые понятия». Препринты ИПМ
   им. М. В. Келдыша, 2018, № 111, 36 с. doi:10.20948/prepr-2018-111.
   - Fetched from: https://keldysh.ru/papers/2018/prep2018_111.pdf
   - On disk: `paperbin/klimov-romanenko2018-superkompilyatsiya-osnovnye-printsipy-i-bazovye-ponyatiya.pdf` and `.txt`
2. И. Г. Ключников. «Суперкомпиляция: идеи и методы». Практика функционального программирования, вып. 7, 2011,
   с. 157 и далее. (The lane brief attributed this article to Klimov and Romanenko; the byline in the issue is Илья Ключников alone.)
   - Fetched from: http://fprog.ru/2011/issue7/practice-fp-7-screen.pdf (whole issue)
   - On disk: `paperbin/klyuchnikov2011-superkompilyatsiya-idei-i-metody-fprog-issue7.pdf` and `.txt`
3. Анд. В. Климов, С. А. Романенко. «Суперкомпиляция в России: история и введение» (title as on the file:
   "Supercompilation History in Russia"), PLC-2017, 8 с.
   - Fetched from: http://pat.keldysh.ru/~anklimov/papers/2017-Klimov_Pomanenko--Supercompilation_History_in_Russia--PLC17.pdf
   - On disk: `paperbin/klimov-romanenko2017-supercompilation-history-in-russia-plc17.pdf` and `.txt`

Quotes join line breaks.

## What they say that matters

- None of the three reports a self-application experiment or names one. A grep for `самопримен` finds no hit
  in the 2017 paper and none in the body of the 2018 preprint; in the 2011 article SCP4 is described by its
  extra tools (recognition of partial constant functions and concatenation monomials, output formats)
  with no mention of self-application.
- The 2018 preprint's history section is about the 1977 pages 92-95 and the Futamura projections. It states
  the priority facts carefully: Futamura had s(i,p) and s(s,i) in 1971 and s(s,s) in a 1973 report. It adds
  the judgment that full supercompilation is not needed for the projections; partial evaluation suffices.
- The 2017 history paragraph on Refal supercompilers again goes from Turchin's own versions directly to
  SCP-4, without SCP-3 or the self-application episode.
- Taken together with Klimov 2011, the Keldysh-side retrospectives treat the 1994 self-application as not
  worth a sentence. Only Nemytykh (2008) and Turchin (1996) tell that story.

## Quotes

Preprint 2018, sec. on history, p. 27 (grep: `полноценная су-`, continuing `перкомпиляция не нужна`):

> «Можно ли считать, что Футамура изобрёл и суперкомпиляцию? Вопрос тонкий. Для практической реализации проекций Футамуры полноценная суперкомпиляция не нужна: вполне достаточно «частичных вычислений». А с точки зрения суперкомпиляции, частичные вычисления — это некоторый экстремальный, вырожденный случай суперкомпиляции.»

[Can one say that Futamura also invented supercompilation? A delicate question. For a practical realisation of
the Futamura projections full-fledged supercompilation is not needed: "partial evaluation" is quite enough.
And from the point of view of supercompilation, partial evaluation is an extreme, degenerate case of supercompilation.]

Preprint 2018, p. 27 (grep: `а в отчете 1973 года`):

> «Впрочем, как потом выяснилось, Ёсихико Футамура додумался до s(i, p) и s(s, i) ещё в 1971 году [2], а в отчете 1973 года [3] привел и s(s, s).»

[However, as it later turned out, Yoshihiko Futamura had arrived at s(i,p) and s(s,i) back in 1971, and in a 1973 report gave s(s,s) as well.]

PLC-2017 (grep: `С 1993 года дальнейшим развитием суперкомпилятора Рефала`):

> «С 1993 года дальнейшим развитием суперкомпилятора Рефала занимался А. П. Немытых. К началу 2000-х годов суперкомпилятор, названный SCP-4, приобрел законченный вид, и А. П. Немытых подготовил и опубликовал его подробное описание [14].»

[From 1993 the further development of the Refal supercompiler was carried on by A. P. Nemytykh. By the early
2000s the supercompiler, named SCP-4, had taken finished form, and Nemytykh prepared and published its detailed description.]

Klyuchnikov 2011, sec. 7.6 (grep: `является своего родом ито-`):

> «Суперкомпилятор SCP4 для языка РЕФАЛ-5 является своего род[а] итогом работ по суперкомпиляции РЕФАЛа. SCP4 использует свойства языка РЕФАЛ (ассоциативность конкатенации) и, помимо методов суперкомпиляции, включает дополнительные инструменты: распознавание частично рекурсивных константных функций, распознавание частично рекурсивных мономов конкатенации, нахождение и анализ выходных форматов.»

[The supercompiler SCP4 for Refal-5 is in a sense the summation of the work on supercompilation of Refal. SCP4
uses properties of Refal (associativity of concatenation) and, besides supercompilation methods, includes
additional tools: recognition of partial recursive constant functions, recognition of partial recursive
concatenation monomials, finding and analysing output formats.]
