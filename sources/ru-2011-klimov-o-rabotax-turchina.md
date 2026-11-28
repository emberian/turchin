# Klimov 2011: О работах Валентина Федоровича Турчина по кибернетике и информатике (SORUCOM memoir)

STATUS: obtained

## Citation

Анд. В. Климов. «О работах Валентина Федоровича Турчина по кибернетике и информатике». Труды SORUCOM-2011
(Вторая международная конференция «Развитие вычислительной техники и её программного обеспечения в России и
странах бывшего СССР», Великий Новгород, 2011). (Conference details from memory, unverified.)

- Fetched from: https://www.computer-museum.ru/histussr/turchin_sorucom_2011.htm
  (PDF of the same text: http://pat.keldysh.ru/~anklimov/papers/2011-Klimov--On_Turchin's_works.pdf)
- On disk: `paperbin/klimov2011-o-rabotax-turchina-sorucom.html` and `.txt`; PDF version
  `paperbin/klimov2011-o-rabotax-turchina-po-kibernetike-i-informatike.pdf`
- Quotes join line breaks.

## What it says that matters

- Dates the birth of supercompilation to seven weekly seminars in winter 1974-75 (the fourth on 11 February
  1975). At the third seminar Turchin presented the generation of a compiler from an interpreter and of a
  compiler of compilers by three metasystem transitions. The author has his own notes of those lectures.
- Presents supercompilation itself as a stack of MSTs: (1) over computation: states to configurations,
  computation to driving, one path to a tree; (2) over driving: folding the infinite tree into a finite graph
  by looping and generalisation; (3) over folding: strategies for stopping, generalising, rebuilding.
- States the hardware judgment: supercompilers could not be run usefully in the 1970s (BESM-6) or 1980s (PCs);
  it "started to work" with gigahertz/gigabyte desktops.
- Says that one two-level supercompiler has since been built, "on other ideas" (the reference is to
  Klyuchnikov-Romanenko higher-level supercompilation). That is a supercompiler calling a supercompiler to
  prove lemmas, not self-application in the Futamura sense.
- The memoir does **not** describe the 1989 or 1994 self-application experiments. It goes from the Obninsk
  book straight to "in 1994 Nemytykh was at CCNY and they began work on the fourth version, SCP4". SCP3 is
  not named in the text; the 1996 "A Self-Applicable Supercompiler" paper appears only as reference [5],
  cited for the SCP4 line of work.

## Quotes

(grep: `путем трех метасистемных переходов`):

> «Тогда были изложены все основные идеи суперкомпиляции. В частности, на третьем семинаре В.Ф. Турчин рассказал, как путем трех метасистемных переходов с помощью суперкомпилятора породить компилятор по интерпретатору и компилятор компиляторов – аналог того, что позже получило название проекций Футамуры.»

[All the main ideas of supercompilation were set out then. In particular, at the third seminar Turchin told
how, by three metasystem transitions with a supercompiler, to generate a compiler from an interpreter and a
compiler of compilers: the analogue of what later became known as the Futamura projections.]

(grep: `теоремой о двойной прогонке`):

> «в статье [27] Андрей Петрович называет формулу второго МСП, выражающую генерирующее расширение через специализатор (суперкомпилятор), теоремой о двойной прогонке В.Ф. Турчина.»

[in paper [27] Ershov calls the formula of the second MST, which expresses the generating extension through a
specialiser (supercompiler), "V. F. Turchin's theorem of double driving".]

(grep: `о первом практичном свистке`):

> «На том семинаре В.Ф. Турчин представил работу [18] о первом практичном свистке – правиле останова прогонки и обобщения конфигурации. Предыдущие версии свистков были либо слишком ресурсоемкими, либо не давали хороших остаточных программ в автоматическом режиме и требовали слишком подробных «подсказок» от пользователя.»

[At that seminar Turchin presented paper [18] on the first practical whistle: a rule for stopping driving and
generalising a configuration. Earlier whistles were either too resource-hungry or did not give good residual
programs automatically and needed overly detailed "hints" from the user.]

(grep: `начали работу над четвертой версией`):

> «В 1994 году у Валентина Федоровича в США стажировался А.П. Немытых, и они начали работу над четвертой версией суперкомпилятора Рефала SCP4, которую в течение следующих лет А.П. Немытых довел до законченного вида [5, 28].»

[In 1994 A. P. Nemytykh was on a research stay with Turchin in the USA, and they began work on the fourth
version of the Refal supercompiler, SCP4, which Nemytykh brought to finished form over the following years.]

(grep: `невозможно было эксплуатировать систему такого рода`):

> «Сейчас, когда мы имеем несколько экспериментальных суперкомпиляторов, ясно, что ни в 1970-е годы на БЭСМ-6, ни в 1980-е годы на персональных компьютерах невозможно было эксплуатировать систему такого рода. Но с начала нового тысячелетия, когда мы получили на своих рабочих столах компьютеры гигагерцовой мощности и с гигабайтной памятью, наконец, стало получаться.»

[Now that we have several experimental supercompilers it is clear that neither in the 1970s on the BESM-6 nor
in the 1980s on personal computers could a system of this kind be operated. But since the start of the new
millennium, with gigahertz, gigabyte machines on our desks, it has at last begun to work.]

(grep: `первый двухуровневый суперкомпилятор`):

> «Однако только недавно удалось построить первый двухуровневый суперкомпилятор [4], правда на других идеях»

[However, only recently has it been possible to build the first two-level supercompiler [4], admittedly on other ideas]
