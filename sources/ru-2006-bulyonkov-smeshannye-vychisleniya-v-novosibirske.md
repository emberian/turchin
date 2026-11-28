# Bulyonkov: Смешанные вычисления в Новосибирске (memoir, Ershov side)

STATUS: obtained (web page; searched for self-application and for Turchin, relevant passages read)

## Citation

М. А. Бульонков. «Смешанные вычисления в Новосибирске». In the memorial volume on A. P. Ershov published on
the Virtual Computer Museum site (book title and year, «Андрей Петрович Ершов — учёный и человек»,
Новосибирск, 2006, are from memory, unverified; the year in this note's file name rests on that).

- Fetched from: https://www.computer-museum.ru/books/n_ershov/2_ershov_sv.htm
- On disk: `paperbin/bulyonkov-smeshannye-vychisleniya-v-novosibirske.html` and `.txt`
- Quotes join nothing; each is from a single paragraph of the page.

## What it says that matters

- The Novosibirsk line reached a self-applicable mixed computer independently of Moscow and of the Refal
  group: a polyvariant specialiser `Mix` for a purpose-built imperative language ЯР, able to perform all three
  Futamura projections, written up by Bulyonkov and Ershov in 1986. The author says the Copenhagen group
  (Sestoft under Jones) got there "literally a few months earlier" for a small Lisp subset.
- So by 1986-87 there were three self-applicable partial evaluators (Copenhagen mix, Novosibirsk Mix,
  Romanenko's Moscow specialiser), each for a specially simplified language, none a supercompiler.
- The memoir treats Ostrovsky's transformational mixed computer (parser specialisation) as first-projection
  only: self-applicability "was not set as a goal".
- Turchin appears only in a footnote, as having found the same relations independently.
- No sizes or timings are given for the Novosibirsk Mix.

## Quotes

(grep: `самоприменимого смешанного вычислителя Mix`):

> «Андрей Петрович с энтузиазмом воспринял идею этого метода [9] — она явилась ключевой в реализации самоприменимого смешанного вычислителя Mix, пригодного для выполнения всех трех проекций Футамуры. Для уменьшения «технических» проблем реализация была проведена для специально разработанного императивного языка программирования ЯР, среди базовых операций которого была, например, операция редукции выражения.»

[Ershov took up the idea of this method with enthusiasm: it proved to be the key to implementing a
self-applicable mixed computer Mix capable of performing all three Futamura projections. To reduce "technical"
problems the implementation was done for a specially designed imperative language ЯР, whose basic operations
included, for example, reduction of an expression.]

(grep: `мы опять немного опоздали`):

> «К сожалению, оказалось, что мы опять немного опоздали. Независимо, буквально на несколько месяцев раньше, успешная реализация всех проекций Футамуры для небольшого подмножества функционального языка LISP была выполнена Петером Сестофтом (Peter Sestoft) под руководством профессора Нила Джоунса (Neil Jones) из Института информатики университета Копенгагена (DIKU).»

[Unfortunately it turned out that we were again a little late. Independently, literally a few months earlier, a
successful implementation of all the Futamura projections for a small subset of the functional language LISP
had been carried out by Peter Sestoft under Professor Neil Jones at DIKU, University of Copenhagen.]

(grep: `задача достижения самоприменимости смешанных вычислений не ставилась`):

> «С этой точки зрения, речь шла лишь о первой проекции и задача достижения самоприменимости смешанных вычислений не ставилась.»

[From this point of view only the first projection was at issue, and the task of achieving self-applicability of mixed computation was not set.]

Footnote 2 (grep: `Аналогичную историю я слышал и про Валентина Федоровича Турчина`):

> «Аналогичную историю я слышал и про Валентина Федоровича Турчина, который также независимо открыл эти соотношения.»

[I have heard a similar story about Valentin Fedorovich Turchin, who also discovered these relations independently.]
