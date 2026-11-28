# Turchin 1972: Эквивалентные преобразования рекурсивных функций, описанных на языке РЕФАЛ

STATUS: obtained (retyped edition, 10 pages; text is our own tesseract OCR; only the opening was read)

## Citation

В. Ф. Турчин. «Эквивалентные преобразования рекурсивных функций, описанных на языке РЕФАЛ». В сб.: Труды
симпозиума «Теория языков и методы построения систем программирования», Киев-Алушта, 1972, с. 31-42.

- Fetched from: http://pat.keldysh.ru/~roman/refal/1972-Turchin--E'kvivalentnye_preobrazovaniya_rekursivnyx_funkcij__opisannyx_na_yazyke_Refal--ru.pdf
  (a facsimile scan is beside it on the same site)
- On disk: `paperbin/turchin1972-ekvivalentnye-preobrazovaniya-rekursivnyx-funktsij-refal.pdf`, `.ocr.txt`
- A longer 1974 version («Эквивалентные преобразования программ на Рефале», ЦНИПИАСС) exists at
  http://pat.keldysh.ru/~roman/refal/ and was not fetched (about 2 MB scan).

## What it says that matters

- The starting point of the line: a system of equivalence transformations for Refal restricted so that
  the transformations are sound. The restrictions listed at the start are the ancestor of "strict Refal":
  no exchange symbols (no side effects on the memory field), no free term variables, no recursive
  variables, no open or repeated expression variables.
- According to Klimov 2011 this paper is the base level (called driving, прогонка, only in the 1974
  version) and also defines inversion of algorithms on the same basis.
- Nothing on self-application.

## Quotes

Opening (grep: `чрезвычайно мощную систему эквивалентных преобразо-`):

> «Если наложить на язык РЕФАЛ [1] некоторые ограничения, то можно построить чрезвычайно мощную систему эквивалентных преобразований алгоритмов (точнее — рекурсивных функций), описанных на этом языке.»

[If certain restrictions are imposed on the language Refal, one can build an extremely powerful system of
equivalence transformations of algorithms (more precisely, of recursive functions) written in that language.]

Klimov 2011 (`paperbin/klimov2011-o-rabotax-turchina-sorucom.txt`, grep: `отсчитывает начало истории суперкомпиляции`):

> «Эта публикация 1972 года отсчитывает начало истории суперкомпиляции. Но это был еще базовый уровень, названный в следующей, более подробной публикации 1974 года [33] прогонкой.»

[This 1972 publication marks the beginning of the history of supercompilation. But it was still the base level,
called driving in the next, more detailed publication of 1974.]
