# Turchin 1989: Refal-5 programming guide and reference manual, chapter 6 "Metasystem transition"

STATUS: obtained (HTML edition, chapter 6 only)

## Citation

Valentin F. Turchin. "REFAL-5: Programming Guide and Reference Manual". New England Publishing Co., Holyoke,
1989. Electronic edition (revised and extended), 1999. Chapter 6: Metasystem Transition (6.1 Metafunction Mu,
6.2 Metacode, 6.3 Evaluator, 6.4 Freezer).

- Fetched from: http://refal.botik.ru/book/refal-book-html.zip (the online copy is http://refal.botik.ru/book/html/)
- On disk: `paperbin/turchin1989-refal5-programming-guide-ch_6.html`, `...-ch_6.1.html` ... `...-ch_6.4.html`;
  plain text of all five in `paperbin/turchin1989-refal5-programming-guide-ch6-metasystem-transition.txt`
- Quotes join line breaks. Arrow glyphs for downgrade/upgrade are images in the HTML and are absent from the text.

## What it says that matters

- Level terminology: level 0 = object expressions; level 1 = the Refal machine with function definitions;
  a metasystem transition = creating a level that treats the Refal machine and its definitions as objects.
- `Mu`: `<Mu s.F e.X>` calls the function named by the symbol `s.F`, the only way to apply a function
  obtained as data. Its definition is `Mu { s.F e.X = <s.F e.X> }` (not expressible in Refal proper),
  with module-local variants.
- Metacode of the Refal-5 system (this is the *system* metacode, different from the Table 2 metacode of the
  1996 papers): `Dn` downgrades an object expression by turning `*` into `*V` and leaving everything else
  alone; a metacoded call `<F E>` is `'*'((F) E')`; a metacoded variable `e.1` is `'*E'1`. `Up` is the
  inverse and, on a metacoded call, actually performs it via `Mu`. So `Up` is an evaluator: `<Up '*'((F)'abc')> == <F 'abc'>`.
  Cost of `Dn`/`Up`: one pass over the expression.
- Freezer (6.4): the device that lets a level-2 program run a level-1 call directly until it needs an
  unknown, then hands back the metacode of the stuck state. This is the mechanism behind "metasystem jumps".
- The manual states the design intent that both object and transforming programs be Refal so that
  self-application is possible. It reports no self-application.

## Quotes

Ch. 6 opening (grep: `We refer to this step as a metasystem transition`):

> "This two-level hierarchy of objects is extended when we create the next level of control which deals with the Refal machine and function definitions as objects. We refer to this step as a metasystem transition."

6.2 (grep: `this makes self-application of transforming`):

> "Program transformation is one of the important fields where Refal is used; both the programs to be transformed (level 1, object programs) and the transforming programs (level 2) will be typically written in Refal — this makes self-application of transforming programs possible."

6.2 (grep: `Such a mapping must, of course,`):

> "A mapping of all Refal objects on a subset of object expressions will be referred to as a metacode. Such a mapping must, of course, be injective; i.e., the images (``the metacodes'') of distinct Refal objects must be distinct, so that there is a unique inverse transformation. Metacode transformation is the lowering of the metasystem level of the object — from a controlling device to an object of work."

6.4 (grep: `This process is known as driving`):

> "When doing program transformation in Refal, we compare the call with the left sides of the defining sentences which, like functional configurations, are used in a metacoded form. Then we simulate a step of the Refal machine. This process is known as driving."
