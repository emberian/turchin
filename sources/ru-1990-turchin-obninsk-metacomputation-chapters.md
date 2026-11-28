# Turchin 1990: Obninsk school chapters ("The Basics of Metacomputation", "The Supercompiler")

STATUS: obtained (two chapters of the unfinished book; scans with usable text layer; skimmed by grep, not read in full)

## Citation

Valentin F. Turchin. School "Metacomputation in the language Refal", Obninsk, July 11-23, 1990. Chapter 3:
"The Basics of Metacomputation" (63 pp.). Chapter 6: "The Supercompiler" (48 pp.). Unpublished; draft chapters
of a book on supercompilation handed out to participants.

- Fetched from: http://pat.keldysh.ru/~roman/refal/1990-Turchin--The_Basics_of_Metacomputation--Obninsk_ch3.pdf
  and http://pat.keldysh.ru/~roman/refal/1990-Turchin--The_Supercompiler--Obninsk_ch6.pdf
- On disk: `paperbin/turchin1990-basics-of-metacomputation-obninsk-ch3.pdf`, `paperbin/turchin1990-the-supercompiler-obninsk-ch6.pdf`, each with `.txt`
- Quotes join line breaks; the text layer reads "fi" as "f" in places ("fmite"), corrected in square brackets.

## What it says that matters

- Chapter 6 is the most detailed description of SCP-2: generalisation by neighborhoods (sec. 6.1-6.2),
  generalisation of nested calls with the stack-prefix rule (6.3, the same material as the 1988 paper),
  then "P-graphs" and "C-graphs" as the internal program forms. It is the place to look for SCP-2's actual
  data structures.
- A grep of both chapters for "self-appl", "itself" (in the sense of the supercompiler), "compiler compiler"
  and "Futamura" finds no discussion of self-application. The chapters distributed in 1990, one year after the
  Glück-Turchin experiments, do not describe them.
- Klimov 2011 describes the status of this text ("обнинская книга").

## Quotes

Ch. 6 opening (grep: `This algorithm always terminates`):

> "The central problem of metacomputation is to find a finite set of configurations (generalized states) of the computing system which is, for a given initial configuration, self-sufficient, in the sense that the process of computation can be defined by a f[in]ite graph of states and transitions using only theses configurations as nodes. Generalization over configurations is necessary for this. Thus we start this chapter with a description of the algorithm of generalization used in the supercompiler. This algorithm always terminates and produces a f[in]ite graph of states and transitions with a self-sufficient set of basic configurations."

Klimov 2011 (`paperbin/klimov2011-o-rabotax-turchina-sorucom.txt`, grep: `обнинскую книгу`):

> «В конце 1980-х годов Валентин Федорович подготовил черновик книги о суперкомпиляции. Но она так и осталась незавершенной. В ней он детально описал устройство второй версии своего суперкомпилятора SCP2. Копии написанных глав были розданы участникам семинара по суперкомпиляции в г. Обнинске летом 1990 года, поэтому иногда на нее ссылаются как на «обнинскую книгу».»

[At the end of the 1980s Turchin prepared a draft of a book on supercompilation, which remained unfinished. In
it he described in detail the second version of his supercompiler, SCP2. Copies of the written chapters were
given to participants of the supercompilation seminar in Obninsk in summer 1990, which is why it is sometimes
cited as "the Obninsk book".]
