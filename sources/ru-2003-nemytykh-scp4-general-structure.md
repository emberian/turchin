# Nemytykh 2003/2004: The supercompiler SCP4: general structure (English papers)

STATUS: obtained (PostScript sources; text re-OCRed because the PS fonts drop the letter "c" on extraction)

## Citations

1. A. P. Nemytykh. "The Supercompiler SCP4: General Structure" (extended abstract). In: Perspectives of
   System Informatics (PSI 2003), LNCS 2890, Springer, 2003, pp. 162-170.
   - Fetched from: http://www.botik.ru/pub/local/scp/refal5/nemytykh_PSI03.ps.gz
   - On disk: `paperbin/nemytykh2003-supercompiler-scp4-general-structure-psi03.pdf`, `.ocr.txt`
2. A. P. Nemytykh. "The Supercompiler SCP4: General Structure" (full version). In: Программные системы:
   теория и приложения, Физматлит, Москва, 2004, т. 1, pp. 448-485.
   - Fetched from: http://www.botik.ru/pub/local/scp/refal5/GenStruct.ps.gz (15 two-column pages)
   - On disk: `paperbin/nemytykh2004-supercompiler-scp4-general-structure-full.pdf`, `.ocr.txt`
   (the `.txt` files lack every "c"; grep the `.ocr.txt`; page markers are PDF pages of the two-column preprint).

Quotes are from the full version; line breaks joined, OCR slips corrected in square brackets.

## What it says that matters

- Object language Refal-5, implementation language Refal-5, about 19,500 lines (800 KB) of commented source.
- Pipeline: the input "MST-scheme" task is compiled to an internal Refal-graph language; driving builds a
  meta-tree of parameterised **stacks** (a configuration is a sequence of calls linked by assignment of results);
  folding with generalisation; global analysis (output formats, recognition of projections and monomials);
  residual graph emitted as Refal-5 (a separate back end to C existed).
- Whistle, two-layer: (a) on function names in the stack, the Obninsk condition attributed to Turchin's
  Obninsk 1989 talk and to the 1988 paper; (b) on arguments, a further similarity test over parameterised
  expressions. When the stack condition fires and the argument test confirms it, the branches from the
  earlier node are pruned and the task is **split** into a loop subtask (`PrevTop`) and a context subtask.
- Examples reported are all first Futamura projection or direct supercompilation: an interpreter for a
  Refal subset specialised to six small programs, with supercompile times 0.81, 3.28, 2.73, 1.69, 15.89 and
  1.67 seconds on a Pentium-4 1.5 GHz with 256 MB under Windows 2000.
- No self-application of SCP4 is reported in either version.

## Quotes

Abstract, PDF p. 1 (grep: `The input language for Scp4`):

> "Scp4 was implemented in a functional language Refal-5. The input language for Scp4 is also Refal-5."

Sec. 1, PDF p. 2 (grep: `19500 lines`):

> "The size of the Scp4 system is about 19500 lines of commented pretty-printed source code ( 800 KB )."

Sec. 7.2.1, PDF pp. 7-8 (grep: `this pair indicates a loop`):

> "Given two stacks labeled by the times - Previous and Current, we say that this pair indicates a loop if the stacks can be represented in the form: Previous = PrevTop; Context; Current = CurrTop; Middle; Context; where the bottom of the stacks is the length-most common part (maybe which length is zero), i.e. this part nowise took part in the process developing of the function stack along the path from the previous node to the current, and the "tops" of the two stacks [...] coincide modulo the creation times of the calls."

Sec. 7.2.1, PDF p. 8 (grep: `split into the subtasks`):

> "In this case, if "similarity" of the considered nodes will be confirmed by other criteria (see below), then the branches outgoing from the previous node are pruned and the task described in the node is split into the subtasks corresponding to the loop and the context."

Sec. on interpreter specialisation (grep: `more general tasks than it is`):

> "All parameterized entry points of the below-given tasks to be transformed do not have parameters describing the restriction to the image of the encoding. So the supercompiler solves more general tasks than it is necessary for the first Futamura projection."

(grep: `262 144 KB RAM`):

> "All the experiments were performed under the operating system Microsoft Windows 2000 with Intel Pentium-4 CPU (R), 262 144 KB RAM, 1.5 GHz."
