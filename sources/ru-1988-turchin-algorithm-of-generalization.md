# Turchin 1988: The algorithm of generalization in the supercompiler

STATUS: obtained (scan; text is our own tesseract OCR)

## Citation

Valentin F. Turchin. "The Algorithm of Generalization in the Supercompiler". In: D. Bjørner, A. P. Ershov,
N. D. Jones (eds.), Partial Evaluation and Mixed Computation (Proc. IFIP TC2 Workshop, Gammel Avernæs,
Denmark, October 1987), North-Holland, 1988, pp. 531-549.

- Fetched from: http://pat.keldysh.ru/~roman/refal/1988-Turchin--The_Algorithm_of_Generalization_in_the_Supercompiler.pdf
- On disk: `paperbin/turchin1988-algorithm-of-generalization-in-the-supercompiler.pdf`; use the
  `.ocr.txt` (English OCR, page markers) for grepping, not the `.txt` (its embedded text layer mixes Cyrillic look-alike letters).
- Quotes join line breaks; OCR slips corrected in square brackets.

## What it says that matters

- This is the source of the "Turchin relation" (called the Obninsk algorithm/condition by the Pereslavl group).
  It is a whistle for the **call stack only**, under outside-in (lazy) driving of nested calls.
- Data structure. A *neighborhood* abstracts one stack element: not the call with its arguments but the
  path (history of contractions) by which it was reached, of which there are finitely many of "first order"
  because they are paths in a finite tree built from the program's sentences. A *stack* is a string of
  neighborhoods. The *ongoing history* (ON-HIS) is a parenthesised structure: at each nesting level a
  history segment (list of earlier stacks at that level) plus the current context neighborhood.
- Rules. T1 (step result is a single active call): append the current top neighborhood to the history at
  its level. T2 (step result passive or partly passive, context exists): pop one parenthesis level,
  distributing the context neighborhood over the stacks of the closed segment. T3: passive result with no context ends the branch.
  Cut-off C1: before each step compare every earlier stack with the current one extended by its contexts;
  if an earlier stack is a **prefix** of the current one, stop and loop back with generalisation.
- Termination theorem: no branch is infinite. Proof idea: each non-empty history segment ends in a stack of
  length one or two; there are finitely many such; two equal ones would have triggered C1.
- What it does not cover: arguments. The whistle sees function identity and path, not the size of data
  inside a call. A configuration with no nested calls (a single call whose argument grows) is outside it.
  Turchin 1996 says so directly; see `ru-1996-turchin-metacomputation-mst-plus-supercompilation.md`.
- Nothing about self-application in this paper.

## Quotes

Sec. 4, p. 537 (grep: `the later configuration is not a subset of the previous one`):

> "The difficult case is when the later configuration is not a subset of the previous one, but is "close" to it in some sense. If we simply ignore this closeness, and go on with driving, we may never loop back, and the process will never stop."

Sec. 4, p. 540 (grep: `we cannot decompose a`):

> "A prefix of a decomposition is still a generalization of a longer decomposition, of course. But we cannot decompose a nested call into a stack without consulting function definitions. The decomposition is still made, but it is made in the process of moving from outside in, and it may depend on the values of variables."

Cut-off rules, p. 547 (grep: `the first element is a prefix of the second`):

> "C1. Before applying the transformation rules, compare every STACK of H_n with f_n, then every STACK of H_{n-1} with f_n f_{n-1}, etc. till the stacks of H_0 are compared with f_n f_{n-1} ... f_0. If in one of such comparisons the first element is a prefix of the second, terminate the ongoing history."

(The subscripts are garbled in the OCR; they are reconstructed here from the surrounding definitions and should be checked against the PDF page before being relied on.)

p. 547 (grep: `short stacks`):

> "Lemma 1. If a history segment is not empty then its last stack consists either [f]rom one, or from two neighborhoods."

p. 548 (grep: `number of different short stacks is finite`):

> "Lemma 3. The number of different short stacks is finite. Proof. The number of different neighborhoods of the first order is finite, because it is the number of paths in a finite tree."

p. 548 (grep: `no branch of`):

> "Theorem. With the driving algorithm described above, no branch of the graph of states may be infinite."
