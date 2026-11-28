# Romanenko 1990: Arity raiser and its use in program specialization

STATUS: obtained (scan with usable text layer; skimmed, not read in full)

## Citation

Sergei A. Romanenko. "Arity Raiser and its Use in Program Specialization". In: N. Jones (ed.), ESOP '90,
LNCS 432, Springer, 1990, pp. 341-360. (Volume and pages from memory, unverified.)

- Fetched from: http://pat.keldysh.ru/~roman/publications/1990-Romanenko--Arity_Raiser_and_its_Use_in_Program_Specialization.pdf
- On disk: `paperbin/romanenko1990-arity-raiser-use-in-program-specialization.pdf` and `.txt`

## What it says that matters

- Describes the arity raiser as a stand-alone post-pass, here for a subset of pure Lisp (not RL): infer the
  structure ("types") of parameters and results, split a parameter known to have shape `(a . b)` into
  several parameters, clean up locally.
- Relevance to self-application: a specialiser whose residual functions keep one environment-like argument
  generates compilers that carry the interpreter's data layout around at run time. Splitting it is what
  makes `Spec(Spec, Int)` look like a compiler. A supercompiler that keeps its stack as one parameter (flat
  Refal, see `ru-1996-nemytykh-pinchuk-turchin-self-applicable-supercompiler.md`) has the same issue in another form.
- No self-application experiment is newly reported here; it refers back to the 1988 paper.

## Quote

Abstract, first page (grep: `only if the specializer does variable splitting`):

> "Experiments on generating compilers by specializing specializers with respect to interpreters have shown that the compilers thus obtained have a natural structure only if the specializer does variable splitting. Variable splitting can result in a residual program using several variables to represent the values of a single variable of the original program. In the case of functional programming variable splitting is done by raising the arities of functions."
