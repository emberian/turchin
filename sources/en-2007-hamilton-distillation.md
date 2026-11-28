# Hamilton 2007: Distillation; Hamilton 2012: A hierarchy of program transformers; Hamilton 2021: The next 700 program transformers; Hamilton and Jones 2012 (not obtained)

STATUS: 2007, 2012 (hierarchy) and 2021 obtained; **Hamilton and Jones 2012 not obtained**.

**Citations.**
- (D) G. W. Hamilton. "Distillation: Extracting the Essence of Programs." As obtained, the text is headed "COCV 2007" (the Compiler Optimization meets Compiler Verification workshop, ENTCS) and is the verification-oriented companion of the PEPM 2007 paper of the same title (PEPM'07, ACM, pp. 61-70; DOI 10.1145/1244381.1244391; details of the PEPM version from memory, unverified). Fetched from http://doras.dcu.ie/17736/1/hamilton.pdf . On disk: `paperbin/hamilton2007-distillation-extracting-the-essence-of-programs.pdf` / `.txt` (724 lines). **Note the mismatch**: the file on disk is the COCV text, not the PEPM text.
- (H) G. W. Hamilton. "A Hierarchy of Program Transformers." In *Proceedings of the Third International Valentin Turchin Workshop on Metacomputation (META 2012)*, Pereslavl-Zalessky, 2012. Fetched from http://meta2012.pereslavl.ru/papers/2012_Hamilton__A_Hierarchy_of_Program_Transformers.pdf . On disk: `paperbin/hamilton2012-a-hierarchy-of-program-transformers.pdf` / `.txt`.
- (N) G. W. Hamilton. "The Next 700 Program Transformers." arXiv:2108.11347 (LOPSTR 2021). Fetched from https://arxiv.org/pdf/2108.11347 . On disk: `paperbin/hamilton2021-the-next-700-program-transformers.pdf` / `.txt`.
- (J) G. W. Hamilton, N. D. Jones. "Distillation with labelled transition systems." PEPM 2012, ACM, pp. 15-24 (pages from memory, unverified). DOI 10.1145/2103746.2103753. **Not obtained**: tried the University of Limerick repository handle https://hdl.handle.net/10344/2374 (page is a JavaScript application; the embedded figshare download link returned a JSON error), and citeseerx by paper id (redirected to the Internet Archive, which was returning its "temporarily offline" page during this session).

## What they say that matters

- **Distillation** (D): same loop as positive supercompilation (process tree, homeomorphic-embedding whistle, generalisation, fold) for a higher-order lazy language, with one change of *what is compared*: where supercompilation tests and folds on **expressions** (configurations), distillation tests and folds on the **process trees** (later: labelled transition systems) obtained by first transforming those expressions. Two configurations that are not instances of each other can have renaming-equivalent *residual behaviours*; folding on those lets recursive calls with accumulating or nested arguments be matched.
- **Why it matters**: Sørensen's theorem bounds positive supercompilation to linear speedup. Distillation can give superlinear speedup (the standard example: naive reverse, quadratic, to linear accumulating reverse).
- **Hierarchy** (H, N): level 0 is positive supercompilation; a level `n+1` transformer runs the level `n` transformer on sub-configurations and compares/folds the level-`n` *results* (LTSs). Each level uses the lower one as a subroutine. (N) says termination is proved for every level and the obtainable speedups characterised.
- **Correctness/termination**: (D) contains no proofs; it says "Proofs of the correctness and termination of the distillation can be found in [5]" (a technical report). Nothing mechanised.
- **Relation to self-application**: the hierarchy is a tower of transformers *calling* each other, the same shape as Klyuchnikov and Romanenko's higher-level supercompilation (`en-2010-klyuchnikov-romanenko-towards-higher-level-supercompilation.md`). The upper level never receives the lower level's *program text* as an object program. So neither distillation nor the hierarchy is a metasystem transition in Turchin's or Futamura's sense, although both are sometimes described in that vocabulary. None of the three texts read mentions self-application or the Futamura projections of the transformer.
- **Benchmarks**: none in the three texts read (worked examples only).

## Verbatim quotes

(D) Section 1 (lines 41-45; grep `can only produce a linear`):
> "Although supercompilation is strictly more powerful than both partial evaluation and deforestation, Sørensen has shown that supercompilation (and hence also partial evaluation and deforestation) can only produce a linear speedup in programs [19]. Distillation, however, can produce a superlinear speedup in programs."

(D) Section 3 (line 447; grep `Proofs of the correctness and termination of the distillation can be found in`):
> "Proofs of the correctness and termination of the distillation can be found in [5]."

(N) Conclusion (lines 692-695; grep `proved that the transformers at each level in the hierarchy terminate`):
> "We have presented a hierarchy of program transformers in which the transformer at each level of the hierarchy builds on top of those at lower levels. We have proved that the transformers at each level in the hierarchy terminate, and have characterised the speedups that can be obtained at each level."

## Notes for the design

- If "self-application" is wanted for *power* (getting past the linear-speedup bound, proving lemmas for the next level), the distillation/higher-level route gets it without specialising the transformer's own text. If it is wanted for *program generation* (compilers, generating extensions, cogen), this route does not provide it.
