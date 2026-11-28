# Sørensen, Glück, Jones 1996: A positive supercompiler

STATUS: obtained.

**Citation.** M. H. Sørensen, R. Glück, N. D. Jones. "A positive supercompiler." *Journal of Functional Programming* 6(6):811-838, November 1996. DOI 10.1017/S0956796800002008.
Fetched from https://www.cambridge.org/core/services/aop-cambridge-core/content/view/4EEE2EBC972AA2FDC861EF7A713EE898/S0956796800002008a.pdf/a-positive-supercompiler.pdf
On disk: `paperbin/sorensen-gluck-jones1996-a-positive-supercompiler.pdf` and `.txt` (scanned journal pages with an OCR text layer; symbols such as the calligraphic transformer name are garbled in the text, prose is clean). Line numbers below are lines of the .txt.

## What it says that matters

- **Object language** (Section 2): first-order functional language; a program is a list of function definitions; terms are variables, constructor applications, function calls, `case` with flat non-overlapping patterns, and an `if b = b' then .. else ..` equality conditional. Intended semantics: normal-order graph reduction to weak head normal form. The semantics is *not* formalised in the paper (they say they do not need to).
- **Configurations** are plain terms with free variables. There is no separate environment, no restrictions (negative information). Positive information is propagated *by substitution*: when driving `case v of p_i -> t_i` with `v` a variable, branch `i` is driven with `v := p_i` substituted throughout the whole term including the context; for the equality conditional, the then-branch gets the most general unifier of the two sides applied.
- **Process tree**: not materialised. The transformer is a recursive function (their Fig. 7, a short list of numbered clauses; the figure is garbled in the text layer) from a term to a residual term, decomposing the term as evaluation context `e` plus redex. The "graph" is implicit in the memo table of already-seen terms.
- **Folding**: "alpha-identical folding" only. Each time the unfold clause (3) fires on `e(f t1..tn)`, a new residual function `f' u1..um` is defined (`u_i` = free variables in order of first occurrence) and recorded; if a term that is a *renaming* of a recorded one comes up, emit a call. Folding is attempted only on terms whose redex is a function call (any infinite transformation must pass through such terms).
- **Whistle / generalisation**: none in this paper. The transformer does not always terminate. A two-line example that is treeless (so deforestation terminates) but on which positive supercompilation loops is given: `f xs xs` with `f ys zs = case ys of [] -> zs; (x:xs') -> f xs' ys`, producing ever larger terms. The fix is deferred to Sørensen and Glück 1995 (see `en-1995-sorensen-gluck-algorithm-of-generalization.md`).
- **Correctness**: argued, not proved. Three issues are named: semantics preservation, non-degradation of efficiency, termination. Each local rule preserves normal-order semantics ("easily proved"); extending to folding is delegated to Sands's improvement theorem (Sands 1995a/b). One concrete soundness trap is recorded: rule (6) (reduce `if b = b'` when the mgu is the identity) must not be used when `b`, `b'` are not closed, because the left side may loop.
- **Efficiency bound**: from Sørensen's thesis, positive supercompilation (like deforestation) gives at most a constant-factor speedup, the constant depending on the initial term. Code duplication and work duplication from non-linear right-hand sides are declared out of scope.
- **Benchmark**: the KMP test only (naive matcher specialised to pattern AAB). No timings, no residual-size table; the residual matcher is shown as a figure. Deforestation and ordinary partial evaluation fail the test without hand rewriting; positive supercompilation passes; full Turchin supercompilation with negative information gives the optimal matcher.
- **Self-application**: not attempted and not listed as future work. The only remark is a footnote (below) saying the substitution-versus-environment choice, which matters for binding-time analysis of an offline PE under self-application, "seems immaterial" for supercompilation because there is no BTA. That is the whole of the paper's engagement with the question.
- Semantics caveat on Turchin's original: his supercompiler does normal-order transformation of an applicative-order language and so may make programs terminate more often; the positive supercompiler for a lazy language does not have this defect "assuming that the transformer itself stops".

## Verbatim quotes

Abstract (lines 15-16; grep `maintaining only`):
> "We introduce a positive supercompiler, a version of Turchin's supercompiler maintaining only positive information during transformation, and using folding without generalization."

Section 5.3 (line 577; grep `The driving algorithm hardly ever terminates`):
> "The driving algorithm hardly ever terminates. The reason is that rule (3) unfolds all function calls regardless of whether the same term has been encountered before or not."

Section 5.4 (lines 656-664; grep `There are three issues of correctness`, `extending`):
> "There are three issues of correctness for [the transformer]: preservation of operational semantics, non-degradation of efficiency, and termination."
> "That each step of the transformation rules [...] preserves normal-order graph reduction semantics is easily proved, but extending rigorously the proof to account for folding is more involved. A general technique due to Sands (1995a) can be used to prove this for deforestation as well as positive supercompilation - see Sands (1995b)."

Section 5.4 (lines 708-709; grep `should always terminate, but in`):
> "The algorithm [...] together with folding should always terminate, but in fact does not, just as deforestation does not always terminate."

Section 5.4 (lines 716-717; grep `the extra power does`):
> "The problem is more complex for positive supercompilation - the extra power does not come for free. The following term is treeless (though not linear) so deforestation terminates, and yet positive supercompilation does not terminate."

Section 5.4 (grep `run faster by at most a constant factor`):
> "In Sørensen (1994a) it is shown that transformed programs arising from deforestation and positive supercompilation run faster by at most a constant factor (the factor may depend on the program's initial term)."

Section 7.2 (grep `make programs terminate more often. On the other hand`):
> "We should note that supercompilation, as defined by Turchin, is a normal-order transformation that is applied to applicative-order programs and that transformed programs are again interpreted call-by-value. As a result, supercompilation may make programs terminate more often."

Section 7.2 (grep `A technique using substitutions`):
> "The technique using environments has the advantage that negative information (restrictions) can be represented as bindings which definitely fail, and this is done in Turchin's supercompiler. A technique using substitutions does not seem possible."

Footnote in Section 7.3 (lines 1220-1225; grep `In self-application of an offline partial evaluator`):
> "In self-application of an offline partial evaluator one does a binding-time analysis of the partial evaluator itself; such an analysis usually gives better results for the environment-based version because it has a better separation of static/dynamic data. However, supercompilation and deforestation do not employ binding-time analysis and do not divide objects into being completely known or completely unknown, so in this setting the difference seems immaterial."

## Notes for the design

- The algorithm here is a *function with a memo table*, not a tree-rewriting loop. That is the easiest shape to write in Lean as a structurally or fuel-recursive function, and it is the shape Bolingbroke later adopts (`sc` with a memoiser). The tree-with-ancestors shape arrives with the whistle in the 1995 paper, because the whistle needs the ancestor chain, and generalisation needs to *discard a subtree* rooted at an ancestor.
- "Substitution, no environments" means the configuration is one term. Under self-application the inner supercompiler's configuration is a first-order term that the outer one sees as data with holes; nothing in this formulation separates "always known at outer level" parts from the rest. The footnote asserts this does not matter; nobody in this line tested the assertion.
