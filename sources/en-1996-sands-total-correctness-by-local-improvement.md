# Sands 1996: the improvement theorem (TOPLAS paper and TCS paper)

STATUS: obtained, both papers. The PDFs use Type 3 fonts with no usable text layer; the `.txt` files beside them are **tesseract OCR** of the page images, so formulas are garbled and prose has occasional OCR errors. Quotes below are prose only, with obvious OCR slips (e.g. "thal" for "that") silently corrected; grep phrases are chosen from stretches that OCR'd cleanly.

**Citations.**
- (A) David Sands. "Total Correctness by Local Improvement in the Transformation of Functional Programs." *ACM Transactions on Programming Languages and Systems* 18(2):175-234, March 1996 (volume/pages from memory, unverified). Fetched from https://www.cse.chalmers.se/~dave/papers/sands-TOPLAS96.pdf . On disk: `paperbin/sands1996-total-correctness-by-local-improvement.pdf` / `.txt` (OCR, 3442 lines).
- (B) David Sands. "Proving the Correctness of Recursion-Based Automatic Program Transformations." *Theoretical Computer Science* 167(1-2):193-233, 1996 (volume/pages from memory, unverified). Fetched from https://www.cse.chalmers.se/~dave/papers/sands-TCS96.pdf . On disk: `paperbin/sands1996-proving-correctness-recursion-based-automatic-program-transformations.pdf` / `.txt` (OCR, 2233 lines).
- Related, already in paperbin: Moran and Sands, "Improvement in a lazy context" (POPL 1999), `paperbin/moran-sands1999-improvement-in-a-lazy-context.txt`, the call-by-need version that Bolingbroke uses.

## What they say that matters

**The problem.** Unfold/fold is only partially correct. Replacing a body by an equivalent expression and then folding can turn a terminating definition into a loop (the standard example: `f x = 42`; `42` is equivalent to `f 0`; "transforming" to `f x = f 0` is a fold and gives a diverging program). Every supercompiler's fold step (the back edge in the process graph) has this shape, so "each driving step preserves semantics" does not give correctness of the residual program.

**Improvement** (A, Section 1 and 3). `e` is improved by `e'` if for every closing context `C`, if `C[e]` terminates using `n` function calls then `C[e']` terminates using no more than `n` function calls. It is a contextual, intensional preorder; the cost unit is the unfolding of a function call. Call-by-name, higher-order language. "Strong improvement" (Klyuchnikov's name) or "cost equivalence" is improvement in both directions.

**Improvement theorem** (A; B Theorem 9). Informally: if a definition `f = e` is transformed by replacing `e` with `e'` where `e` is *improved by* `e'` (with `f` free in `e'` allowed, i.e. `e'` may still call the old `f`), and the new definition is `g = e'[g/f]`, then `f` is improved by `g`, and in particular the transformation is totally correct. Combined with the easy partial-correctness direction (B Theorem 8): if `e` and `e'` are equivalent, the new program is below the old one; if additionally the step is an improvement, they are equivalent.

**Local improvement theorem** (B Theorem 19; restated as Klyuchnikov's Theorem 16 and Jonsson-Nordlander's Theorem 5.27): the same for local `letrec` definitions, which is the form needed when a transformer introduces a local recursive function at each fold.

**How fold becomes correct.** A fold in isolation is not an improvement (it costs a call). The amortisation: every fold target was produced by at least one unfold, and unfold saves exactly one call; so "unfold then simplify then fold" is cost-neutral or better. Sands formalises this with a "tick" (a syntactic marker costing one call) so that `f args` is cost-equivalent to `tick(body)`.

**Application to deforestation and positive supercompilation** (B Sections 4-7). Deforestation is reformulated as one-step rules with *explicit memoisation* (a memo list parameter), so that folding is a rule, not a meta-level afterthought. Result (B Proposition 35): higher-order deforestation with folding yields a program in which the new function is *cost-equivalent* to the original. The proof is "robust with respect to the folding strategy" and "modular with respect to the transformation steps": each new rule only needs a local improvement lemma. B Section 7.4 adds the positive-information rule of the positive supercompiler (substitute the pattern for the scrutinised variable in the branch) and proves it is an improvement step (B Proposition 38). B Section 7.2: termination control (where rules are applied, when to stop, generalisation) is independent of the correctness argument, because stopping anywhere leaves a well-formed, correct program.

**What is and is not proved.**
- Proved (on paper): total correctness, under call-by-name operational equivalence, of any transformation whose steps are improvements, *whenever the transformer terminates*. For the specific rule sets: deforestation, higher-order deforestation, plus positive information propagation.
- Not covered: termination of the transformer; the whistle; any particular generalisation algorithm (only the statement that generalisation, being "stop here and residualise", cannot break correctness); folding to *arbitrary* earlier configurations. Folding is justified only when the folded term has a function call in redex position (so that an unfold was paid for). Klyuchnikov's HOSC proof exists precisely because HOSC folds on configurations of any shape (`en-2010-klyuchnikov-hosc-proof-of-correctness.md`).
- Call-by-need sharing is not covered by A or B (that is Moran-Sands 1999).
- Nothing here is mechanised. I found no mechanisation of the improvement theorem in Coq/Agda/Isabelle/HOL/Lean cited by any source in this lane (searched the verified-supercompiler papers' related-work sections; none cites one).

## Verbatim quotes

(A) abstract (grep `guarantees neither improvement`; OCR has `improvementin`):
> "Unfortunately the unfold-fold method itself guarantees neither improvement in efficiency nor total correctness."

(A) Section 1 (lines 225-228; grep `The main technical result is the Improvement Theorem`):
> "The main technical result is the Improvement Theorem, which says that if the transformation steps are guided by certain optimization concerns (a fairly natural condition for program transformation), then correctness of the transformation follows."

(A) definition (lines 336-339; grep `terminates using`, `uses no more than`):
> "if computation of C[e] terminates using n function-calls then computation of C[e'] also terminates, but uses no more than n function-calls."

(A) Section 1 (lines 392-396; grep `fold steps, viewed in isolation, are not improvement steps`):
> "The problem is that fold steps, viewed in isolation, are not improvement steps. The solution we propose follows, in spirit, the idea of 'more unfolds than folds,' in that it amortizes the cost of fold steps against the savings made by unfolding steps."

(A) footnote on prior PE correctness proofs (grep `ignore the memoization aspects`):
> "[a] number of rigorous studies of correctness in partial evaluation [Gomard 1992; Palsberg 1993; Wand 1993] ignore the memoization aspects and deal with the orthogonal issue of the correctness of binding-time analysis"

(B) Section 1 (lines 180-184; grep `The proof is robust with respect to the`):
> "The proof is robust with respect to the folding strategy, and is modular with respect to the transformation steps. Section 7 illustrates the robustness of the proof by considering a number of further generalisations, including the 'positive supercompilation' rule"

(B) Section 6 (line 1020; grep `whenever it terminates`):
> "Here we are only interested in proving that the transformation, whenever it terminates, [is correct]" (bracketed completion mine; the OCR line continues on the next page)

(B) Section 7.2 (lines 1905-1910; grep `the correctness argument is completely independent of these choices`):
> "We are at liberty to control (restrict) where the rules are applied or simply to stop the transformation after a certain number of steps, and the result will be a well-formed program. Furthermore, the correctness argument is completely independent of these choices."

(B) Section 7.4 (lines 1981-1986; grep `subsume deforestation`):
> "In terms of transformational power (but ignoring termination issues) Turchin's driving techniques, as realised in the supercompiler [...] subsume deforestation."

## Notes for the design

- For a Lean development the improvement route costs: a cost-instrumented operational semantics, contextual improvement as a relation, a context lemma or a simulation-style proof technique for it (Sands uses "improvement simulation"), the improvement theorem itself, and one local lemma per driving rule. The payoff is that fold is handled once and whistle/generalisation need no semantic proof at all.
- The alternative taken by all three *mechanised* developments in this lane is to avoid the improvement theorem: Krustev 2010 has no fold (loop unrolling only), Krustev 2014 pushes fold correctness into a user-discharged commutation hypothesis, the Agda staged-MRSC work proves no semantic theorem. See `en-2010-krustev-simple-supercompiler-verified-in-coq.md`, `en-2014-krustev-modular-verification-mrsc.md`, `en-2014-grechanik-klyuchnikov-romanenko-staged-mrsc.md`.
- A third route, used by Mendel-Gleason and Hamilton (cited by Klyuchnikov, not fetched here), is bisimulation on cyclic proofs; it loses the efficiency statement.
