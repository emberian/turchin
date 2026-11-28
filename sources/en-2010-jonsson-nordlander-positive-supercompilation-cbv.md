# Jonsson, Nordlander 2009/2010: Positive supercompilation for a higher-order call-by-value language

STATUS: obtained (the extended journal version).

**Citation.** Peter A. Jonsson, Johan Nordlander. "Positive Supercompilation for a Higher-Order Call-By-Value Language." *Logical Methods in Computer Science* 6(3:5), 2010, pp. 1-39. arXiv:1005.5278. Conference version: POPL 2009, pp. 277-288 (DOI 10.1145/1480881.1480916).
Fetched from https://arxiv.org/pdf/1005.5278
On disk: `paperbin/jonsson-nordlander2010-positive-supercompilation-higher-order-call-by-value.pdf` / `.txt` (1895 lines).

## What it says that matters

- **Object language**: higher-order, *call-by-value*, with `letrec`; implemented in the Timber compiler.
- **The call-by-value problem**: positive supercompilation as defined for lazy languages substitutes arguments into bodies and discards unused ones, so a looping or failing argument can disappear ("accidental termination"). Turchin's Refal supercompiler has this defect. Their fix: unfold/substitute a non-value argument only where a **strictness analysis** says the body is strict in it; otherwise keep a `let`.
- **Configuration**: an expression in an evaluation context `R<e>`; the driver `D[[e]]_{R,G,rho}` is a recursive function with the context, the definitions `G`, and a **memoisation list** `rho` of previously seen terms with their new function names.
- **Whistle**: homeomorphic embedding against the memo list. **Generalisation**: when the whistle blows the transformation "splits the input expression into strictly smaller terms that are driven separately in the empty context" (their Section 4, .txt lines 631-632; grep `smaller terms that are driven separately in the empty context`; two splitting mechanisms are described, the first based on msg; details in their Figures 6 and 8, not extracted).
- **Proved, on paper** (appendix A.1-A.20 for correctness):
  - Theorem 5.13 (Termination): "The driving algorithm D[[]] terminates for all inputs." Via Kruskal's tree theorem (their Theorem 5.5) and a weight that decreases; Lemma 5.10 says the memo list only holds terms built from the input.
  - Theorem 5.28 (Total Correctness): under side conditions on the environment, `R<e>` is *strongly improved by* the driven result (`R<e> ⊵s rho(D[[e]]_{R,G,rho})` in their notation). Uses Sands's improvement theorem (their 5.16), cost equivalence, and the local improvement theorem (their 5.27), adapted to call-by-value.
  - Not mechanised. The strictness analysis is assumed sound.
- **Benchmarks** (small programs; their Tables 1-3): all run times improve; binary size "slightly increased" (individual cases: +1316 bytes, about +10%); **compile time +10-15%**. This is two orders of magnitude gentler than Bolingbroke's numbers, on much smaller inputs and with a conservative whistle.
- **Self-application**: not mentioned.

## Verbatim quotes

Abstract (lines 17-23; grep `may introduce acci`):
> "Previous deforestation and supercompilation algorithms may introduce accidental termination when applied to call-by-value programs. This hides looping bugs from the programmer, and changes the behavior of a program depending on whether it is optimized or not."

Theorem 5.13 (line 863; grep `Theorem 5.13 (Termination)`):
> "Theorem 5.13 (Termination). The driving algorithm D[[]] terminates for all inputs."

Section 6 (lines 1067-1070; grep `Compilation times are increased by 10-15%`):
> "Binary sizes are slightly increased by the supercompiler, but all run-times are faster. [...] Compilation times are increased by 10-15% when enabling the supercompiler."

## Notes for the design

- If the object language of the Lean supercompiler is strict (and a self-applicable one written in its own object language, executed by Lean, effectively is), this paper is the reference for what must change in driving: no substitution of non-values into non-strict positions, or else the theorem has to be weakened to "residual terminates at least as often", as Bolingbroke and Turchin accept.
- Mazeppa takes the other way out (strict functions, lazy constructors); see `en-2024-mazeppa.md`.
