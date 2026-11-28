# Klyuchnikov 2009/2010: HOSC under the hood, and HOSC proof of correctness

STATUS: obtained, both preprints (English versions).

**Citations.**
- (U) Ilya G. Klyuchnikov. "Supercompiler HOSC 1.0: under the hood." Keldysh Institute Preprints, No. 63, Moscow, 2009, 28 pp. Fetched from https://keldysh.ru/papers/2009/source/prep2009_63_eng.pdf . On disk: `paperbin/klyuchnikov2009-supercompiler-hosc-1-0-under-the-hood.pdf` / `.txt` (1148 lines).
- (P) Ilya G. Klyuchnikov. "Supercompiler HOSC: proof of correctness." Keldysh Institute Preprints, No. 31, Moscow, 2010, 28 pp. Fetched from https://keldysh.ru/papers/2010/source/prep2010_31_eng.pdf . On disk: `paperbin/klyuchnikov2010-supercompiler-hosc-proof-of-correctness.pdf` / `.txt` (1196 lines).
- Cited by (P) but not fetched: I. Klyuchnikov, "Supercompiler HOSC 1.1: proof of termination", Preprint 21, Keldysh Institute of Applied Mathematics, Moscow, 2010 (reference [10] of (P)).

## (U) The data structures and the loop

- **Object language HLL**: higher-order, call-by-name, untyped terms with Hindley-Milner typing assumed for input: variables, constructors, lambda, application, `case`, local `letrec`, and `let` (the last only as the *result of generalisation*, never in source).
- **Configuration**: an HLL expression with free variables. No environment, no restrictions.
- **Process tree**: directed tree, nodes labelled with expressions. **Partial process tree**: the same, where (i) node labels may be `let`-expressions (from generalisation), and (ii) a leaf `beta` may carry a *return edge* `beta => alpha` to an ancestor `alpha` whose expression is a renaming of `beta`'s. The node operations provided are `ancestor(t, beta, R)` for three relations `R`: renaming, instance, and coupling-embedding; plus `drive`, `fold`, `abstract`, `children`, `unprocessedLeaves`.
- **Whistle**: "extended" homeomorphic embedding on expressions with binders, parameterised by a table `rho` relating bound variables of the two terms. Three kinds: embedding of variables, diving, coupling. Only **coupling** (`Ec`, same head construct at the root) triggers generalisation; a pure dive does not.
- **Generalisation**: most specific generalisation of two *coupled* expressions, represented as a `let`.
- **The loop** (Fig. 7), for the first unprocessed leaf `beta`: (1) if trivial, drive; (2) else if an ancestor is a renaming, fold; (3) else if an ancestor `alpha` has `beta` as an instance, generalise `beta` (downward: `abstract(t, beta, alpha)`); (4) else if an ancestor `alpha` is coupling-embedded in `beta`, generalise **`alpha`** (upward: `abstract(t, alpha, beta)`, the subtree below `alpha` is replaced); (5) else drive.
- **Residualisation** (Fig. 8 of U, Fig. 7 of P): two mutually recursive functions walk the partial process tree; each node that is the target of return edges becomes a local `letrec` whose parameters are the free variables that *differ* between the node and its repeats (so residual `letrec`s may have free variables: an automatic static-argument transformation).
- Implementation language: Scala (from memory, unverified; neither preprint's text states it or a line count).

## (P) What is proved, by hand

Method: Sands's improvement theory. Cost unit = unfolding of a function call. `e1` is improved by `e2` as in Sands; **strong improvement** = improvement plus operational equivalence.

Supercompilation is first restated as a **transformation relation** (non-deterministic rules that say what a correct partial process tree looks like, with no whistle and no strategy). Three relations of increasing liberality:

- `HOSC0`: folding allowed only for configurations of the form `con<f>` (a function call in redex position). Differs from Sands's higher-order deforestation only by having a generalisation step.
  - **Theorem 18**: for a partial process tree built by the `HOSC0` rules, at every node `alpha`, `alpha.expr` is *strongly improved by* the residual expression generated for `alpha`. Proof by induction on the structure of the expression, using Sands's improvement laws (their Proposition 17) and the local improvement theorem (their Theorem 16).
  - Corollary 20 ("Correctness of the transformation relation HOSC0"): `e` is strongly improved by `SC0[[e]]`. So `HOSC0` never produces a slower program in call count.
- `HOSC1/2`: folding allowed for *all* configurations (e.g. on a `case` or a constructor).
  - **Theorem 21**: "Let t be a partial process tree of an expression e built according to the rules in Fig. 5. Let SC1/2[[e]] be a residual program extracted from the tree t according to the rules in Fig. 7. Then e is operationally equivalent to SC1/2[[e]]." Proof trick: for each folded configuration `c_i` not of the form `con<f>`, add a fresh function `g_i` to the *source* program with body `c_i`, and replace `c_i` by a call; the modified source is strongly improved by the residual via `HOSC0`, and the modified source is equivalent to the original. **Improvement is lost**: "H1/2[[e]] and H[[e]] are not guaranteed to be improvements".
- `HOSC`: the full relation (residual `letrec`s with free variables). Equivalence again.
- Typing: residual programs may have *more general* inferred types than the source; fixed by inserting explicit type constraints.

**Scope of the proof.**
- Proved: operational equivalence of source and residual for any tree satisfying the relation. Hence partial correctness of HOSC *as an algorithm*, on the unverified premise that the Scala code only builds trees satisfying the relation.
- Termination of the algorithm (whistle + generalisation) is a separate preprint (HOSC 1.1 termination), also by hand.
- Nothing is mechanised. The link between the Scala implementation and the relation is by inspection.
- Call-by-name only; sharing is not modelled.

**Benchmarks**: none in either preprint (no timings, no residual sizes).

**Self-application**: not mentioned in either. HOSC is written in Scala and processes HLL.

## Verbatim quotes

(P) Section 1 (lines 80-87; grep `ortogonal to the problem of termination`, `this implies the total correctness`):
> "In the context of supercompilation the problem of correctness is, in a sense, ortogonal to the problem of termination. In this paper we abstract from the problem of termination and reformulate supercompilation of higher-order functions in the form of a transformation relation."
> "Since HOSC 1.1 satisfies the transformation relation formulated in this paper, this implies the total correctness of the supercompiler HOSC 1.1."

(P) Section 1 (lines 101-105; grep `folding being allowed for`):
> "The correctness proof for deforestation is based on the fact that, given two configurations c1 and c2, folding is performed only if c1 = con<f> (so that the next reduction step is going to be an unfolding of f). The transformation relation HOSC does not impose such a restriction, folding being allowed for any pair of configurations."

(P) Section 6 (line 976; grep `are not guaranteed to be improvements over`):
> "Note that H1/2[[e]] and H[[e]] are not guaranteed to be improvements over [the original]" (the sentence continues past a page break and a figure in the .txt)

(P) Section 7, survey of what had been proved by 2010 (lines 1050-1062; grep `A proof of partial correctness of SCP4 has not been published yet`, `A proof of correctness of Supero has not been published yet`, `Krustev verified a simple supercompiler mechanically`):
> "A proof of partial correctness of SCP4 has not been published yet."
> "Mitchell described a supercompiler Supero for a subset of Haskell [17, 16]. A proof of correctness of Supero has not been published yet."
> "Krustev verified a simple supercompiler mechanically [13]."

(P) Section 7 (lines 1043-1049; grep `SCP4 may extend the domain of programs it transforms`):
> "SCP4 may extend the domain of programs it transforms [...] in some cases a residual program produced by SCP4 terminates and returns a result, while the original program does not terminate"

(U) Section 8 (grep `The fourth case is the central point of the algorithm`):
> "The fourth case is the central point of the algorithm: removing it would cause the supercompiler not to terminate for a lot of source programs!"

(U) Section 7 (lines 594-596; grep `possibly cyclic) graph, which is referred to as a partial process tree`):
> "The task of supercompilation is to turn this tree into a finite (possibly cyclic) graph, which is referred to as a partial process tree."

## Notes for the design

- "Transformation relation first, algorithm second" is the proof architecture worth copying: state a relation `Tree e t` (or a typing-like judgment on graphs) that admits every tree any whistle could produce, prove residualisation correct against the relation, then prove separately that the executable loop only produces related trees and terminates. Krustev 2014 and the Agda work have the same shape (their relation is "the graph unfolds to a tree in the set of all driving trees").
- If the Lean supercompiler folds only at function-call redexes, the simpler `HOSC0` argument applies and gives an improvement statement for free. Folding anywhere costs the improvement statement.
