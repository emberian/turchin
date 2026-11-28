# Krustev 2010: A simple supercompiler formally verified in Coq

STATUS: obtained (inside the META 2010 proceedings volume).

**Citation.** Dimitur Krustev. "A Simple Supercompiler Formally Verified in Coq." In A. P. Nemytykh (ed.), *Proceedings of the Second International Valentin Turchin Memorial Workshop on Metacomputation in Russia (META 2010)*, Pereslavl-Zalessky, Ailamazyan University of Pereslavl, 2010, pp. 102-127.
Fetched from http://meta2010.pereslavl.ru/accepted-papers/meta2010_issue.pdf (whole proceedings).
On disk: `paperbin/meta2010-proceedings-second-turchin-workshop-metacomputation.pdf` / `.txt`; this paper is .txt lines 4630-5700 approximately. `pdftotext` renders Coq identifiers containing `_` with a space (e.g. `sscp correct` is `sscp_correct`).

This is, as far as I could find, the first mechanically checked correctness proof of anything called a supercompiler.

## What it says that matters

- **Prover**: Coq. The supercompiler is a Coq function and is run inside Coq with `Eval vm_compute`.
- **Object language**: deliberately tiny, and *not* a functional language with recursion.
  - Values: binary trees `Val ::= VNil | VCons Val Val | VBottom`.
  - Expression language `Trm` (not Turing-complete, variable-free, point-free): `Nil`, `Cons`, `Sel HD|TL`, `Id`, `Cmp` (composition), `IfNil`, `Bottom`. Denotational semantics is a total Coq function `evalT : Trm -> Val -> Val`.
  - Programs: a single-loop imperative language `SWhileStmt` in Kleene normal form: `VAR <- init; WHILE cond DO VAR <- body DONE; VAR <- final`, each component a `Trm`. One variable, one loop. Big-step relational semantics `SWhileEvalRel`, and an executable fuel-indexed evaluator `evalKNF : nat -> KNFProg -> Val -> option Val`, proved equivalent to the relation.
- **Configuration**: the `init` expression of the KNF program (the only part that changes). **Process tree**: there is none. The "tree" is a *stream* `Stream KNFProg := nat -> KNFProg` of successive one-step loop unrollings of the program, each normalised. No branching, no graph.
- **Driving** is split into independently proved passes over `Trm`: `normConv` (normalisation = deforestation without unfolding, into a normal-form type `NTrm`) and `propagateIfCond` (positive information propagation, by explicit substitution at selector paths). `norm = propagateIfCond . normConv`. Theorem `normPreservesEval : forall t v, evalNT (norm t) v = evalT t v`.
- **Unfold/fold** are replaced by **one-step loop unrolling** `unrollToInit`: push one guarded iteration of the body into the initialiser and normalise. Correctness of one step: `evalKNF_unrollToInit`, under the side condition `strictTrm (condExp knf)`.
- **Whistle**: homeomorphic embedding `homemb` as an executable boolean function on first-order terms (`FOTerm`, with nullary and binary function symbols only), applied to the initialiser expressions injected into `FOTerm`.
- **Kruskal's theorem is an axiom**: `Theorem Kruskal : forall s : Stream FOTerm, exists i j, i < j /\ homemb (s i) (s j) = true. Admitted.` Everything about termination rests on it.
- **Generalisation**: none ("We ignore generalization for the time being").
- **The supercompiler**: `sscpCore alwaysSome unroll knf2trm n knf` builds the stream of unrollings, searches the first `n` elements for an embedded pair with `firstEmbedded`, and returns the unrolled program at that index (or `None` if no pair is found within `n`). `n` is a fuel-like search bound supplied by the caller.
- **Theorems (exact statements as printed)**:
  - Totality: `Theorem sscp_total : forall b knf, exists n, exists knf1, sscp b n knf = Some knf1.` (There *exists* a bound for which a result is returned; this uses the admitted Kruskal axiom. It is not a statement that a given call terminates with a result, and Coq functions are total anyway.)
  - Semantics preservation: `Theorem sscp_correct : forall b knf knf1 n v1 v2, strictTrm (condExp knf) -> sscp b n knf = Some knf1 -> ((exists d1, evalKNF d1 knf v1 = Some v2) <-> (exists d2, evalKNF d2 knf1 v1 = Some v2)).` Input and output programs produce the same value on every input, in both directions (so termination behaviour is preserved), provided the loop condition is strict.
- **What is NOT covered**: recursion/function calls in the object language; folding to an earlier configuration (the result is just "the program after m unrollings", there is no back edge); generalisation; any process graph; negative information; efficiency/improvement; Kruskal (assumed).
- **Benchmarks**: one worked example (`listHasWFalse` specialised to an input with a negated copy of its head): with positive propagation the residual initialiser makes the loop dead; without it the initialiser is several times larger. No timings.
- **Self-application**: not discussed. The supercompiler is written in Gallina and processes `KNFProg`; the two languages are unrelated.

## Verbatim quotes

Abstract (lines 4636-4648; grep `first, a very lim`):
> "The presented method relies on two important technical features to achieve a compact and modular formalization: first, a very limited object language; second, decomposing the supercompilation process into many sub-transformations, whose correctness can be checked independently."

Section 1 (lines 4697-4701; grep `we take Kruskal`):
> "The treatment of the 'whistle' brings no novelties beside the fact that the proof of termination is completely separated from the proof of (partial) correctness (Sect. 3.2). This is one of the few places where we 'cheat' a bit - we take Kruskal's tree theorem as an assumption, as its formal proof is a big topic of its own"

Section 1 (line 4702; grep `We ignore generalization for the time being`):
> "We ignore generalization for the time being, as it does not appear essential for our current definition of loop unrolling."

Section 1 (lines 4693-4694; grep `basic form of loop unrolling`):
> "Unfolding and folding are correspondingly replaced by a basic form of loop unrolling."

Section 3.2 (grep `so we just take it as an`):
> "It is beyond the scope of the current work to give a formal proof of this result, so we just take it as an assumption."

Section 3.4 (grep `Totality of the supercompiler function is a direct consequence`):
> "We consider two aspects of supercompiler correctness - totality and preservation of semantics. Totality of the supercompiler function is a direct consequence of totality of firstEmbedded"

Section 1 (grep `too limited to be practically useful`):
> "While the resulting supercompiler is too limited to be practically useful, it can still achieve interesting results on select small examples"

## Notes for the design

- The architecture lesson that survives into Krustev's later work and into the Agda developments: keep the whistle out of the semantic proof entirely. Correctness of the output is proved for *any* index into the stream of unrollings; the whistle only chooses the index.
- The price paid for mechanisation was removing exactly the hard parts: fold and generalisation. A Lean development that includes a real fold has no mechanised precedent in this paper.
- Kruskal as an axiom: by 2012-2014 this is replaced by an inductive bar (`Bar`/`BarWhistle`) that makes the whistle's termination content a constructive datum; see `en-2014-krustev-modular-verification-mrsc.md` and `en-2014-grechanik-klyuchnikov-romanenko-staged-mrsc.md`.
