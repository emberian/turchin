# Sørensen 1994: Turchin's supercompiler revisited (MSc thesis)

STATUS: obtained (153 pages).

**Citation.** Morten Heine Sørensen. *Turchin's Supercompiler Revisited: An Operational Theory of Positive Information Propagation.* Master's thesis, Department of Computer Science, University of Copenhagen (DIKU), 1994. DIKU-rapport 94/17 (report number as cited by Sørensen-Glück-Jones and the Keldysh supercompilation pages; not printed in the text I read).
Fetched from http://web.archive.org/web/2id_/http://citeseerx.ist.psu.edu/viewdoc/download?doi=10.1.1.50.8214&rep=rep1&type=pdf
On disk: `paperbin/sorensen1994-turchins-supercompiler-revisited.pdf` / `.txt` (5898 lines; ligatures and many symbols dropped; line numbers below are .txt lines).

## What it says that matters

The long form behind the 1996 JFP paper, with the proofs the JFP paper only cites.

- **Languages**: a family of first-order lazy languages `M0`, `M1/2`, `M1` (increasing: pattern-matching `case`, equality conditionals); a rewrite interpreter `I` and the positive supercompiler `W` defined as an extension of `I` to terms with free variables.
- **Trees**: interpretation trees `T_I[t]` and transformation trees `T_W[t]`; the transformer is characterised through the (possibly infinite) transformation tree and a folding scheme giving a graph `G_W[t]`.
- **Proved on paper** (statement locations in the .txt):
  - Semantics preservation, Proposition 10.2.2 (line 3866): "For all t, if W[t] terminates then t =w W[t]", where `=w` is equivalence under the lazy (weak head normal form) semantics, the left side using the original definitions and the right side the new ones. Proof by induction on the definition of `W`. This is the correctness result Klyuchnikov refers to when he says Sørensen "proves correctness of the described supercompiler". It is conditional on termination of `W` and is for alpha-identical folding only.
  - Linearity of speedups, Theorem 11.1.8 (line 4120): the result of transformation plus post-unfolding, if it terminates, is faster than the original by at most a constant factor `a` (for all ground substitutions).
  - Idempotence of `W`, Proposition 11.1.9.
  - Characterisation of non-termination, Proposition 12.3.2 and Corollary 12.4.7: `W` fails to terminate iff the transformation tree contains an infinite branch of a described form; Theorem 12.4.3 is a Kruskal-style statement about infinite sequences of terms over finitely many function names (the seed of the 1995 whistle).
  - Undecidability, Theorem 12.5.4 (line 4645): "The W-halting problem is recursively unsolvable." So no exact whistle exists; any terminating strategy over-generalises somewhere.
  - Deforestation theorem and extensions (Theorems 13.1.1, 13.1.2, 13.1.4): `W` terminates on treeless input classes.
- **Chapter 6** restates the Futamura projections, metasystem transition, compiler and specialiser "extraction", and the Futamura projections by metasystem transition (Propositions 6.2.3, 6.5.2, 6.6.1, 6.7.1) as *equations*; no experiment.
- **Self-application**: discussed only as history and as an admitted omission. The preface says the problem "is dealt with in very little detail" and that "implementation of a self-applicable positive supercompiler with an automatic technique for ensuring termination should have been mentioned as future work". The historical section records the state of the art as of early 1994: one single self-application (Glück and Turchin), needing user-supplied information for termination, and "this situation has not changed since then".
- No whistle/generalisation algorithm (that is the 1995 paper), no benchmarks beyond worked examples.

## Verbatim quotes

Preface/addendum (lines 107-110; grep `The problem of self-application is dealt with in very little detail`):
> "The problem of self-application is dealt with in very little detail, and implementation of a self-applicable positive supercompiler with an automatic technique for ensuring termination should have been mentioned as future work in Section 15.3."

Chapter 1 history (lines 345-349; grep `only single self-application was considered`):
> "In 1988 the paper [Tur88] described the means of automatically ensuring termination of supercompilation. As far as the author knows, it is still the only paper on automatic termination of the supercompiler. In 1989 the first implementation of a self-applicable supercompiler was reported by Glück and Turchin [Glu89]. However, only single self-application was considered, and the supercompiler needed information from the user to ensure termination. As far as the author knows, this situation has not changed since then."

Proposition 10.2.2 (line 3866; grep `Proposition 10.2.2`):
> "For all t, if W[t] terminates then t =w W[t], where the left hand side uses definitions from the original program and the right hand side uses the new definitions computed by W."

Theorem 12.5.4 (line 4645; grep `halting problem is recursively unsolvable`):
> "Theorem 12.5.4 The W-halting problem is recursively unsolvable."

## Notes for the design

- Proposition 10.2.2 is a direct proof by induction on the transformer's definition, without improvement theory, and it suffices because folding is alpha-identical and each fold target is a function-call redex. It is the simplest correctness statement to mechanise first: `scp t = some t' -> t ≈ t'` for the no-whistle positive supercompiler.
- "Only single self-application, with user information for termination, and nothing since" (1994) plus JGS 1993 plus Glück 2009 plus Krustev 2016 give four dated statements of the same status across 23 years; see the ledger in the lane report.
