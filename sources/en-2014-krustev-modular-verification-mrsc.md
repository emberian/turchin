# Krustev 2014: An approach for modular verification of multi-result supercompilers

STATUS: obtained. (Its predecessor, Krustev TFP 2012, was not obtained: see `en-2012-krustev-framework-verified-supercompilers-coq.md`.)

**Citation.** Dimitur Nikolaev Krustev. "An Approach for Modular Verification of Multi-Result Supercompilers." In A. V. Klimov, S. A. Romanenko (eds.), *Proceedings of the Fourth International Valentin Turchin Workshop on Metacomputation (META 2014)*, Pereslavl-Zalessky, University of Pereslavl, 2014, pp. 177-193 (first page 177 inferred from running heads 179-193; unverified).
Fetched from http://meta2014.pereslavl.ru/papers/2014_Krustev__An_Approach_for_Modular_Verification_of_Multi-Result_Supercompilers.pdf
On disk: `paperbin/krustev2014-modular-verification-multi-result-supercompilers.pdf` / `.txt` (794 lines; `_` in Coq identifiers is rendered as a space).
Coq sources: the paper points to https://sites.google.com/site/dkrustev/Home/publications ; I did not obtain them (the page embeds Drive links that need a browser session).

## What it says that matters

A Coq development of a **generic, object-language-independent** big-step multi-result supercompiler `mrsc`, with a semantics-preservation theorem that holds for *every* graph it returns, parameterised by hypotheses the user must discharge for a concrete language.

- **Prover**: Coq. The paper gives statements; "All proofs, some auxiliary definitions, and most lemmas are omitted" from the text.
- **Object language**: none fixed. Section variables: `Cfg : Type` (configurations), `Val`, `EvalEnv`, an evaluator `evalCfg : EvalEnv -> Cfg -> nat -> option Val` (fuel-indexed, required monotone in the fuel; partiality is modelled as `nat -> option A`, not coinduction).
- **Driving plus generalisation, as one primitive**: `mrscSteps : Cfg -> list (list Cfg)`. Each inner list is one alternative way to decompose the configuration (a driving step or some generalisation), giving the list of child configurations. Multi-result means all alternatives are explored.
- **Trees and graphs**: `CfgTree` (potentially infinite set of driving trees produced by `buildCfgTrees`), and `CfgGraph` with constructors `CGForth c gs` (a node with subgraphs) and `CGBack n f` (a back edge: index `n` into the list of ancestors on the path, plus a *configuration transformer* `f : Cfg -> Cfg` relating the ancestor to the current configuration, i.e. the renaming/substitution of the fold). `graph2tree` unfolds a graph into a tree by replaying the ancestor's subgraph through `f`.
- **Whistle**: an inductive bar, `BarWhistle Cfg` (a decidable `dangerous` predicate on histories plus a proof `Bar dangerous []`), following Grechanik et al. The main function `mrscHelper` recurses *structurally on the bar proof*, which is what makes it a total Coq function. No Kruskal axiom.
- **Folding**: a parameter `tryFold : list Cfg -> Cfg -> option (nat * (Cfg -> Cfg))`.
- **Theorems (as printed)**:
  1. `Theorem evalGraph_evalCfgTree : forall env g, EvalEquiv (evalGraph env g) (evalCfgTree env (graph2tree g)).` Evaluating a graph equals evaluating its unfolding.
  2. `Theorem graph2tree_mrsc_In_buildCfgTrees : forall c g, In g (mrsc c) -> TreeInSet (graph2tree g) (buildCfgTrees c).` Every graph `mrsc` returns unfolds to a tree that pure driving (no folding, no whistle) could have built.
  3. Main: `Theorem mrsc_correct : forall env g c, In g (mrsc c) -> EvalEquiv (evalGraph env g) (evalCfg env c).`
- **Hypotheses left to the user** (the real proof obligations for a concrete supercompiler):
  - `evalCfg_evalCfgTree_equiv`: every *driving tree* of `c` evaluates like `c`. This is "driving and generalisation steps preserve semantics", language-specific, and called "the cornerstone".
  - Four conditions on `tryFold`: `tryFold_nil_None`; `tryFold_length` (the index is in range); `tryFold_funRelatesCfgs` (if folding to ancestor `c1` with `f`, then `c = f c1`); `tryFold_funCommutes` (`f` commutes with driving steps: `CommutesWithSteps f`). The last is what makes "unfold the back edge by replaying the ancestor's subtree through `f`" produce a legitimate driving tree.
  - monotonicity of `evalCfg`.
- **What is NOT covered**:
  - No instantiation. "it has not been field-tested yet on specific supercompilers"; an SLL supercompiler verification was started and "is not complete". So the theorem has no inhabitant exhibited in the paper, and whether a realistic fold (instance-of with substitution, plus generalisation via `let`) satisfies `tryFold_funCommutes` is not shown.
  - Residual program generation: the theorem is about `evalGraph`, an interpreter of the *graph*. Turning the graph into a program of the object language and proving that step is outside.
  - The whistle's quality or that any particular whistle is a bar (the bar is a parameter).
  - Efficiency (no improvement statement).
  - Termination of the residual program versus the source is covered only as far as `EvalEquiv` on fuel-indexed evaluators captures it (equal results when either converges).
- **Benchmarks**: none.
- **Self-application**: not discussed.

## Verbatim quotes

Abstract (grep `has not yet been studied in detail`):
> "The problem of preservation of semantics by multi-result supercompilers has not yet been studied in detail. So, while the implementation of a new multi-result supercompiler is simplified by the high degree of modularity, its verification is not."

Section 1 (lines 86-88; grep `can also be obtained by performing multi-result driving alone`):
> "A key idea for simplifying and modularizing the overall correctness proof is the assumption that any graph created by multi-result supercompilation, if unfolded to a tree, can also be obtained by performing multi-result driving alone."

Section 1 (lines 105-110; grep `has no impact on seman`):
> "The advantage is that the impact of folding is limited only to checking its specific conditions; other parts of the proof can ignore folding completely. The whistle is used only for ensuring termination, and has no impact on semantics preservation at all."

Footnote 2 (line 141; grep `All proofs, some auxiliary definitions, and most lemmas are omitted`):
> "All proofs, some auxiliary definitions, and most lemmas are omitted."

Section 5.3 (lines 530-534; grep `is the main task left to the user of the approach`):
> "The last assumption is the main task left to the user of the approach to verify individually in each particular case."

Section 6 (grep `has not been field-`, `is not complete`):
> "The main disadvantage of the current approach is that it has not been field-tested yet on specific supercompilers."
> "Although the verification of this supercompiler - using the proposed approach - is not complete, it has already pointed to some improvements."

## Notes for the design

- This is the most reusable mechanised *theorem shape* in the literature: `In g (mrsc c) -> EvalEquiv (evalGraph g) (evalCfg c)`, proved once, generic in `Cfg`. It handles fold without the improvement theorem by demanding a commutation property of the fold's configuration map. A Lean port is small. The risk is entirely in the hypotheses: nobody has shown them for a language with recursion and msg-generalisation.
- Fold correctness here is *not* a cost argument. It works because `graph2tree` literally unrolls the back edge; correctness of an infinite unrolling is then a statement about fuel-indexed evaluation of trees. Compare Sands (cost amortisation) and Klyuchnikov (same, by hand).
- The back-edge representation `CGBack (n : nat) (f : Cfg -> Cfg)` stores a *function* in the graph. That is convenient for proof and unusable as data for a self-applicable supercompiler (the outer level cannot inspect a closure); a first-order representation (substitution as data) would be needed.
