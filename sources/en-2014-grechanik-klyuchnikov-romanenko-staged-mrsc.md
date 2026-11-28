# Grechanik, Klyuchnikov, Romanenko 2014: Staged multi-result supercompilation (Agda)

STATUS: obtained (paper and repository README; the Agda sources themselves were not read).

**Citation.** Sergei A. Grechanik, Ilya G. Klyuchnikov, Sergei A. Romanenko. "Staged Multi-Result Supercompilation: Filtering by Transformation." In A. V. Klimov, S. A. Romanenko (eds.), *Proceedings of the Fourth International Valentin Turchin Workshop on Metacomputation (META 2014)*, Pereslavl-Zalessky, University of Pereslavl, 2014, pp. 54-78. Extended version of Keldysh Institute Preprint No. 70, 2013 ("Staged multi-result supercompilation: filtering before producing").
Fetched from http://meta2014.pereslavl.ru/papers/2014_Grechanik_Klyuchnikov_Romanenko__Staged_Multi-Result_Supercompilation__Filtering_by_Transformation.pdf
On disk: `paperbin/grechanik-klyuchnikov-romanenko2014-staged-multi-result-supercompilation.pdf` / `.txt` (1131 lines; Agda Unicode is partly lost in the text layer).
Repository: https://github.com/sergei-romanenko/staged-mrsc-agda (README at https://raw.githubusercontent.com/sergei-romanenko/staged-mrsc-agda/master/docs/README.md states "Usable with Agda 2.5.2 and stdlib 0.13").

## What it says that matters

An Agda model of big-step multi-result supercompilation that is *abstract in the object language*, with machine-checked theorems about **sets of graphs**, not about program semantics.

- **Prover**: Agda. Modules named in the paper: `Graphs.agda`, `BigStepSc.agda`, `BigStepScTheorems.agda`, `BarWhistles.agda`, `Whistles.agda`, `GraphsTheorems.agda`, `Util.agda`.
- **Object language**: none fixed. A "world of supercompilation" is a record `ScWorld` with fields: `Conf` (configurations), a folding relation (`Foldable h c`, decidable), a function `c =>` giving the list of alternative decompositions of `c` (each a list of child configurations; driving and all rebuildings together), and a bar whistle. The paper instantiates it for counter systems (Petri-net-like protocols); there is no functional object language with a semantics.
- **Graphs**: `Graph C ::= back c | forth c (gs : List (Graph C))`. A back node carries only the configuration (the ancestor is found by the fold relation, not stored).
- **Relational specs**: `h |-NDSC c --> g` (non-deterministic supercompilation: at each node either fold or pick any decomposition) and `h |-MRSC c --> g` (same, but building is allowed only when the history is not `dangerous`).
- **Whistle = inductive bar**: `data Bar {A : Set} (D : List A -> Set) : List A -> Set` with constructors `now : D h -> Bar D h` and `later : (forall c -> Bar D (c :: h)) -> Bar D h` (it lives in `Set`, so functions can recurse on it); a `BarWhistle` packages a decidable, monotone `dangerous` predicate with `bar[] : Bar dangerous []`. `naive-mrsc'` takes the bar as an argument and recurses on it; Agda's termination checker accepts the function because `bs c` is structurally smaller than `later bs`. The history and the configuration do not decrease.
- **Staging**: `naive-mrsc c = << lazy-mrsc c >>`. `lazy-mrsc` returns a `LazyGraph` (a compact representation of the *set* of graphs with Cartesian products left unexpanded); `<<_>>` expands it. Filters on the set of graphs (e.g. "contains no bad configuration", "minimal size") are replaced by *cleaners* on the lazy graph.
- **Theorems (as printed)**:
  - `MRSC->NDSC : h |-MRSC c --> g -> h |-NDSC c --> g`.
  - `|-MRSC-->⇔naive-mrsc : [] |-MRSC c --> g ⇔ g ∈ naive-mrsc c`: the function is sound and complete for the relation.
  - `naive≡lazy : (c : Conf) -> naive-mrsc c ≡ << lazy-mrsc c >>`.
  - Cleaner correctness, e.g. `cl-bad-conf-correct : <<_>> ∘ cl-bad-conf bad ≗ fl-bad-conf bad ∘ <<_>>`; similarly for the empty-graph cleaner and the minimal-size selector.
  - Totality of `naive-mrsc` and `lazy-mrsc` (by definition in Agda).
- **What is NOT covered**:
  - **No semantics preservation.** There is no evaluator for configurations or graphs in the model; the theorems relate graph-producing functions to each other and to the relational spec. That a graph in the set denotes a program equivalent to the source is not stated, let alone proved. (Krustev 2014 adds exactly this layer in Coq on top of the same big-step design: `en-2014-krustev-modular-verification-mrsc.md`.)
  - Residual-program generation.
  - That homeomorphic embedding is a bar. The bar is a field of the whistle record; which concrete whistles `Whistles.agda` provides was not read.
- **Benchmarks**: counts of graphs before and after cleaning for counter-system protocols (not extracted here; not relevant to self-application).
- **Self-application**: not discussed. The word "staged" refers to splitting graph generation from graph enumeration, not to Futamura-style staging of the supercompiler with respect to its input program.

## Verbatim quotes

Section 3 (lines 223-226; grep `an idealized model of big-step`):
> "We have formulated and implemented in Agda [2] an idealized model of big-step multi-result supercompilation [1]. This model is rather abstract, and yet it can [be instantiated]" (the sentence continues: the abstract model "has been instantiated to produce a multi-result supercompiler"; grep `abstract model has been instantiated to produce a multi-result supercompiler`)

Section 3.8 (lines 571-578; grep `is correct (sound and complete) with respect to`):
> "The function naive-mrsc is correct (sound and complete) with respect to the relation [MRSC]"
> "A proof of this theorem can be found in BigStepScTheorems.agda."

Section 3.9 (lines 590-598; grep `the purpose of the parameter b is to persuade the termination checker`):
> "But Agda's termination checker still accepts this recursive call, because the second parameter does become smaller (later bs becomes bs c)."
> "Thus the purpose of the parameter b is to persuade the termination checker that the function terminates. If lazy-mrsc is reimplemented in a language in which the totality of functions is not checked, the parameter b is not required and can be removed."

Section 3.5 (grep `can also be produced by non-deterministic supercompilation`):
> "Multi-result supercompilation is a special case of non-deterministic supercompilation, in the sense that any graph produced by multi-result supercompilation can also be produced by non-deterministic supercompilation"

Section 4 (line 705; grep `A formal proof of naive`):
> "A formal proof of naive≡lazy can be found in BigStepScTheorems.agda."

## Notes for the design

- The inductive bar is the idea to take. In Lean 4: `inductive Bar (D : List C -> Prop) : List C -> Prop | now : D h -> Bar D h | later : (forall c, Bar D (c :: h)) -> Bar D h` (it must live in `Type` or use `Acc`-style well-founded recursion for the supercompiler to compute by recursion on it). It makes "the whistle eventually blows on every infinite history" a first-class hypothesis; proving it for homeomorphic embedding is a constructive Kruskal/Higman theorem, which exists in Coq/Agda/Isabelle literature (from memory, unverified) but is not supplied by this paper.
- The "sound and complete with respect to a relation" theorem is a good regression harness for refactoring a supercompiler (naive versus optimised implementations), but it is not a correctness theorem about residual programs. The README's and paper's use of "correct" should not be read as semantic correctness.
