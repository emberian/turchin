# Sørensen, Glück 1995: An algorithm of generalization in positive supercompilation

STATUS: obtained (author preprint, 16 pages).

**Citation.** Morten H. Sørensen, Robert Glück. "An Algorithm of Generalization in Positive Supercompilation." In J. W. Lloyd (ed.), *Logic Programming: Proceedings of the 1995 International Symposium (ILPS'95)*, MIT Press, 1995, pp. 465-479 (page range from memory, unverified). DOI 10.7551/mitpress/4301.003.0048.
Fetched from https://citeseerx.ist.psu.edu/document?repid=rep1&type=pdf&doi=8d2fe193679b1e3c014c457b294ebd33a2735936
On disk: `paperbin/sorensen-gluck1995-an-algorithm-of-generalization-in-positive-supercompilation.pdf` and `.txt` (843 lines; `pdftotext` drops ligatures and the embedding symbol; quotes restore ligatures and write the embedding as `<|`). Page numbers of the proceedings are not on the preprint; locations are given by section and .txt line.

## What it says that matters

This is the paper that fixes the now-standard supercompiler loop: homeomorphic-embedding whistle over *ancestors*, fold if instance, otherwise generalise by most specific generalisation (msg).

- **Object language**: the first-order lazy language of the positive supercompiler (terms over variables, constructors, function calls, `case`).
- **Process tree** (Section 3): a tree whose nodes are labelled with terms; driving a node adds children (one per case branch, with the substitution applied). **Partial process tree** (Section 4.4): the same plus two extra node kinds.
  - `F`-node: label `F x1..xn`, `n` children (the arguments of the recursive call), and a dashed edge to an ancestor (the function being called).
  - `G`-node: label `G x1..xn`, `n+1` children: the generalised term `tg` and the `n` terms substituted out.
  - Leaves are marked (done) or unmarked (to process).
- **Whistle** (Section 4.2, Definition 4.2): homeomorphic embedding `s <| t` on terms, three rules. Variable: `x <| y` for any variables. Diving: `s <| sigma(t1..tn)` if `s <| ti` for some `i`. Coupling: `sigma(s1..sn) <| sigma(t1..tn)` if `si <| ti` for all `i`. For `case` the coupling rule additionally requires the patterns to be renamings of each other. All variables are identified, so it is a relation on term *shapes*.
- **msg** (Definition 4.5, Algorithm 4.6): `msg(s,t) = (tg, theta1, theta2)` with `tg theta1 = s`, `tg theta2 = t`, computed by the usual two rewrite rules (decompose equal head symbols; merge equal pairs of bindings).
- **The three operations** (Definition 4.9), on an unmarked leaf `N` labelled `t`:
  1. `UNFOLD(T,N)`: drive one step; add the children.
  2. `FOLD(T,M,N)`, when `t` is an instance of ancestor `M`'s label `s`: relabel `N` as an `F`-node with a dashed edge to `M`, children = the instantiating terms.
  3. `GENERALIZE(T,M,N)`, when `msg(s,t) = (tg, {xi := ti}, _)`:
     (a) if `tg` is not a variable: **delete all descendants of the ancestor `M`**, relabel `M` as a `G`-node with children `tg, t1..tm`. This is upward generalisation: work below `M` is thrown away.
     (b) if `tg` is a variable (the two terms have nothing in common at the root): do not touch `M`; instead *split* `N`: `split(sigma(t1..tn)) = (sigma, <t1..tn>)`, make `N` a `G`-node with children `sigma(y1..ym), t1..tm`.
- **Main loop** (Algorithm 4.10): while there is an unmarked leaf `N`: if no ancestor `M` has `WHISTLE(M,N)`, UNFOLD; else take the *nearest* such ancestor; FOLD if `N` is an instance of `M`, else GENERALIZE. Leaf selection order is left open. Only ancestors are searched, not the whole tree (they tie this to Turchin's principle that generalisation needs a common computation history).
- **Transient reductions** (Section 5.1): terms that drive deterministically (one child, no branching on a variable) are unfolded without consulting the whistle, and are skipped when comparing against ancestors. The paper's examples (Section 5) are all run with this modification.
- **Termination** (Theorem 4.11): "Algorithm 4.10 always terminates." The proof is *not in the paper*: it "is proved in an extended version". The stated ingredients: the embedding is a well-quasi-order (Kruskal), and there is a well-founded order under which every GENERALIZE strictly decreases the replaced label. (The full proof appears later in Sørensen's "Convergence of program transformers in the metric space of trees"; see `en-1998-sorensen-convergence-metric-space-of-trees.md`.)
- **Correctness (semantics preservation)**: not addressed in this paper.
- **Cost**: not discussed. The loop as stated tests each new leaf against every ancestor with a recursive embedding check, which is quadratic in path length times the cost of the check; later implementers report this dominating run time (Mitchell and Runciman 2007: over 90%; see `en-2007-mitchell-runciman-supercompiler-core-haskell.md`).
- **Benchmarks**: worked examples only (constant propagation, deforestation `append`, KMP). No timings or sizes.
- **Self-application**: not mentioned.

## Verbatim quotes

Abstract (line 10-14; grep `guarantees termination, yet it is not overly conservative`):
> "This paper presents a termination technique for positive supercompilation, based on notions from term algebra. [...] the technique guarantees termination, yet it is not overly conservative."

Section 4 (lines 221-224; grep `seems likely`):
> "The basic idea is as follows: if a leaf node M has an ancestor L and it 'seems likely' that continued driving will generate an infinite sequence L, ..., M, N, ... then M should not be driven any further."

Section 4.2 (lines 255-260; grep `all the subterms of ti are present in tj`):
> "The rationale behind using this relation is that, on the one hand, in any infinite sequence t0, t1, ... there definitely exists some i < j with ti <| tj. This ensures that driving does not proceed infinitely. On the other hand, if ti <| tj then all the subterms of ti are present in tj embedded in extra subterms."

Definition 4.9 3(a) (grep `delete all descendants of M`):
> "If tg is not a variable: delete all descendants of M, give M label G x1 ... xn and let M have m + 1 unmarked children labeled tg, t1, ..., tm."

After Algorithm 4.10 (lines 416-420; grep `has a meaning only if they have a common computation`):
> "This formulation of the supercompilation algorithm is in accordance with Turchin's generalization principle [24] which states that a generalization between two terms has a meaning only if they have a common computation history. Indeed, our algorithm searches only the ancestors of a leaf node."

Theorem and its status (lines 428-432; grep `is proved in an extended version`, `Theorem 4.11`):
> "The following theorem is proved in an extended version of this paper. The crucial properties is that <| is a wqo and that there is a wfo such that whenever GENERALIZE is used, the new term is strictly smaller according to this wfo."
> "Theorem 4.11 Algorithm 4.10 always terminates."

Section 6 (lines 706-709; grep `we push the problem of ensuring local termination to the global level`):
> "we do not distinguish between local and global termination in supercompilation. Rather we perform always exactly one step of unfolding. We do not perceive this as being conservative; rather we push the problem of ensuring local termination to the global level."

Section 7, on Turchin's 1988 whistle (lines 758-763; grep `have not been described in the literature`):
> "The termination technique described in [24] deals with the problem of nested function calls and uses a sophisticated strategy for structuring the stack to detect recurrent call patterns; it appears that our method is at least as good as that method. [...] Later versions of the supercompiler use more refined techniques, but have not been described in the literature."

## Notes for the design

- The termination argument has two parts that are separable in a proof assistant: (1) the whistle relation is a wqo (Kruskal's tree theorem, or an inductive `Bar` predicate that avoids stating Kruskal); (2) a measure showing generalisation cannot be repeated forever at one node. Krustev 2010 does (1) by *assuming* Kruskal as an axiom; the Agda and later Coq developments replace it with an inductive bar supplied as a parameter (see the verified-systems notes).
- GENERALIZE 3(a) mutates an ancestor and deletes a subtree. In a functional implementation that is a restart of the recursion from the ancestor (an exception or a rollback), which is what Bolingbroke's "rollback" and Mitchell's design decisions revolve around. HOSC and SPSC keep the explicit tree.
- Under self-application the ancestor chain is the data that matters: its length depends on the inner object program's run, which is dynamic for the outer level. The embedding test against "every ancestor" is then a loop over a dynamic-length list of partially known terms.
