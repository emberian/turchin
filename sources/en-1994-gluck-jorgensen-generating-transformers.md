# Glück, Jørgensen 1994: Generating transformers for deforestation and supercompilation

STATUS: obtained (author version, 17 pages).

**Citation.** Robert Glück, Jesper Jørgensen. "Generating Transformers for Deforestation and Supercompilation." In B. Le Charlier (ed.), *Static Analysis (SAS'94)*, LNCS 864, Springer, 1994, pp. 432-448 (page range from memory, unverified). DOI 10.1007/3-540-58485-4_57.
Fetched from http://web.archive.org/web/2id_/http://citeseerx.ist.psu.edu/viewdoc/download?doi=10.1.1.36.5748&rep=rep1&type=pdf
On disk: `paperbin/gluck-jorgensen1994-generating-transformers-for-deforestation-and-supercompilation.pdf` and `.txt` (854 lines; ligatures dropped by `pdftotext`, restored in quotes). Locations are section + .txt line.

Companion: `en-1994-gluck-jorgensen-generating-optimizing-specializers.md` (the call-by-value predecessor, ICCL'94).

## What it says that matters

This paper obtains a stand-alone program that behaves like a (simple) supercompiler **without ever running a supercompiler on a supercompiler**. What is self-applied is an ordinary *offline partial evaluator* (Similix). The supercompiler is the residual program.

How, exactly:

1. Write an interpreter `Int` for the object language `L` (first-order, call-by-name, constructors and `case`) in the partial evaluator's language (Scheme). `Int` takes the `L`-program `P`, `P`'s static input `D1`, and `P`'s dynamic input.
2. Make it a **two-level interpreter**: two environments, so that everything derived from `P` and `D1` lives in arguments that the binding-time analysis classifies as static, and only the dynamic input's values are dynamic. With a naive interpreter `D1` gets mixed with dynamic data in one environment and the BTA marks everything dynamic; the paper's work is the sequence of semantics-preserving rewrites of the interpreter (each with a small equivalence theorem, Theorems 1-4) that fix this.
3. The key representation change: bind interpreter variables to *unevaluated L-expressions* (static syntax) with the dynamic leaves in a separate environment `rho`. The interpreter then manipulates `L`-terms symbolically; residual code is generated only where `rho` is consulted. This interpreter "never builds intermediate data structures" at run time, so its specialisations do not either: the generated transformer is a **deforestation algorithm**.
4. One more change, to the `case`-on-variable rule (3.4): in the selected branch, substitute the pattern for the scrutinised variable in the (static) branch expression: `R[case x of as] rho = let c(e) = rho x in R[e_c[p_c/x]] rho[x_c -> e]`. This is positive information propagation. The generated transformer now passes the KMP test and does "a certain class of theorem proving tasks". They call it a version of Turchin's supercompiler; it is positive driving with identical-term folding.
5. Generation: `Spec = Cogen(Int_ssd)` using Similix's compiler generator (equivalently the 2nd "specializer projection" `Spec = [[Mix]](Mix, Int)` with division static-static-dynamic). The **third** projection gives a specialiser generator, which is literally the same program as the ordinary cogen.

Why this sidesteps the online self-application problem: the program that is specialised by `Mix` is *an interpreter annotated offline*, not an online specialiser. All of the would-be supercompiler's "decisions" (which subterm is the redex, which constructor a pattern has) are computations on static syntax; the JGS staticness tests never arise because there is no tagged `On-Value` domain. The cost is that the generated transformer has exactly the control that Similix has:

- **Folding / whistle**: the generated transformer folds only where the partial evaluator inserts memoisation points, and only on *identical* static arguments (after a normalisation of the term representation). Similix puts memo points at dynamic conditionals; this alone lets the generated deforester loop on `ones = 1:ones`, so the user places memo points by hand at the unfold rules. Mix's structural-induction strategy would place them automatically.
- **Generalisation**: none. "Because static data can grow unboundedly [...] the termination of the generated supercompiler can not be guaranteed." The generated supercompiler does not terminate on the proof of `x+y = y+x`.
- **Correctness**: extensional correctness of the generated transformer is *derived*, not proved separately: (partial) correctness of the specialiser (mix equations) plus correctness of the interpreter (their Theorem 4 chain). Intensional correctness ("really deforests") is argued informally and they say a real proof "would require an operational analysis of the involved partial evaluator".
- **Numbers**: generation time 2.51 s for the deforester (2416 cons cells) and 2.58 s for the supercompiler (2544 cons cells), Similix 5.0 / Chez Scheme 3.2 on a Sparc. No residual-program size table beyond worked examples.
- **Self-applicability of the result**: not achieved and posed as an open question. The generated supercompiler is a Scheme program transforming `L`-programs into Scheme; it is not written in `L` and cannot be applied to itself. They ask whether one can "automatically generate more powerful, self-applicable specializers" and whether the generation can be bootstrapped repeatedly.

## Verbatim quotes

Abstract (lines 13-17; grep `straightforward interpretive`):
> "We show that a few semantics-preserving transformations applied to a straightforward interpretive definition of a first-order, call-by-name language are sufficient to generate Wadler's deforestation algorithm and a version of Turchin's supercompiler using a partial evaluator."

Introduction (lines 30-32; grep `transformations than the self-applicable partial evaluator used for their genera`):
> "This is noteworthy because the generated transformers achieve stronger transformations than the self-applicable partial evaluator used for their generation."

Section 2.2 (lines 126-128; grep `are actually the same`):
> "Note that the specializer generator Specgen and the compiler generator Cogen in the third projections are actually the same."

Section 2.4 (lines 166-170; grep `becomes dynamic in the interpreter`):
> "One will hardly be successful in obtaining anything but trivial residual programs for the L-program P using a straightforward L-interpreter because P's static input D1 is usually 'mixed' with P's dynamic input in the interpreter. As a result, the input D1 becomes dynamic in the interpreter and cannot be exploited at specialization time."

Section 5, Correctness (lines 501-503; grep `is a consequence of the Mix-equations`):
> "This is a consequence of the Mix-equations [JGS93]. The (partial) correctness of the generated transformer follows from the (partial) correctness of the specializer and the correctness of the interpreter R which is a consequence of Theorem 4."

Section 5, memoisation (lines 542-546; grep `may fail to terminate, e.g. given`):
> "Similix inserts memoization points at dynamic conditionals (and dynamic lambdas). [...] As a consequence the deforestation algorithm generated by Similix may fail to terminate, e.g. given the program ones = 1:ones (which makes sense in a call-by-name language)."

Section 5.2 (line 585; grep `The generation time was 2.51 s`) and 6.1 (line 687-688; grep `is 2544 cons cells`):
> "The generation time was 2.51 s. The size of the transformer is 2416 cons cells"
> "The generation time was 2.58 s. The size of the generated supercompiler is 2544 cons cells."

Section 6.1 (lines 643-646; grep `seemingly small change`):
> "It is a surprising fact that this, seemingly small change, radically increases the power of the generated transformer, allowing transformations which neither the generic partial evaluator (i.e. Similix) nor the deforestation algorithm can perform."

Section 6.1, Termination (lines 677-682; grep `can not be guaran`):
> "Because static data can grow unboundedly, as a result of changing rule (3.7), the termination of the generated supercompiler can not be guaranteed as in the case of the deforestation algorithm. This is also true for supercompilers implemented by hand, so this not a drawback of automatic transformer generation. To ensure termination more sophisticated folding strategies are required. This is a topic of current research."

Section 6.2 (line 724; grep `cannot be directly proven`):
> "a slightly more difficult commutativity theorem x+y=y+x cannot be directly proven (the generated specializer does not terminate)."

Section 8 (lines 756-758; grep `How to tame termination and`):
> "Future work is desirable in several directions: How to tame termination and generalization in the generated transformers? Can one automatically generate more powerful, self-applicable specializers? What is the minimal functionality a generic specializer must provide?"

## Notes for the design

- This is the cleanest existing evidence that the *driving* part of a supercompiler is a specialisation of an interpreter: positive driving = interpreter over symbolic terms + substitution in the `case` rule. A verified route suggested by the paper: prove a small-step interpreter correct, prove a generic specialiser correct once, and obtain the driver as a residual program whose correctness is a corollary. Nobody has mechanised that route.
- What cannot be obtained this way is the history-based whistle and msg generalisation: an offline PE has no place for "compare against every ancestor and rebuild". Any supercompiler-with-whistle obtained by specialisation needs the whistle either inside the interpreter (then the history is interpreter data, and its binding time is the problem again) or inside the specialiser.
