# Sørensen, Glück 1998/1999: Introduction to supercompilation; Sørensen 1998/2000: Convergence of program transformers in the metric space of trees; Leuschel 2002: Homeomorphic embedding for online termination of symbolic methods

STATUS: **none of the three obtained.** One note for the three because the reason is the same and nothing can be quoted.

## Citations

1. Morten Heine B. Sørensen, Robert Glück. "Introduction to Supercompilation." In J. Hatcliff, T. Æ. Mogensen, P. Thiemann (eds.), *Partial Evaluation: Practice and Theory* (DIKU 1998 International Summer School), LNCS 1706, Springer, 1999, pp. 246-270 (pages from memory, unverified). DOI 10.1007/3-540-47018-2_10.
2. Morten Heine B. Sørensen. "Convergence of program transformers in the metric space of trees." In *Mathematics of Program Construction (MPC'98)*, LNCS 1422, Springer, 1998, pp. 315-337 (pages from memory, unverified); journal version *Science of Computer Programming* 37(1-3):163-205, 2000 (pages from memory, unverified), DOI 10.1016/S0167-6423(99)00026-X.
3. Michael Leuschel. "Homeomorphic Embedding for Online Termination of Symbolic Methods." In T. Æ. Mogensen, D. A. Schmidt, I. H. Sudborough (eds.), *The Essence of Computation: Complexity, Analysis, Transformation* (Neil D. Jones festschrift), LNCS 2566, Springer, 2002, pp. 379-403 (pages as cited in the Mazeppa README). DOI 10.1007/3-540-36377-7_17.

## What was tried (2026-11-27)

- Springer chapter PDFs: paywalled (HTML returned).
- ScienceDirect PDF for (2), which OpenAlex lists as the open-access location: returned an HTML interstitial, not the PDF, to a plain HTTP client.
- citeseerx copies exist for all three (old ids 10.1.1.98.4404, 10.1.1.45.3006, 10.1.1.232.3195) but both the old-style download URLs through the Wayback Machine and the new-style citeseerx URLs keyed by Semantic Scholar paper id (89914ec90c94c2c7f4d026717b594e3ae8c37f02, ddeabc010f5ce7a28fa9b3eddf2843217a73a943, a0571238e390cfcafc663560fb790d16433475c3) ended at the Internet Archive's "temporarily offline" page on every attempt during the session. Other items fetched the same way earlier in the session succeeded, so a retry on another day will probably work.
- Leuschel: the Düsseldorf STUPS download path and a Southampton eprints guess both returned error pages.
- CORE: records exist, no full text.

## What other sources on disk say about them

These are second-hand and are quoted from the citing texts, not from the three papers.

- On (2): the 1995 whistle paper defers its termination proof to "an extended version" (`paperbin/sorensen-gluck1995-an-algorithm-of-generalization-in-positive-supercompilation.txt`, grep `is proved in an extended version`). The Mazeppa README credits (2), sections 4.6 and 4.7, for examples motivating the global/local node classification of histories.
- On (3): Mitchell 2010 cites it for the homeomorphic embedding as termination criterion (`paperbin/mitchell2010-rethinking-supercompilation.txt`, grep `homeomorphic embedding (Leuschel 2002)`); Mazeppa cites it for the claim that the embedding "has gained reputation for being an excellent technique for online termination checking of symbolic methods".

## Background statements, all (from memory, unverified)

- (1) is the standard tutorial presentation of the 1995 algorithm: the first-order language, driving, the partial process tree with fold and generalisation nodes, homeomorphic embedding with transient-reduction and global/local distinctions, and worked examples; no new theorems and no self-application.
- (2) proves termination of a class of transformers abstractly: a transformer is a sequence of trees; if the sequence is Cauchy in the metric on trees (trees agreeing to depth n are at distance 2^-n) and every limit is finite, the transformer terminates; the positive supercompiler with the embedding whistle and msg generalisation is an instance. This is the published proof of Theorem 4.11 of the 1995 paper.
- (3) compares homeomorphic embedding with well-founded-order approaches to online termination and shows the embedding is strictly more powerful than any monotonic simplification ordering used as a whistle (it admits every sequence they admit); it discusses the plain embedding's blind spots (it identifies all variables, so `p(X,X)` and `p(X,Y)` embed each other) and the stricter "homeomorphic embedding with variable handling" used in partial deduction, and notes that deciding the embedding is polynomial but not cheap in practice.

None of these three statements should be relied on for the design documents until the texts are fetched.
