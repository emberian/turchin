# Glück 1991: Towards multiple self-application

STATUS: not obtained

## Citation

Robert Glück. "Towards Multiple Self-Application". In: Proceedings of the Symposium on Partial Evaluation and
Semantics-Based Program Manipulation (PEPM '91), New Haven, Connecticut, ACM Press, 1991, pp. 309-320.
DOI 10.1145/115865.115900.

## What was tried

- dl.acm.org/doi/pdf/10.1145/115865.115900 returned HTTP 403 to a plain fetch; the Semantic Scholar API lists
  the only copy as CLOSED. One Kagi query found no mirror.
- The author's old DIKU home page URLs no longer resolve.

## What is said about it in texts on disk

Turchin 1996 (`paperbin/turchin1996-metacomputation-metasystem-transitions-plus-supercompilation.txt`,
grep: `which was originally developed for the Refal supercompiler`):

> "After returning to Europe Robert went to Copenhagen. He carried over the techniques of metacoding and doing MSTs, which was originally developed for the Refal supercompiler, to partial evaluation and list-based languages. In the early work on partial evaluation by N. Jones with co-workers [19] it was stated that in order to achieve good results in self-application, a preliminary binding time analysis ("off-line") was necessary. However, Robert showed ([11]) that with a correct use of metacoding, partial evaluation is self-applicable without any binding time analysis: "on line"."

Turchin and Nemytykh 1995 (`paperbin/turchin-nemytykh1995-metavariables-implementation-use-program-transformation.txt`,
grep: `which in terms of the`) restate this and identify "correct use of metacoding" with correct treatment of
elevated variables. Nemytykh, Pinchuk, Turchin 1996 credit this paper with the first published use of MST
schemes (their footnote 2, grep: `In a published form it`).

So the relevance for the lane is the claim that an on-line specialiser can be self-applied if each variable's
metacode level is tracked exactly. The paper's own experiments (which specialiser, how many levels, sizes) are
not known to us from a primary text. The sibling Western-line notes may have it.
