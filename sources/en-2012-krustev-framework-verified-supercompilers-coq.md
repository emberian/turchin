# Krustev 2012: Towards a framework for building formally verified supercompilers in Coq

STATUS: not obtained.

**Citation.** Dimitur Krustev. "Towards a Framework for Building Formally Verified Supercompilers in Coq." In H.-W. Loidl, R. Peña (eds.), *Trends in Functional Programming (TFP 2012)*, LNCS 7829, Springer, 2013, pp. 133-148. DOI 10.1007/978-3-642-40447-4_9. (Citation text as given in the reference list of Krustev 2014, `paperbin/krustev2014-modular-verification-multi-result-supercompilers.txt` lines 770-773.)

**What was tried.**
- Springer: paywalled (https://link.springer.com/chapter/10.1007/978-3-642-40447-4_9).
- OpenAlex lists no open-access location for the DOI.
- Semantic Scholar paper id e56ffb2a1acae3e4d6a9bafd206d33068cfb562f via citeseerx (`https://citeseerx.ist.psu.edu/document?repid=rep1&type=pdf&doi=<id>`): redirected to the Internet Archive, which was returning its "temporarily offline" page throughout this session (2026-11-27).
- The author's publications page https://sites.google.com/site/dkrustev/Home/publications : loads, but the document links are embedded Drive widgets that are not retrievable with a plain HTTP client.
- No public source repository under the author's name was found through the GitHub API.

**What can be said without the text.** Nothing about its theorems is stated here from the paper itself. What later papers by the same author say about it, from texts on disk:

- Krustev 2014 positions its own contribution against earlier work as moving to the multi-result (MRSC) setting and to "a more streamlined set of primitive operations", starting from the Agda model of Grechanik et al. ported to Coq. It cites the 2012 paper as reference [13] without restating its theorems (grep `Towards a framework for building formally verified supercompilers in` in the 2014 .txt).
- Krustev 2016 (`paperbin/krustev2016-supercompiler-assisting-its-own-formal-verification.txt`, lines 1024-1030; grep `mostly concentrated`) summarises the post-2010 work, including this paper among its references [16, 17, 21], as "providing general frameworks, which can simplify the verification of many different supercompilers", all done in "a general proof assistant (Coq, Agda)".

(from memory, unverified): the 2012 paper defines, in Coq, a generic single-result supercompiler parameterised by an abstract driving/normalisation interface for a small first-order object language, uses an inductive-bar whistle in place of the Kruskal axiom of the 2010 paper, and proves semantics preservation of the generic algorithm from hypotheses on the parameters; it has no end-to-end verified supercompiler for a language with general recursion. I could not check any of this against the text, so the report's table lists this system as "not obtained; theorem not stated".

**Why it matters and what to do.** It is the middle step between `en-2010-krustev-simple-supercompiler-verified-in-coq.md` (concrete, toy language, no fold) and `en-2014-krustev-modular-verification-mrsc.md` (generic, multi-result, fold by commutation hypothesis). If the lane lead has institutional Springer access, this is the one paywalled item in the verified cluster worth fetching; the 2014 paper's statements are likely a superset of its design.
