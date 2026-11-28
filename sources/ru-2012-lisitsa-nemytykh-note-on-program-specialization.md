# Lisitsa, Nemytykh 2012/2014: A note on program specialization: what can syntactical properties of residual programs reveal?

STATUS: obtained (arXiv version, 6 pages; checked for self-application content only)

## Citations

1. Alexei Lisitsa, Andrei P. Nemytykh. "A Note on Program Specialization. What Can Syntactical Properties of
   Residual Programs Reveal?" arXiv:1209.5407 [cs.PL], 24 September 2012. Later in: VPT 2014, EPiC Series
   vol. 28, pp. 52-65.
   - Fetched from: https://arxiv.org/pdf/1209.5407
   - On disk: `paperbin/lisitsa-nemytykh2012-note-program-specialization-syntactical-properties-residual-programs.pdf` and `.txt`
2. Also saved, same authors, not read beyond a grep: "Reachability Analysis in Verification via Supercompilation"
   (2007), `paperbin/lisitsa-nemytykh2007-reachability-analysis-verification-via-supercompilation.pdf` and `.txt`.
3. Located but not obtained: A. V. Korlyukov, A. P. Nemytykh, "Supercompilation of Double Interpretation (How One
   Hour of the Machine's Time Can Be Turned to One Second)", Vestnik NTU "KhPI", Kharkov, No. 1 (2004),
   pp. 123-150. The listed URL (refal.net/~korlukov/scp2int/Karliukou_Nemytykh.pdf) now returns a domain-parking
   page; the Semantic Scholar PDF link returned an empty body; the Wayback Machine did not answer. This is the
   paper to get next: it is SCP4 removing two interpretation layers, the nearest published thing to a
   multi-level run of SCP4. Its title is all we can state about it.

## What it says that matters

- The lane brief listed this paper as a possible place where MSCP-A self-application results are reported.
  It is not. The paper uses SCP4 as an interactive "calculator": interpreters of small dynamic systems (word
  equations, the missionaries-and-cannibals puzzle) are specialised with respect to partially known data,
  and the *shape* of the residual program is read as an answer to a question about the original system.
- A grep of the text for `self`, `itself` in the sense of the supercompiler, and `MSCP` finds nothing relevant.
- It is first-projection work (interpreter specialised with respect to data). See
  `ru-2016-nemytykh-mscp-a.md` for the MSCP-A findings.

## Quote

(grep: `produces quite a large residual program`):

> "The supercompiler SCP4 produces quite a large residual program."

(Quoted only to show that the paper does discuss residual-program size, in a first-projection setting.)
