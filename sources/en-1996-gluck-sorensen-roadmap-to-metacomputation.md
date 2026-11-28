# Glück, Sørensen 1996: A roadmap to metacomputation by supercompilation; Jones 1994: The essence of program transformation by partial evaluation and driving

STATUS: both obtained (author versions).

**Citations.**
- (R) Robert Glück, Morten Heine Sørensen. "A Roadmap to Metacomputation by Supercompilation." In O. Danvy, R. Glück, P. Thiemann (eds.), *Partial Evaluation* (Dagstuhl Seminar, February 1996), LNCS 1110, Springer, 1996, pp. 137-160 (pages from memory, unverified). DOI 10.1007/3-540-61580-6_8. Fetched from https://citeseerx.ist.psu.edu/document?repid=rep1&type=pdf&doi=ea7ff9b5825e8fabdac356b2ed20e904bca77ab6 . On disk: `paperbin/gluck-sorensen1996-a-roadmap-to-metacomputation-by-supercompilation.pdf` / `.txt` (1431 lines).
- (E) Neil D. Jones. "The Essence of Program Transformation by Partial Evaluation and Driving." In N. D. Jones, M. Hagiya, M. Sato (eds.), *Logic, Language and Computation*, LNCS 792, Springer, 1994, pp. 206-224 (pages from memory, unverified); a revised version appeared in the Ershov memorial conference proceedings, LNCS 1755, 1999 (DOI 10.1007/BFb0032402 is one of the two; not disambiguated). Fetched from https://citeseerx.ist.psu.edu/document?repid=rep1&type=pdf&doi=af23951deb016cf1545f77b9a1fdea3e97444187 . On disk: `paperbin/jones1994-the-essence-of-program-transformation-by-partial-evaluation-and-driving.pdf` / `.txt` (848 lines).

## (R) What it says that matters

A survey/tutorial. Defines driving for a small first-order language, positive supercompilation with the 1995 whistle and generalisation, and then a "metasystem transition language" with *elevated metavariables* for writing multi-level towers `scp(scp(...))` precisely: when a program is encoded as data for the next level, its free variables must be marked with the level they belong to, otherwise the outer level cannot tell an inner-level unknown from encoded syntax. They say this notation is "so essential in self-application" that it is built into their MST language.

On self-application it only gives pointers, in the bibliographic section: the first self-applied PE (Jones, Sestoft, Søndergaard); "A self-applicable supercompiler for Refal is described in [98, 60]" (Turchin; Nemytykh-Pinchuk-Turchin); binary subtraction from addition by self-application of "a simple supercompiler" ([39], Glück-Turchin 1990, an inversion experiment); multiple self-application [27, 32] (Glück 1991 and related). No experiment of its own, no assessment of how well those worked. The roadmap title is literal: it lists destinations and does not travel to them.

## (E) What it says that matters

Jones reconstructs driving for a flowchart-like imperative language as *abstract interpretation over sets of stores*: a configuration is a program point paired with a description of a set of stores; driving computes successor configurations precisely; a specialiser must choose, at each program point, a finite set of store-set descriptions (a "generalisation" `S(sigma, C)` large enough for finiteness, small enough to optimise). Partial evaluation is the special case where a description fixes some variables' values exactly and says nothing about the rest.

Two statements about self-application:

1. Of the three techniques (deforestation, PE, driving), self-application "has been achieved on practical applications" only for PE.
2. Whether Turchin's online, history-based generalisation can give practical compiler generation by self-application is "as yet unclear"; if offline preprocessing is needed, it will be "rather different from binding-time analysis".

The second is the earliest statement I found, in this line, that a *supercompiler-specific offline analysis* (something that predicts which parts of a configuration will be generalised) might be the missing ingredient. Nobody in the sources I read built one.

## Verbatim quotes

(R) Section 5.3 (lines 1063-1065; grep `is so essential in self-application`):
> "The correct treatment of metacode is so essential in self-application [27], that we make elevated metavariables [97] an integral part of the MST-language."

(R) Section 6 (lines 1147-1149; grep `A self-applicable supercompiler for Refal is described in`):
> "The generation of an algorithm representing binary subtraction from binary addition by self-application of a simple supercompiler was reported in [39]. A self-applicable supercompiler for Refal is described in [98, 60]."

(E) Introduction (lines 62-64; grep `it is only in the latter case that self-application has been achieved`):
> "First, the greater strength of driving makes it correspondingly harder to tame; cause and effect are less easily understood than in deforestation and partial evaluation, and in fact it is only in the latter case that self-application has been achieved on practical applications."

(E) Section on generalisation (lines 733-739; grep `How to achieve termination without overgeneralization is not yet fully under`, `It is as yet unclear whether`):
> "How to achieve termination without overgeneralization is not yet fully understood. Turchin advocates an online technique, using the computational history of the driving process to guide the choices of new [descriptions]. It is as yet unclear whether self-application for practical compiler generation can be achieved in this way, or whether some form of preprocessing will be needed. If offline preprocessing is needed, it will certainly be rather different from 'binding-time analysis' as used in partial evaluation [19]."

## Notes for the design

- Jones's formulation (configuration = program point x store-set description; specialiser = choice of a finite cover) is language-independent and small, and is a reasonable abstract interface for a Lean development: `Descr`, a concretisation `gamma : Descr -> Set Store`, a sound successor function, and a generalisation operator with `gamma d ⊆ gamma (gen d)`. Correctness of the residual program then reduces to soundness of these two.
- Elevated metavariables are the bookkeeping device needed for towers. In a typed setting they correspond to a level index on free variables of encoded terms; an untyped encoding without them is where "the outer supercompiler confuses the inner one's unknowns with syntax" bugs come from. The sibling lane covers Turchin-Nemytykh "Metavariables: their implementation and use in program transformation".
