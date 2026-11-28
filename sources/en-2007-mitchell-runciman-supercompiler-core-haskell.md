# Mitchell, Runciman 2007: A supercompiler for Core Haskell; Mitchell 2010: Rethinking supercompilation

STATUS: both obtained (author versions).

**Citations.**
- (S) Neil Mitchell, Colin Runciman. "A Supercompiler for Core Haskell." In *Implementation and Application of Functional Languages (IFL 2007)*, LNCS 5083, Springer, 2008, pp. 147-164 (pages from memory, unverified). Fetched from https://ndmitchell.com/downloads/paper-a_supercompiler_for_core_haskell-01_may_2008.pdf . On disk: `paperbin/mitchell-runciman2007-a-supercompiler-for-core-haskell.pdf` / `.txt` (854 lines).
- (R) Neil Mitchell. "Rethinking Supercompilation." In *ICFP 2010*, ACM, 2010, pp. 309-320 (pages from memory, unverified). Fetched from https://ndmitchell.com/downloads/paper-rethinking_supercompilation-29_sep_2010.pdf . On disk: `paperbin/mitchell2010-rethinking-supercompilation.pdf` / `.txt` (two-column; grep phrases are single-column fragments).

## (S) Supero, 2007

- **Object language**: Yhc Core (higher-order, lazy, after desugaring Haskell), whole-program.
- **Configuration**: a Core expression. **Process tree**: implicit; the driver is a recursive function with a memo table from expressions to residual function names.
- **Whistle**: homeomorphic embedding (dive/couple) of the current expression against previous ones; it also stops when further unfolding cannot change the root of the expression (e.g. the root is a constructor). **Generalisation**: a new operator (written `./` in the text layer) chosen when the embedding fired through the dive rule, instead of msg; variants `msg`, `spine`, `none` are benchmarked as controls.
- **Correctness/termination**: no proof. (Klyuchnikov 2010 notes: "A proof of correctness of Supero has not been published yet.")
- **Cost**: compile times "from a few seconds to five minutes" on nofib-style small programs, and "over 90% of supercompilation time is spent testing for a homeomorphic embedding", implemented naively.
- **Self-application**: not mentioned.

## (R) Rethinking, 2010

- A redesign for simplicity and compile speed: "under 300 lines of Haskell"; compile times "under four seconds" on the same kind of benchmarks.
- **Configuration**: an expression in a restricted normal form (a `let` of flat bindings around a root variable), each binding carrying a *name/tag* from the source program.
- **Whistle**: the **tag-bag** order: compare the multisets of source tags; blow when the set of tags is the same and the bag did not shrink. Chosen because it is cheap (no tree matching), simple to prove a wqo given finitely many tags, and "follows more directly from the proof". Homeomorphic embedding is discussed as the alternative (their Section 5.1.2).
- **Generalisation**: on whistle, *split* the expression (residualise the root and supercompile the pieces); no msg.
- **Termination**: argued from the wqo; **correctness**: not proved.
- **Cost breakdown**: "Profiling shows that 80% of the compilation time is spent simplifying expressions" (grep `that 80% of the compilation time is spent simplifying expressions`).
- **Self-application**: not mentioned.

## Verbatim quotes

(S) Section 7 (lines 762-766; grep `over 90% of supercompilation time is spent testing for a homeomorphic`):
> "The compilation times are tolerable for benchmarking and a final optimised release, but not for general use. Basic profiling shows that over 90% of supercompilation time is spent testing for a homeomorphic embedding, which is currently done in a naive manner - dramatic speedups should be possible."

(S) Section 5 (line 605; grep `Compilation times ranged from a few seconds to five minutes`):
> "Compilation times ranged from a few seconds to five minutes."

(R) Introduction (in `paperbin/mitchell2010-rethinking-supercompilation.txt`; grep `under 300 lines of Haskell`, `Our compilation times are under four sec`):
> "The supercompiler can be implemented in under 300 lines of Haskell."
> "Previous supercompilers have reported compilation times of up to five minutes for small examples (Mitchell and Runciman 2008). Our compilation times are under four seconds"

## Notes for the design

- Two independent implementations report the same hot spot: the whistle. With homeomorphic embedding checked against every history element, the whistle is where the time goes (over 90% in Supero; "consuming most" in Mazeppa before caching; matching+msg 75% in Bolingbroke's). The tag-bag whistle is the cheap alternative and is the one with the simplest wqo proof (bags over a finite set, i.e. Dickson's lemma), at the price of blowing early.
- For self-application the tag-bag whistle has a property the embedding lacks: it depends only on *which source program points* occur in the configuration and how many times, not on the term structure. The set of tags of the inner supercompiler's configuration is a function of the inner program text. That makes part of the whistle's input static at the outer level in the JGS sense. Nobody in the sources read here made or tested this observation; it is mine.
