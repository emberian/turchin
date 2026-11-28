# Jones, Gomard, Sestoft 1993: Partial Evaluation and Automatic Program Generation

STATUS: obtained (already in paperbin).

**Citation.** Neil D. Jones, Carsten K. Gomard, Peter Sestoft. *Partial Evaluation and Automatic Program Generation.* Prentice Hall International, 1993 (page count from memory, unverified: xii + 415 pp.). With chapters by L. O. Andersen and T. Mogensen.
Text on disk: `paperbin/jones-gomard-sestoft-1993-partial-evaluation-automatic-program-generation.txt` (16784 lines). The `pdftotext` output drops the `fi`/`ff`/`ffl` ligatures ("offline" appears as "o ine", "efficient" as "e cient"). Quotes below restore the ligatures; every "grep" phrase is ligature-free and matches the .txt verbatim. Line numbers are lines of the .txt.

## What it says that matters

The book is the standard statement of *why an online specialiser self-applies badly*, and the argument transfers unchanged to a supercompiler, which is an online specialiser with a stronger driving step and a history-based whistle.

The argument (Section 7.3, book pp. 153-157):

1. Take an online partial evaluator whose expression reducer `OnPE` returns a tagged value `On-Value = inVal(v) | inExp(e)`: at every primitive it tests, *at specialisation time*, whether the arguments are known.
2. Self-apply: `mix_int = [[mix]] [mix, int]`. The outer `mix` specialises the inner `mix`'s `OnPE` to each expression of `int`. The syntactic dispatch on the expression disappears (the expression is static). The tests "is this argument `inVal` or `inExp`?" do **not** disappear, because the inner `mix`'s static data (the future source program's values) are unknown to the outer `mix`. They are residualised into the compiler.
3. Consequence one: the generated compiler re-decides binding times at every operation at compile time. It is large and slow.
4. Consequence two ("excessive generality"): the generated compiler is correct for *any* static/dynamic split of `int`'s inputs, including the useless split where the source program is dynamic and the input data static (their program `crazy`). Nothing told the inner `mix` which of `int`'s arguments would be static in the compiler's use.
5. Remedy: tell the inner specialiser the division in advance (annotations, i.e. binding-time analysis). Then the staticness tests in `mix2` depend only on the annotations, which are part of the static program text, so the outer `mix1` reduces them away. This is the offline strategy. Its price is stated in 7.2: the classification is fixed at compiler-generation time and is source-program independent, so the generated compilers cannot do anything that depends on values seen at compile time (no constant folding in generated compilers).

For a supercompiler the analogue is direct: the inner supercompiler's configurations (terms with free variables) and its history are *data of the inner supercompiler*. When the outer supercompiler drives the inner one with the object program known and the object program's input unknown, every test of the inner one on its configuration ("is this subterm a constructor or a variable?", "does the whistle blow against ancestor k?", "what is the msg?") is a test on partially known data of unbounded size. Either the outer supercompiler follows these tests precisely (then its own configurations contain the inner history and grow without bound, and its own whistle fires and generalises them away), or it generalises them (then the residual "compiler" contains the inner supercompiler essentially uninterpreted). JGS give this for partial evaluators only; the supercompiler reading is mine and is marked as such in the ledger.

"The Trick" (Section 4.8.3, book p. 93): when a dynamic value is known to range over a finite static set (their case: the label `pp` of the pending set, bounded by the program's labels), insert a case-dispatch over the static set so that each branch has the value static. JGS say it is *necessary* for non-trivial self-application of the flowchart mix. Supercompilation performs the trick automatically wherever driving a test on a configuration variable produces the finite case split (this is exactly positive information propagation); what it does not do automatically is bound the *set* being split over.

On supercompilation itself (Section 17.4, book p. 358): one sentence of status, quoted below, and a reconstruction of driving/deforestation for a lazy first-order language. No data structures or benchmarks for supercompilers.

Recipe for getting self-application to work at all (Section 7.4, book pp. 157-159): first get `p' = [[mix]] sint p` to be essentially `p` ("optimality", Section 6.4), by hand, on a cut-down core language, before attempting `[[mix]] mix p`.

## Verbatim quotes

Chapter 7 opening (line 5813-5816; grep `seem necessary to allow self-`):
> "All early partial evaluators were online, but offline techniques seem necessary to allow self-application and the generation of program generators (compilers, parser generators, etc.)."

Section 7.2.1, p. 150 (lines 6084-6090; grep `are large and slow`):
> "Switching to pure online techniques is no real solution because compilers generated by self-application of an online specializer are large and slow. We believe that the solution is to find a compromise between offline and online methods, as suggested by, for example, Bondorf [26]. Ruf and Weise [230] have taken a step in another direction and used a strong and large online specializer to specialize a weaker and simpler online specializer with respect to an interpreter thus obtaining compiler generation [230]."

Section 7.2.2 (lines 6094-6097; grep `enormous amounts of memory and disk`):
> "It was realized as early as 1971 that it would in principle be possible to generate compilers by self-application, but all computer experiments achieved little apart from using enormous amounts of memory and disk space."

Section 7.3.2, p. 154 (lines 6249-6252; grep `have completely dynamic arguments`):
> "The dispatch on the input expression syntax has been reduced away by the program specialization, but the case-expressions testing for staticness have completely dynamic arguments and hence they appear in the specialized OnPE."

Section 7.3.2, p. 154 (line 6264; grep `The second observation concerns excessive generality`), and p. 155 (line 6297; grep `much more general than necessary`):
> "The second observation concerns excessive generality."
> "This compiler feature is a very useless one. Conclusion: the compiler mix_int is much more general than necessary."

Section 7.3.2, p. 155 (lines 6302-6304; grep `it will decide online whether`):
> "Each time mix meets a cons operator, for example, it will decide online whether it is doing a compile time action or a run time action, and the compiler generated from the online mix inherits this behaviour."

Section 7.3.3, p. 156 (lines 6326-6329; grep `extra information must`, and lines 6335-6336; grep `The claim is thus that mix2`):
> "To make these tests static in mix2, extra information must be supplied because there is no way a priory that mix2 can infer that comp should produce only normal target programs and no crazy programs as shown above."
> "The claim is thus that mix2 should be an offline partial evaluator and that accordingly int should be annotated."

Section 7.4, p. 157-158 (grep `is very tricky`, line 6398; grep `must contain a self-interpreter`, line 6402-6403):
> "Getting [[mix]] mix p to give good results, or any at all, is very tricky."
> "in order to be able to perform its static computations, a non-trivial mix must contain a self-interpreter."

Section 4.8.3, p. 93 (lines 3765-3769; grep `is necessary to avoid trivial`, `has been named The Trick`):
> "In fact the trick of exploiting 'statically bounded values' is necessary to avoid trivial self-application in the mix described above."
> "This trick is so common that it has been named The Trick."

Section 7.2.1 on online termination (lines 6171-6176; grep `danger criterion`):
> "Online partial evaluators often test a large part of the computation history to determine whether the partial evaluator is possibly entering an infinite loop. If a certain 'danger criterion' (e.g. a growing parameter in a recursive function) is observed, then an online generalization is performed [235,281]. Offline partial evaluators cannot, by definition, do this."

Section 17.4, p. 358 (lines 14158-14159; grep `has not yet been self-`):
> "On the other hand, supercompilation in its full generality has not yet been self-applied without hand annotations, partly due to problems concerning termination."

Section 18.2.2 (lines 14673-14674; grep `does not need binding-time analysis`):
> "but Glück shows that it is possible to construct a self-applicable partial evaluator which does not need binding-time analysis [98, Section 3]."

## Notes for the design

- The JGS diagnosis is about *which tests of the inner specialiser become static for the outer one*. Any design for a self-applicable supercompiler has to answer the same question for the whistle and the generalisation step: they inspect the inner history, whose length is dynamic for the outer level. Glück 2010 (see `en-2010-gluck-self-applicable-online-partial-evaluator.md`) removes the problem for a flowchart online PE by never putting program points into a dynamic container (depth-first recursive polyvariant specialisation), but his specialiser has no whistle and takes a hand-placed generalisation.
- The 1993 statement about supercompilation ("not yet been self-applied without hand annotations") is the earliest in the Western textbook literature. The 1989 Glück-Turchin experiment it alludes to is in the sibling note `ru-1989-glueck-turchin-experiments-self-applicable-supercompiler.md`.
