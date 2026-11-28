# Open questions

Each is meant to be sharp enough to start on. "The core" is the language of `Turchin/Positive.lean`;
`sc` is its supercompiler; route letters refer to `DESIGNS.md`.

## About the supercompiler that exists

**Q1. Prove `Turchin.Preserves`, or find the counterexample.**
The statement is an *iff*: the residual program gives `v` exactly when the original does, so it may
neither lose answers nor terminate more often. Three places could break the right-to-left direction
and should be attacked first: (a) residual `let`s are substituted in (`r.subst θ'` after a rollback),
which is only exact because the core is call-by-name; (b) `drive` on `if x = C(...)` keeps a test with
two equal branches so that `x` is still forced; (c) a term on which `drive` is stuck is returned
unchanged and refers to functions that the residual program does not define. The proof obligation
that is not local is folding: a fold to an ancestor is sound because at least one unfolding lies
between them. State that as an invariant of `sc`'s history and prove it; then the left-to-right
direction is an induction on the evaluator's fuel in which every fold consumes fuel.
A cheaper first step that still means something: a checker `checkResidual p t p' t' : Bool` that
validates one output, proved sound, in the style of obend's `checkSpecializesProg`.

*Status (`Turchin/Audit.lean`, `Turchin/Check.lean`, `Turchin/Examples.lean`, `Turchin/Completeness.lean`, by GPT-6.2 Astra):*
`Audit.not_preserves` refutes the literal `Preserves` statement on `if x = f() then T else E` (`f() = A`).
`Check.checkGraph_sound` proves the two-way `Evaluates` biconditional for any accepted residual graph,
including recursive folds and generalisations; `Examples.published_preserves` proves kernel-checked
(`decide +kernel`) preservation on all six published benchmarks. `Completeness.not_checkGraph_complete`
refutes completeness of `checkGraph` on hoisted guards (`g(if x = f() then T else E) ↦ if x = A then Y else N`),
while `Completeness.hoist_head`, `driveSound`, `rewriteRules_preserves`, and `guard_preserves` prove
exact strict-context `ifEq` hoisting and certify the rejected witness.

**Q2. Does `sc` terminate for every program, with fuel a function of the input?**
The classical argument: homeomorphic embedding is a well-quasi-order on terms over a finite
signature (Kruskal), so every infinite sequence of configurations blows the whistle. Here the whistle
is applied only to global nodes (those that branch on a variable) and transient nodes are folded
only by renaming, so the argument needs a second part: no infinite run of transient steps without a
repeat. Is that true? `f(x) = f(S(x))` is a transient chain that never repeats up to renaming. On it
`sc` runs out of fuel today (checked). So the answer to the question as posed is no. What is the
smallest change that makes it stop without spoiling the matcher? Lean has no Kruskal theorem in core; how much of it is needed for
terms over a finite set of head symbols with bounded arity?

*Status (`Turchin/TransientWhistle.lean`, by Devin; `Turchin/TransientAudit.lean`, `Turchin/Wqo.lean`, `Turchin/Termination.lean`, by GPT-6.2 Astra):*
closed. Both existing fuel-bounded drivers fail Q2 on concrete inputs (`Original.positive_every_fuel_fails`
on `f(x) = f(S(x))` at `f(Z)`, and `Q2Witness.every_fuel_fails` against `TransientWhistle` on
`f(a, b) = f(a, S(b))` at `f(z, z)`). `Wqo.lean` proves Nash-Williams `higman`, ranked Kruskal
(`embed_wqo_on_ranked_sig`), bounded-arity `embed_wqo_on_sig`, unbounded subword Kruskal
(`embedSubword_wqo_on_sig`), and `not_embed_wqo_on_sig`; `Termination.lean` proves `strict_generalization`
and defines fuel-free `scTotal` (`scTotal_eventually`), terminating on **every** program and term while
matching all six baseline residuals rule-for-rule.

**Q3. Dead parameters.**
`int(Add(X, Add(X, Lit(S(Z)))), x)` residualises to `_g18(x, x)` with `_g31(Z, _29) = S(Z)`: the second
parameter of `_g31` is never used, and `_g18` takes `x` twice. Generalisation made them. Write the
post-pass (remove parameters that no clause uses, transitively; merge parameters that every call
passes equal) and prove it preserves `Evaluates`. Romanenko's arity raiser is the historical
precedent. For self-application this is not cosmetic: every useless parameter of a residual function
is a variable the next level has to carry and may generalise on.

*Status (`Turchin/PostPass.lean`, by Devin):* closed. `postPass` computes liveness from all-dead masks
and merges identical call-vector positions; `postPass_correct` proves bidirectional `Evaluates`
preservation without axioms or `sorry`.

**Q4. Negative information.**
The residual matcher tests `_10.0 = A` again in `_f7` after `_f13` has just found it false. A perfect
supercompiler records `x ≠ A` in the else-branch. Add restrictions to configurations (a list of
`(variable, atom)` disequalities), make `drive` consult them, and decide how they enter `embed`,
`msg` and `matchTm`. Does the `AAB` matcher then reach the textbook KMP automaton, state for state?

*Status (`Turchin/Negative.lean`, by Devin):* yes, state for state (`_g5`, `_g11`, `_g17`, cutting
total steps on `{A,B}≤10` from `50,806` to `38,816`).

**Q5. A call-by-need evaluator that provably agrees with `eval`.**
`whnf` substitutes unevaluated arguments, so an argument used twice is evaluated twice, and nested
this is exponential. Nothing large (in particular no supercompiler written in the core) can be run
with it. Write a machine with sharing (heap of thunks, or evaluation to values when the argument is
known to terminate) and prove `evalNeed n p t = some v → ∃ m, eval m p t = some v` and the converse.

*Status (`Turchin/Need.lean`, by GPT-6.2 Astra):* closed in stronger form — `evalNeedC_eq_evalC` and
`evalNeed_eq_eval` prove exact equality at the *same* fuel for every program and term.

## About writing the supercompiler in its own language

**Q6. `sc` in the core, with identical output.**
Rewrite `sc` as rules of the core: no `StateT`, no exceptions, no strings. Names become constructor
terms (a function name is `F(n)` with `n` unary or binary), the state is threaded, `Exn.rollback`
becomes a result constructor that each caller inspects. How many rules is it? (Estimate before
starting: 150 to 250.) The acceptance test is exact: for every example in `Positive.lean`,
`eval (scCore (quote p) (quote t))` equals `quote (supercompile p t)`. Until this passes, no
statement about self-application can be tested.

*Status (`Turchin/Self.lean`, by Gemini 4 Carbon):* closed. `scCore` is **543 rules** in g-function
A-normal form, proved `WellFormed` (`scCore_wellFormed`), passing all seven `matchesRef` tests
bit-for-bit under plain `eval`.

**Q7. What is the metacode, and what does a level cost?**
`quote : Tm → Tm` must turn `var x` into a constructor term so that the quoted configuration is
ground, and the outer supercompiler's variables must be able to stand for subterms of a quoted
configuration. Define `quote`, prove `unquote (quote t) = t`, and measure: the size of
`quote (quote t)` relative to `t`, for the matcher. If the factor per level is `c`, the third
application pays `c²` on every configuration. Is there an encoding with `c` near 1 (Turchin's
elevated metavariables; Glück's level-indexed variables) that does not complicate `matchTm`?

*Status (`Turchin/Metacode.lean`, by Gemini 4 Carbon; `Turchin/Onion.lean` & `Turchin/RouteC.lean`, by GPT-6.2 Astra):*
uniform AST quoting measures `[9, 51, 305, 1829]` on `matchAAB` ($c = 6$); Turchin–Nemytykh degree-indexed
quoting (`quoteDeg`) measures `[9, 15, 17, 17]` (asymptotic $c = 1$). `Onion.lean` seals elevated data behind
`QStatic` (`fv_sealed`), and `RouteC.lean` proves exact $c = 1$ constant `0` (`size_quoteC : size (quoteC t) = size t`,
`fv0_quoteC : fv0 (quoteC t) = []`).

## About self-application itself

**Q8. Remove the obstacle from the ten-rule walker.**
`walker` in `Positive.lean` runs a known three-state machine on unknown input and keeps a list of the
states visited, stopping when the current state is in the list. All of that is determined by the
machine; the right residual program is a three-state automaton with no list. `sc` produces 21 rules
that carry the state and the list as unknowns and search the list at run time, because
`walk(bs, next(L0, b), L0 : Nil)` embeds the root `walk(i, L0, Nil)` by diving twice and the root is
generalised. Three remedies to try, each a small change with a yes/no outcome on this example:
(a) blow the whistle only on *coupling* at the root (same head, arguments embedded pairwise), never on
a pure dive; (b) drive the inner call `next(L0, b)` to a value before the whistle looks (normalise
before comparing, as Bolingbroke and Mitchell do); (c) compare only configurations that branch on the
*same* variable or its descendants. For each: does the walker come out as three states, and do the
matcher, double append, reverse and the interpreter keep their present results? Remedy (b) has been tried once, crudely (reduce every
redex that needs no case split, anywhere in the term, before each node is examined): the interpreter
example improves to `_g10(x, _g13(x))` with no dead parameter, the matcher still agrees with the naive
one but its functions gain parameters, and the walker gets *worse*, 30 rules, because the next state
`if b = A then L1 else L2` sits in an argument position where nothing splits on `b` and so never
becomes a value. The change was not kept.
What does work, with the whistle untouched, is rewriting the *walker* (`walkerForced`): one function
with a clause per state forces `next(l, b)` to a value before it is stored, and the residual program
is the 8-rule automaton with no list. So on this example the obstacle is a property of how the inner
program is written, and it yields because the set of states is finite and known. The walker pair is
the test case for any proposed whistle, and it runs in two seconds. Then scale it: replace the three-state
machine by one whose states are terms with variables, which is what a supercompiler's history holds.
There `force` has no finite list of clauses to offer, and the question becomes whether the inner
supercompiler's configurations can be confined to a finite set known from its program (Q9).

*Status (`Turchin/Shapes.lean`, by GPT-6.2 Astra):* remedies (a), (b), and (c) all leave a runtime
history search in `walker` (21, 30, and 21 rules); propagating both outcomes of `ifEq` into pending
copies of `next` reduces unmodified `walker` to the 8-rule automaton while preserving `AAB`, `appApp`,
`revNil`, and `interp`.

**Q9. Is there a whistle that depends only on the current configuration and still gives KMP?**
(Route D.) Define a finite set `Shapes p t` computable from the program and the initial term, with
"outside `Shapes`" as the whistle and "cut to the largest prefix inside" as the generalisation.
Requirements, each checkable: (a) `sc` with it terminates, by counting; (b) the `AAB` matcher still
loses its backing up; (c) the interpreter example still loses its interpreter; (d) on the program of
Q8 the keys of the memo table are static. The matcher's configurations contain the matched prefix,
whose length is bounded by the pattern, which is data in the initial term, not program text: so
`Shapes` must count static data from `t` separately from rule bodies. Find such a definition or show
that (b) and (d) cannot both hold.

*Status (`Turchin/Shapes.lean`, by GPT-6.2 Astra):* `Shapes p t` satisfies (a)–(d) on the finite
examples (`fill_count` axiom-free; 6-rule single-pass `AAB` matcher, 600 steps on `A^200 B`; 8-rule
`walker`); on the scaled symbolic walker `syntaxWalker`, `probe_returns` and `noFiniteKeys` prove
that no finite `Fin k` key can answer exact history-membership queries for unbounded symbolic depth.

**Q10. What exactly should `sc(sc, int)` contain?**
Write the expected compiler for the three-clause interpreter in `Positive.lean` *by hand*: the
program one would be satisfied to get. Does it still contain `embed` and `msg` (because source
programs can loop, and the compiler must decide when to stop unfolding them), or can those be
decided once from `int`? The answer fixes what "loss of specialisation" means: if the hand-written
ideal keeps the whistle, a residual program that keeps it has lost nothing.

*Status (`Turchin/Compiler.lean`, by Grok and Gemini 4 Carbon; `Turchin/CompilerSound.lean`, `Turchin/Onion.lean`, `Turchin/SelfInterp.lean`, by GPT-6.2 Astra):*
for `Lit`/`X`/`Add`, `CompilerSound.compileInterp_preserves` proves bidirectional `Evaluates` equivalence of
`compileInterp` (51-rule `compilerCore`, no whistle), and `Onion.generatedCompiler` (`Scp(scBtCore ++ bridge, interpGoal)`)
terminates with a **7-rule compiler** (`14` unfoldings vs `173` on `x + (x + 1)`), diffed rule-by-rule in
`reviews/wave2-onion-diff.md`. Replacing `interp` with the recursive core self-interpreter `SelfInterp.selfInterp`
(`SelfInterp.lean`, `reviews/wave2-q10-selfinterp.md`) shows that `Scp(selfInterp, (quoteProg p, template t))`
eliminates the interpreter and supercompiles `p` (`certifyNative` on `fab`, `appApp`, `revNil`, `matchAAB`), so any
Stage-1 compiler preserving supercompilation quality over arbitrary recursive source programs **must** retain a
whistle (`embed` + `msg` or static shapes).

**Q11. The fixed point as a test.**
If `cogen = sc(sc, sc)` then `cogen(sc)` must equal `cogen` as text, up to the names of residual
functions. Which canonical naming makes "up to names" an equality of terms (numbering by first
occurrence in a fixed traversal)? Is the fixed-point test sensitive to the order of clauses emitted
by `sc`? This is the acceptance test for the whole lane, and it should be executable before there is
anything that passes it.

*Status (`Turchin/SelfApp.lean`, by Gemini 4 Carbon):* `canonOut` numbers reachable `_`-functions in
deterministic pre-order from the entry term and sorts g-clauses by constructor tag, making structural
equality (`==`) invariant under alpha-renaming, dead rules, and clause emission order.

**Q12. Can obend's `mix` specialise `sc`?** (Route A.)
`MixProg` has one static and one dynamic value per procedure and hand-placed binding times. Which
parts of `sc` are static when the program is known and the configuration is not? Candidate answer:
only rule lookup and clause selection, through a static loop over the program's function names. Write
`drive` alone in `MixProg` with annotations, run `runMixSpecialize` on it with the matcher as static
input, and see whether `checkSpecializesProg` accepts the result. That is a day's experiment and
tells whether Route A is annotation work or a research problem.

**Q13. What does a certificate for one supercompilation look like?** (Route B.)
The process graph with, per node, its configuration, the step taken and the fold target. Define it
as a Lean structure for the core first, make `sc` emit it, and write the checker. How large is it for
the matcher (nodes, bytes) relative to the residual program? Then the question for CakeML: is
"every cycle of the graph passes an unfolding" enough for an induction on `evaluate`'s clock, given
that the clock ticks on application and the residual functions are applied at each fold?

**Q14. Driving Refal's `e.`-variables exactly.** (Route C.)
For flat Refal, driving a call whose argument contains `e.`-variables against a pattern containing
`e.`-variables is solving a word equation. For which syntactic class of (argument, pattern) pairs is
the set of contractions finite and computable by a terminating procedure, and is the supercompiler's
own text inside that class? SCP4's answer is in its source and its book; state it as a predicate and
a theorem.

*Status (`reviews/wave1-kimi-sources-audit.md`, by Kimi; `Turchin/RouteC.lean`, by GPT-6.2 Astra):*
SCP4 restricts finite exact driving to strict/rigid source patterns (no repeated `e.`-variables or multiple
`e.`-variables per parentheses frame) against arbitrary parameterized arguments (`rigid_partition` in
`RouteC.lean`). `RouteC.lean` mechanises a 15-rule bounded positive specialiser (`scCCore`) over degree-indexed
spines with `let` sharing; adding residual function synthesis, `embed`, and `msg` to `RouteC` remains open.

## About the history

**Q15. What did the 1990s self-application runs actually print?**
`STATE.md` records what the papers say. The residual programs themselves, if they survive in the
SCP4 distribution or in the authors' archives, are the primary evidence for where specialisation was
lost. Find one and read it.

*Status (`reviews/wave1-kimi-sources-audit.md`, by Kimi; `reviews/wave2-q15-scp4-self-driving.md`, by GPT-6.2 Astra):*
SCP3's spring 1994 letter and 1996 paper print readable forms of three automatic `Fab` runs (1 s,
3 s, 23 s). For SCP4's 6–7 September 1998 self-driving experiment (`SCP4[Drive(e.x)]`), PDF pp. 82–84 give the
entry projection (`DRV` → `F96227`) and the 42 residual `F...` functions plus `GRAPH`; sentence-level reading of
`F112782` (`VALUEVAR`), `F129794` (`SUBTR`, satisfying `F129794(prefix s B, v) = FROM (v) B`), and `F129851`
(`THROW1`) separates genuine control/lookup loops from suffix-rebuilding partial identities and compares them
against `SelfApp.Xray` (`sizeAcc`, `fvRev`, `substTm`).
