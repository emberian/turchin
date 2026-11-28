# Four routes to a supercompiler that can be applied to itself

No winner is picked here. Each route is given the same headings so they can be compared: the object
language, the data structures, the whistle, the generalisation, what is proved and how, what
self-application would produce, and how it fails.

Three terms used throughout.

- **Self-applicable** means: the supercompiler `sc` is a program *in its own object language* `L`, so
  that `sc` can be given the text of `sc` as its program argument. `Turchin/Positive.lean` is not that:
  it is written in Lean and transforms a different, smaller language.
- **The three applications.** With `int` an interpreter for a language `S` written in `L`, `src` an
  `S`-program and `d` its input:
  1. `sc(int, src)` is `src` compiled to `L` (it computes `int(src, d)` from `d`);
  2. `sc(sc, int)` is a compiler from `S` to `L`;
  3. `sc(sc, sc)` is a compiler generator `cogen`, and `cogen(sc)` must print `cogen` again. That last
     equation is checkable by comparing two texts.
- **Metacode.** To give a configuration (a term with free variables) to a program as data, its
  variables have to become constants: `x` becomes something like `Var("x")`. The outer supercompiler's
  own variables then stand for unknown *pieces of the inner one's data*. Every level of
  self-application adds one layer of this encoding.

The obstacle all four routes must answer is the same, and it is concrete. A supercompiler decides what
to do next by looking at its **history**: the list of configurations on the path from the root. That
list grows at every step. When an outer supercompiler drives the inner one, the inner history is just
a growing data structure in the outer configuration; the outer whistle sees it grow, blows, and
generalises it to a variable. From then on every decision the inner supercompiler makes from its
history (fold here? generalise there?) is unknown to the outer one, which can only copy the whole
decision procedure into the residual program. The residual "compiler" is then the supercompiler itself
with the interpreter passed along, and nothing was gained. The routes differ in where they put the
history so that this does not happen.

Three facts fix the shape of the problem (details and sources in `STATE.md`).
- It has been observed, not only argued. In 1989 SCP-2 on SCP-2 looped until generalisation was
  removed and the configurations to fold to were written in by hand. In 1998 SCP4 on its own driver
  ran 21 hours and left loops that walk over unknown data and change nothing. Here, `walker` in
  `Turchin/Positive.lean` is ten rules, keeps a list of visited states, and comes out as 21 rules
  searching an unknown list.
- It yields to how the inner program is written. `walkerForced` adds one function that forces the
  next state to a known value before it is stored, and the same supercompiler returns the 8-rule
  automaton. Glück's 2010 online partial evaluator became self-applicable by a change of the same
  kind: recurse depth-first instead of keeping a pending set, so that program points are never put
  into a container that holds unknowns.
- The one automatic success (SCP3, 1994) needed the object language cut down until the call stack was
  an ordinary argument, direct execution of whatever the lower level could compute outright, and
  variables marked with the level that will supply them. Its supercompiler was not written in the
  language it accepted; a partly manual translation stood between.

---

## Route A. Specialise the supercompiler with obend's self-applicable `mix`

**Starting point.** `obend` (`lean/Obend/Leaf/SelfApplicableMixCore.lean`, `SelfApplicableMix.lean`)
has a specialiser `mixProg` written in its own language `MixProg`, and all three applications run:
`mix(mix, objInterp)` is a 6-procedure compiler and `mix(mix, mix)` is a 13-procedure compiler
generator (checked by `#guard` in `lean/tests/metasystem/TrueFutamuraAndBytecodeJitTest.lean`).
What it proves and does not prove is set out in `STATE.md`. The route is: do not apply a supercompiler
to itself directly; write the supercompiler in `MixProg` and apply `mix`, which already self-applies,
to it. Glück and Jørgensen (1994) did the nearest thing: an offline specialiser's compiler generator applied
to a suitably written interpreter produced a program that does positive driving and passes the KMP
test. Theirs had no whistle and no generalisation, and its correctness was argued from the
specialiser's; nobody has mechanised that route.

**Object language.** `MixProg`: first-order procedures over one static value `s` and one dynamic value
`d`, both S-expressions (`MixVal`: `nil`, `num`, `sym`, `pair`). Every construct is marked static
(`SExpr`, `sIf`, `sLet`, `sCall`) or dynamic (`dVar`, `dIf`, `dWhile`, `dCall`, ...) **by hand**; there
is no binding-time analysis. `spCall callee key d` asks for a residual procedure named by the pair
`(callee, value of key)`.

**Configurations and process tree.** Two layers, and they must not be confused. `mix` itself has no
process tree: its "configuration" is a pair (procedure name, static value), its memo table is the
list `visited` in `mixProcProcessReqs`, compared by equality. The supercompiler written *in* `MixProg`
has the real ones: configurations as `MixVal` trees (terms in metacode), the history as a `MixVal`
list, both **dynamic** from `mix`'s point of view. Static for `mix`: the program being supercompiled
(the interpreter). So `mix(sc, int)` unfolds everything in `sc` that depends only on `int`'s text:
looking up a function's rules, selecting the clauses of a g-function, building the unfolded body.

**Whistle and generalisation.** Unchanged from `Turchin/Positive.lean` (homeomorphic embedding over
the history, most specific generalisation), but they are run by the *residual* program, on dynamic
data. This route does not try to specialise them. It answers the obstacle by declaring the history
dynamic from the start, by hand, instead of letting an outer whistle discover it.

**What is proved, and how.** Two independent things. (1) The supercompiler's own correctness
(`Turchin.Preserves`, or its `MixProg` twin) is a theorem about `sc`, proved once in Lean. (2) Each
residual program from `mix` is accepted or rejected by obend's checker `checkSpecializesProg`, whose
soundness theorem gives: accepted implies the residual program computes exactly what the original
does with the static value fixed. So `compiler = mix(sc, int)` comes with "`compiler(src)` equals
`sc(int, src)`", by a `decide`, with no proof about `mix` or about the compiler's code.

**What self-application produces.** `mix(sc, int)`: a compiler in which `int`'s rules have been
compiled into straight-line driving code and the whistle is a library call. `mix(mix, sc)`: a
generator of such compilers. `mix(mix, mix)` already exists. None of these is `sc(sc, sc)`; the
supercompiler is never driven.

**How it fails.**
- `MixProg` procedures take one static and one dynamic argument and there are 46 fixed symbols;
  writing unification-like code (`msg`, matching) in it by hand, with hand-placed annotations, is
  several hundred lines of pair-projection chains. A wrong annotation is not an error; it is a
  specialiser that loops until the fuel runs out, or a residual program the checker rejects.
- `mix` terminates only if the set of static values reaching each `spCall` is finite. For `sc` the
  static values are pieces of `int`'s text, so this holds, provided no static value is ever built
  from a dynamic one. The one place that wants to is the lookup of a function by a *dynamic* name
  (the configuration's head symbol); it needs "the trick" (a static loop over `int`'s finite list of
  names, as in `mixProcDispatchCallee`).
- The checker replays the specialisation in Lean (`specShadow`) and compares. Its cost is the cost of
  specialising again, and the compared programs must be syntactically equal, so any post-pass on the
  residual program (dead-parameter removal, which `Positive.lean`'s interpreter example already
  wants) falls outside the certificate.
- What comes out is as good as partial evaluation of a supercompiler, not better. If the claim to be
  tested is Turchin's (driving is strong enough to do the job of the specialiser too), this route
  does not test it.

---

## Route B. A certificate-producing supercompiler for a CakeML fragment, installed through svenvs's gate

**Starting point.** `svenvs` installs a compiler pass only if it arrives with a hypothesis-free
theorem (`ouro_install_compiler_pass` in `candle/ouroboros.ml` checks `hyp th = []` and the shape of
the conclusion), and `certifierScript.sml` proves that a sound certifier is exactly what makes that
safe (`sound_certifier_iff_transfers`, `cgate_safe`). The passes installed so far (`orw_exp`,
`ofold`, `bvl_fold`, the Pancake folder) are fixed rewrites over fragments (`oexp`: variables,
literals, `+ - *`, a dead `let`, a constant test). The route: a supercompiler is the next pass, and
the gate is what makes an unverified, aggressive one acceptable.

**Object language.** A first-order, call-by-value fragment of CakeML source (`exp`): top-level
`letrec` functions, constructors, `Mat` on one level of constructor patterns, integer literals and
equality, no references, no exceptions, no FFI. The supercompiler itself must be written inside this
fragment (so no higher-order library calls in its text), translated from HOL by CakeML's translator
so that its HOL definition and its CakeML code are linked by a certificate theorem.

**Configurations and process tree.** Configurations are `exp` with free variables, kept in
A-normal form: because the language is strict, an argument that is not a value cannot be dropped or
duplicated, so every non-trivial argument is `let`-bound and stays bound (Jonsson and Nordlander's
discipline). The process tree is not kept implicit as in `Positive.lean`; it is **output**: a finite
graph, each node carrying its configuration, its step kind (unfold, case split with the constructor
learned, generalise with the substitution, fold with the renaming and the target node), and the
residual function name. That graph is the certificate.

**Whistle and generalisation.** Homeomorphic embedding and most specific generalisation, unverified.
They only choose which graph to build. Nothing about them needs proof, because a wrong choice
produces either a worse program or a graph the checker rejects.

**What is proved, and how.** One HOL theorem about a *checker* `check_graph prog graph resid`:
if it returns true, then for all environments and clocks the residual expression and the original
evaluate to the same result (`evaluate` with CakeML's clock). The checker verifies each node locally:
an unfold node's child is the body with arguments substituted; a case node's children are the
instantiations; a fold node's configuration is the renaming of its target. Soundness of folds is the
part that is not local, and here CakeML helps: `evaluate` decrements the clock at every function
application, so "every cycle in the graph passes through at least one unfold" turns the usual
improvement argument (Sands) into an induction on the clock. The checker runs in the logic by
`cv_compute`, as svenvs's existing checkers do, and its `true` is the hypothesis-free theorem the
gate wants. Termination of the supercompiler is not proved and not needed.

**What self-application produces.** `sc(sc_code, int_code)` is a CakeML program; with its graph it
passes or fails the same gate as any other pass. So does `sc(sc_code, sc_code)`. The byte-for-byte
check `cogen(sc) = cogen` is an equality of two `exp` values that `EVAL` can decide. Each generation
is certified independently of how good it is.

**How it fails.**
- The obstacle is untouched. Driving the supercompiler's own code makes its history a growing
  dynamic value; the gate certifies the resulting program, which is correct and useless (the
  supercompiler, residualised). The route makes failure *safe and measurable* (certified residual,
  size and clock counts from `cv_compute`), not absent.
- Strictness costs specialisation: `let`-bound arguments block the substitution that makes
  deforestation work in the call-by-name core. Double append still fuses; an interpreter's
  environment lookups may not.
- Graph size. The certificate is as large as the process tree, not the residual program. Bolingbroke
  measured a geometric-mean compile-time increase of 1865% on Haskell benchmarks, with two that did
  not finish in hours; the log of SCP4's run on its own driver shows function names up to `F25250`. A
  checker run by `cv_compute` over a graph of that size is hours (svenvs's KMAC theory alone takes
  more than one).
- The corresponding fold and generalisation checks for this repository's recursive call-by-name core
  are now mechanised in `Turchin/Graph.lean` and `Turchin/Check.lean` (`checkGraph_sound`). Route B
  still needs a proof for CakeML's call-by-value semantics.
- `exp` includes much the supercompiler will not handle. A fragment predicate (like `ofrag`) has to
  be part of the theorem, and the supercompiler's own translated code has to satisfy it. The
  translator emits code using library functions and pattern-match compilation that may fall outside.
- Builds are heavy: this route needs the CakeML theory chain on the build host, not the laptop.

---

## Route C. Start from Refal: SCP4's design, rebuilt small, with its semantics in Lean

**Starting point.** The only supercompilers that have ever been run on themselves are Turchin's
Refal ones (see `STATE.md` for exactly what ran and where it stopped). The route: take the language
and the three mechanisms that got furthest (flat Refal, metasystem jumps, elevated variables), cut
them to a core small enough to give a formal semantics, write the supercompiler *in* flat Refal this
time, and put an interpreter at the bottom, which was never done.

**Object language.** Flat Refal: a program is a list of functions, a function a list of sentences
`pattern = expression`, tried top to bottom; the right side is a passive expression or a single call
with passive arguments, and nested calls are compiled away by passing the stack of pending calls as
a first argument (SCP3's 302 sentences became 499 this way). Data are *object expressions*: sequences of symbols and
parenthesised sequences. Patterns contain `s.`-variables (one symbol), `t.`-variables (one term) and
`e.`-variables (any sequence, including empty); matching is by Refal's left-to-right projection, the
leftmost `e.`-variable taking the shortest match. No conditions, no blocks, function calls only on
the right. The supercompiler is itself written in this subset. This is the choice that decides
everything else: the data are associative strings, not constructor trees.

**Configurations and process tree.** A configuration is a **stack** of function calls
`<F1 args1> ← <F2 args2> ← ...` (inner call first), each argument an expression over *configuration
variables* of the same three kinds. Driving a call against a sentence solves the matching equation
`args : pattern`, and the solution is not a substitution but a finite list of pairs
(**contraction** of the configuration variables, **assignment** to the pattern variables):
`e.1 → s.2 e.3` or `e.1 → empty`. The tree's edges are labelled with contractions; this is Turchin's
"Refal graph", and the residual program is read off it directly, contractions becoming patterns.

**Whistle.** Not homeomorphic embedding on the whole configuration. Turchin's relation compares
**stacks**: an earlier stack `A B` and a later stack `A' C B`, where `A` and `A'` have the same
function names in the same order and `B` is untouched since. The repeated prefix is the sign of a
loop. It costs a walk down two stacks of names and it never looks inside arguments. Arguments are
handled separately by a size or embedding bound.

**Generalisation.** On a stack whistle, cut the later stack between `A'` and `C B` and supercompile
the pieces separately (this is a `let` on the call stack). On arguments, most specific generalisation
of expressions. For strings it does not exist uniquely: `A B` and `A C B` generalise to `A e.1 B`,
`A e.1`, `e.1 B`, and Refal's `e.`-variables make each of them a legitimate pattern. Every Refal
supercompiler picks by rule of thumb.

**Metacode.** A configuration is turned into an object expression by marking variables
(`e.1` becomes `(*E 1)` or similar) and escaping the marker. One level costs a constant factor; the
trouble is that an outer supercompiler driving `Up`/`Dn` must treat a metacoded variable of level 1 as
a constant and a variable of level 2 as a variable, in the same expression. Turchin's answer was
*elevated* metavariables with a level index, so that one representation serves all levels.

**What is proved, and how.** A Lean semantics for flat Refal (matching as a function from pattern and
object expression to an optional assignment), the driving step proved complete and exact
(the contractions of a call against a sentence list partition the instances of the configuration
exactly as the interpreter would), and preservation for the whole. The first of these is small. The
second is the real content: `e.`-variable matching against a configuration containing `e.`-variables
is a word-equation problem, and the proof must cover whichever incomplete fragment is implemented
plus the fallback (generalise, do not drive) outside it.

**What self-application produces.** As in the 1990s experiments: `scp(scp, int)` where `int` is tiny,
the result inspected by hand. With a checked semantics the residual program can at least be run
against `scp(int, src)` on all small inputs.

**How it fails.**
- Driving an open `e.`-variable against a pattern with two `e.`-variables has no finite set of
  contractions in general; SCP4 special-cases it. The Lean statement of "driving is exact" has to
  carve out the cases, and the carve-out is where specialisation is lost.
- The stack whistle has a termination theorem (Turchin 1988) and ignores arguments. Flat Refal turns
  the stack into an argument, and the supercompiler's main loop carries its history in an argument
  too. Turchin wrote in 1996 that the proven whistle "gave nothing for generalization of flat
  configurations" and that the rule applied to them over-generalises; SCP3 ran on heuristics with no
  termination theorem. The route inherits the choice: a proven whistle that does not see the
  problem, or an unproven one that does.
- The supercompiler has to stay inside flat Refal. SCP4 and MSCP-A are written in full Refal-5 and
  accept less (MSCP-A) or are 19,500 lines (SCP4); neither can be handed to itself without a
  translation, and the 1994 translation was partly manual.
- Non-unique generalisation of strings means two runs that differ in a heuristic give different
  residual programs, and the byte-for-byte fixed-point test `cogen(scp) = cogen` depends on the
  heuristic being stable under its own specialisation.
- Existing Refal implementations are needed to run anything of size, and the formal semantics must
  agree with them on the leftmost-shortest rule, which is the part people get wrong.

---

## Route D. Make the supercompiler's control a function of the program: a history-free whistle

**Starting point.** The obstacle is the history. Partial evaluators became self-applicable when the
decision "static or dynamic?" was moved out of the specialiser's run and computed beforehand from
the program alone. The route does the same to a supercompiler: the decision "drive, fold or
generalise?" must depend on the **current configuration and the program text only**, never on the
path that led there. There is a precedent on each side. In 1989 Glück and Turchin got SCP-2 through
self-application by writing the set of configurations to fold to by hand, per task, and switching
generalisation off; this route computes that set. And Jones guessed in 1994 that self-application of
driving might need a preprocessing analysis "rather different from binding-time analysis"; nobody
has tried one.

**Object language.** The first-order core of `Turchin/Positive.lean` (f- and g-functions,
constructors, equality on atoms), given a call-by-value or call-by-need evaluator for running large
programs (see below), with the supercompiler rewritten in that same core: no monad, no exceptions,
no strings; names are constructor terms.

**Configurations.** A term with free variables, as now, but with a **static bound**: before
supercompiling, compute from the program and the initial term a finite set `Shapes` of permitted
configuration skeletons, for example all terms built by nesting at most `k` subterms of rule bodies
and of the initial term (Mitchell's "tag bag" bound is one such measure; a depth bound per function
symbol is another). A configuration outside `Shapes` is cut to its largest prefix inside it, the cut
parts becoming variables. This replaces whistle and generalisation both: the "whistle" is `t ∉ Shapes`,
the "generalisation" is the cut.

**Process tree.** Not a tree: a **table** from configuration (up to renaming) to residual function
name, filled by a worklist. Folding is a table hit. There are no ancestors, so there is no rollback
and no `Exn`. The table is finite because `Shapes` is.

**What is proved, and how.** Termination becomes a theorem with an elementary proof (the table has
at most `|Shapes|` entries; each worklist step adds one), where the history-based version needs
Kruskal's tree theorem. Preservation is as before, and simpler: every table entry is an equation
"residual function = configuration" justified by one driving step, and a system of such guarded
equations has the original as its unique solution on terminating inputs.

**What self-application produces.** In `sc(sc, int)` the outer supercompiler drives the inner one's
worklist loop. The inner table is keyed by configurations over `int`, and `Shapes(int)` is finite and
computable from `int`, which is known. So the inner table's *keys* are static even though the terms
filling the configuration variables are not: the lookup is a finite case analysis (bounded static
variation). What is left dynamic is only what should be: the source program. The expected compiler is
a table of pre-driven interpreter configurations indexed by shape, and `sc(sc, sc)` terminates by the
same counting argument one level up.

**How it fails.**
- `|Shapes|` is exponential in `k` and in the number of rule-body subterms. It has not been counted
  even for the 7-rule matcher; for a supercompiler of 200 rules it is not enumerable, so the table
  must be built lazily and the finiteness argument, not the set, is what self-application relies on.
  If the outer supercompiler needs the set itself to be explicit, the route is dead.
- A bound that does not look at the path loses what homeomorphic embedding keeps. The matcher's
  configurations carry the matched prefix (`A : A : s : ss`), whose size depends on the *pattern*,
  which is static data, not program text; the bound has to count static data separately or KMP comes
  out as the naive matcher. Whether there is a bound that keeps KMP, keeps the first projection on a
  real interpreter and is still computable from the program is the open question of this route.
- The outer supercompiler here is the *same* history-free one, so it too only keeps what fits in
  `Shapes(sc)`; the argument above that the inner keys are static has to go through with that bound,
  and it has not been checked on paper beyond this paragraph.
- The core is call-by-name without sharing. Run on itself under `evalC` the supercompiler recomputes
  every duplicated argument; the cost can be exponential in the depth of the term. A call-by-need
  machine with a proof that it agrees with `eval` is needed before any timing means anything.

---

## What the four have in common, and where they part

| | history lives in | whistle specialised away? | proof style | first runnable milestone |
|---|---|---|---|---|
| A | dynamic data, by hand annotation | no, kept as residual code | checker per residual (`decide`) plus one theorem about `sc` | `sc` in `MixProg`, `mix(sc, int)` accepted by the checker |
| B | dynamic data, discovered by the outer whistle | no | checker on the process graph, clock induction | `check_graph` proved for unfold and case nodes |
| C | an argument of the main loop, under a stack whistle | no | exactness of driving on string patterns | flat Refal semantics and one driving step in Lean |
| D | nowhere; control is a function of the program | yes, that is the point | counting plus guarded equations | history-free `sc` in Lean, KMP still reduces |

A milestone shared by B, C and D: the supercompiler written in its own object language, giving output
identical to the reference one on the examples already in `Turchin/Positive.lean`. Nothing about
self-application can be measured before that exists.
