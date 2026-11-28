# State of the art

What has been achieved, by whom, with what limits. Claims about the literature cite a note in
`sources/`, where the quotation and its location are. Claims about code cite the file.

## The short version

- The first application (supercompile an interpreter with respect to a program) has worked since the
  early 1980s and is routine.
- A supercompiler has been run on a supercompiler, automatically, with a sensible result, exactly
  once in the published record: SCP3 at the City College of New York in spring 1994. The program at
  the bottom was four sentences long. It was not an interpreter.
- No text found for this repository reports a run of `Scp(Scp, Int)` (a compiler by
  supercompilation) or of `Scp(Scp, Scp)` (a compiler generator). SCP4's book writes the first of
  these down as a task and does not report running it.
- All three applications *have* been run for partial evaluators, offline (the Copenhagen `mix` in the mid-1980s,
  Novosibirsk and Moscow about 1986) and for one online partial evaluator (Glück 2010). None of those has a
  whistle or a history.
- Mechanised proofs exist for the correctness of small supercompilers' outputs. None covers a
  self-applicable one. See the table under "What is proved".

## Self-application attempts, in order

Each row: what was applied to what, what came out, and the stated reason it went no further.
`Fab` is the two-function program that replaces `a` by `b` in a string.

| when, who, system | applied to | result | where it stopped |
|---|---|---|---|
| 1975-80, Turchin, formulas | a compiler-program applied to the metacode of its own call | nothing run; driving was still done by hand in 1980 | no implementation |
| 1981-82, Turchin, SCP-1 (IBM/370) | second metasystem transition tried | not reported | "when I tried self-application (2nd MST), I met a dozen of technical difficulties" |
| 1984-86, Turchin, SCP-2 | not attempted as a whole | first projection: about 2 minutes per small program, residual about 40 times faster than interpreting | "too big and too slow to be applied to itself as a whole" |
| 1988-89, Glück and Turchin, SCP-2 | SCP-2 on SCP-2, "simple cases" | terminated only after the generalisation algorithm was removed and the set of basic configurations for each task was written by hand from the trace of the looping run | the automatic run looped; "a thorough overhaul of the supercompiler is needed" |
| spring 1994, Turchin and Nemytykh (then Pinchuk), SCP3 | `Scp2(Scp1(Fab, ·))` with three choices of which part of `Fab`'s argument is known at which level | 1 s, 3 s, 23 s; in the last, a four-sentence residual with the shape of `Fab`, all of the inner supercompiler's driving and folding gone | "the zero-level programs in these tests are still small"; no interpreter was ever put under two levels |
| 6-7 September 1998, Nemytykh, SCP4 | SCP4 on its own driving subroutine with every argument unknown | 20 h 53 min; a residual listing of about 80 printed pages; not reported as run | called "partial self-application" by its author; nothing was static, so it is not a projection; it was used to find what SCP4 lacked |
| 2007, Nemytykh, SCP4 book | `<SCP4 … <SCP4 e.Prog … <Int e.data …>>>` written down as a task | no run reported | a worked paper example shows loops over unknown-size data surviving in the residual program |

Sources: `ru-1996-turchin-metacomputation-mst-plus-supercompilation.md` (Turchin's own history, rows
2 to 5), `ru-1986-turchin-concept-of-a-supercompiler.md` (row 3),
`ru-1989-glueck-turchin-experiments-self-applicable-supercompiler.md` and
`ru-2008-nemytykh-place-of-supercompilation.md` (row 4; the 1989 report itself was not obtained),
`ru-1994-turchin-nemytykh-friends-to-letter.md` and
`ru-1996-nemytykh-pinchuk-turchin-self-applicable-supercompiler.md` (row 5),
`ru-1998-nemytykh-superkompilyatsiya-progonki.md` (row 6),
`ru-2007-nemytykh-superkompilyator-scp4-kniga.md` (row 7).

### What each stop was, mechanically

**SCP-2, 1989: the whistle and generalisation.** The outer supercompiler did not terminate on the
inner one. It was made to terminate by taking generalisation out and telling it in advance, per task,
which configurations to fold to. That is supercompilation with the process graph's cut points
supplied by a person. Turchin had described this fallback in 1986.

**SCP3, 1994: what had to change to get one automatic run.** Three things, by the authors' account.
(1) The object language was cut to *flat Refal*: the right side of a sentence is a passive expression
or one call with passive arguments. Nested calls are removed by a transformation that passes the
stack of pending calls as a first argument, so the stack "is not a separate structure, but just one
of the parameters". (2) *Metasystem jumps*: when the upper level would have to interpret a lower-level
computation that is fully known, control passes down, the computation runs directly, and control
returns when an unknown blocks it; reported speed-up more than 20 times. (3) *Elevated variables*: a
variable in an inner configuration carries the level at which its value will be supplied. With one
variable's elevation set wrongly "the program went into an apparently infinite loop".
The supercompiler was not written in its own object language. It was 302 sentences of extended
Refal, translated to strict Refal partly by hand (347 sentences), then flattened automatically (499).
The upper copy was the extended one and the lower copy the flat one.
Its generalisation of flat configurations was heuristic: "no termination theorems were proven". The
whistle that did have a termination theorem (Turchin 1988, on the stack of nested calls) "gave nothing
for generalization of flat configurations", and flattening had just turned the stack into a flat
parameter.

**SCP4, 1998 and 2007: loss of specialisation, and size.** The 1998 run's residual program was too
large to use and was read for diagnosis. Two defects were named and became SCP4 features: residual
functions returning more structure than their callers needed (*output formats*), and passes of the
lower copy that walk over data only to inspect it, which survive as loops that do nothing (*partial
identity functions*, later "syntactic monomials"). The 2007 book's worked example is the second: the
lower supercompiler scans a configuration for its leftmost innermost call; when the data inside the
configuration is unknown, the scan is a loop over data of unknown size that returns it unchanged, and
it stays in the residual program. The book's claim is conditional: without recognising such loops and
without subtyping parameters by metacode level, acceptable residual programs "cannot be expected".
SCP4 is about 19,500 lines of Refal-5 and handles all of Refal-5.

**Later Refal systems.** MSCP-A (Nemytykh, 2016 to 2023) is a supercompiler for a subset of basic
Refal with word-equation constraints on parameters; no text found reports applying it to itself.
The Java supercompiler JScp likewise.

## What the partial-evaluation line did instead

Sources: `en-1993-jones-gomard-sestoft-partial-evaluation-book.md`,
`ru-1988-romanenko-compiler-generator-self-applicable-specializer.md`,
`ru-2006-bulyonkov-smeshannye-vychisleniya-v-novosibirske.md`,
`en-1994-gluck-jorgensen-generating-transformers.md`,
`en-2010-gluck-self-applicable-online-partial-evaluator.md`.

- **The diagnosis** (Jones, Gomard, Sestoft, section 7.3). An online specialiser tests at every
  operation whether its operands are known. When it is the *input*, those tests are on data the outer
  specialiser does not have, so they are all copied into the generated compiler, which then
  re-decides at compile time what an analysis could have decided once. The remedy was to compute the
  static/dynamic division beforehand and write it into the program text, where the outer specialiser
  can read it.
- **Moscow**: Romanenko's Refal-family specialiser generated a readable compiler generator, by
  specialising a meta-interpreter with respect to its own annotated text; it worked on a restricted
  language `RL` without Refal's pattern matching, because pattern matching "tends to complicate the
  operation of the specializer".
- **Glück and Jørgensen 1994** produced a program that behaves like a simple positive supercompiler
  without running a supercompiler on anything: they wrote an interpreter for a first-order
  call-by-name language so that all program-derived data is static, and applied an ordinary offline
  specialiser's compiler generator to it. The result passes the KMP test. It folds only on identical
  configurations, has no generalisation, does not terminate on some inputs, and is a Scheme program
  that cannot take itself as input.
- **Glück 2010** is the one online partial evaluator with all three applications and the textual
  fixed point `cogen = cogen(onmix)`. The change that made it work: the specialiser recurses
  depth-first over the program instead of keeping a *pending set* of (program point, static store)
  pairs. A pending set containing unknown stores is itself unknown, and the program points in it are
  lost with it; with recursion the program point is an ordinary argument and stays known. It has no
  whistle, and generalisation is inserted by hand in the subject program.

## Statements about self-application in the English-language line

| who, when | what | where it stopped, as stated |
|---|---|---|
| Jones, Gomard, Sestoft 1993, section 17.4 | status | "supercompilation in its full generality has not yet been self-applied without hand annotations, partly due to problems concerning termination" |
| Sørensen 1994 | status | "only single self-application was considered, and the supercompiler needed information from the user to ensure termination" |
| Jones 1994 | driving | "It is as yet unclear whether self-application for practical compiler generation can be achieved in this way, or whether some form of preprocessing will be needed" |
| Glück 2009 | status | "the online specializers constructed so far are not fully self-applicable" |
| Klyuchnikov and Romanenko 2010 | an upper supercompiler calls a lower one to find lemmas | two levels, as a subroutine; the lower one's text is not driven; termination of the upper level "least elaborated" |
| Hamilton 2007 to 2021, distillation | level n+1 calls level n | also a subroutine tower |
| Krustev 2016 | a supercompiler for a total first-order Lisp run on its own definitions to help prove it | "It cannot hope to achieve Futamura-projection-like self-application, mostly because it currently lacks folding" |
| Mazeppa 2024 | a self-interpreter supercompiled with respect to a program | first application only; the supercompiler is in OCaml |

Bolingbroke, Mitchell, Jonsson and Nordlander, HOSC and MRSC do not discuss self-application.
No published impossibility argument was found. The reasons given are termination, hand annotation,
and missing folding. The extension of the Jones-Gomard-Sestoft argument from "is this operand
known?" to "does the whistle blow?" is this repository's reading, not a quotation.

## What is proved, mechanically, about any supercompiler

| system | prover | object language | theorem | not covered |
|---|---|---|---|---|
| Krustev 2010 | Coq | one variable, one `while`, binary trees; the expression language is not Turing-complete | output evaluates to `v` iff input does (`sscp_correct`); the supercompiler is total (`sscp_total`) | Kruskal's theorem is `Admitted`; no function calls, no fold, no generalisation, no process graph |
| Grechanik, Klyuchnikov, Romanenko 2014 | Agda | none: an abstract world of configurations | three ways of enumerating the graphs of a multi-result supercompiler give the same set | no evaluator at all, so nothing about meaning; no residual program |
| Krustev 2014 | Coq | none: abstract configurations with a fuel-indexed evaluator | every graph produced evaluates as the configuration does | assumes four properties of folding, including that it commutes with driving; no instance of the framework exists |
| Krustev 2016 | J-Bob, a Coq prototype | total first-order Lisp | the supercompiler emits rewrite steps that the prover replays | no folding; the proof is unfinished |

Proved on paper only: equivalence under renaming-only folding (Sørensen 1994); the improvement
theorem, which is the standard argument that a fold is sound when an unfold precedes it (Sands 1996);
strong improvement for HOSC when folding only at call redexes (Klyuchnikov 2010); termination and
total correctness for a call-by-value positive supercompiler (Jonsson and Nordlander); correctness
of supercompilation by evaluation with `split` and `msg` argued informally (Bolingbroke 2013). The
1995 termination theorem for the homeomorphic-embedding whistle is stated with its proof deferred to
an extended version.

Nothing was found in Lean, Isabelle or HOL. **No mechanised development contains a fold proved
correct for a language with recursion, a generalisation step, or a termination proof of the usual
whistle without an axiom.** A proof of `Turchin.Preserves` would be the first of the first two.

## Costs that have been measured

- **The whistle.** Supero spends over 90% of its time in homeomorphic embedding; Bolingbroke's
  supercompiler 75% in matching and generalisation and 18% in name management; Mazeppa needed
  hash-consing and two caches for the embedding test.
- **Compile time and code size** (Bolingbroke 2013, on Haskell benchmarks): geometric mean +1865%
  compile time, worst case +132002%; one benchmark allocates +8226.9% more after supercompilation;
  two did not finish in hours.
- **Refal.** SCP-2, about 2 minutes per small program on an IBM/370; SCP3's three self-application
  tests 1 s, 3 s, 23 s; SCP4 on its own driver, 20 h 53 min.
- **Metacode.** Turchin 1986 proves that no metacode can leave all object expressions fixed, so each
  level re-encodes even fully known data; metasystem jumps exist to avoid interpreting through that.

Sources for this section and the two before: the `en-*` notes, each named by year and author.


## What exists in the neighbouring repositories

### obend: a self-applicable partial evaluator (not a supercompiler)

Files, in the public `obend` repository: `lean/Obend/Leaf/SelfApplicableMixCore.lean`,
`lean/Obend/Leaf/SelfApplicableMix.lean`, tests in
`lean/tests/metasystem/TrueFutamuraAndBytecodeJitTest.lean`.

**What it is.** A two-level first-order language `MixProg`. Values are S-expressions (`MixVal`).
A procedure has one static argument `s` and one dynamic argument `d`. Every construct is marked
static or dynamic in the syntax (`SExpr` and `sIf`/`sLet`/`sCall` against `dVar`/`dIf`/`dWhile`/
`dWithEnv`/`dCall`), and `spCall callee key d` requests a residual procedure named by
`(callee, value of key)`. The marks are written by hand; there is no binding-time analysis. The
specialiser `mixProg` is a nine-procedure `MixProg` value, so it can be quoted (`quoteProg`) and
given to itself. It is an offline, polyvariant program-point specialiser: it unfolds every `sCall`,
memoises `spCall`s in a `visited` list compared by equality, and has no whistle and no
generalisation. It terminates when the static values reaching `spCall`s are finitely many, and
otherwise runs out of fuel.

**What runs.** All three projections, as `#guard`s (compiled evaluation, not kernel reduction):
`mix(objInterp, src)` gives a one-procedure target with the polynomial inlined;
`mix(mix, objInterp)` gives a compiler that compiles two source programs correctly;
`mix(mix, mix)` gives a 13-procedure compiler generator that turns two different interpreters into
working compilers. `objInterp` interprets a ten-constructor expression language with one `while`.

**What is proved.** One theorem carries everything: `checkSpecializesProg_sound`.

    checkSpecializesProg kd orig s0 res = true →
      hasStaticConstruct res = false ∧
      ∀ d v, (∃ fuel, evalMix fuel orig s0 d = some v) ↔ (∃ fuel', evalMix fuel' res .nil d = some v)

`checkSpecializesProg` is a Boolean function that recomputes, in Lean, what the specialisation of
`orig` at `s0` should be (`specShadow`) and compares it with `res` procedure by procedure. The three
theorems named after the projections (`futamura1_target_sound`,
`futamura2_self_application_compiler_sound`, `futamura3_self_self_cogen_sound`) each take two
hypotheses, "running `mixProg` in `evalMix` produced `res`" and "the checker accepted `res`", and
conclude what the checker's soundness gives for that instance. Their proofs are a few lines.

**What is not proved.**
- Nothing about `mixProg` itself. There is no theorem that `mixProg` produces a correct residual
  program for every input, or for any class of inputs. Replace `mixProg` by any other program in
  the three theorems and they remain true, because the semantic content comes from the checker.
  This is translation validation: each output is certified, the transformer is not.
- That the checker accepts what `mixProg` produces, in general. It does on the instances in the
  tests (`decide`, with explicit fuel 280 to 4000).
- Termination of specialisation, for any class of programs.
- The hypotheses of the second and third theorems are exhibited only by `#guard` in the test file,
  not as theorems; the library proves an inhabitant for the first (`futamura1_target_inhabited`).
- Optimality of any kind. The check `hasStaticConstruct res = false` says no static construct is
  left, not that nothing more could have been computed.

**Why it self-applies when a supercompiler does not.** The decision what to compute at
specialisation time is in the program text (the hand-placed marks), so when `mix` is the input, its
own control is static data for the outer `mix`. The one place where a dynamic value selects static
code, the name of the procedure to specialise next, is handled by a static loop over the known
procedure list (`mixProcDispatchCallee`), the standard device called "the trick". `Positive.lean`'s
`walkerForced` is the same device at the size of three clauses.

`lean/Obend/Leaf/Specialize.lean` is unrelated to the projections despite its name: it is about
keeping an emitted specialised artifact (a "book") only while the code it was specialised against
is unchanged, with theorems `book_usable_sound`, `specialize_choice`, `moved_pin_blocks`. The guard
is structural equality of whole layers, decided once before a run.

### svenvs: a gate that installs a transformation only with its theorem

Read at `origin/main` of the public `svenvs` repository.

- `certifierScript.sml`: `sound_certifier chk sem ⇔ ∀ob. chk ob ⇒ sem ob`; `cgate yes old new =
  if yes then new else old`; `cgate_safe`: a sound certifier and `sem ob ⇒ J new` and `J old` give
  `J (cgate (chk ob) old new)`; and the converse (`sound_certifier_iff_transfers`).
- `candle/ouroboros.ml`: `ouro_install_compiler_pass name const th fn` replaces the active pass only
  if `th` has no hypotheses and its conclusion is the preservation statement for `const`. Passes
  installed: `orw_exp` then `ofold`.
- `reflectsem/fueledBridgeScript.sml`: `ofold` folds constants in `oexp` (variable, literal,
  `+ - *`, a dead `let`, a test of two literals); `ofold_eval_n_fuel_preserves` relates it to
  CakeML's fueled evaluator `eval_n` on the embedded expression.
- `compilerOpt/`: `bvl_fold` on CakeML's BVL with `bvl_fold_correct`; a Pancake constant-shift folder
  and a three-pass Pancake optimiser, with preservation theorems.

Every pass so far is a fixed bottom-up rewrite with a direct inductive proof. None unfolds a
function, none builds anything like a process tree, and none is applied to its own text. What
svenvs offers this lane is the gate and the habit of certifying outputs; what it does not have is
a transformation whose correctness depends on folding.

### This repository

`Turchin/Positive.lean`, checked by `lean` 4.36.0. A positive supercompiler for a first-order
call-by-name core. Measured results (all `#eval`):

| input | result |
|---|---|
| naive matcher, pattern `AAB` | 9 rules, never backs up; agrees with the naive matcher on all 2047 strings over `{A,B}` up to length 10; 50806 unfoldings against 66354 in total; on `A^200 B`, 801 against 1991 |
| `app(app(xs, ys), zs)` | two functions, one traversal each, no intermediate list |
| `rev(xs, Nil)` | whistle blows, ancestor generalised to `rev(xs, _a)`; residual is `rev` |
| three-clause interpreter on `x + (x + 1)` | no interpreter left; one dead parameter, one duplicated argument |
| `walker` (10 rules, keeps a list of visited states) | 21 rules, list and state unknown at run time |
| `walkerForced` (same, next state forced first) | 8 rules, the automaton, no list |
| `f(x) = f(S(x))` | out of fuel |

Not proved: anything. `Turchin.Preserves` is a definition of type `Prop`.
The residual matcher re-tests a character it has just found unequal, because the else-branch learns
nothing: positive supercompilation keeps no negative information
(`en-1996-sorensen-gluck-jones-positive-supercompiler.md`).
