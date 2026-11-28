# State of the art

What has been achieved, by whom, with what limits. Claims about the literature cite a note in
`sources/`, where the quotation and its location are, and were audited against the primary texts in
[`reviews/wave1-kimi-sources-audit.md`](reviews/wave1-kimi-sources-audit.md) (by **Kimi**, checked
against the local paper archive). Claims about code cite the file.

## The short version

- The first application (supercompile an interpreter with respect to a program) has worked since the
  early 1980s and is routine.
- One published successful automatic self-application test series was found in the literature: SCP3
  at the City College of New York in spring 1994, reporting three automatic `Fab` runs (`1 s`,
  `3 s`, `23 s`). The program at the bottom was four sentences long. It was not an interpreter.
- No text found for this repository reports a run of `Scp(Scp, Int)` (a compiler by
  supercompilation) or of `Scp(Scp, Scp)` (a compiler generator). SCP4's 2007 book writes the first
  of these down as a task and does not report running it.
- All three applications *have* been run for partial evaluators, offline (the Copenhagen `mix` in
  the mid-1980s, Novosibirsk and Moscow about 1986) and for the obtained online partial evaluator
  with a textual fixed point (Glück 2010; see related earlier online specialisers such as V-Mix noted
  below). None of those has a homeomorphic-embedding whistle or an ancestor history.
- Among the obtained and examined mechanised developments prior to this repository, none contained a
  correctness proof for folding or generalisation over a recursive language, nor a self-applicable
  supercompiler written in its own object language. See "What is proved" and "This repository" below.

## Primary texts read in full vs. unobtained

- **Primary papers and monographs read or audited directly against full text/OCR**:
  Turchin 1980 (*The Language Refal...*), Turchin 1986 (*TOPLAS*, "The Concept of a Supercompiler"),
  Romanenko 1988 (*Compiler Generator Produced by a Self-Applicable Specializer*), Jones, Gomard &
  Sestoft 1993 (*Partial Evaluation and Automatic Program Generation*), Sørensen 1994 (MSc thesis),
  Jones 1994, Glück & Jørgensen 1994, Turchin & Nemytykh 1994 ("Friends-to-Letter" self-application
  report), Turchin & Nemytykh 1995 (metacode report), Sørensen & Glück 1995 (MSG algorithm),
  Sørensen, Glück & Jones 1996 (positive supercompiler), Turchin 1996 ("Metacomputation: Metasystem
  Transitions plus Supercompilation"), Nemytykh, Pinchuk & Turchin 1996 (*JFP*, SCP3 self-application),
  Nemytykh 1998 (*Superkompilyatsiya progonki*, SCP4 self-driving report and 84-page listing),
  Nemytykh 2004 & 2007 (*Superkompilyator SCP4: Obshchaya struktura*), Bulyonkov 2006, Mitchell &
  Runciman 2007 (Supero), Nemytykh 2008 (*META 2008* retrospective), Glück 2009, Glück 2010 (*META
  2010*, online `onmix`), Krustev 2010 (*META 2010*, Coq), Klyuchnikov 2010 (HOSC), Klyuchnikov &
  Romanenko 2010, Bolingbroke 2013 (PhD thesis), Grechanik, Klyuchnikov & Romanenko 2014, Krustev
  2014, Krustev 2016.
- **Cited in `sources/` as unobtained or not inspected at source-archive level** (claims bounded
  accordingly): Glück & Turchin 1989 CCNY technical report (reconstructed via Turchin 1996 and
  Nemytykh 2008), Krustev TFP 2012 ("A Simple Framework for Building Verified Supercompilers in
  Coq" — theorem scope unknown), Hamilton & Jones 2012, the Coq/Agda source archives for Krustev
  2014 and Grechanik et al. 2014, MSCP-A's C++/Refal source archive (descriptions/examples read), and
  Mazeppa 2024 (project README/examples rather than a peer-reviewed paper).

## Self-application attempts, in order

Each row: what was applied to what, what came out, and the stated reason it went no further.
`Fab` is the two-function program that replaces `a` by `b` in a string.

| when, who, system | applied to | result | where it stopped |
|---|---|---|---|
| 1975-80, Turchin, formulas | a compiler-program applied to the metacode of its own call | nothing run; algorithmisation/driving was still manual in 1980 | no implementation |
| 1981-82, Turchin, SCP-1 (IBM/370) | second metasystem transition tried | not reported | "when I tried self-application (2nd MST), I met a dozen of technical difficulties" |
| 1984-86, Turchin, SCP-2 | not attempted as a whole | first projection: one small `EXSEQ` example took slightly under 2 minutes; two examples ran ~40× faster than interpreting | "too big and too slow to be applied to itself as a whole" |
| 1988-89, Glück and Turchin, SCP-2 | SCP-2 on SCP-2, "some simple cases" | per Nemytykh's 2008 retrospective (the 1989 report itself was not obtained), terminated only after removing the generalisation algorithm and supplying the basic configurations per task by hand from the looping trace | the automatic run looped; "a thorough overhaul of the supercompiler is needed" (Turchin 1996) |
| spring 1994, Turchin and Nemytykh (then Pinchuk), SCP3 | `Scp2(Scp1(Fab, ·))` in three automatic tests varying which part of `Fab`'s argument is known at which level | 1 s, 3 s, 23 s; in the last, a four-sentence residual with the shape of `Fab`, all of the inner supercompiler's driving and folding gone | "the zero-level programs in these tests are still small"; no interpreter was ever put under two levels |
| 6-7 September 1998, Nemytykh, SCP4 | SCP4 on its own driving subroutine with every argument unknown | 20 h 53 min; ~80 printed pages whose final `Content:` table (p. 84) lists **42 residual `F...` functions plus `GRAPH`**; not reported as run | called "partial self-application" by its author; nothing was static, so it is not a projection; used to diagnose what SCP4 lacked |
| 2007, Nemytykh, SCP4 book | `<SCP4 … <SCP4 e.Prog … <Int e.data …>>>` written down as a task | no run reported | a schematic paper example (`IntLC`, printed with ellipses) argues that scan loops over unknown-size data survive unless removed |

Sources: `ru-1996-turchin-metacomputation-mst-plus-supercompilation.md` (Turchin's own history, rows
2 to 5), `ru-1986-turchin-concept-of-a-supercompiler.md` (row 3),
`ru-1989-glueck-turchin-experiments-self-applicable-supercompiler.md` and
`ru-2008-nemytykh-place-of-supercompilation.md` (row 4; 1989 report not obtained),
`ru-1994-turchin-nemytykh-friends-to-letter.md` and
`ru-1996-nemytykh-pinchuk-turchin-self-applicable-supercompiler.md` (row 5),
`ru-1998-nemytykh-superkompilyatsiya-progonki.md` (row 6),
`ru-2007-nemytykh-superkompilyator-scp4-kniga.md` (row 7).

### What each stop was, mechanically

**SCP-2, 1989: the whistle and generalisation.** By Nemytykh's 2008 participant account, the outer
supercompiler did not terminate automatically on the inner one; it was made to terminate by taking
generalisation out and telling it in advance, per task, which configurations to fold to (a fallback
Turchin had already noted in 1986).

**SCP3, 1994: what had to change to get an automatic series.** Three things, by the authors' account.
(1) The object language was cut to *flat Refal*: the right side of a sentence is a passive expression
or one call with passive arguments. Nested calls are removed by passing the stack of pending calls as
a first argument, so the stack "is not a separate structure, but just one of the parameters".
(2) *Metasystem jumps*: when the upper level would have to interpret a lower-level computation that
is fully known, control passes down, the computation runs directly, and control returns when an
unknown blocks it; reported speed-up more than 20 times. (3) *Elevated variables*: a variable in an
inner configuration carries the level at which its value will be supplied. With one variable's
elevation set wrongly "the program went into an apparently infinite loop".
The supercompiler was not written directly in its own object language: the upper copy was 302
sentences of extended Refal, translated to strict Refal partly by hand (347 sentences), then
flattened automatically (499) to form the lower copy. Its generalisation of flat configurations was
heuristic ("no termination theorems were proven"), because Turchin's 1988 stack whistle "gave nothing
for generalization of flat configurations".

**SCP4, 1998 and 2007: loss of specialisation, and size.** The 1998 run's residual listing (42 `F...`
functions plus `GRAPH`, with internal labels reaching numbers such as `F25250` before pruning) was
read for diagnosis. Two defects were named and became SCP4 features: residual functions returning
more structure than their callers needed (*output formats*), and passes of the lower copy that walk
over data only to inspect it, surviving as loops that do nothing (*partial identity functions*, later
"syntactic monomials"). The 2007 book's Chapter 15 `IntLC` discussion illustrates the second
schematically on paper (with ellipses rather than an executable printout): when the lower
supercompiler scans a configuration whose inner data is unknown, the scan over unknown-size data
survives unless recognised and combined with metacode-level subtyping. SCP4 is about 19,500 lines of
commented Refal-5 source and handles Refal-5.

**Later Refal systems.** MSCP-A (Nemytykh, 2016 to 2023) is a supercompiler for a strict-pattern
subset of basic Refal with word-equation constraints on parameters; no text found reports applying it
to itself. The Java supercompiler JScp likewise.

## What the partial-evaluation line did instead

Sources: `en-1993-jones-gomard-sestoft-partial-evaluation-book.md`,
`ru-1988-romanenko-compiler-generator-self-applicable-specializer.md`,
`ru-2006-bulyonkov-smeshannye-vychisleniya-v-novosibirske.md`,
`en-1994-gluck-jorgensen-generating-transformers.md`,
`en-2010-gluck-self-applicable-online-partial-evaluator.md`.

- **The diagnosis** (Jones, Gomard, Sestoft, section 7.3). An online specialiser tests at every
  operation whether its operands are known. When it is the *input*, those tests are on data the outer
  specialiser does not have, so they are all copied into the generated compiler, which then
  re-decides at compile time what an analysis could have decided once. The offline remedy computes
  the static/dynamic division beforehand and writes it into the program text.
- **Moscow**: Romanenko's Refal-family specialiser generated a readable compiler generator (with
  hand-renamed generator functions) by specialising a meta-interpreter with respect to its own
  annotated text, restricting to a language `RL` without Refal's pattern matching because pattern
  matching "tends to complicate the operation of the specializer".
- **Glück and Jørgensen 1994** produced a program behaving like a simple positive supercompiler
  without running a supercompiler on anything: they wrote an interpreter for a first-order
  call-by-name language so that all program-derived data is static, and applied an offline
  specialiser's compiler generator to it. It passes the KMP test, folds only on identical
  configurations, has no generalisation, fails to terminate on examples such as commutativity, and is
  a Scheme program that cannot take itself as input.
- **Glück 2010** is the obtained online partial evaluator reporting all three projections and the
  textual fixed point `cogen = cogen(onmix)` (Glück's related-work section also cites earlier online
  self-application work including Ruf/Weise and Glück's V-Mix, with varying compiler generality). The
  change that made `onmix` work: recursing depth-first over the program instead of keeping a
  *pending set* of `(program point, static store)` pairs whose unknown stores turn the whole pending
  set dynamic. It has no whistle, and generalisation (`GEN`) is inserted by hand in the subject
  program.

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
| Mazeppa 2024 | a self-interpreter supercompiled with respect to a program (project README/examples) | first application only; the supercompiler is in OCaml |

Bolingbroke, Mitchell, Jonsson and Nordlander, HOSC and MRSC do not discuss self-application.
No published impossibility argument was found. The extension of the Jones–Gomard–Sestoft argument
from "is this operand known?" to "does the whistle blow?" is this repository's reading, not a
quotation.

## What is proved, mechanically, in prior work

Bounded to the developments obtained and examined (noting that Krustev TFP 2012 and the external
Agda/Coq source archives of rows 2–3 were not obtained):

| system | prover | object language | theorem | not covered |
|---|---|---|---|---|
| Krustev 2010 | Coq | one variable, one `while`, binary trees; not Turing-complete | output evaluates to `v` iff input does (`sscp_correct`); total (`sscp_total`) | Kruskal's theorem is `Admitted`; no function calls, no fold, no generalisation, no process graph |
| Grechanik, Klyuchnikov, Romanenko 2014 | Agda | abstract configurations | three ways of enumerating graphs of a multi-result supercompiler give the same set | no evaluator, so nothing about meaning; no residual program |
| Krustev 2014 | Coq | abstract configurations with a fuel-indexed evaluator | every graph produced evaluates as the configuration does | assumes four properties of folding (including commutation with driving); SLL instance incomplete |
| Krustev 2016 | J-Bob / Coq prototype | total first-order Lisp | supercompiler emits rewrite steps replayed by prover | no folding; proof postponed |

Proved on paper only: equivalence under renaming-only folding conditional on termination (Sørensen
1994); the improvement theorem for folds preceded by an unfold (Sands 1996); strong improvement for
HOSC0 when folding only at call redexes (Klyuchnikov 2010); termination and total correctness for a
call-by-value positive supercompiler (Jonsson and Nordlander); correctness of supercompilation by
evaluation with `split` and `msg` argued informally (Bolingbroke 2013). Sørensen & Glück 1995 state
termination for the homeomorphic-embedding whistle with the proof deferred to an extended version.

## Costs that have been measured

- **The whistle.** Supero spends over 90% of its time in homeomorphic embedding; Bolingbroke's
  supercompiler 75% in matching and generalisation and 18% in name management; Mazeppa's README notes
  hash-consing and two caches for the embedding test.
- **Compile time and code size** (Bolingbroke 2013, on Haskell benchmarks): geometric mean +1865.5%
  compile time, worst case +132002.0%; `tak` allocates +8226.9% more after supercompilation; two
  benchmarks did not finish in several hours.
- **Refal.** SCP-2, slightly under 2 minutes on the small `EXSEQ` example on an IBM/370; SCP3's three
  automatic `Fab` self-application tests 1 s, 3 s, 23 s; SCP4 on its own driver, 20 h 53 min.
- **Metacode.** For concatenation-homomorphic injective metacodes over Refal expressions with
  activation brackets, Turchin 1986 proves that no metacode can leave all object expressions fixed,
  so each level re-encodes known data unless metasystem jumps or degree-indexed variable tags (`c = 1`
  asymptotic factor, `Turchin/Metacode.lean`) are used.

## What exists in the neighbouring repositories

### obend: a self-applicable partial evaluator (not a supercompiler)

Files in `obend`: `lean/Obend/Leaf/SelfApplicableMixCore.lean`,
`lean/Obend/Leaf/SelfApplicableMix.lean`, tests in
`lean/tests/metasystem/TrueFutamuraAndBytecodeJitTest.lean`.

- **What it is.** A two-level first-order language `MixProg` with hand-placed static/dynamic syntax
  marks, a nine-procedure offline polyvariant specialiser `mixProg`, static procedure dispatch via
  `mixProcDispatchCallee` ("the trick"), equality-memoised `spCall`s, and no whistle or
  generalisation.
- **What runs and what is proved.** `checkSpecializesProg_sound` proves that if `checkSpecializesProg
  kd orig s0 res = true` (where `kd` is the recursion-depth bound of the shadow specialiser
  `specShadow`, distinct from `runMixSpecialize`'s execution fuel), then `res` has no static
  constructs and preserves `evalMix` evaluation. The first projection has a library witness proved by
  `decide` (`futamura1_target_inhabited`); the second (6-procedure compiler) and third (13-procedure
  compiler generator) projections are verified as `#guard` evaluations in
  `TrueFutamuraAndBytecodeJitTest.lean`.
- `lean/Obend/Leaf/Specialize.lean` and `LinkSpecialize.lean` address retaining or linking
  specialised method books (`book_usable_sound`, `gpaco_upToStep_sound`), not Futamura self-application.

### svenvs: a gate that installs a transformation only with its theorem

Read at `origin/main` (`42244a3752f8a495b9b041c49b62b7b1f16ce9d7`) of `svenvs`:

- `certifierScript.sml`: `sound_certifier chk sem ⇔ ∀ob. chk ob ⇒ sem ob`; `cgate yes old new =
  if yes then new else old`; `cgate_safe`, `sound_certifier_iff_transfers` (transfer through faithful
  meanings), and the gate converse `sound_certifier_iff_cgate_safe`.
- `candle/ouroboros.ml`, `reflectsem/fueledBridgeScript.sml`, `compilerOpt/`: installs `orw_exp` and
  `ofold`, plus `bvl_fold` (`bvl_fold_correct`) and three bottom-up Pancake passes
  (`pancakeOptGateScript.sml`). None unfolds recursive functions or folds process trees.

## This repository (`Turchin/*.lean`, Lean 4.36.0, zero external dependencies)

### 1. Baseline (`Turchin/Positive.lean`, extended with `supercompileFixed` by GPT-6.2 Astra)

| input | result |
|---|---|
| naive matcher, pattern `AAB` | 9 rules, never backs up; agrees on all 2,047 `{A,B}` strings up to length 10 (`50,806` vs `66,354` unfoldings; `801` vs `1,991` on `A^200 B`) |
| `app(app(xs, ys), zs)` | two functions, one traversal each, no intermediate list |
| `rev(xs, Nil)` | whistle blows, ancestor generalised to `rev(xs, _a)`; residual is `rev` |
| three-clause interpreter on `x + (x + 1)` | no interpreter left; one dead parameter (`_29`), one duplicated argument (`_g18(x, x)`) |
| `walker` (10 rules, visited-state list) | 21 rules, list and state unknown at run time |
| `walkerForced` (next state forced first) | 8 rules, the automaton, no list |
| `f(x) = f(S(x))` (`Self.growLoop`) | out of fuel under `Positive.supercompile`; folds cleanly under `TransientWhistle` |

### 2. Mechanised theorems and modules added in Wave 1

- **Q1 & Q13 — Counterexample and relational process-graph certifier (`Turchin/Audit.lean`,
  `Turchin/Check.lean`, `Turchin/Examples.lean`, plus `Reduction`, `Simulation`, `Congruence`,
  `Instantiation`, `Contraction`, `Open`, `Branches`, `AtomTest`, `Drive`, `Graph` — by GPT-6.2
  Astra)**:
  - `Audit.not_preserves : ¬ Preserves`: refutes `Positive.lean`'s literal `Preserves` on `p =
    [f() = A]`, `t = if x = f() then T else E` at compiler fuel `2` (`supercompile` returns `([],
    if x = f() then E else E)`, stuck at every fuel while the source evaluates to `T`).
  - `Check.checkGraph_sound` & `Check.checkedCompile_preserves`: clocked simulation and finite
    `PartialData` factorisation proving the two-way `Evaluates` biconditional across recursive folds
    and generalisations without trusting `embed` or `msg`.
  - `Examples.published_preserves`: kernel-checked (`decide +kernel`) preservation for all six
    published examples across all closing substitutions, plus `split_accepted` and
    `repaired_witness_accepted`. Universal `Preserves` for ungated `supercompileFixed` remains open.
- **Q5 — Call-by-need heap evaluator (`Turchin/Need.lean` — by GPT-6.2 Astra)**:
  - `evalNeed_eq_eval` and `evalNeedC_eq_evalC` prove exact same-fuel agreement (including failure
    and exact reconstruction of the call-by-name unfolding count) for every program and term.
- **Q7 — Uniform (`c = 6`) and degree-indexed (`c = 1`) metacodes (`Turchin/Metacode.lean` — by
  Gemini 4 Carbon)**:
  - Proves `unquoteTm_quoteTm`, `unquoteRule_quoteRule`, `unquoteProg_quoteProg`, `quoteTm_isValue`,
    and `unquoteDeg_quoteDeg` (`matchAAB` tower sizes `[9, 51, 305, 1829]` vs `[9, 15, 17, 17]`).
- **Q6 — Self-hosting positive supercompiler (`Turchin/Self.lean` — by Gemini 4 Carbon)**:
  - `scCore : Prog` (**543 rules** in the unmodified object language), proved `WellFormed`
    (`scCore_wellFormed`) and `#eval`-checked `Hygienic`, producing bit-for-bit identical quoted
    output to `Positive.supercompile` on all seven `matchesRef` benchmarks.
- **Q6, Q8, Q11 — Canonical fixed-point equality and self-application X-ray (`Turchin/SelfApp.lean`
  — by Gemini 4 Carbon)**:
  - `canonOut` normalises reachable residual names and g-clause order.
  - Baseline bounded-spine `Scp(scCore, fab(Cons(a, xs)))` eliminates all 543 rules (`0` residual
    rules) and exposes triple `if a = A` re-testing.
  - Linear-budgeted `SelfApp.Xray` on `Scp(scCore, interp)` catches Layer 1 (`tmSize` at tracer step
    `323` on `encAddX` / `638` on `encExpr`) and Layer 2 (`fvRev` at tracer step `513` on
    `scNoSizeScan + encExpr` / `1159` on `scCore + encExpr`). After patching both scans (`scNoScan`),
    a 3,500-node tracer budget terminates with `[]` before reaching the next whistle; continuing the
    binding-time improvements of `scCore` until `Scp(sc', interp)` terminates is the central Wave 2
    task.
- **Q8 & Q9 — Whistle experiments, total `Shapes` compiler, and `noFiniteKeys`
  (`Turchin/Shapes.lean` — by GPT-6.2 Astra)**:
  - Branch-outcome propagation reduces unmodified `walker` from 21 rules to 8; total `Shapes`
    compiler (`fill_count` axiom-free) yields a 6-rule single-pass `AAB` matcher (`30,159` vs
    `50,806` steps on `{A,B}≤10`; `600` vs `801` on `A^200 B`); `noFiniteKeys` proves no `Fin k`
    static key separates `syntaxWalker`'s unbounded symbolic history.
- **Q10 — Target yardstick compiler for `interp` (`Turchin/Compiler.lean` — by Grok and Gemini 4
  Carbon)**:
  - `compileInterp` (`compileInterp_sourceFree` proves syntax elimination of `int`/`Lit`/`X`/`Add`)
    and 51-rule `compilerCore` (`compilerCore_wellFormed`, `#guard`-checked `Hygienic`; `173` vs
    `14,528` unfoldings on `x + (x + 1)`). Extending Q10 to a self-interpreter for recursive core
    programs and proving semantic equivalence of `compileInterp` are active Wave 2 targets.
- **Q2 — Transient-prefix whistle (`Turchin/TransientWhistle.lean` — by Devin)**:
  - Whistling on `hist.takeWhile (!e.global)` folds `f(x) = f(S(x))` and `d(x) = S(d(S(x)))` while
    preserving all six baseline outputs.
- **Q3 — Dead and duplicate parameter elimination (`Turchin/PostPass.lean` — by Devin)**:
  - `postPass` with machine-checked `postPass_correct` (`Evaluates` `iff`, zero axioms/`sorry`).
- **Q4 — Negative information (`Turchin/Negative.lean` — by Devin and Gemini 4 Carbon)**:
  - Disequality restrictions `(x, c)` reduce `AAB` to the state-for-state 3-state KMP automaton
    (`38,816` vs `50,806` steps on `{A,B}≤10`).
