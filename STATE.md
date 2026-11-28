# State of the art

What has been achieved, by whom, with what limits. Claims about the literature cite a note in
`sources/`, where the quotation and its location are, and were audited against the primary texts in
[`reviews/wave1-kimi-sources-audit.md`](reviews/wave1-kimi-sources-audit.md) (by **Kimi**) and
[`reviews/wave2-q15-scp4-self-driving.md`](reviews/wave2-q15-scp4-self-driving.md) (by **GPT-6.2
Astra**). Claims about code cite the file.

## The short version

- The first application (supercompile an interpreter with respect to a program) has worked since the
  early 1980s and is routine.
- One published successful automatic self-application test series was found in the prior literature:
  SCP3 at the City College of New York in spring 1994, reporting three automatic `Fab` runs (`1 s`,
  `3 s`, `23 s`). The program at the bottom was four sentences long. It was not an interpreter.
- No prior text found for this repository reports a run of `Scp(Scp, Int)` (a compiler by
  supercompilation) or of `Scp(Scp, Scp)` (a compiler generator). SCP4's 2007 book writes the first
  of these down as a task and does not report running it. In this repository,
  [`Turchin/Onion.lean`](Turchin/Onion.lean) runs `Scp(scBtCore ++ bridge, interpGoal)` to
  termination, producing a 7-rule compiler for `interp` diffed rule-by-rule against the 51-rule
  hand-written yardstick `compilerCore` ([`reviews/wave2-onion-diff.md`](reviews/wave2-onion-diff.md)).
- All three applications *have* been run for partial evaluators, offline (the Copenhagen `mix` in
  the mid-1980s, Novosibirsk and Moscow about 1986) and for the obtained online partial evaluator
  with a textual fixed point (Glück 2010; see related earlier online specialisers such as V-Mix noted
  below). None of those has a homeomorphic-embedding whistle or an ancestor history.
- Among the obtained and examined mechanised developments prior to this repository, none contained a
  correctness proof for folding or generalisation over a recursive language, an axiom-free Kruskal
  WQO + total termination proof for a positive supercompiler, or a self-applicable supercompiler
  written in its own object language. See "What is proved" and "This repository" below.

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
| 6-7 September 1998, Nemytykh, SCP4 | SCP4 on its own driving subroutine with every argument unknown (`SCP4[Drive(e.x)]`) | 20 h 52 min 50 s; ~80 printed pages whose final `Content:` table (p. 84) lists **42 residual `F...` functions plus `GRAPH`**; not reported as run | called "partial self-application" by its author; nothing was static, so it is not a projection; see [`reviews/wave2-q15-scp4-self-driving.md`](reviews/wave2-q15-scp4-self-driving.md) for sentence-level analysis of `F112782` (`VALUEVAR`), `F129794` (`SUBTR`), and `F129851` (`THROW1`) |
| 2007, Nemytykh, SCP4 book | `<SCP4 … <SCP4 e.Prog … <Int e.data …>>>` written down as a task | no run reported | a schematic paper example (`IntLC`, §15.3, printed with ellipses) argues that scan loops over unknown-size data survive unless removed |

Sources: `ru-1996-turchin-metacomputation-mst-plus-supercompilation.md` (rows 2–5),
`ru-1986-turchin-concept-of-a-supercompiler.md` (row 3),
`ru-1989-glueck-turchin-experiments-self-applicable-supercompiler.md` and
`ru-2008-nemytykh-place-of-supercompilation.md` (row 4; 1989 report not obtained),
`ru-1994-turchin-nemytykh-friends-to-letter.md` and
`ru-1996-nemytykh-pinchuk-turchin-self-applicable-supercompiler.md` (row 5),
`ru-1998-nemytykh-superkompilyatsiya-progonki.md` (row 6),
`ru-2007-nemytykh-superkompilyator-scp4-kniga.md` (row 7).

## What the partial-evaluation line did instead

Sources: `en-1993-jones-gomard-sestoft-partial-evaluation-book.md`,
`ru-1988-romanenko-compiler-generator-self-applicable-specializer.md`,
`ru-2006-bulyonkov-smeshannye-vychisleniya-v-novosibirske.md`,
`en-1994-gluck-jorgensen-generating-transformers.md`,
`en-2010-gluck-self-applicable-online-partial-evaluator.md`.

- **The diagnosis** (Jones, Gomard, Sestoft, section 7.3): an online specialiser tests at every
  operation whether its operands are known; under self-application those tests become dynamic unless
  the static/dynamic division is written into the program text beforehand.
- **Moscow**: Romanenko's Refal-family specialiser generated a readable compiler generator (with
  hand-renamed generator functions) on a pattern-free subset `RL`.
- **Glück and Jørgensen 1994**: applied an offline `cogen` to a call-by-name interpreter, passing
  KMP without generalisation or termination guarantees.
- **Glück 2010**: the obtained online partial evaluator reporting all three projections and the
  textual fixed point `cogen = cogen(onmix)` (alongside earlier online work such as V-Mix cited in
  its related work), replacing a dynamic pending set with depth-first recursion over static program
  points, with hand-inserted `GEN` and no whistle.

## What is proved, mechanically, in prior work

Bounded to the developments obtained and examined (noting that Krustev TFP 2012 and the external
Agda/Coq source archives of rows 2–3 were not obtained):

| system | prover | object language | theorem | not covered |
|---|---|---|---|---|
| Krustev 2010 | Coq | one variable, one `while`, binary trees; not Turing-complete | output evaluates to `v` iff input does (`sscp_correct`); total (`sscp_total`) | Kruskal's theorem is `Admitted`; no function calls, no fold, no generalisation, no process graph |
| Grechanik, Klyuchnikov, Romanenko 2014 | Agda | abstract configurations | three ways of enumerating graphs of a multi-result supercompiler give the same set | no evaluator, so nothing about meaning; no residual program |
| Krustev 2014 | Coq | abstract configurations with a fuel-indexed evaluator | every graph produced evaluates as the configuration does | assumes four properties of folding (including commutation with driving); SLL instance incomplete |
| Krustev 2016 | J-Bob / Coq prototype | total first-order Lisp | supercompiler emits rewrite steps replayed by prover | no folding; proof postponed |

## Neighbouring repositories (`obend` and `svenvs`)

- **`obend`** (`lean/Obend/Leaf/SelfApplicableMixCore.lean`, `SelfApplicableMix.lean`,
  `TrueFutamuraAndBytecodeJitTest.lean`): 9-procedure offline `mixProg` with hand-placed static/
  dynamic marks, `mixProcDispatchCallee` ("the trick"), and `checkSpecializesProg_sound` (where `kd`
  bounds `specShadow` recursion depth and `runMixSpecialize` takes execution fuel; projection 1
  witnessed by `decide`, projections 2 and 3 checked by `#guard`).
- **`svenvs`** (`certifierScript.sml` at `42244a37`): `cgate_safe`, `sound_certifier_iff_transfers`,
  and the gate converse `sound_certifier_iff_cgate_safe`, gating bottom-up passes (`orw_exp`,
  `ofold`, `bvl_fold`, Pancake passes).

## This repository (`30` Lean 4.36.0 modules, zero external dependencies, zero `sorry`)

| Module(s) | Provenance | Main theorems & verified results |
|---|---|---|
| `Positive.lean` | Baseline + **GPT-6.2 Astra** (`supercompileFixed`) | SGJ core, `whnf`/`eval`, `drive`, `embed`, `msg`, `sc`, `supercompileFixed`, 6 benchmarks |
| `Audit.lean`, `Check.lean`, `Examples.lean`, `Completeness.lean` + 10-module simulation stack (`Q1`, `Q13`) | **GPT-6.2 Astra** | `Audit.not_preserves`; `checkGraph_sound` & `checkedCompile_preserves`; `Examples.published_preserves` (`decide +kernel` on all 6 benchmarks); `Completeness.not_checkGraph_complete`, `hoist_head`, `driveSound`, `rewriteRules_preserves`, `guard_preserves` |
| `Wqo.lean`, `Termination.lean`, `TransientWhistle.lean`, `TransientAudit.lean` (`Q2`) | **GPT-6.2 Astra** & **Devin** | Plain-Lean `higman`, `embed_wqo_on_ranked_sig`, `embed_wqo_on_sig`, `embedSubword_wqo_on_sig`, `not_embed_wqo_on_sig`; `positive_every_fuel_fails` & `TransientAudit.every_fuel_fails`; `msg_collision`, `strict_generalization`, total fuel-free **`scTotal`** & `scTotal_eventually` |
| `PostPass.lean` (`Q3`) | **Devin** | Dead & duplicate parameter elimination with proved `postPass_correct` |
| `Negative.lean` (`Q4`) | **Devin** & **Gemini 4 Carbon** | Disequality restrictions yielding 3-state KMP on `AAB` (`38,816` vs `50,806` steps), certified by `negative_matcher_preserves` |
| `Need.lean` (`Q5`) | **GPT-6.2 Astra** | Call-by-need heap evaluator with exact same-fuel `evalNeed_eq_eval` & `evalNeedC_eq_evalC` |
| `Metacode.lean` (`Q7`) | **Gemini 4 Carbon** | Uniform (`c = 6`, `[9, 51, 305, 1829]`) and degree-indexed (`c = 1`, `[9, 15, 17, 17]`) metacodes with `unquoteTm_quoteTm`, `unquoteDeg_quoteDeg` |
| `Self.lean`, `SelfApp.lean` (`Q6`, `Q8`, `Q11`) | **Gemini 4 Carbon** | `scCore` (`543` rules, `scCore_wellFormed`, bit-identical `matchesRef` on all 7 tests); `canonOut`; `SelfApp.Xray` |
| `Onion.lean` (`Q6`, `Q7`, `Q8`, `Q10`) | **GPT-6.2 Astra** & **Gemini 4 Carbon** | Layer 3 X-ray (`substTm` at step `13,871`, `matchApp` at `10,426`); `scBtCore` (`644` rules, `scBtCore_wellFormed`, `fv_sealed`, `frames_stuck`); **`generatedCompiler` (`7` rules, `14` unfoldings on `x + (x + 1)`)** diffed rule-by-rule against `compilerCore` |
| `Compiler.lean`, `CompilerSound.lean` (`Q10`) | **Grok**, **Gemini 4 Carbon**, **GPT-6.2 Astra** | `compileInterp` & `51`-rule `compilerCore` (`compilerCore_wellFormed`, `compileInterp_sourceFree`, **`compileInterp_related`**, **`compileInterp_preserves`**, `closed_thunk_counterexample`, `compilerCore_literal`, `compilerCore_names`) |
| `SelfInterp.lean` (`Q10` in full) | **GPT-6.2 Astra** | Recursive core `selfInterp` (`selfInterp_wellFormed`, `evalMeta_quote`), kernel-certified first projections (`certifyNative` on `fab`, `appApp`, `revNil`, `matchAAB`), and Q10 whistle-necessity demonstration across recursive loops |
| `Shapes.lean` (`Q8`, `Q9`) | **GPT-6.2 Astra** | Branch-outcome propagation (`walker` `21 → 8` rules), total `Shapes` compiler (`fill_count`), `noFiniteKeys` |
| `RouteC.lean` (`Q14`) | **GPT-6.2 Astra** | Degree-indexed spine + `let` core (`unquoteC_quoteC`, `size_quoteC : size (quoteC t) = size t`, `fv0_quoteC`, 15-rule bounded `scCCore`, `#guard projectionsWork`) |
