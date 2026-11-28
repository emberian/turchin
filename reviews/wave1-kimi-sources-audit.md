# Wave 1 Primary-Source Audit of `STATE.md` and Refal Literature (Kimi)

# Primary-source audit: Q14, Q15, `STATE.md`, and `sources/`

## Scope and evidence discipline

I read `STATE.md` and `QUESTIONS.md`, inspected the named local primary texts, rendered selected pages of the 1998 SCP4 listing and the 2007 book, and checked the local `obend`, `svenvs`, and `Turchin` code. I did not use Kagi, download anything, or modify `<local-path>`.

Citations below use text-file line numbers where available. “PDF p. N” means the PDF page, not the printed book page. A statement described as an author's “Statement” is not silently upgraded to an independently checked formal proof.

## Executive findings

1. **Q15 has new concrete evidence.** The 1998 listing's final page names **42 residual functions plus `GRAPH`**. The early `F25250` construction-log entry is not a residual-function count. The 1994 sources give readable versions of three automatic SCP3 runs, including the exact four-sentence residual function for the 23-second run.
2. **The 2007 `IntLC` example does not contain a complete Refal definition.** It prints ellipses and one schematic `(Call ...)` rule. Consequently, a request to “write out the exact Refal rules” cannot be fulfilled from that book without fabrication. The book gives a conditional, on-paper argument for two residual identity loops and their removal; it does not report executing that example.
3. **Q14's key predicate is pattern strictness/rigidity, not a restriction to ground arguments.** SCP4's book asserts an algorithm for *any strict pattern* against *any parameterized expression*. A strict pattern has no repeated `t`- or `e`-variable and no two `e`-variables at one bracket level. SCP3's “rigid” predicate bans repeated `e`-variables and two `e`-variables at one level, but does not add SCP4's repeated-`t` ban. MSCP-A retains the SCP3-like source-pattern restriction and adds word equations for delayed matches and accumulated constraints.
4. **`STATE.md` is mostly accurate on the detailed literature claims, but several statements need qualification.** In particular, “exactly once” literally conflicts with the three automatic 1994 tests; the uniqueness claim for online partial evaluation omits earlier work named by Glück himself; the detailed 1989 mechanism is secondary because the 1989 report was not obtained; and the mechanised-proof survey omits an unobtained Krustev 2012 paper from its accounting.
5. **The local code is largely as described.** `obend` has the claimed checker, projections, and test sizes. One sentence confuses `#guard` with `decide` and execution fuel with checker depth. The `svenvs` gate citation labelled “the converse” points to the wrong theorem. The reported `Positive.lean` measurements were reproduced successfully with Lean 4.36.0.

# Q15: What the 1990s runs actually printed

## 1. SCP3, spring 1994: three automatic runs, with readable residual forms

The dated primary letter explicitly says: “Here are three tests ... All tests were run in a completely automatic fashion; no adjustments have been done” (`paperbin/turchin-nemytykh1994-friends-to-letter-self-application.txt:26-27`). Thus `STATE.md:10-12` should say **one published series/system**, not literally one run.

The bottom program is two functions and four sentences (`...friends-to-letter-self-application.txt:16-23`): a one-sentence `Fab` wrapper and three sentences of `Fab1`.

### Run 1: nothing elevated, 1 second

The outer result `P2` takes no input and outputs `P1`; `P1` is identical to the original `Fab` program. The letter refuses to include the raw I/O because the Refal graphs are “hardly readable” (`...friends-to-letter-self-application.txt:33-45`). The 1996 paper calls this Test 2 and gives the metacoded wrapper `(Define ...)(Call ...)`, not just an unadorned four-line program (`paperbin/nemytykh-pinchuk-turchin1996-a-self-applicable-supercompiler.txt:430-477`).

### Run 2: the first symbol elevated, 3 seconds

The readable outer residual has two clauses (`...friends-to-letter-self-application.txt:51-73`):

```refal
P1 {
  'a' = <Output P11>;
  s2  = <Output P12>;
}
```

`P11` is the `Fab1` loop except for its final sentence:

```refal
(e1) = 'b'e1;
```

`P12` instead ends with:

```refal
(e1) = s2 e1;
```

The 1996 paper calls this Test 3 and prints the two recurrent three-sentence functions `Fn1` and `Fn2` (`nemytykh-pinchuk-turchin1996-a-self-applicable-supercompiler.txt:478-538`). It also explains that `s.2` occurs in a negative metacode degree; the brief letter's `s2` presentation hides that encoding detail.

### Run 3: the whole argument elevated, 23 seconds

The letter prints this complete readable residual (`...friends-to-letter-self-application.txt:77-102`):

```refal
Fab { e1 = <Fab1 () e1> }

Fab1 {
  (e1) 'a'e2 = <Fab1 (e1'b') e2>;
  (e1) sX e2 = <Fab1 (e1 sX) e2>;
  (e1) = (A (e1)'e'0);
  e1 = Z;
}
```

Here `(A (e1)'e'0)` is graph notation for a program that outputs `e1`; `Z` represents recognition impossible/abnormal stop. The fourth sentence handles inputs beginning with a parenthesis, which the original string-only `Fab1` did not cover.

The 1996 paper calls this Test 4 and prints the same four-clause core as `Fn1`, together with its `Define`/`Call` wrapper (`nemytykh-pinchuk-turchin1996-a-self-applicable-supercompiler.txt:545-598`). It says there was exactly **one recurrent configuration**, with two free variables (`...:561-569`). This supports `STATE.md`’s claim that the inner driving/folding machinery disappeared for this example, but the actual printed artifact includes metacode and failure behaviour, not merely a clean textual copy of `Fab`.

No interpreter is at the bottom of these three schemes. Separately, Test 1 of the 1996 paper is `Scp(Int, Fab)` and returns `Fab` up to variable names (`...:405-427`); that is the first projection, not `Scp(Scp, Int)`.

## 2. SCP4, 6–7 September 1998: the actual surviving listing

### What was supercompiled

The cover says an intermediate/working SCP4 release supercompiled **one SCP4 subprogram: the driving algorithm**, described as a meta-extension of the Refal-5 interpreter. All driving arguments were parameterized/unknown (`paperbin/nemytykh1998-scp4-self-driving.ocr.txt:18-31` and the clean English at `:60-71`). This is all the source states about the input's exact function boundary. It is not a full `SCP4(SCP4, ...)` run and not a projection with static data.

The listing's first construction-log page names generated functions by the source routine from which they were built (`...self-driving.ocr.txt:88-169`, visually checked on PDF p. 4):

- `F305`, `F415` from `VALUEVAR`;
- `F407` from `SUBS`;
- `F388` from `SUBSAS`;
- `F550`, `F688` from `REDEFIN`;
- `F1264` from `EQUAL`;
- `F793` from `RULE_AR` and `F2828` from the OCR/print variant `RULEAR`;
- `F2905` from `SUBSST`;
- `F25138`, `F25250` from `DECMPEXP`;
- `F25223` from `DECMPAS`.

These are **construction provenance entries**, not proof that these were separate top-level input functions and not the final residual inventory.

### Duration and size

The printed timestamps are 09:38:40 on 6 September and 06:31:30 on 7 September 1998 (`...self-driving.ocr.txt:88` and `:10254`). That is **20 hours 52 minutes 50 seconds**, accurately rounded to 20 h 53 min in `STATE.md`.

PDF pp. 4–84 contain 81 pages of listing. The cover calls it the complete residual program with original author comments (`...self-driving.ocr.txt:75-79`). No execution or timing of the residual program is reported.

### Final residual inventory: 42 functions plus `GRAPH`

PDF p. 84 ends with `Content:` followed by this list (`...self-driving.ocr.txt:10246-10254`, also visually checked):

```text
F112637 F114293 F114285 F114266 F114428 F114566 F115129 F114658 F115387
F115492 F116490 F116644 F116699 F116688 F116750 F117010 F117087 F118758
F118911 F118899 F119160 F119133 F119383 F119712 F119955 F119919 F119678
F120273 F118961 F114087 F125183 F125934 F126126 F125137 F121906 F114063
F128958 F129794 F129851 F112491 F138049 F96227 GRAPH
```

There are 42 `F...` names. This corrects the evidentiary emphasis in `sources/ru-1998-nemytykh-superkompilyatsiya-progonki.md:30-33`: that note reads page 4's `F25250` and counters but says later pages are illegible. Most OCR is indeed poor, but the final inventory is clear and should be recorded. `STATE.md` itself is not wrong about “about 80 printed pages”; it omits the now-checkable count.

### Handwriting and what is legible

PDF p. 4 has a readable handwritten title, signed and dated:

> Немытых  
> 06.09.1998  
> Эксперимент с самоприменением рабочей версии суперкомпилятора SCP4  
> (результат — остаточный код)

That is: “Experiment in self-application of a working version of the SCP4 supercompiler (result — residual code).” There is also a partially cropped note ending in `Drive` at the top, which I do not transcribe as if complete.

PDF p. 83 (printed listing p. 159) is sideways in the scan. After rotation it shows internal Refal-graph syntax including `NODE`, `STACK`, `CALL`, `RS`, `DECOMPOSITION`, `SECONDARY`, and `RISERSEC`, with several contractions circled by hand and an English pointer toward the top of a subgraph/`Drive`. The handwriting is not clear enough for an exact full transcription. The OCR of these pages is mostly rotated garbage.

**Therefore no exact source-level residual loop should be quoted from the 1998 OCR as though it were cleanly recovered.** The artifact certainly contains a large internal-graph residual and marked contractions, but an exact loop requires careful page-by-page visual reading of the graph notation. The 2007 book supplies a conceptual example, not a transcription of a particular loop from this 1998 listing.

### What the experiment caused

The cover explicitly names two algorithms motivated by analysing the residual: online construction of output formats and recognition of partial identity functions (`...self-driving.ocr.txt:25-31`, English `:66-71`). This supports `STATE.md:70-78`. It does not say that the 1998 residual was usable, compiled, or run.

## 3. Nemytykh 2007, Chapter 15: the `IntLC` example is schematic

### The self-application scheme is posed, not run

Printed pp. 89–90 (PDF pp. 90–91) write the scheme with `SourceSCP4` and `SourceInt` (`paperbin/nemytykh2007-superkompilyator-scp4-obshchaya-struktura.ocr.txt:4785-4808`). It is described as one possible self-application task. No execution, output, time, or residual size follows. This confirms `STATE.md:13-15` and the 2007 row of its table.

### The exact `IntLC` text that actually appears

The entire displayed “definition” on printed p. 94 (PDF p. 95) is, visually and in OCR (`...obshchaya-struktura.ocr.txt:5038-5045`):

```refal
IntLC {
  ...
  ... (Call ...) ... = ...;
  /* После прогонки этого предложения не будет. */
  ...
}
```

The comment means: “After driving, this sentence will not exist.” Everything else is elided. There are no exact scan-loop patterns, recursive right-hand sides, or base cases to copy out. Reference [52] is Nemytykh's “A Note on Elimination of Simplest Recursions” (2002), named in the bibliography at `...obshchaya-struktura.ocr.txt:7951-7953`; that paper is not among the local `nemytykh` files. The book therefore cannot support a request for the example's complete exact Refal rules by itself.

### Why the book says loops survive

The worked reasoning is as follows (`...obshchaya-struktura.ocr.txt:4992-5060`):

1. `IntLC` scans an interpreted configuration for the leftmost innermost active call. The relevant configuration implicitly has the form of two nested calls `<F ! <G ! >>`, with unknown elevated data on either side.
2. Discovering that structure requires traversing the unknown data throughout its bracket depth and throughout the expression length at each level (`:5006-5021`). The book identifies **two** loops, over `e₁.data` and `e₁.data1`, not just one generic loop.
3. At specialization time those parameters are fixed but unknown and of unknown size. Without further analysis, both loops remain in their factorisation components (`:5029-5032`).
4. The elevated parameters' domains exclude expressions `(Call ...)`, so subtype-aware driving prunes the branches that would discover another function call (`:5033-5036`).
5. If the constant second argument `((Prog))` is not generalised by folding, the remaining component is a partial identity, more specifically a syntactic identity (`:5047-5053`). Monomial/identity recognition then removes each scan and replaces its call by the corresponding parameter (`:5053-5055`).

The conclusion is explicitly conditional: without parameter subtyping and syntactic-monomial recognition, acceptably optimal residual programs are not to be expected (`:4992-4997`). It is **not a report of an executed residual `IntLC` program**. `STATE.md`’s broad mechanical diagnosis is right, but “a worked paper example shows” should not be read as “a printed executable example demonstrates.”

The separate definition of syntactic identity is at `...obshchaya-struktura.ocr.txt:3128-3132`: after formally replacing each call by its argument, every sentence's left side must graphically equal its right side. The corresponding sufficient identity theorem and replacement corollary are at `:3146-3179`.

# Q14: Finite driving contractions for Refal `e`-variables

## 1. Exact predicates

For a source pattern `P`, the 2007 book's **strict pattern** predicate is (`...obshchaya-struktura.ocr.txt:986-995`):

```text
Strict(P)  ⇔
  P contains no repeated occurrence of the same t- or e-variable
  ∧ no bracket level/subexpression of P contains two e-variables.
```

Repeated `s`-variables are allowed; the book's own Example 3 uses `s.x s.x e.y` (`:1250-1259`).

SCP3's 1996 **rigid pattern** predicate is (`paperbin/nemytykh-pinchuk-turchin1996-a-self-applicable-supercompiler.txt:112-127`):

```text
RigidSCP3(P)  ⇔
  no subexpression has the form E₁ e.i₁ E₂ e.i₂ E₃
  ∧ no e-variable occurs twice in P.
```

The first clause is exactly “no two `e`-variables on one bracket level.” SCP3's definition does **not** add a repeated-`t` ban, so the book's `Strict` is slightly stronger. Ordinary matching of a ground expression to a rigid pattern has at most one resolution (`...self-applicable-supercompiler.txt:119-127`).

MSCP-A's object language `L` uses the SCP3-like restriction: no repeated `e`-variable and no multiple `e`-variables at one bracket level (`paperbin/nemytykh2016-model-supercompiler-mscp-a-informal-description-methods-algorithms.txt:191-198`). Its right-hand-side variables must occur in the pattern.

## 2. The SCP4 assertion, stated as a predicate and theorem

The strongest book statement is (`...obshchaya-struktura.ocr.txt:1200-1224`):

> For **any strict pattern** `Pattern` and **any expression** `Parameterized_Expr` in SCP4's parameter language, there is an algorithm for “solving” `Pattern = Parameterized_Expr`.

Its result is one of:

1. an explicit answer in the parameter language;
2. a splitting tree/cluster whose predicates are conjunctions of compositions of strict patterns, with explicit answers at the leaves;
3. “no roots for any parameter values”; or
4. a parameterized function call on whose value solvability depends.

The 2004 English full paper states the corresponding result more narrowly for an **arbitrary elementary pattern** and an **arbitrary parameterized Refal expression**, and explicitly says the splitting tree is **finite** (`paperbin/nemytykh2004-supercompiler-scp4-general-structure-full.ocr.txt:631-655`). It also states that driving edge predicates are compositions of elementary contractions (`:658-660`).

Thus the Q14 theorem can be stated without pretending there is a word-equation solver:

```text
If Strict(P), then DriveMatch(P, A) terminates for every SCP4
parameterized expression A and yields an explicit answer, no-solution,
a finite strict-contraction splitting tree, or a blocking call.
```

For the 2004 version, replace `Strict(P)` by `Elementary(P)`. The book treats the general strict case by decomposition into elementary strict patterns; the internal graph is explicitly built from a finite set of simple patterns (`nemytykh2004-supercompiler-scp4-general-structure-full.ocr.txt:408-426`).

The elementary contraction patterns listed in 2004 are, modulo OCR arrows (`...full.ocr.txt:617-629`):

```text
e.n → (e.n₁) e.n₂       e.n → e.n₁ (e.n₂)
e.n → SYMBOL e.n₁       e.n → e.n₁ SYMBOL
e.n → s.n₁ e.n₂         e.n → e.n₁ s.n₂
e.n → t.n₁ e.n₂         e.n → e.n₁ t.n₂
s.n → s.n₁               s.n → SYMBOL
t.n → s.n₁               t.n → (e.n₁)       t.n → SYMBOL
e.n → []
```

The exact source restriction is therefore on the **pattern**, while the argument can remain an arbitrary parameterized expression, including unknown parameters and calls. A call can force stack reconstruction rather than a finite case answer (`...full.ocr.txt:749-776`).

### Why rigidity gives finiteness

This is the mechanical reading, not a quotation of a full proof: matching proceeds from determined symbols/parentheses inward or from the ends. At one bracket level, a single pattern `e`-variable is the only unknown-length split; two such variables would introduce the arbitrary word split. Repeating a pattern `e`-variable would introduce a nonlinear equality constraint. An unknown argument parameter needs only finitely many syntax-directed refinements—empty versus a head/tail form, or the relevant parenthesised form—before the next pattern constructor is exposed. Function values are the explicit escape case.

The book labels its proof “Obvious” and refers to references [66, 67] (`...obshchaya-struktura.ocr.txt:1221`), rather than presenting a full induction. The audit therefore confirms the precise **claimed theorem and restriction**, not a reconstructed formal proof of every algorithmic detail.

Also, this is local termination of driving/matching. It is not a termination theorem for the whole supercompiler, whose folding/generalisation still needs a whistle. The 2004 paper separately argues driving totality from finite source graphs and bounded stack reconstruction (`...full.ocr.txt:770-776`).

## 3. SCP3 versus SCP4 versus MSCP-A

- **SCP3:** source left sides are rigid by definition of flat Refal; contractions are a variable or variable-list matched to a rigid pattern (`...self-applicable-supercompiler.txt:81-85` and `:233-249`). Flat Refal additionally restricts each right side to a passive expression or one call with a passive argument (`:128-136`). No word-equation constraint language is presented.
- **SCP4:** the 2007 strict predicate adds the repeated-`t` ban. The book's statement covers arbitrary strict patterns; the 2004 English paper's explicit finite-tree statement covers elementary patterns. Parameter subtyping added in Chapter 15 preserves the same elementary-strict edge language (`...obshchaya-struktura.ocr.txt:4839-4861`).
- **MSCP-A:** it does **not** drop the rigid source-pattern condition. It delays matches that cannot be resolved immediately, turns delayed matches into equations, and processes them with word-equation algorithms (`nemytykh2016-model-supercompiler-mscp-a-informal-description-methods-algorithms.txt:527-532`, `:646-661`). Equations also become persistent constraints on parameterized states (`:66-86`). Quadratic equations, Levi's lemma, and length equations are therefore additional machinery for constraints and analysis, not evidence that its source rules allow two pattern `e`-variables at one level.

MSCP-A includes a separate termination argument for generating equations by transitivity, using Higman's lemma and a finite nonincreasing supply of variables (`...methods-algorithms.txt:783-803`). That should not be conflated with SCP4's finite matching cluster.

## 4. Would a flat-Refal supercompiler's own rules remain rigid?

**For its source left-hand sides, yes, by definition.** Any program genuinely written in SCP3 flat Refal has rigid rule patterns. SCP3 itself was not originally written in that object language: the upper `Scp2` was 302 sentences of extended Refal; the lower `Scp1` was obtained through 347 strict-Refal sentences and then 499 automatically flattened sentences (`...self-applicable-supercompiler.txt:430-440`). The lower source used as an object program is consequently rigid by construction.

This does **not** imply that every metacoded pattern manipulated as data is rigid, nor that arbitrary intermediate equations cannot arise. It also does not supply a global termination proof. The safe Q14 claim is: source rules of a flat-Refal implementation satisfy the pattern predicate; SCP4's theorem then permits arbitrary parameterized arguments to those strict patterns. SCP4's own unrestricted Refal-5 source is not shown to be rigid merely because SCP4 accepts Refal-5; the book separately scopes its main strict-pattern discussion to a restricted basic-Refal subset (`...obshchaya-struktura.ocr.txt:986-995`).

# Adversarial audit of `STATE.md`

## A. Corrections and qualifications that should be made

### 1. “Exactly once” is literally too strong (`STATE.md:10-12`)

The 1994 letter reports **three** completely automatic tests (`turchin-nemytykh1994-friends-to-letter-self-application.txt:26-27`). The intended and supportable statement is:

> One published successful automatic self-application series was found: SCP3 at CCNY in spring 1994, with three `Fab` tests.

Krustev 2016 likewise says “a single description of successful experiments,” plural experiments, not one run (`paperbin/krustev2016-supercompiler-assisting-its-own-formal-verification.txt:1004-1012`).

### 2. Online-partial-evaluator uniqueness is not established (`STATE.md:16-18`, `:109-114`)

Calling Glück 2010 “the one online partial evaluator with all three applications” omits the earlier online self-application literature that Glück explicitly names. His related-work section says:

- self-application of an online lambda-calculus partial evaluator was reported, with “overly general” compilers;
- V-Mix is “a notable exception on the self-application of online specializers”;
- a weaker online specializer was specialized by a stronger one.

See `paperbin/meta2010-proceedings-second-turchin-workshop-metacomputation.txt:1725-1731`.

The local texts do establish Glück 2010's three equations and textual fixed point (`...meta2010...txt:1643-1662`). They do **not** establish that no earlier system performed all three. A safe wording is “the obtained online example with all three applications and a textual fixed point,” without uniqueness. Whether earlier online results meet every quality criterion in `STATE.md` remains unchecked.

### 3. The detailed 1989 account is secondary (`STATE.md:32`, `:48-51`)

`ru-1989-glueck-turchin-experiments-self-applicable-supercompiler.md:3` says the report was **not obtained**. The hand-built basic sets and removal of generalisation come from Nemytykh's 2008 retrospective (`paperbin/meta2008-proceedings-first-workshop-metacomputation-russia.txt:6390-6398`). Turchin 1996 directly supports only “some simple cases” and the need for overhaul (`paperbin/turchin1996-metacomputation-metasystem-transitions-plus-supercompilation.txt:243-248`).

The mechanical description is plausible and accurately copied from 2008, but should be labelled a later participant's account, not as though the 1989 report itself had been checked.

### 4. The SCP-2 timing is example-specific (`STATE.md:31`, `:163-164`)

“About 2 minutes per small program” sounds like a general rate. Turchin 1986 reports that **program (1)** took slightly less than two minutes and that two examples ran about 40 times faster after supercompilation (`paperbin/turchin1986-the-concept-of-a-supercompiler.txt:1548-1567`). Use “one small EXSEQ example took slightly less than two minutes,” not a per-program generalisation.

### 5. The 1998 source note misses the final inventory

`sources/ru-1998-nemytykh-superkompilyatsiya-progonki.md:30-33` discusses page 4 and says later pages are not legible in OCR. The final `Content` page is legible and gives 42 functions plus `GRAPH` (`nemytykh1998-scp4-self-driving.ocr.txt:10246-10254`). `STATE.md` should add that count and should not use the largest early `F` number as a proxy for output size.

### 6. The 2007 example is not executable evidence (`STATE.md:35`, `:70-78`)

The broad claim is supported, but the omission matters for Q15: `IntLC` is displayed only with ellipses (`nemytykh2007-superkompilyator-scp4-obshchaya-struktura.ocr.txt:5038-5045`). Two loops are asserted on paper, conditionally removed using subtyping and syntactic-identity recognition. No run or exact residual rules are printed.

### 7. The mechanised-proof census has an explicit evidence gap (`STATE.md:134-153`)

The obtained Krustev 2010, Grechanik et al. 2014, Krustev 2014, and Krustev 2016 claims match the local papers. In particular:

- Kruskal is literally `Admitted` in Krustev 2010 (`paperbin/meta2010-proceedings-second-turchin-workshop-metacomputation.txt:5429-5434`), and generalisation is ignored (`:4697-4703`).
- The Agda work proves relation/function/list-of-graph properties, not semantics preservation; e.g. `naive≡lazy` is at `paperbin/grechanik-klyuchnikov-romanenko2014-staged-multi-result-supercompilation.txt:697-705`.
- Krustev 2014 says the framework had not been field-tested and the SLL verification was incomplete (`paperbin/krustev2014-modular-verification-multi-result-supercompilers.txt:541-547`).
- Krustev 2016 says the proof was postponed and describes fake-axiom shunting (`...krustev2016...txt:899-910`).

But `sources/en-2012-krustev-framework-verified-supercompilers-coq.md:3-19` says that potentially relevant paper was **not obtained** and its theorems unknown. It is absent from `STATE.md`’s table rather than listed as unknown. The same sources also record that the Agda sources were not read, Krustev 2014's Coq sources were not obtained, and a possible Mendel-Gleason Coq/cyclic-proof artefact was not fetched (`sources/en-2014-grechanik-klyuchnikov-romanenko-staged-mrsc.md:3,26-30`; `sources/en-2014-krustev-modular-verification-mrsc.md:8`; `sources/en-2008-lisitsa-nemytykh-verification-by-supercompilation.md:27`).

Thus “No mechanised development contains ...” should be explicitly bounded to **the obtained and examined developments**, not presented as an exhaustive census. No contrary artefact was established here.

### 8. The metacode theorem needs its defining assumptions (`STATE.md:165-166`)

Turchin's proof is real, but it concerns his defined metacode: an injective encoding of general expressions into object expressions, homomorphic over concatenation. The proof uses a non-ground expression and its activation-bracket image to contradict injectivity (`paperbin/turchin1986-the-concept-of-a-supercompiler.txt:403-411`). It is not an assertion about every conceivable identifier convention outside that definition.

### 9. `obend`: `#guard`, `decide`, fuel, and checker depth are conflated (`STATE.md:214-215`)

The checker does accept the tested outputs, but the second and third projection witnesses are `#guard` computations (`obend/lean/tests/metasystem/TrueFutamuraAndBytecodeJitTest.lean:220-236` and `:250-270`), not `decide` proofs of those hypotheses. The first projection has a theorem with a local `by decide` computation (`obend/lean/Obend/Leaf/SelfApplicableMix.lean:193-209`).

Also, `checkSpecializesProg`’s `kd` is the recursion/depth bound of `specShadow` (`obend/lean/Obend/Leaf/SelfApplicableMixCore.lean:1006-1008`, `:1075-1082`), whereas `runMixSpecialize`’s first argument is execution fuel (`:1084-1088`). Calling all numbers from 280 to 4000 “fuel” hides that distinction.

### 10. `svenvs`: the theorem named as “the converse” is the wrong one (`STATE.md:238-240`)

The actual gate converse is `sound_certifier_iff_cgate_safe`, with the necessary good-point/bad-point side condition (`svenvs/certifierScript.sml:161-175`). `sound_certifier_iff_transfers` instead expresses soundness as transfer through faithful meanings (`:88-96`). Both are real, but they are not interchangeable citations.

### 11. “Not proved: anything” is too broad for the current worktree (`STATE.md:270`)

For `Turchin/Positive.lean` and semantic preservation, the statement is correct: `Preserves` is only a `Prop` definition (`Turchin/Positive.lean:492-500`). The current worktree also contains untracked `Turchin/Self.lean`, which claims and contains soundness proofs for executable well-formedness/hygiene checkers (`Turchin/Self.lean:19-23`). A repository-wide “anything” should therefore be narrowed to “no semantic-preservation theorem for `sc`.” This does not alter the main conclusion about `Preserves`.

## B. Claims checked and found consistent

The following groups were checked against the indicated primary/code evidence; no further substantive discrepancy was found beyond the qualifications above.

### Self-application history (`STATE.md:22-84`)

- **1980 design:** self-application is explicit in the project design, and the compiler-compiler formulas are present (`turchin1980-language-refal-theory-of-compilation-metasystem-analysis.txt:235-254`, `:11044-11058`). The “driving by hand” wording is consistent with the preface's statement that algorithmisation was then manual (`:183-189`). No implementation run is reported.
- **SCP-1:** Turchin's later “dozen of technical difficulties” statement is exact (`turchin1996-metacomputation-metasystem-transitions-plus-supercompilation.txt:223-227`).
- **SCP-2 1986:** the reported 40-fold speedups and “too big and too slow” statement are exact (`turchin1986-the-concept-of-a-supercompiler.txt:1552-1567`). The user-supplied basic-configuration analogy to MIX is at `:1581-1589`.
- **SCP3:** rigid/flat language, 302/347/499 sentence counts, extended upper and flat lower versions, one recurrent configuration in the last test, and absence of an interpreter under two levels match the 1994/1996 texts. The letter's exact timings are 1, 3, and 23 seconds. Turchin 1996 explicitly says no termination theorems were proved for flat generalisation (`turchin1996-metacomputation-metasystem-transitions-plus-supercompilation.txt:406-413`). The stack whistle's domain mismatch is stated there too.
- **SCP4:** 19,500 lines of commented source and Refal-5 input/implementation are in `paperbin/nemytykh2004-supercompiler-scp4-general-structure-full.ocr.txt:13-18` and `:131-134`. The 1998/2007 findings are detailed above.
- **MSCP-A and JScp:** no self-application report was found in the obtained local texts. This remains a bounded absence claim, as `STATE.md` phrases it.

### Partial evaluation (`STATE.md:85-114`)

- **JGS diagnosis:** dynamic staticness tests surviving specialisation are explicit (`jones-gomard-sestoft-1993-partial-evaluation-automatic-program-generation.txt:6249-6253`), as is the annotation/offline remedy (`:6332-6337`). `STATE.md` correctly marks extension of this argument to whistles as its own reading (`STATE.md:130-132`).
- **Romanenko:** the pattern-matching motivation is direct (`romanenko1988-compiler-generator-produced-by-self-applicable-specializer.txt:217-222`), as are `Spec(M-Int,Ann-Int)` and `Spec(M-Int,Ann-M-Int)` (`:829-838`) and hand-renamed readable generator functions (`:858-863`).
- **Novosibirsk:** Bulyonkov's memoir explicitly claims all three projections for the purpose-built imperative language and says Copenhagen was a few months earlier. It is a memoir/secondary historical account, which is the appropriate evidence class.
- **Glück–Jørgensen 1994:** the generated transformer's missing termination guarantee is direct (`gluck-jorgensen1994-generating-transformers-for-deforestation-and-supercompilation.txt:677-682`), and nontermination on commutativity is direct (`:721-726`). The paper asks about more powerful self-applicable specialisers rather than claiming one (`:755-759`).
- **Glück 2010:** the second and third projections and textual self-generation are direct (`meta2010-proceedings-second-turchin-workshop-metacomputation.txt:1643-1662`). Hand-inserted `GEN` is at `:1639-1640`. The pending-set diagnosis and recursive replacement match the paper.

### English-language status table (`STATE.md:116-132`)

- JGS's “full generality” statement is verbatim at `jones-gomard-sestoft-1993-partial-evaluation-automatic-program-generation.txt:14155-14160`.
- Sørensen's user-information statement is at `sorensen1994-turchins-supercompiler-revisited.txt:345-350`.
- Jones's preprocessing statement is at `jones1994-the-essence-of-program-transformation-by-partial-evaluation-and-driving.txt:731-739`.
- Glück 2009's “not fully self-applicable” statement, Klyuchnikov–Romanenko's two-level oracle tower, Hamilton's subroutine hierarchy, Krustev's no-fold limitation, and the obtained Mazeppa note all agree with the corresponding source notes and primary text where present.
- Krustev 2016 is not a counterexample to the Futamura claim: it explicitly distinguishes processing its own definitions from Futamura-like self-application (`krustev2016-supercompiler-assisting-its-own-formal-verification.txt:1004-1012`).

The Mazeppa item is weaker evidentially than the journal papers: `sources/en-2024-mazeppa.md` describes a README and example fetched into lane scratch, not a primary paper in `paperbin`; I did not independently refetch it. The same caution applies to its cache-engineering numbers in `STATE.md:157-159`.

### Paper proofs and mechanised systems (`STATE.md:134-153`)

The specific theorem scopes are accurately narrowed:

- Sørensen's Proposition 10.2.2 is conditional on termination (`sorensen1994-turchins-supercompiler-revisited.txt:3866-3869`).
- The 1995 termination theorem explicitly defers proof to an extended version (`sorensen-gluck1995-an-algorithm-of-generalization-in-positive-supercompilation.txt:428-432`).
- Sands's improvement route, HOSC0 strong improvement versus more general HOSC folding, Jonsson–Nordlander's call-by-value termination/total correctness, and Bolingbroke's informal `split`/`msg` gaps match the obtained sources.
- Krustev 2014's fold correctness is genuinely conditional on driving/fold hypotheses, including commutation; `STATE.md` does not overstate it as a concrete verified recursive-language supercompiler.

The limitation is census completeness, not an identified false row.

### Costs (`STATE.md:155-168`)

- Supero's over-90% embedding cost is direct (`mitchell-runciman2007-a-supercompiler-for-core-haskell.txt:761-766`).
- Bolingbroke's geometric mean `+1865.5%`, maximum `+132002.0%`, `tak` allocation `+8226.9%`, 75% matching/MSG, and 18% name management are direct (`bolingbroke2013-call-by-need-supercompilation.txt:8844-8853`, `:9504-9515`). Several-hour failures are direct at `:8783-8787`.
- SCP3 and SCP4 timings match the primary letters/listing. The SCP-2 wording needs the example-specific qualification above.

### `obend` (`STATE.md:173-232`)

Apart from the `#guard`/`decide`/bound wording, the section is unusually accurate:

- `MixExpr` has one static and one dynamic environment per procedure and explicit static/dynamic constructors (`SelfApplicableMixCore.lean:170-197`).
- `spCall` is residualised to a call keyed by `(callee, evaluated key)` (`:1044-1046`).
- `mixProg` has exactly nine listed procedures (`:996-1002`). `mixProcDispatchCallee` statically scans known procedure names (`:960-968`), and `processReqs` carries the visited list (`:970-983`).
- The soundness theorem is exactly the claimed no-static-construct conjunction and bidirectional existential-fuel equivalence (`:1405-1411`).
- The three projection theorems take run and certificate hypotheses (`SelfApplicableMix.lean:45-53`, `:66-80`, `:95-109`). Their content is translation validation, not a universal correctness theorem for `mixProg`.
- The second-projection guard checks a six-procedure compiler on two source programs (`TrueFutamuraAndBytecodeJitTest.lean:220-236`). The third checks a 13-procedure generator on `objInterp` and `affineInterp` (`:250-270`). `ObjSrc` has ten constructors including `whilePos` (`SelfApplicableMix.lean:149-154`).
- `Specialize.lean` is indeed about retaining emitted books under structural code pins, not about the Futamura projections; see its own overview and `book_usable_sound` (`obend/lean/Obend/Leaf/Specialize.lean:16-33`, `:779-787`).

No Lean commands were run locally in `obend`; these are static source checks, consistent with its repository instructions.

### `svenvs` (`STATE.md:234-253`)

The audit used recorded `origin/main` commit `42244a3752f8a495b9b041c49b62b7b1f16ce9d7`, because local `main` is older.

- `sound_certifier`, `cgate`, and `cgate_safe` match `certifierScript.sml:84-96`, `:127-159`. Only the converse citation is wrong, as flagged above.
- `ouro_install_compiler_pass` checks empty hypotheses and the exact pass-preservation conclusion (`candle/ouroboros.ml:479-497`). The installed names are `orw_exp` and then `ofold` (`:498-503`).
- `ofold` covers variables, literals, arithmetic, dead `let`, and literal tests (`reflectsem/fueledBridgeScript.sml:783-790`), with the fueled preservation theorem at `:1114-1122`.
- `bvl_fold` and `bvl_fold_correct` exist in `compilerOpt/compilerOptScript.sml:773-823`.
- On `origin/main`, `compilerOpt/pancakeOptGateScript.sml` has constant-shift folding at lines 9-43 and three bottom-up passes—algebraic identities, constant-condition branches, and `Skip` removal—at lines 609-689. The earlier local `main` does not contain that file, which is why the revision qualifier matters.
- The claim that these are fixed structural/bottom-up rewrites rather than function-unfolding process-tree supercompilers is consistent with the inspected definitions. No pass-to-own-text Futamura experiment was found.

### This repository (`STATE.md:255-273`)

I ran `lean Turchin/Positive.lean` successfully with Lean 4.36.0. It reproduced:

- 9 residual matcher rules;
- `some (true, 66354, 50806)` for all 2,047 `A`/`B` strings through length 10 (the order is naive, residual, matching `STATE.md`’s 66354 versus 50806);
- 1991 naive versus 801 residual unfoldings on `A^200 B`;
- two functions for double append;
- the generalised reverse residual;
- `_g18(x,x)` and the dead parameter in the interpreter example;
- 21 rules for `walker` and 8 for `walkerForced`;
- the repeated character test after an unsuccessful equality branch.

`Preserves` remains an unproved `Prop` (`Positive.lean:492-500`). The “not proved anything” wording should nevertheless be narrowed as noted above.

The `f(x)=f(S(x))` example is not in `Positive.lean`; it occurs in the untracked `Self.lean` at lines 1081-1093 as part of a reference-comparison `#eval`. I did not execute `Self.lean`: its untracked `Turchin.Metacode` dependency was not built, and building inside the protected tree was not permitted. Thus the out-of-fuel row is consistent with the visible code path but was not independently executed in this audit.

## C. Source-note limitations that matter to future claims

The notes themselves generally mark these limitations well; the risk is dropping the qualification when copying into `STATE.md`:

- The 1989 Glück–Turchin report is not obtained.
- Krustev TFP 2012 is not obtained; its theorem content should not be guessed.
- Hamilton–Jones 2012 and the MRSC PSI 2011 version are not obtained; the obtained Hamilton 2007 file is the COCV text, not the PEPM text.
- The HOSC 1.1 termination preprint is cited but not fetched.
- The Agda sources for staged MRSC and Coq sources for Krustev 2014 were not inspected locally.
- MSCP-A's source archive was not downloaded; claims about its implementation rest on the description/readme/examples, not source inspection.
- Mazeppa evidence is a project README/example rather than a paper.
- Numerous notes mark bibliographic page ranges and years as “from memory, unverified.” I audited technical content, not every bibliographic page range. Those metadata should remain flagged until checked against title pages or publisher records.

## Bottom line

The primary evidence strengthens `STATE.md`’s central conclusion: SCP3's success was real but tiny and metacode-heavy; SCP4's 1998 experiment was a large, non-projection driver experiment whose final output contained 42 functions plus `GRAPH`; and the 2007 book poses rather than executes the compiler-by-self-application task. The exact finite-driving restriction for Q14 is strict/rigid patterns against arbitrary parameterized arguments, with MSCP-A adding constraint solving rather than relaxing its source-pattern predicate.

The most important editorial fixes are to replace “exactly once” with “one published series,” remove unsupported online-PE uniqueness, label the 1989 mechanism as secondary, record the 42-function inventory, state explicitly that `IntLC` is schematic, and bound the mechanised-proof census to the artefacts actually obtained and examined.
