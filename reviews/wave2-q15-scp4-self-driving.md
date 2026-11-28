# What SCP4 printed when it drove its driver

On 6–7 September 1998 an intermediate SCP4 specialized its own Refal-5 driving subprogram with its arguments fully parameterized. The residual still makes decisions about a stack, substitutions, and branches. Some residual recursion copies a component of its input on the way out. Other recursion actually computes a lookup or a change of control state. The listing lets us distinguish these cases. It also lets us correct the proposed identification of the final 42 functions. [Nemytykh, annotated printout, PDF pp. 1–4, 6–7, 82–84](paperbin/nemytykh1998-scp4-self-driving.pdf)

## Entry and exit

The English cover note on PDF p. 3 describes the fixed code as the metalevel extension of the Refal-5 interpreter implementing driving. Its inputs were all unknown. In modern notation the experiment is `SCP4[Drive(e.x)]`, where `e.x` ranges over an entire input expression. There is no fixed object interpreter or fixed source program below Drive. The time stamps are 09:38:40 on September 6 and 06:31:30 on September 7, Moscow time, an elapsed 20 h 52 min 50 s. The retrospective cover note dates from 2013. Page 4 starts logging generation events. Its first format, `<F305 e.850 e.681>`, belongs to a descendant of `VALUEVAR`. [PDF pp. 1–4, 84](paperbin/nemytykh1998-scp4-self-driving.pdf)

The exact machine-level evidence for the entry is at the **end**. On p. 83, right half, the top of the whole subgraph starts by projecting `e.1 -> (e.21)(e.22)(FORK e.23)`. It inspects a `NODE` with `RS` and a `STACK` containing `CALL` inside the second field. It extracts an assignment into an `AS` field, uses `PLACE` in the corresponding function slot, supplies `DECOMPOSITION` as the mode, and calls `F96227`. On p. 82 the origin of that six-parameter residual is explicitly `DRV`. Its body inspects the fork, passes `PASSIVE` into `F112491`, and later calls the branch-exit machinery. The six residual parameters are the result of projecting the single unknown input. Treating the residual format itself as the original invocation loses this distinction. [PDF pp. 82–83](paperbin/nemytykh1998-scp4-self-driving.pdf)

## Two inventories with different evidence

PDF p. 84 lists 42 numbered functions and `GRAPH` by name only. A generation record elsewhere says which source function generated a particular number. The numbers have to match. For example, p. 4 gives `F407 ← SUBS`, but `F407` is absent from p. 84. Page 6 even prints sentences for a `VALUEVAR` version which is absent from the final inventory. Assigning all final names by transferring those earlier labels would manufacture a lineage. [PDF pp. 4, 6, 84](paperbin/nemytykh1998-scp4-self-driving.pdf)

| Subsystem or identifiable use | Identifiers from the final inventory | Evidence |
|---|---|---|
| Driver, branch driving and branch exit | F96227, F112491, F138049 | Explicitly built from `DRV` (82 right), `DRVBR` (7 right), and `EXITBRS` (81 right). |
| Expression operations | F112637, F129794 | Explicitly built from `TIMES` and `SUBTR` (6 right). The `TIMES` name alone gives no timing measurement. The `SUBTR` body starts on 7 left. |
| Branch processing | F129851, F115129 | F129851 was built from `THROW1` (7 left). F115129 is a separate final callee here. Its result is tested for a `BRANCHES FROM` format or a symbol. |
| Called while driving constraints or a stack | F114063, F116490, F125137, F128958 | F114063 receives a `CT`/assignment/stack configuration (7 right, 23 left). F116490 receives a sequence tail used in a subsequent constraint (32 right). F125137 receives three arguments after a symbol is peeled (62 right). F128958 is called with a `RISERSEC` mode (9 right). These are call-site identifications. |
| Graph | GRAPH | Named separately on 84. The top-of-subgraph projection and call are on 83 right. |
| Appearing in the inventory without a recoverable subsystem label in this scan | F114293, F114285, F114266, F114428, F114566, F114658, F115387, F115492, F116644, F116699, F116688, F116750, F117010, F117087, F118758, F118911, F118899, F119160, F119133, F119383, F119712, F119955, F119919, F119678, F120273, F118961, F114087, F125183, F125934, F126126, F121906 | These 31 names complete the p. 84 inventory. Neither numerical proximity nor the order of the contents establishes the source subsystem. |

For comparison, the **generation log** on p. 4 shows binding lookup (`F305`, `F415` from `VALUEVAR`), substitution (`F407/SUBS`, `F388/SUBSAS`, `F2905/SUBSST`), redefinition and comparison (`F550`, `F688/REDEFIN`, `F1264/EQUAL`), rule handling (`F793/RULE_AR`, `F2828/RULEAR`, printed with different spellings), and decomposition (`F25138`, `F25250/DECMPEXP`, `F25223/DECMPAS`). Subsequent pages also record variable listing, clearing, and definition handling. This establishes which subsystems ran. It leaves the 31 individual final origins unresolved. The scan has upright single pages at its ends and sideways two-up pages in between. Page numbers here refer to the PDF, with left and right taken after rotating those two-up sheets clockwise. [PDF pp. 4–7, 84](paperbin/nemytykh1998-scp4-self-driving.pdf)

## Three bodies, three different computations

The printout uses a Refal graph notation with projections, assignments, call-result bindings and ordered alternatives. The equations below rename variables and contract administrative assignments. Parentheses inside a sequence enclose a single term. Juxtaposition is concatenation. These equations describe the exhibited paths.

**F112782, from VALUEVAR, p. 6 right.** The first projection takes an entry `(e.95136 : (e.95137))` off the second argument. The hit branch takes two symbols from the key `e.95123`, matches those same symbols in a `VAR` record in `e.95137`, and returns `e.95136`. Another branch recurses on the remaining entries. When the table is empty the result is the singleton parenthesized term `(VAR e.95123)`. On a miss this is a lookup which reconstructs a variable marker. On a hit it returns the bound expression. It never reconstructs the binding table it traversed. This is concrete evidence of a generated lookup loop and of why a proof about its input domain would matter. The header says `F112782` and p. 84 does not list it. [PDF p. 6 right, 84](paperbin/nemytykh1998-scp4-self-driving.pdf)

**F129794, from SUBTR, pp. 6–7.** Write its arguments as `u, v`. There are just two printed alternatives. For `u = prefix s` ending in a symbol, it returns `FROM (v)`. For `u = prefix (w)`, it computes `r = F129794(prefix,v)` and returns `r (w)`. Thus for any trailing sequence of bracketed terms `B` and any symbol `s`,

```text
F129794(prefix s B, v) = FROM (v) B
```

Induction on the number of brackets in the *outer suffix* proves this directly from the sentences. The suffix is rebuilt intact, without opening its bracketed elements. The prefix and last symbol are discarded. An input of bracketed terms alone reaches an empty prefix for which the listing shows no alternative. This is the closest of the three to the partial-identity diagnosis. It isolates an actual identity component and its domain. It also shows why simply replacing the whole call by its first argument would change the program. [PDF pp. 6 right, 7 left](paperbin/nemytykh1998-scp4-self-driving.pdf)

**F129851, from THROW1, p. 7 left.** Its first recursive alternative matches the second argument as `+ (a b rest) tail` and the third as `b more`, using the same symbol in both places. It appends that symbol to the first argument, puts `a` in front of `tail`, and continues on `more`. Another alternative encounters bracketed fields, calls `F115129`, inspects the result and takes different actions on `TRUE` and `FALSE`. The final default returns a parenthesized first argument. This loop aligns inputs and changes branch and accumulator state. Copying some fields on a recursive edge is insufficient evidence for identifying the entire function as a partial identity. Both F129851 and F115129 occur on p. 84. [PDF pp. 7 left, 84](paperbin/nemytykh1998-scp4-self-driving.pdf)

## What the executable X-ray adds

I reran `Xray.inspectFirstHits` on the warm Lean build. With `scCore ++ encAddXRules`, outer visit 323 rolls back in the `scActiveSz` continuation. Its pending argument contains the recursive size calculation. With full `encExprRules`, the size and FV rollbacks occur at visits 638 and 1159. Replacing the size scan by the experimental bound 16 moves the first full-expression rollback to visit 513, in `scWithFv`. The run with both scan patches on `encAddX` records no hit in 3,500 visits. A visit counts a process-tree node. These numbers cannot be compared to the integers preceding generation records on p. 4. [X-ray and actual entry builders](../Turchin/SelfApp.lean) · [Object definitions of sizeAcc and fvRev](../Turchin/Self.lean)

| Inspection | What flows back | What information would eliminate work? |
|---|---|---|
| F112782 | A binding on a hit, a variable record on a miss | Knowledge of the binding environment or of exclusion of a matching key |
| F129794 | A new prefix and exactly the trailing bracketed terms | A known suffix boundary and access to that suffix as one value |
| F129851 | Updated branch data depending on two inputs and a helper result | Information about the alignment and helper result |
| sizeAcc | A numeral incremented on every node | A different way of finding the evaluation context that never requests the unknown tree's size |
| fvRev | The incoming accumulator on a variable-free island, with names added elsewhere | Evidence that the island excludes active variable markers |

`sizeAcc` genuinely counts. Even on passive data its answer depends on the size. `fvRev` on passive data has an identity law **on the accumulator**. The stronger textual parallel for the latter is §15.3 of the 2007 book. There `IntLC` seeks the leftmost innermost call, traverses unknown-length and unknown-depth passive data, and returns that data unchanged. Elevation excludes encoded calls from the parameter's domain. With that restriction and the stated assumption on the fixed program argument, recognition of a syntactic identity removes the residual traversal. In 1998 the arguments of Drive were fully parameterized. Reading the later domain restriction back into those earlier arguments would invalidate the comparison. The two artifacts agree on the cost of inspecting unknown structure. Only the Lean trace identifies the exact first rollback in a run on a fixed interpreter. [Nemytykh 2007, §15.3, PDF pp. 94–95](paperbin/nemytykh2007-superkompilyator-scp4-obshchaya-struktura.pdf) · [1998 cover note, PDF p. 3](paperbin/nemytykh1998-scp4-self-driving.pdf)
