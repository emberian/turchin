# Wave 2 Report — Peeling `Scp(sc', interp)` and Rule-by-Rule Diff Against `compilerCore` (GPT-6.2 Astra & Gemini 4 Carbon)

Mechanised in [`Turchin/Onion.lean`](../Turchin/Onion.lean) (`399` lines, zero `sorry`, kernel-checked
`scBtCore_wellFormed`), building on [`Turchin/Self.lean`](../Turchin/Self.lean),
[`Turchin/SelfApp.lean`](../Turchin/SelfApp.lean), and [`Turchin/Compiler.lean`](../Turchin/Compiler.lean).

## 1. Layer 3 Observed: What Actually Fires Behind `tmSize` and `fvRev`

Wave 1 observed two outer rollbacks on `Scp(scCore, interp)` under the linear node-visit tracer
`SelfApp.Xray` before `int` unfolded a second `Add`, and stopped at `3,500` tracer nodes (`[]`) on
`scNoScan`. Running a compiled native tracer with the **identical linear node-visit step semantics**
out to `500,000` nodes closed the empirical gap — and showed that Layer 3 was **still not** `hist`
or `fresh`, but **two more whole-term syntax scans over elevated source data**:

| Layer | Configuration | Linear tracer step | Outer whistle site & `msg` diff | Mechanism |
|---|---|---|---|---|
| **Layer 1** | `scCore + encAddX` / `encExpr` | `323` (`encAddX`), `638` (`encExpr`) | `scActiveSz`: `sizeAcc(encAddX(src), B1(BZ))` vs `sizeAccAfterInc(sizeAcc(encAddX(_28.1), B1(B1(BZ))), Nil)` | `drive` computes `t.size` on the whole configuration (including unknown-size `src`) just to bound context depth |
| **Layer 2** | `scNoSizeScan + encExpr` | `513` (`1,159` unpatched) | `scWithFv`: `fvRev(encNat(_158.0), Nil)` vs `fvRevStep(fvRev(encNat(_734.0), Nil), Nil)` | `sc` scans elevated source data for lower-level `QVar`s |
| **Layer 3a** | `scNoScan + encExpr` | `7,412` & `10,426` | `fvRev(encNat(_7008.0), Nil)` (`7,412`) and `matchApp(encNat(_14901.0), HCon(Sym(S)), ...)` (`10,426`) | Wave 1's `fvSkipSourceAst` named `Lit`/`X`/`Add` but missed unwrapped `S`/`Z` numerals, and `findFold`'s `matchTm` still traversed `encNat` |
| **Layer 3b** | `scNoScan + encAddX` | `13,871` & `21,370` | `substTm(encAddX(_824.1), [(x, Z)])` (`13,871`) and `substTm(encAddX(_27530), [(x, S(DrvV(...)))])` (`21,370`) | When `add(x, int(encAddX(b), x))` splits on `x := Z` / `x := S(m)`, `Step.plug` substitutes into the surrounding frame and walks the entire static AST `encAddX(b)` looking for `QVar("x")` |

## 2. Rewriting the Inner Supercompiler (`scBtCore`, `644` rules)

`Turchin/Onion.lean` replaces `scNoScan`'s `Lit`/`X`/`Add` special-casing with five interpreter-
independent mechanisms (the object supercompiler `scBtCore` contains **zero** source constructor
names; the two-sorted constructor signature `exprSignature` lives solely in the 5-rule reflection
bridge `bridge exprSignature`):

1. **Sealed next-stage values (`QStatic(view)`, joining Q7 with Layer 2 & Layer 3)**:
   `sealedClause` gives `QStatic` short-circuit equations in `fvRev` (`↦ acc`, proved in 1 step in
   `fv_sealed`), `substTm` (`↦ QStatic(view)`), `embedVar` (`↦ False`), and `scTm` (`↦ btQuoteData`),
   forcing `view` only when a `g`-rule pattern-matches on a constructor. This eliminates Layers 2,
   3a (`fvRev`), and 3b (`substTm`) at once for *any* constructor signature.
2. **One-frame context-free driving (`driveTm`, eliminating Layer 1)**:
   As `frames_stuck` proves, the number of pending `add` frames on the stack is unbounded by the
   size of `interp`, whereas each contraction step inspects only the next active redex/frame without
   computing `t.size`.
3. **Binary-tree path supply (`btFork` / `btRestore`, `B1` child / `B2` sibling)**:
   Splits the fresh-name seed lexically (`2n + 1` down, `2n + 2` across) instead of threading a
   monotonically growing counter across sibling branches.
4. **Head-keyed static history buckets (`btSlots` / `btGet` / `btPutKey`, "the trick")**:
   Initialises one history cell per rule head in `p` (plus `HIf`), turning ancestor lookup for
   `int` vs `add` into a static scan over `p`'s 5 clauses.
5. **Structural clause-hole splitting on `g(QStatic(view), rest)` (`templateRules`)**:
   With (1)–(4) alone (`btOnline`), the outer whistle hits `0` rollbacks in `7,135` visits at inner
   fuel `16`, because pure online driving of `int(QStatic(src), x)` eagerly unfolds unbounded trees
   of `Add(Add(...))` branches until inner fuel runs out. `templateRules` resolves this for any
   `g`-function called on `QStatic(view)` by abstracting exact structural subcalls `g(fieldᵢ, ps)`
   in each clause body to holes `SplV(BZ, i)`, supercompiling each open clause body *once* via the
   online driver, and instantiating those compiled clause templates recursively over `view`.
   On all first-level benchmarks (`matchAAB`, `appApp`, `revNil`, `interp`, `walker`,
   `walkerForced`, `growLoop`), `scBtCore` agrees with `Positive.supercompile` (`#guard` lines
   382–396).

## 3. Running `Scp(scBtCore ++ bridge, interpGoal)` and Diffing Against `compilerCore`

Running `Positive.supercompile 3500 (scBtCore ++ bridge exprSignature) (interpGoal 16 (v "src"))`
(`generatedCompiler`, identical under `Negative.supercompile`) **terminates** (`2,643` visits, `6`
folds, `0` splits, `0` rollbacks) and emits a **7-rule compiler** whose entry term already carries
the specialized 2-clause runtime `add` prelude (`_g55`):

```text
Entry:
  Some(Pair(
    [ _g55(Z, _0.s1)       = _0.s1
    , _g55(S(_27.0), _0.s1) = S(_g55(_27.0, _0.s1)) ],
    _f4607(src)))

Rules (7):
  _f4607(src)                   = _g4609(src)
  _g4609(Lit(_4608.0))          = _f4675(_4608.0)
  _g4609(X)                     = QVar(Sym(x))
  _g4609(Add(_4608.0, _4608.1)) = QApp(HFn(_g55), (_f4607(_4608.0) : (_f4607(_4608.1) : Nil)))
  _f4675(_4608.0)               = _g4677(_4608.0)
  _g4677(Z)                     = QApp(HCon(Sym(Z)), Nil)
  _g4677(S(_4676.0))            = QApp(HCon(Sym(S)), (_f4675(_4676.0) : Nil))
```

### Rule-by-rule comparison: `generatedCompiler` (`7` rules) vs. `compilerCore` (`51` rules)

| Dimension | `scCore` (`Self.lean`) | `compilerCore` (`Compiler.lean`, hand yardstick) | `generatedCompiler` (`Onion.lean`, `Scp(scBtCore, interp)`) |
|---|---|---|---|
| **Rules in compiler** | `543` | `51` | **`7`** (`2` forwarding `f`-rules + `3` `Expr` clauses + `2` `Nat` quoting clauses) |
| **Unfoldings to compile `x + (x + 1)`** | `14,528` | `173` | **`14`** (`1,037×` fewer than `scCore`, `12.4×` fewer than `compilerCore`) |
| **`int`/`Lit`/`X`/`Add` in target?** | Eliminated | Eliminated (`compileInterp_sourceFree`) | Eliminated (`#guard` verified across all 10 `interpSamples`) |
| **`embed` / `msg` / `p`-lookup left in compiler?** | Full supercompiler | None | **None** — all 644 rules of `scBtCore` and all 5 rules of `interp` vanished |
| **Target emitted on `X`** | `x` (`0` rules) | `x` (`0` rules) | `x` (+ static 2-rule `_g55` prelude; `0` reachable rules after `PostPass`/link) |
| **Target emitted on `Add(Lit(2), X)`** | `S(S(x))` (`0` rules) | `S(S(x))` (`0` rules, `peelS` peels static left numeral) | **`_g55(S(S(Z)), x)`** (`2` rules — does *not* peel `Lit(2)` at compile time) |
| **Target emitted on `Add(X, Lit(1))`** | `_g(x)` (`2` rules, right arg `S(Z)` specialized in `Z`-clause) | `_c0(x)` (`2` rules, `1` parameter) | **`_g55(x, S(Z))`** (`2` rules, generic 2-arg `_g55`) |
| **Target emitted on `x + (x + 1)`** | `_g18(x, x)` (`4` rules, dead param + duplicate arg) | `_c1(x, x)` (`4` rules, dead param gone, `2k` rules for `k` dynamic `Add`s) | **`_g55(x, _g55(x, S(Z)))`** (`2` shared rules total for any AST depth, no dead/duplicate params) |

### What the diff teaches
Every rule of `scBtCore` — rule lookup, driving, `fvRev`, `substTm`, `embed`, `msg`, fresh-seed
forking, and `templateRules` — specialised away completely into 5 constructor-translation clauses
plus 2 trivial forwarding rules. Meanwhile, the target-code diff pinpoints the exact price of
`templateRules`'s compositional hole split: abstracting `int(a, x)` and `int(b, x)` to independent
holes `SplV_0`, `SplV_1` before inspecting `a` gives an $O(|src|)$ 7-rule compiler with a constant
2-rule target prelude, at the cost of not folding cross-node constant prefixes like `Add(Lit(2), X)
↦ S(S(x))` that online `sc` and `compilerCore`'s `peelS` fuse across AST levels.
