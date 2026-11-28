# Wave 2 Framing Critique and `Route C` Prototype (GPT-6.2 Astra & Gemini 4 Carbon)

Mechanised in [`Turchin/RouteC.lean`](../Turchin/RouteC.lean) (`629` lines, zero `sorry`), paired
with the SCP4 1998 primary-source forensic analysis in
[`reviews/wave2-q15-scp4-self-driving.md`](wave2-q15-scp4-self-driving.md).

## 1. Inherited Fixities vs. Essential Obstacles

Separating what is **intrinsic** to supercompiler self-application from what was **self-inflicted**
by `Positive.lean`'s Sørensen–Glück–Jones (SGJ) object language:

1. **Lack of `let` sharing (self-inflicted)**:
   `Positive.lean` has no `let` binder. Under call-by-name evaluation, every intermediate result
   inspected more than once in `scCore` (`Turchin/Self.lean`) had to be lifted to an auxiliary
   `g`-function dragging 7–9 live variables, inflating `sc` from ~15 rules to **543 rules** and
   multiplying outer driving spine steps by ~2.7×. Adding lexical `let` (`op 0 "let"`) in
   `RouteC.lean` collapses the object-language driver `scCCore` to **15 rules** (`baseRules ++
   driverRules`) while preserving observable sharing (`letE "$" (prim "left" (v "x")) ...`).
2. **Rigid per-constructor pattern matching vs. generic spine primitives (self-inflicted)**:
   In SGJ, a `g`-function can only list fixed constructor tags one clause at a time, forcing
   `scCore` to represent object ASTs with uniform $c = 6$ quoting (`QApp`, `HCon`, `HFn`, `Cons`,
   `Sym`) where elevated data and lower-level syntax are indistinguishable without a recursive scan.
   In `RouteC.lean`, constructors are passive binary spines (`Data`) inspected through a finite
   table of value primitives (`left`, `right`, `tag`, `kind`, `probe`, `up`, `down`), allowing
   object-level transformers to manipulate arbitrary subject syntax uniformly.
3. **Uniform string variables vs. degree-indexed code (self-inflicted)**:
   In `RouteC.lean`, `Term` carries explicit metacode degrees on `var degree name` and
   `op degree tag arg`, while ground constructor trees stay in `Data`:
   - `unquoteC_quoteC`: `unquoteC (quoteC t) = some t`
   - `size_quoteC`: **`size (quoteC t) = size t` (exact factor `1`, additive constant `0`)**
   - `fv0_quoteC` & `fv0_data`: **`fv0 (quoteC t) = []` and `fv0 (data a) = []` by `rfl`/induction**,
     eliminating the `fvRev` scan over elevated source ASTs at the language level.
4. **Unbounded context/history accumulation across unknown source recursion (essential)**:
   Even with $c = 1$ degree-indexed syntax, explicit `let`, and zero-scan `fv0`, specializing an
   online driver with respect to an interpreter whose source AST `src` can nest operations to
   arbitrary depth (`Add(Add(...))` or recursive source calls) still faces unbounded call-stack /
   process-history growth unless either (a) structural subcalls over `QStatic` data are split into
   compositional clause templates (`Onion.lean`), or (b) the outer whistle and `msg` generalise the
   surrounding evaluation context cleanly.

## 2. Critical Scope Note on `RouteC.scC` (`Turchin/RouteC.lean`)

`RouteC.lean` proves the representation and self-hosting compactness point (`size (quoteC t) =
size t`, `fv0 (quoteC t) = []`, 15-rule `scCCore` matching `scC` on all five ported benchmarks, and
terminating second-projection specialization `second = scC 200000 scCCore compilerGoal` verified by
`#guard projectionsWork`).

**Important limitation (stated plainly)**: `RouteC.scC` (`lines 262–293`) is a **bounded positive
call unroller**, *not* a full process-tree supercompiler:
- It propagates positive atom equalities (`refine`) and shares dynamic `let` bindings,
- When a call's leading argument is unknown and the callee is already in `hist` (`dynamicFocus arg
  && (assoc key hist).isSome`) or an argument is non-ready (`!ready arg`, e.g. `prim "right"
  (v "s")`), it folds back to the **original unspecialized source function `f` in `p`**, returning
  `(p, r)` without synthesizing new specialized residual function definitions, without homeomorphic
  embedding (`embed`), and without `msg`.
- Consequently, `RouteC.scC` peels static interpreter dispatch (`projectionsWork`) and preserves
  benchmark semantics (`compareRun`), **but does not synthesize the multi-state KMP automaton on
  `matchAAB` or fuse `appApp` into a new single-pass recursive function**. Extending `RouteC`'s
  15-rule driver with process-tree residual function emission, `embed`, and `msg` is the natural
  next step for `Route C`.
