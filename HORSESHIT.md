# What still smells like horseshit

Candid notes on where the literature's framing, `Positive.lean`'s shortcuts, and our own
constructions cut corners or pay stupid taxes. Every claim below points to a file and a
measurement in this repository.

## 1. `Positive.lean`'s headline `Preserves` statement is literally false

`Turchin/Positive.lean` states `Preserves` as a clean biconditional (`Evaluates p (t.subst σ) v
↔ Evaluates p' (t'.subst σ) v`) for every `WellFormed p` and `Hygienic p t`. It fails in four
lines (`Turchin/Audit.lean` / `Q1`):

- For `p = [f() = A]` and `t = if x = f() then T else E`, `supercompile 2 p t` returns
  `([], if x = f() then E else E)`.
- Two bugs fire on the same four-node term:
  1. `drive` on `if x = b` checks `isAtom b` syntactically before `b` has been driven; because
     `f()` is a call rather than an atom constructor, `drive` replaces the `then` branch with `e`
     (`E`), changing the meaning from `T` to `E` at `x := A` even if `f`'s definition is kept.
  2. `sc` emits `if x = b then r1 else r2` without residualising `b` and returns stuck calls
     unchanged while dropping `p`'s rules from `p'`, so `f()` is undefined in `[]` and the
     residual term gets stuck (`none`).

Even when both bugs are repaired, `sc`'s rollback handler (`r.subst θ'`) substitutes residual
expressions directly into call-by-name positions because the object language has no `let`. That
preserves extensional `Evaluates` (`Check.lean`), **not** evaluation cost: if a generalised
parameter `_v` is used twice, the residual program re-evaluates its subterm twice. Calling a
program "supercompiled" when a generalisation can quietly square its runtime is graded on a very
generous curve.

## 2. Tree-depth `fuel` is an exponential trap masquerading as a step bound

Both `evalC` and `sc` in `Positive.lean` pass `n` unchanged into every child branch (`as.mapM
(sc p n hist)`, both branches of `ifEq`, all `caseVar` alternatives, and — on rollback — `g`
plus every binding in `θ`). Tree depth `fuel = 600` is not "600 steps": on a 3-way split with
rollbacks it permits up to $3^{600}$ recursive visits. Any honest budget for `sc` or `eval`
threads work linearly through state (`SelfApp.Xray`) or memoises over a shared heap (`Need.lean`).

## 3. Writing `sc` in an ANF-less core (`Self.lean`) pays a 2.7× plumbing tax

`QUESTIONS.md` estimated 150–250 rules for `sc` in the core; `scCore` in `Turchin/Self.lean`
is **543 rules**. None of that bloat is algorithmic:

- Because `Positive.lean` has no `let` and matches constructors only at argument 1 of a
  g-function, every intermediate call that could duplicate work under call-by-name — and every
  monadic check for `ROk | RRollback | RFuel` — must be lifted into its own auxiliary g-function
  dragging 7–9 live variables in its parameter list.
- When `scCore` is fed to an outer transformer (`SelfApp.lean`, `Shapes.lean`), every one of
  those 300+ continuation helper functions becomes another control point, another flat fallback
  shape in `Shapes(scCore, ...)`, and another layer of spine steps before anything real happens.

A core language with explicit `let` (or hash-consed DAG handles, like `Obend.Lower.ExprCAM`)
would cut `scCore` roughly in half and eliminate call-by-name thunk duplication structurally
instead of relying on discipline in how rules are written.

## 4. "The history list is *the* obstacle to `Scp(sc, int)`" was half-true lore

`README.md` and `DESIGNS.md` blame `hist` (the ancestor list) for why `Scp(sc, int)` loses
specialisation. Running `Scp(scCore, interp)` under `SelfApp.Xray` showed that `sc` **never even
reaches** a second `Add` before blowing the outer whistle on two much dumber loops:

1. **Step 323 (`tmSize` / `sizeAcc`)**: `Positive.lean` line 391 calls `drive p k t.size t`,
   traversing the entire quoted configuration — *including static elevated source ASTs of
   unknown size* (`encAddX(src)`, `encNat(n)`) — just to compute an upper bound on evaluation-
   context depth (which for `interp` is at most 2!). That traversal is a recursive loop with a
   growing binary accumulator over unknown-size static data, so `embed` fires at step 323 and
   generalises the size accumulator before a single `Add` is unfolded.
2. **Step 1159 (`fvRev` / `containsName`)**: `Positive.lean` line 414 calls `t.fv`, scanning the
   entire static source AST to check whether any lower-level `QVar` hides inside `Lit(n)` or
   `Add(a, b)` — even though elevated level-1 source data contains zero level-0 variables by
   construction. That reproduces Nemytykh's 2007 Chapter 15 "partial identity / syntactic scan"
   obstruction in miniature.
3. **Only after patching out both scans (`scNoScan` in `SelfApp.lean`)** does `scCore` reach
   **Layer 3**: `hist` (`Cons(Entry(...))`) and `st.fresh` (`B1`/`B2`) growing across nested
   `Add`s.

And even on the bounded-spine run that *succeeds* (`Scp(scCore, fab(Cons(a, xs)))` → 0 residual
rules), the emitted residual term tests `if a = A` **three times in a row** because positive
supercompilation forgets `a ≠ A` in every `else` branch (`Q4`).

## 5. Route D (`Shapes.lean`) cannot turn `Scp(sc, int)` into a literal-peeling compiler

`Turchin/Shapes.lean` makes Route D concrete and total: `Shapes p t` terminates by an axiom-free
counting bound, turns `AAB` into a 6-rule single-pass matcher (600 steps vs. 801 on `A^200 B`),
and turns unmodified `walker` into the 8-rule automaton. Here is where the pitch breaks:

- At compiler-generation time (`Scp(Scp, interp)`), `src` in `int(src, x)` is a **variable**,
  not a concrete depth-8 `Add` tree.
- Any finite table `Shapes(interp, int(src, x))` computed once from `interp` has ~10 shapes
  (`int(•, x)`, `add(•, •)`). Specialising against that fixed table gives the 5-rule residual
  interpreter — it **cannot** peel `Add(Lit(2), X) ↦ S(S(x))` with 0 rules or emit `2d`
  specialised clauses for depth-`d` `Add(X, ...)` unless the generated compiler itself walks
  `src` dynamically and allocates fresh residual functions per source node (`Compiler.lean`).
- On `syntaxWalker`, `noFiniteKeys` in `Shapes.lean` proves unconditionally that no `Fin k`
  static key can answer membership queries against an unbounded-depth symbolic history.

## 6. Degree-indexed metacode (`c = 1`) is proved externally, not inside `scCore`

`Turchin/Metacode.lean` proves round-trip correctness for both uniform AST metacode (`matchAAB`
sizes `[9, 51, 305, 1829]`, asymptotic factor $c = 6$ per level) and Turchin–Nemytykh degree-
indexed metacode (`[9, 15, 17, 17]`, asymptotic factor $c = 1$). `scCore` still uses the $c = 6$
encoding. Why? Because in `Positive.lean`, a finite g-function can only match a closed list of
constructor tags named in its rules; it has no primitive to decompose an arbitrary user
constructor `c(as)` generically without quoting heads into `QApp(HCon(Sym(tag)), args)`. Getting
$c = 1$ *inside* self-application requires either generic spine decomposition in the core
language or Turchin's metasystem jump.

## 7. Using `Scp(Scp, interp)` as the north star misidentifies what supercompilation is good for

`Turchin/Compiler.lean` writes out the ideal compiler for `interp` both in Lean (`compileInterp`)
and in the core language (`compilerCore`, **51 rules**, zero `embed`, zero `msg`, zero history).
On `x + (x + 1)` it runs in **173** unfoldings against `scCore`'s **14,528** (~84× fewer steps)
and emits no dead parameter. Even when loops (`Down`, `Spin`) are added to the source language (`interpLoop`), `embed` and `msg` do
not come back.

If all you want is a compiler for a cleanly staged interpreter, **offline partial evaluation
([`obend`](https://github.com/emberian/obend)'s 9-procedure `mixProg`) or a direct syntax-directed
lowering pass ([`minidregg`](https://github.com/emberian/minidregg)'s `PredCompile`) wins every
time**. Supercompilation's real teeth are where staging is *not* syntax-directed: fusing
multi-pass pipelines (`app(app(xs, ys), zs)`), synthesising state automata from naive specs
(`AAB`), and propagating positive + negative path constraints across composed guards (`Pred`
laws and turn cohorts) — paired with a relational translation-validation checker (`Check.lean`)
so the heuristic search never enters the trusted computing base.
