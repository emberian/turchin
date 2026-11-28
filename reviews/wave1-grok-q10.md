# Wave 1 Q10 Analysis: Hand-Written Target Compiler for `interp` (Grok)

# Q10. What `sc(sc, int)` should contain

The ideal compiler for the three-clause interpreter does not contain `embed` or `msg`. Both are decided once from `int`. A residual of `sc(sc, int)` that still contains them has lost specialisation.

`interp` has no source-level loop. Its only recursion is `add` on a unary numeral, and that recursion is a global case split. Supercompilation of a ground source fires the whistle once per dynamic `Add`, always with the same outcome, and the number of residual rules grows without a bound as the source grows (measured: `2` rules per nested `Add`, `16` rules at depth `8`). The outcome is fixed by the two `add` clauses: case on the left value, do not let the right value grow under `S`. A structural walk of the source emits that scheme and stops because the source is a finite tree.

A source language that can loop does not put the whistle back. `Down` is closed by an instance fold, with zero whistle hits. `Spin`, the transient loop `ev(Spin, x) = ev(Spin, S(x))`, never consults the whistle (`sc` only whistles on global nodes) and runs out of fuel. A syntax-directed compiler emits one residual rule for `Spin` and terminates at compile time. The whistle is the wrong tool for that loop, and it is not in the ideal compiler.

Checked with Lean 4.36.0 on `grok_q10_test.lean` (a copy of the core from `Turchin/Positive.lean`, plus the compiler and the traces). The repository under `<local-path>` was not modified. `elan run leanprover/lean4:v4.36.0 lean grok_q10_test.lean` exits 0.

## What was read

`README.md`, `START.md`, `STATE.md`, `DESIGNS.md`, `QUESTIONS.md`, and all of `Turchin/Positive.lean`.

`interp` is `Positive.lean` 622–629:

```
int(Lit(n), x) = n
int(X, x)     = x
int(Add(a, b), x) = add(int(a, x), int(b, x))
add(Z, y)     = y
add(S(m), y)  = S(add(m, y))
```

`sc` (`Positive.lean` 380–448) folds a transient node only by renaming. It folds a global node (`caseVar` or `ifEq`) to a global ancestor by instantiation, or to any ancestor by renaming (`findFold`, 369–373). The whistle runs only at a global node, against global ancestors (400). On a hit, `msg` either returns a bare variable, and `sc` splits the term into its head and its arguments (402–408), or it rolls the ancestor back to the generalisation (409).

## 1. Ground sources: what `sc` visits

The start term is `int(src, x)` with `src` a known tree of `Lit`, `X`, and `Add`. Driving unfolds every call whose scrutinee is a constructor. The first global node is an `add` whose first argument has become a variable.

### `Add(X, X)` — 2 rules, 1 whistle, 1 fold

Successful configurations, in the order `sc` keeps them:

```
int(Add(X, X), x)                         transient
add(int(X, x), int(X, x))                 transient
add(x, int(X, x))                         global
add(_9, int(X, _10))                      global, the generalisation
int(X, _10)                               transient, reduces to _10
```

The `S` branch of `add(x, int(X, x))` is `add(m, int(X, S(m)))`. That is not an instance of the ancestor: matching binds `x ↦ m` and then fails, because the second argument is `S(m)` rather than `m`. Renaming-fold does not apply. Homeomorphic embedding does: the second argument dives through `S`.

```
ancestor  add(x,  int(X, x))
child     add(m,  int(X, S(m)))
msg       add(_9, int(X, _10))
```

Rollback, then both parameters are instantiated back to `x`. The `S` branch of the generalised node is a renaming, so it folds. Residual, as printed:

```
_g12(Z, _10)       = _10
_g12(S(_11.0), _10) = S(_g12(_11.0, _10))
term               = _g12(x, x)
```

Unary addition, called as `x + x`. No `int`, no `Add`, no `Lit`.

Without `msg` this run does not terminate. The next `S` branch is `add(m, int(X, S(S(m))))`, which matches no ancestor, and the chain of numerals is infinite. The node is global, so the whistle is consulted. This is a different failure from Q2. Q2's `f(x) = f(S(x))` is transient, and line 400 never looks at it.

### `Add(X, Add(X, X))` and `Add(X, Add(X, Add(X, X)))`

Same whistle, once per `Add`. Each hit is `add(v, int(e, v))` embedded in `add(m, int(e, S(m)))` for one static subexpression `e`, and `msg` splits the two occurrences of the scrutinee. The `Z` branch is `int(e, _)`, one source smaller.

Depth 2, 4 rules, 2 whistles:

```
_g31(Z, _29)        = _29
_g31(S(_30.0), _29) = S(_g31(_30.0, _29))
_g18(Z, _16)        = _g31(_16, _16)
_g18(S(_17.0), _16) = S(_g18(_17.0, _16))
term                = _g18(x, x)
```

Depth 3, 6 rules, 3 whistles: a third copy of the same pair, `_g24(Z, _22) = _g43(_22, _22)`.

Right-nested `Add(X, …)` of depth `d`, fuel 2000, depths 0 through 8, all finished:

| depth | `sc` rules | hand rules | `sc` term |
|---:|---:|---:|---|
| 0 | 0 | 0 | `x` |
| 1 | 2 | 2 | `_g12(x, x)` |
| 2 | 4 | 4 | `_g18(x, x)` |
| 3 | 6 | 6 | `_g24(x, x)` |
| 4 | 8 | 8 | `_g30(x, x)` |
| 5 | 10 | 10 | `_g36(x, x)` |
| 6 | 12 | 12 | `_g42(x, x)` |
| 7 | 14 | 14 | `_g48(x, x)` |
| 8 | 16 | 16 | `_g54(x, x)` |

Two rules per `Add`. The `S`-chain at each `Add` is bounded: one `msg`, then a renaming fold, independent of the depth of the numeral. The set of configurations is not bounded as `src` grows. There is no finite set of `add` shapes, computed from `interp` alone, that covers every depth.

The whistle's outcome does not depend on which ground `e` sits in the context. It depends on `add` substituting its scrutinee into the second argument before that argument is driven (`drive`, 233–240).

### Where the whistle invents a dead parameter

`Add(X, Lit(1))`, which is `x + 1`. `sc` cases on `x` while the second argument is still the call `int(Lit(S(Z)), x)`, so the `S` branch embeds the ancestor and `msg` allocates a parameter for a subterm that reduces to the constant `S(Z)`:

```
_g12(Z, _10)        = S(Z)
_g12(S(_11.0), _10) = S(_g12(_11.0, _10))
term                = _g12(x, x)
```

`_10` is unused. This is the dead parameter STATE.md records for `x + (x + 1)`, and the same run reproduces that example:

```
_g31(Z, _29)        = S(Z)
_g31(S(_30.0), _29) = S(_g31(_30.0, _29))
_g18(Z, _16)        = _g31(_16, _16)
_g18(S(_17.0), _16) = S(_g18(_17.0, _16))
term                = _g18(x, x)
```

Two whistles, four rules, one of them dead. The hand compiler below has no dead parameter.

### A static left spine never whistles

`Add(Lit(2), X)` drives `add(S(S(Z)), x)` by three transient constructor steps and finishes as `S(S(x))`. Zero rules, zero whistles, six transient configurations. `Add(Lit(2), Lit(3))` is `S(S(S(S(S(Z)))))`, zero rules.

`(1 + x) + x` peels the outer literal and leaves one addition: term `S(_g22(x, x))`, 2 rules.

### Left nesting reassociates

`Add(Add(X, X), X)` does whistle, and the hit is bigger than a single `add`. The ancestor is the whole nest

```
add(add(x, int(X, x)), int(X, x))
```

embedded in the same term with `x` replaced by `S(m)` in every argument. `msg` splits `x` from `S(x)` through both levels at once. The residual is the right-nested form, 4 rules:

```
_g31(Z, _29)        = _29
_g31(S(_30.0), _29) = S(_g31(_30.0, _29))
_g20(Z, _18)        = _g31(_18, _18)
_g20(S(_19.0), _18) = S(_g20(_19.0, _18))
term                = _g20(x, x)
```

which computes `x + (x + x)`. The source was `(x + x) + x`. Same function. The hand compiler keeps the source's association, `c1(c0(x, x), x)`, and the values agree for `x = 0 .. 7`.

`(x + 2) + (x + x)` is the one sample where the rule counts differ. `sc` reassociates and parks the literal in a `Z` branch, 4 rules:

```
_g51(Z, _49)        = _49
_g51(S(_50.0), _49) = S(_g51(_50.0, _49))
_g30(Z, _28)        = S(S(_g51(_28, _28)))
_g30(S(_29.0), _28) = S(_g30(_29.0, _28))
term                = _g30(x, x)
```

The hand compiler emits 6 rules and the term `c2(c0(x), x)`. Same values.

### `src` unknown is a different run, and it is finite

`supercompile` at fuel 12 on `int(src, x)` with `src` a variable, not a ground tree. One whistle, and `msg` is a bare variable, so the path taken is the split at line 402, not a rollback:

```
ancestor  int(src, x)
child     add(int(a, x), int(b, x))
msg       _3
```

Residual, 5 rules, 3 folds:

```
_g1(Lit(_0.0), x)         = _0.0
_g1(X, x)                 = x
_g1(Add(_0.0, _0.1), x)   = _g5(_g1(_0.0, x), _g1(_0.1, x))
_g5(Z, _3.s1)             = _3.s1
_g5(S(_4.0), _3.s1)       = S(_g5(_4.0, _3.s1))
term                      = _g1(src, x)
```

The two recursive calls fold to `_g1` by instantiation. `add` on two distinct variables folds by renaming: the `S` branch does not grow the second argument, because that argument is a different variable and the scrutinee substitution misses it. No further whistle.

This is a cleaned-up interpreter. It still cases on `Lit` / `X` / `Add` at run time. It is not a compiler: `compiler(src)` has to be a program in which that particular `src` has disappeared, matching `supercompile interp (int(src, x))` for ground `src`. Fed `Add(Lit(2), X)`, these 5 rules still execute `add` at run time; the ground run returns `S(S(x))` with no rule. The 5-rule program is what one projection can do when the source is dynamic. The second projection has to do the walk at compile time.

It is still the evidence that matters for the whistle. Aimed at this `int` with an unknown source, `sc` itself deletes `embed` and `msg`. The one whistle it uses is the trivial split, and the residual is five ordinary clauses.

## 2. `interp` and `interpLoop`, at compile time

| run | whistle | compile-time termination of `sc` | ideal compiler |
|---|---|---|---|
| `int` on ground `Add(X, …)` | one rollback per dynamic `Add`, always the same `msg` | yes, after that `msg` | the scheme below, no `embed`, no `msg` |
| `int` on a variable `src` | one split, `msg` a variable | yes, the tree is finite | a compile-time walk, not these 5 run-time rules |
| `Down` | none, the recursive call is an instance | yes | the constant `Z` |
| `Inc` / `Seq` of `Done` | none, transient and shrinking | yes | the numeral `S(S(x))` |
| `Spin` | never consulted | no, fuel runs out | one residual rule `spin(x) = spin(S(x))` |

`interpLoop`, in the test file, is:

```
ev(Done, x)    = x
ev(Inc(k), x)  = ev(k, S(x))
ev(Seq(a, b), x) = ev(b, ev(a, x))
ev(Spin, x)    = ev(Spin, S(x))
ev(Down, x)    = down(x)
down(Z)        = Z
down(S(m))     = down(m)
```

`Down` on a variable, fuel 60: 2 residual rules, 0 whistles.

```
_g3(Z)       = Z
_g3(S(_2.0)) = _g3(_2.0)
term         = _g3(x)
```

`down(m)` is an instance of `down(x)`, and line 372 folds it because the node is global. The hand compiler reads the same two clauses and emits `Z` directly. Values agree for `x = 0 .. 5` (`ok=true`).

`Inc(Inc(Done))` and `Seq(Inc(Done), Inc(Done))` are transient and shrink. Residual term `S(S(x))`, 0 rules, 0 whistles. The hand compiler produces the same term.

`Spin`, fuel 30: `FUEL OUT`. Each step is transient, `ev(Spin, S(S(…)))` is not a renaming of the previous configuration, and line 400 does not whistle on a transient node. This is Q2 placed inside an interpreter. The syntax-directed compiler still terminates:

```
spin(x) = spin(S(x))
term    = spin(x)
```

One rule, no history, no embedding. Runtime behaviour is the same divergence. Compile time is one clause.

So the parenthetical in Q10 ("because source programs can loop, the compiler must decide when to stop unfolding them") describes a real decision, and the decision is visible in the source syntax. `While`, `Spin`, and `Down` are fold points you can write down by reading `interpLoop`. The general whistle does not see `Spin` at all. Keeping `embed` and `msg` in the compiler would not be what made `Spin` compile, and it is not what the ground-`Add` runs need either: those runs need one fact about `add`, which the two clauses already state.

What would force a residual analysis that looks at configurations, rather than at syntax, is a demand that `compiler(src)` reproduce program-dependent folds that are not a scheme of the interpreter. The `AAB` matcher is that demand. This interpreter is not. Every fold the first projection finds for `Lit` / `X` / `Add` is the add scheme or a static unroll.

## 3. The hand compiler

`compileProg : Tm → Prog × Tm` in `grok_q10_test.lean`. Control state is `CSt`, a fresh-name counter and a list of `Rule`. No `Entry`, no history, no `Exn`, no `embed`, no `msg`.

Scheme, which is the whole compiler:

```
compile(Lit(n))     = n                          if n is the numeral it already is
compile(X)          = x
compile(Add(a, b))  = addCompiled(compile(a), compile(b))

addCompiled: peel a static S-spine off the left term
  S(t)  + b  →  S(addCompiled(t, b))
  Z     + b  →  b
  other + b  →  a fresh g-function
                  g(Z, ys)    = b
                  g(S(m), ys) = S(g(m, ys))
                  call g(left, ys)
                where ys = fv(b), in order of first occurrence
```

Rule count of the compiler itself: three clauses for `compile`, and `emitDyn` writes two clauses per dynamic left operand. The data structures are the core's `Tm`, `Rule`, and `Prog`, plus the two-field state. Compilation terminates by structural recursion on `src`. The residual `g` terminates at run time by recursion on `S`, which is the ordinary `add` recursion, emitted rather than rediscovered.

`emitDyn` is the `msg` step, written out. It passes `fv(b)` through and does not substitute the scrutinee into `b`. That is the split `sc` rediscovers every time it rolls `add(v, C[v])` back to `add(_a, C[_b])`. Doing it in the emitter is why `Add(X, Lit(1))` comes out as arity 1:

```
c0(Z)    = S(Z)
c0(S(m0)) = S(c0(m0))
term     = c0(x)
```

against `sc`'s `_g12(x, x)` with the dead `_10`. And `x + (x + 1)`:

```
c0(Z)     = S(Z)
c0(S(m0)) = S(c0(m0))
c1(Z, x)  = c0(x)
c1(S(m1), x) = S(c1(m1, x))
term      = c1(x, x)
```

`c0` computes `x + 1` in one parameter. `sc`'s `_g31(Z, _29) = S(Z)` carries `_29` and ignores it. The outer call is still `c1(x, x)`, because the right subexpression mentions `x` and the case variable of the left `X` is that same `x`, passed twice. That part matches `sc`.

`Add(X, X)` matches up to names:

```
c0(Z, x)    = x
c0(S(m0), x) = S(c0(m0, x))
term        = c0(x, x)
```

### What was checked

For each sample, `x = 0 .. 7`: the interpreter, `supercompile` at fuel 800, and `compileProg` return the same value. All returned `ok=true`.

`X`, `Lit(3)`, `Add(X, X)`, `Add(X, Add(X, X))`, `Add(X, Add(X, Add(X, X)))`, `Add(X, Lit(1))`, `Add(Lit(2), X)`, `Add(Lit(2), Lit(3))`, `x + (x + 1)`, `(1 + x) + x`, left-nested depth 3, `Add(Add(X, X), Lit(4))`, `(x + 2) + (x + x)`.

Right-nested depths 0..8 and left-nested depths 0..5 finish under fuel 2000. Rule counts are in the table above. The hand compiler's rule count equals `sc`'s on every sample except `(x + 2) + (x + x)`, where `sc` reassociates (4 rules against 6) and the values still agree.

For `interpLoop`, the same check on `x = 0 .. 5` gives `ok=true` for `Done`, `Inc(Inc(Done))`, `Seq(Inc(Done), Inc(Done))`, `Down`, `Inc(Down)`, and `Seq(Inc(Inc(Done)), Down)`. `Spin` is the fuel-out above; the hand rule is not compared to a residual `sc` did not produce.

The programs are equivalent, not syntactically identical. Names differ, `sc` keeps dead parameters, and on some left-nested terms `sc` reassociates. The question allows an equivalent `Prog × Tm`. Nothing in the hand output is named `embed` or `msg`, and the compiler does not call them.

## 4. What "loss of specialisation" means here

For this `int`, loss means the residual compiler still contains `embed`, `msg`, or a history list. The hand-written ideal has none of them. A run of `sc(sc, int)` that returns `sc` with `int` inlined, whistle and all, has lost the specialisation that is already visible in two places: the uniform `msg` on `add`, and the 5-rule split `sc` produces when `src` is a variable.

For `interpLoop`, loss means the same thing. The ideal compiler folds `Down` and `Spin` because the clauses say they are loops. A residual whistle is not a faithful copy of a necessary analysis. It is an analysis that, on `Spin`, does not even run.

## 5. The four routes

The obstacle paragraph (`DESIGNS.md` 23–30) describes one outcome of the whistle: the history grows, embedding fires, the ancestor is generalised to a variable, and every later decision is copied into the residual. `Positive.lean` 402–408 has another outcome. If `msg` is a bare variable, `sc` does not roll back. It splits the call into a head and arguments and supercompiles them separately. That is the outcome that builds the 5-rule program for `int(src, x)` with `src` unknown. All four routes are aimed at the rollback failure. None of them mentions the split, which is the successful case for this interpreter.

### Route A

Lines 78–81 leave homeomorphic embedding and `msg` as residual code on dynamic data, on purpose, and say the route does not try to specialise them. For this `int` that decision is the loss Q10 defines. The run with `src` a variable already specialises them away: one split, then renaming folds, and the residual is five clauses with no whistle. Declaring the configuration dynamic from the start forbids that split. An annotation that keeps `mix` terminating by refusing to look at dynamic structure cannot perform the case on `src` that folds both recursive calls back to `_g1`.

Lines 74–76 say `mix(sc, int)` unfolds everything in `sc` that depends only on `int`'s text: rule lookup, clause selection, the unfolded body. The fresh names `drive` allocates (`Positive.lean` 238, `_{k}.i` from a counter) are not a piece of `int`. If the counter is static, the set of static values reaching `spCall` is infinite and `mix` does not terminate, which is the side condition at 100–101, here with a concrete witness the route does not name. If the counter is dynamic, then `msg`'s test `x == y` (`Positive.lean` 320) is a comparison of dynamic names, so the "same variable" half of generalisation stays dynamic even for this interpreter, where the only real generalisation is "the two occurrences of the scrutinee become two parameters".

Lines 84–88 make the checker the certificate. The checker replays specialisation and compares text. It will accept a residual that still contains `embed`, which is a correct specialisation of `sc` under the dynamic-history annotation and a failure by the criterion above. Lines 109–111 say the route does not test Turchin's claim that driving can do the specialiser's job. They do not say the acceptance test is blind to the loss Q10 is about, nor that the annotation blocks a run `Positive.lean` already finishes.

The burdens that are already listed — pair-projection size, a wrong annotation looping to fuel, the trick for a dynamic callee name, syntactic equality blocking a dead-parameter pass — stand. The dead-parameter pass matters here in particular: `Add(X, Lit(1))` really does come out of `sc` with an unused parameter, and line 106–108 already says a post-pass falls outside the certificate.

### Route B

Lines 144–145 state the theorem as: for every environment and every clock, the residual and the original evaluate to the same result. CakeML's `evaluate` returns a timeout when the clock hits zero, and it decrements on application (the fact line 148 uses). A fold is an extra residual application. Generalisation in this supercompiler substitutes the residual of a subterm into the general one (`Positive.lean` 445, `r.subst θ'`), and under the A-normal form of lines 132–133 that substitution becomes `let`s the source term did not have. For a small clock the residual times out on an input the source returns. The induction at 147–150, "every cycle passes an unfold, induct on the clock", can show that the residual does not invent an answer. It does not show the biconditional at every clock. The statement has to be weakened to a clock-ignoring observation, or to a function from the source clock to a sufficient residual clock. Q13 asks whether the cycle condition is enough. The design states it as the method. The failure list at 159–176 does not include an over-strong statement.

Lines 139–141 say a wrong whistle produces a worse program or a graph the checker rejects, so the whistle needs no proof. The checker in 145–148 has three local cases: unfold, case, fold-by-renaming. It has no case for generalisation. Rollback (`Positive.lean` 353–354 and 441–446) replaces an ancestor by `g` with `g.subst θ` equal to the old term, and it throws away the tree underneath. A bad `θ` leaves a graph whose unfold, case, and fold nodes are locally the ones the checker knows how to accept, and whose residual computes something else. Line 126 also excludes exceptions from the fragment, and rollback is an exception in the Lean supercompiler. Encoded as a value, it still needs a node kind. The design says the emitted graph is the certificate (134–137) and does not say whether abandoned pre-rollback branches are in it. A certificate of the search will not match the residual node for node. A certificate of only the final tree has no local check that the cut was a real `msg`.

The failure list already has the obstacle left untouched, the cost of strictness, graph size, the missing mechanised fold, the fragment predicate against the translator's output, and the weight of the CakeML build. Those stand. The translator remark at 175–176 is about the emitted code falling outside the fragment. The dual is in the input: a HOL `sc` with an exception for rollback is outside the fragment of line 126 before translation starts.

### Route C

Lines 203–205 say the residual program is read off the Refal graph, contractions becoming patterns. Line 194 says a sentence list commits to the leftmost `e.`-variable's shortest match. A finite partition into contractions can still be a wrong program once it is written as ordered sentences. Two patterns that driving treated as disjoint can overlap under shortest-match, and the earlier sentence then fires on a value the graph assigned to a later contraction. The failure list discusses the case with no finite contraction set (238–240) and the dependence of the fixed-point test on a stable heuristic (250–252). It does not discuss the encoding of a finite, exact partition into Refal's match order.

Lines 220–223 say one metacode level costs a constant factor, and that elevated variables let a level-1 constant and a level-2 variable sit in the same expression. The driving step that has to be proved exact (226–231) is a word equation on `e.`-variables. A level-2 variable is an `e.`-variable from the outside and a constant from the inside. If the matcher does not know the level, it binds the level-2 hole to a concrete sequence and the outer supercompiler loses the variable it was supposed to keep. The carve-out in 238–240 therefore gets strictly larger at each metasystem level, not only with the number of `e.`-variables in one sentence. The constant-factor claim can be true of the encoding size and still false of the set of configurations driving will actually contract.

The failure list already has the flat-stack whistle ignoring arguments, the size of a faithful flat encoding, non-unique string generalisation, and agreement with existing Refal on leftmost-shortest. Those stand.

### Route D

Lines 293–297 say that in `sc(sc, int)` the inner table's keys are static, because `Shapes(int)` is finite and known, and that the expected compiler is a table of pre-driven interpreter configurations indexed by shape. For this `int` the finite object is real, and it was measured: `sc` on `int(src, x)` with `src` a variable produces the 5-rule program, with keys essentially `int(•, x)` and `add(•, •)`. Ordinary `findFold` closes that tree. No shape bound is required.

The same measurement shows what a finite shape table costs. `sc` on ground `Add(Lit(2), X)` returns `S(S(x))` and no rule. The 5-rule table returns a call to residual `add` and interprets the literal spine at run time. Depth 8 of `Add(X, …)` is 16 specialised rules, one pair per `Add`. A bound `k` that stops short of arbitrary source depth cannot contain those keys; line 276 builds shapes by nesting at most `k` subterms of the rules and of the initial term, and at compiler-generation time the initial term contains `src` as a variable, not as a tree of depth 8. The cut at 279–280 would fire on a deep ground source and replace the specialised chain with a variable. The compiler one is satisfied with peels `Add(Lit(2), X)` and emits the per-`Add` chain for a deep source, by walking the source when the source is known. A table indexed only by shapes of `int` does the walk only if the residual program is itself the walker. That walker is the 5-rule interpreter, and it does not peel.

Lines 289–291 say every table entry is an equation "residual function = configuration" justified by one driving step, with the original as unique solution on terminating inputs. The cut at 279 is not a driving step. It replaces a term by a strictly more general one. The equation at a cut node is false as an equality of terms; it is `g.subst θ = t` for a `θ` the proof sketch does not mention. Folding, line 284, is any table hit, and lines 284–285 drop ancestors and rollback together. A hit on a key that was entered by a cut, with no driving step on the cycle, is a residual loop the source need not have taken. Finiteness of the table (287–288) still gives termination of the supercompiler. It does not give the unique-solution claim. `Down` shows a sound instance fold; the proof sketch does not separate that fold from a zero-progress cycle.

Lines 309–313 call the static-key argument unchecked, and they are right that the matcher's prefix is static data the bound has to count. For this `int` the situation is sharper than "unchecked". The finite key set exists, folding already finds it, and the shape cut is what would throw away the first projection's literal peeling. The failure list's other entries — `|Shapes|` exponential, call-by-name duplication, the outer supercompiler being history-free too — stand.

## 6. Files

- `grok-q10.md`, this note.
- `grok_q10_test.lean`, the file Lean checked. It is the core of `Turchin/Positive.lean` through the printer, with a trace field on `sc` (the control flow is the same; a whistle note rides the rollback exception because the handler restores state), then `compileProg`, the samples, and `interpLoop`.
- `grok_q10_app.lean`, the appendix that was concatenated onto the core to build the test file.

Re-run from this directory:

```
elan run leanprover/lean4:v4.36.0 lean grok_q10_test.lean
```
