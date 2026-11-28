# Q2. Termination of positive supercompilation

Both existing drivers have well-formed inputs on which **every fuel fails**. The repaired driver, `Turchin.Termination.scTotal p t`, returns a residual program and term by well-founded recursion. Its clocked counterpart runs the same node computation. Lean proves

```text
∀ p t, ∃ n, ∀ m ≥ n, scTotalFuel m p t = some (scTotal p t)
```

This holds even for malformed programs and terms. The six published examples produce structurally identical residual programs and entry terms in the same rule order as the reference driver. The result proved here concerns termination. Semantic preservation for arbitrary inputs is the separate Q1 question. [Implementation and theorems](../Turchin/Termination.lean)

## Which embedding orders the configurations?

The checked-in `Turchin.embedAll` couples argument lists of **equal length**, position by position. Let `tₙ` be `C(x,…,x)` with exactly `n` arguments. For `i < j`, coupling `tᵢ` to `tⱼ` fails on arity, and diving fails because an application cannot embed in a variable. Thus a single head with unbounded arity admits an infinite antichain. `not_embed_wqo_on_sig` proves this for the executable Boolean. [Reference whistle](../Turchin/Positive.lean) · [WQO proofs](../Turchin/Wqo.lean)

| Theorem | Domain and relation |
| --- | --- |
| `higman` | Subword embedding on arbitrary finite lists over a WQO |
| `embed_wqo_on_ranked_sig` | The reference Boolean on any finite list of allowed (head, arity) pairs |
| `embed_wqo_on_sig` | The reference Boolean over finitely many heads with a common arity bound |
| `embedSubword_wqo_on_sig` | The subword-coupling Boolean from the brief, over finitely many heads with arbitrary arities |

The proof minimises each entry among infinite bad continuations of the chosen prefix. The pool of smaller pieces is itself WQO. Given a bad sequence of pieces, start its suffix at a piece whose parent has the least index among all parents in that sequence. Splice the suffix in at that index. A good pair crossing the splice would dive into a parent and contradict badness of the original sequence. The new first piece is smaller, contradicting minimality. List tails give Higman. Immediate children give Kruskal. Finite root labels and Higman on the child pool give a coupled pair. For the reference Boolean, equal ranked labels force a subword witness to use every position. The argument permits arbitrarily many variables and arbitrarily deep trees. [WQO proofs](../Turchin/Wqo.lean)

## Which heads can enter recursion?

The finite signature is `progSig p ++ tmSig t₀`. It collects (head, arity) pairs from the initial term, every rule body, and every constructor pattern. Constructor patterns matter even if a rule body omits their constructors. A positive case step can substitute its pattern back into the surrounding evaluation context.

`drive_over` covers both driver modes, plugged contexts, guards, and all case alternatives. `fold_over` covers recursive compilation of a matched argument. `split_over` preserves the root arity. `msg_over` covers the generalisation and both substitutions, including the ancestor actuals processed at rollback. `generated_over` and `generated_heads` close these facts under every source of recursive configurations. The closure allows any two generated terms as MSG operands. `generated_good` applies ranked Kruskal directly to any infinite sequence in this closure. Generated residual function names appear in returned calls and emitted rules. None of the recursive argument constructors feeds an emitted call back into driving. The positive and transient drivers use the same operations here. The checked closure is on the `Positive` datatypes. [Signature and reachability proofs](../Turchin/Termination.lean)

## Where the old drivers loop

In `Positive.sc`, every step of `f(x) = f(S(x))` from the closed term `f(Z)` pushes a transient entry. At depth `n`, all ancestors have arguments `Sᵐ(Z)` with `m < n`. Matching fails for each one, and the global whistle is disabled. `Original.positive_every_fuel_fails` proves failure for every fuel. [Reference counterexample](../Turchin/Termination.lean)

The transient-prefix variant keeps the same history across a split and tries folding before whistling. This gives the following outcomes.

| Definition and input | Trace |
| --- | --- |
| `f(x) = f(S(x))`, at `f(x)` | The growing call splits. Its fresh unary skeleton folds by renaming. The residual body is `_f1(S(x))`. |
| `f(x) = f(x)`, at `f(x)` | The first successor folds directly to the root. |
| `h(x,y) = h(S(x),S(y))`, at distinct `x,y` | Both growth arguments are split off. The two fresh skeleton variables rename the two distinct ancestor variables. |
| `f(x) = g(S(x))`, `g(y) = f(y)` | The transient prefix spans both functions. The later `f(S(x))` splits and the skeleton folds. |
| `d(x) = S(d(S(x)))` | Descending through the returned constructor preserves the transient prefix. The residual body is `S(_f1(S(x)))`. |
| `f(a,b) = f(a,S(b))`, at `f(z,z)` | The successor `f(z,S(z))` whistles. The ancestor embeds the fresh skeleton `f(u,v)`. Its repeated `z` cannot match distinct `u,v`. Splitting again changes only their names. |

The last input is hygienic and its program is well formed. Each retry consumes one more unit of fuel before the argument computations can run. The proof below uses the actual standalone `TransientWhistle.sc`. That module redeclares the names in `Turchin.Positive`, so its proof runs in a separate Lean invocation. [Transient driver](../Turchin/TransientWhistle.lean)

## Strict rollback and the total driver

The unchecked claim about `msg a b n` fails when its fresh counter collides with a variable already in the input. For any seed `n`, let `x` be named `_n`, `a = f(x,x)`, and `b = f(x,S(x))`. The embedding succeeds, matching fails, and the generated disagreement variable is also `x`. The output pattern equals `a`. `msg_collision` proves all three facts. Well-formedness of the program alone places no restriction on the names in the initial term.

`not_renaming_of_matchTm_none` proves that, when `g.subst θb = b` and matching `a` to `b` fails, **no substitution** maps `a` to `g`. With the left reconstruction `g.subst θa = a` as well, `strict_generalization` proves a strict lexicographic decrease in (application-node count, repeated variable occurrences). If substitution preserves the node count, every live variable maps to a variable. If it also preserves the number of distinct names, that map is injective on the live variables and can be inverted, contradicting the failed match. The repaired driver checks both reconstruction equations and uses this theorem to justify the actual rollback call.

The recursion has three ordered components.

1. Extending the global history with a term avoided by all earlier global entries makes progress by ranked Kruskal. It can reset the entire transient prefix.
2. Between global nodes, the same argument applies to the purely transient prefix.
3. With both histories fixed, rollback generalisations, split pieces, constructor children, guards, and fold arguments recurse on a smaller term rank. A cut with equal or larger rank residualises that piece directly. Reachable source clauses accompany residual source calls.

On the repeated-variable example, the irreducible fresh skeleton becomes a source call. Substituting back its actuals yields the residual entry `f(z,S(z))` backed by the original rule. Rollback exceptions carry the target and its membership in the history, the strict decrease, and signature evidence for the restart. Membership makes an uncaught rollback at the root impossible. The fuel theorem accounts for sequential requests whose inputs depend on earlier residual terms and state. [Total driver](../Turchin/Termination.lean)

Sørensen and Glück state termination for Algorithm 4.10 in Theorem 4.11. Section 5.1 then describes unconditional unfolding of transient reductions and explicitly allows infinite trees. The two reference drivers and the repaired split policy above have distinct control rules. [Paper and repository source note](../sources/en-1995-sorensen-gluck-algorithm-of-generalization.md)

## Reproducing the checks

From this worktree, the following commands compile both modules and check each Lean block below in its own process. The axiom reports for the main theorems contain only `propext`, `Classical.choice`, and `Quot.sound`.

```sh
set -euo pipefail
export LEAN_PATH=.build
/Users/ember/.elan/bin/lean -o .build/Turchin/Wqo.olean Turchin/Wqo.lean
/Users/ember/.elan/bin/lean -o .build/Turchin/Termination.olean Turchin/Termination.lean
python3 - <<'PY'
import pathlib, re, subprocess
review = pathlib.Path("reviews/wave2-q2-kruskal-termination.md").read_text()
for source in re.findall(r"^```lean\n(.*?)^```$", review, re.M | re.S):
    subprocess.run(["/Users/ember/.elan/bin/lean", "--stdin"], input=source, text=True, check=True)
PY
```

### Transient counterexample and terminating controls

```lean
import Turchin.TransientWhistle
namespace Turchin.Q2Witness
open Turchin
def arg (x : Tm) := Tm.app (.con "S") [x]
def f (x y : Tm) := call "f" [x,y]
def p : Prog := [⟨"f",none,["a","b"],f (v "a") (arg (v "b"))⟩]
def root := f (v "z") (v "z")
def anc : Entry := ⟨1,root,"_f1",["z"],false⟩
def name (n i : Nat) := s!"_{n}.s{i}"
theorem distinct (n : Nat) : name n 0 ≠ name n 1 := by
  simp [name]
  decide
private theorem drive_f (k : Nat) (a b : Tm) :
    drive p k (f a b).size (f a b) = .transient (f a (arg b)) := by
  change drive p k (1 + _) _ = _
  rw [Nat.add_comm]
  rfl
private theorem splitFuel (fuel : Nat) (a b : Tm) (st : St)
    (miss : findFold [anc] (f a b) false = none)
    (whistle : findWhistleT [anc] (f a b) = some anc)
    (next : (sc p fuel [anc] (f (v (name (st.fresh+1) 0)) (v (name (st.fresh+1) 1)))).run
      {st with fresh := st.fresh+2} = .error .fuel) :
    (sc p (fuel+1) [anc] (f a b)).run st = .error .fuel := by
  have hd := drive_f st.fresh a b
  unfold f call at miss whistle hd ⊢
  rw [sc]
  simp only [StateT.run,bind,StateT.bind,pure,freshNat,modifyGet,
    MonadStateOf.modifyGet,StateT.modifyGet,Except.bind,Except.pure,hd,miss,whistle]
  change Except.bind ((sc p fuel [anc] (f (v (name (st.fresh+1) 0)) (v (name (st.fresh+1) 1)))).run
    {st with fresh := st.fresh+2}) _ = _
  rw [next]
  rfl
  simp
private theorem skeleton (n k : Nat) (st : St) :
    (sc p n [anc] (f (v (name k 0)) (v (name k 1)))).run st = .error .fuel := by
  induction n generalizing k st with
  | zero => rfl
  | succ n ih =>
    apply splitFuel
    · have ne : (v (name k 0) == v (name k 1)) = false :=
        show (name k 0 == name k 1) = false from beq_eq_false_iff_ne.mpr (distinct k)
      have mm : matchTm anc.term (f (v (name k 0)) (v (name k 1))) [] = none := by
        simp [anc,root,f,call,v,matchTm,matchList,List.lookup,reduceBEq] at ne ⊢
        rw [ne]
      simp [findFold,mm]
    · rfl
    · exact ih _ _

theorem every_fuel_fails (n : Nat) : supercompile n p root = none := by
  cases n with
  | zero => rfl
  | succ n =>
    have fails : (sc p n [anc] (f (v "z") (arg (v "z")))).run {fresh := 2} = .error .fuel := by
      cases n with
      | zero => rfl
      | succ n => exact splitFuel _ _ _ _ rfl rfl (skeleton _ _ _)
    have body : ((sc p (n+1) [] root).run {}) = .error .fuel := by
      change (Except.tryCatch (Except.bind ((sc p n [anc] (f (v "z") (arg (v "z")))).run
        {fresh := 2}) _) _) = _
      rw [fails]
      rfl
    simp [supercompile,body]

theorem wf : WellFormed p := by
  simp [WellFormed,p,f,call,v,arg,Tm.fv,Tm.fvAcc,Tm.fvAccList]
def idLoop : Prog := [⟨"f",none,["x"],call "f" [v "x"]⟩]
def both : Prog := [⟨"h",none,["x","y"],call "h" [arg (v "x"),arg (v "y")]⟩]
example : ([supercompile 8 fSucc (call "f" [v "x"]),
            supercompile 8 idLoop (call "f" [v "x"]),
            supercompile 8 both (call "h" [v "x",v "y"]),
            supercompile 12 fgLoop (call "f" [v "x"]),
            supercompile 12 dSucc (call "d" [v "x"])].all Option.isSome) = true := by decide +kernel
#print axioms wf
#print axioms every_fuel_fails
end Turchin.Q2Witness
```

### Structural comparison of the six residuals and the repaired loop

```lean
import Turchin.Termination
open Turchin Turchin.Termination
namespace Q2Regression

def sameRule (a b : Rule) : Bool :=
  a.name == b.name && a.pat == b.pat && a.params == b.params && a.body == b.body

def sameOutput (a b : Prog × Tm) : Bool :=
  a.1.isEqv b.1 sameRule && a.2 == b.2

def benchmarks : List (Prog × Tm) :=
  [(naive,matchAAB),(lists,appApp),(lists,revNil),(interp,call "int" [src,v "x"]),
   (walker,walkL0),(walkerForced,walkL0)]

#guard benchmarks.all fun (p,t) =>
  let r := scTotal p t
  (supercompile 200 p t).any (sameOutput r) && (scTotalFuel 200 p t).any (sameOutput r)

def bad : Prog := [⟨"f",none,["a","b"],call "f" [v "a",.app (.con "S") [v "b"]]⟩]
def repeated := call "f" [v "z",v "z"]
#guard sameOutput (scTotal bad repeated) (bad,call "f" [v "z",.app (.con "S") [v "z"]])
#guard (scTotalFuel 8 bad repeated).any (sameOutput (scTotal bad repeated))

end Q2Regression
```
