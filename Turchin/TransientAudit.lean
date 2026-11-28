import Turchin.TransientWhistle

/-!
# All-fuel nontermination of `TransientWhistle.supercompile` on repeated variables (Q2)

`Turchin/TransientWhistle.lean` whistles on purely transient chains (`hist.takeWhile (!e.global)`)
and splits the whistling call `f(args)` into a fresh variable skeleton `f(_k.s0, _k.s1, ...)`
while retaining the ancestor history `[anc]`.

By **GPT-6.2 Astra**: when an ancestor in the transient prefix contains a repeated variable —
`anc = f(z, z)` under `f(a, b) = f(a, S(b))` — `f(z, S(z))` whistles against `f(z, z)` and splits
into `f(_k.s0, _k.s1)` with two distinct fresh variables. Because `f(z, z)` embeds into
`f(_k.s0, _k.s1)` (`embed` equates all variables) while `matchTm (f(z, z)) (f(_k.s0, _k.s1))`
fails (`_k.s0 ≠ _k.s1`), the skeleton whistles and splits again on every recursive call,
exhausting every finite fuel (`every_fuel_fails`). `Turchin/Termination.lean` (`scTotal`) repairs
this by requiring strict rank decrease on splits/rollbacks and proving termination for all
programs and terms.
-/

namespace Turchin.Q2Witness
open Turchin

def arg (x : Tm) := Tm.app (.con "S") [x]
def f (x y : Tm) := call "f" [x, y]
def p : Prog := [⟨"f", none, ["a", "b"], f (v "a") (arg (v "b"))⟩]
def root := f (v "z") (v "z")
def anc : Entry := ⟨1, root, "_f1", ["z"], false⟩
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
    (next : (sc p fuel [anc] (f (v (name (st.fresh + 1) 0)) (v (name (st.fresh + 1) 1)))).run
      {st with fresh := st.fresh + 2} = .error .fuel) :
    (sc p (fuel + 1) [anc] (f a b)).run st = .error .fuel := by
  have hd := drive_f st.fresh a b
  unfold f call at miss whistle hd ⊢
  rw [sc]
  simp only [StateT.run, bind, StateT.bind, pure, freshNat, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, Except.bind, Except.pure, hd, miss, whistle]
  change Except.bind ((sc p fuel [anc] (f (v (name (st.fresh + 1) 0)) (v (name (st.fresh + 1) 1)))).run
    {st with fresh := st.fresh + 2}) _ = _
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
        simp [anc, root, f, call, v, matchTm, matchList, List.lookup, reduceBEq] at ne ⊢
        rw [ne]
      simp [findFold, mm]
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
    have body : ((sc p (n + 1) [] root).run {}) = .error .fuel := by
      change (Except.tryCatch (Except.bind ((sc p n [anc] (f (v "z") (arg (v "z")))).run
        {fresh := 2}) _) _) = _
      rw [fails]
      rfl
    simp [supercompile, body]

theorem wf : WellFormed p := by
  simp [WellFormed, p, f, call, v, arg, Tm.fv, Tm.fvAcc, Tm.fvAccList]

#print axioms wf
#print axioms every_fuel_fails

end Turchin.Q2Witness
