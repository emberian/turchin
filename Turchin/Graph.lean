import Turchin.AtomTest

namespace Turchin.Graph

abbrev Graph := List GoalPair
abbrev Evidence (P : Prop) := Option (PLift P)

def allEvidence {α : Type} {P : α → Prop} (xs : List α) (f : (x : α) → Evidence (P x)) : Evidence (∀ x ∈ xs, P x) :=
  match xs with
  | [] => some ⟨by simp⟩
  | x::xs => show Option _ from do
    let hx ← f x
    let hs ← allEvidence xs f
    return ⟨by simpa using And.intro hx.down hs.down⟩

def clock (paid : Bool) (n : Nat) := if paid then n else n+1

/-- A back edge is available at `n`. Before a source contraction the current
    obligation is at `n+1`. Each direction uses its own source clock. -/
def Claim (p q : Prog) (g : Graph) (paid : Bool) (s t : Tm) : Prop :=
  ∀ n, (∀ z ∈ g, NodeOK p q n z.1 z.2) → NodeOK p q (clock paid n) s t

theorem data_refl (hd : PartialData d) (p q n) : Sim false p q n d d := by
  induction hd generalizing n with
  | hole =>
    cases n with
    | zero => simp [Sim]
    | succ => rw [Sim]; intro _ _ _ he; cases he
  | con _ ih =>
    apply Sim.con
    apply Pairs.of_get rfl
    intro i hi
    exact ih _ (List.getElem_mem hi) n

theorem var_same (x) : Claim p q g paid (.var x) (.var x) :=
  fun n _ _ hv => data_refl (hv x) p q (clock paid n)

private theorem clock_le (paid n) : clock paid n ≤ n+1 := by cases paid <;> simp [clock]

theorem left (u : Reduct p s) (h : Claim p q g true u.val t) : Claim p q g paid s t :=
  fun n hyp ρ hv => Sim.mono (clock_le paid n) ((u.property ρ).left (h n hyp ρ hv))

theorem right (u : Reduct q t) (h : Claim p q g paid s u.val) : Claim p q g paid s t :=
  fun n hyp ρ hv => (u.property ρ).right (h n hyp ρ hv)

theorem if_returns (h : Returns p s → Sim false p q n s t) : Sim false p q n s t := by
  cases n with
  | zero => simp [Sim]
  | succ n =>
    rw [Sim]
    intro c xs k he hk
    exact (Sim.expose (h ⟨c,xs,k,he⟩) he (by omega)) |> fun ⟨ys,j,hj,hc,ps⟩ =>
      ⟨ys,j,hj,hc,ps.imp (Sim.mono (by omega))⟩

theorem cover (cv : Cover p s t) (h : ∀ z ∈ cv.goals, Claim p q g paid z.1 z.2) :
    Claim p q g paid s t := by
  intro n hyp ρ hv
  apply if_returns
  intro hs
  obtain ⟨z,hz,η,hη,eq1,eq2⟩ := cv.covers ρ hv hs
  rw [← eq1,← eq2]
  exact h z hz n hyp η hη

theorem test (a : TestSite p s) (b : TestSite q t) (hx : a.x = b.x) (hb : a.operand = b.operand)
    (yes : mayBeAtom a.operand → Claim p q g true a.yes b.yes) (no : Claim p q g true a.no b.no) : Claim p q g paid s t := by
  intro n hyp ρ hv
  apply if_returns
  intro hs
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp (a.defined ρ hv hs)
  have l := a.contract ρ k hk
  have r := b.contract ρ k (hx ▸ hb ▸ hk)
  apply Sim.mono (clock_le paid n)
  apply l.left
  apply r.right
  cases k
  · exact no n hyp ρ hv
  · exact yes (mayBeAtom_of_test _ _ hk) n hyp ρ hv

theorem constructors (len : as.length = bs.length)
    (hs : Pairs (Claim p q g paid) as bs) : Claim p q g paid (.app (.con c) as) (.app (.con c) bs) := by
  intro n hyp ρ hv
  apply Sim.con
  rw [Tm.instArgs_map,Tm.instArgs_map]
  apply Pairs.of_get (by simpa using len)
  intro i hi
  simp at hi
  simpa using (hs.get i hi) n hyp ρ hv

theorem tests (ha : Claim p q g paid a a') (hb : Claim p q g paid b b')
    (ht : Claim p q g paid t t') (he : Claim p q g paid e e') :
    Claim p q g paid (.app .ifEq [a,b,t,e]) (.app .ifEq [a',b',t',e']) := by
  intro n hyp ρ hv
  exact Sim.test (ha n hyp ρ hv) (hb n hyp ρ hv) (ht n hyp ρ hv) (he n hyp ρ hv)

structure InstanceOf (s t : Tm) (z : GoalPair) where
  lhs : Subst
  rhs : Subst
  eqL : z.1.subst lhs = s
  eqR : z.2.subst rhs = t

def instanceOf (s t : Tm) (z : GoalPair) : Option (InstanceOf s t z) := do
  let a ← matchTm z.1 s []
  let b ← matchTm z.2 t []
  if hl : z.1.subst a == s then
    if hr : z.2.subst b == t then return ⟨a,b,eq_of_beq hl,eq_of_beq hr⟩ else none
  else none

def InstanceOf.keys (m : InstanceOf s t z) := m.lhs.map Prod.fst ++ m.rhs.map Prod.fst

private theorem off_keys (x) (a : Subst) (hn : x ∉ a.map Prod.fst) : a.read x = .var x := by
  simp only [Subst.read]
  have he : a.lookup x = none := List.lookup_eq_none_iff.mpr fun y hy => by
    have ne : x ≠ y.1 := fun eq => hn (List.mem_map.mpr ⟨_,hy,eq.symm⟩)
    simpa using ne
  simp [he]

theorem instantiate (m : InstanceOf s t z) (callee : Claim p q g paid z.1 z.2)
    (args : ∀ x ∈ m.keys, Claim p q g paid (m.lhs.read x) (m.rhs.read x)) :
    Claim p q g paid s t := by
  intro n hyp ρ hv
  have h := (callee n hyp).instantiate (σ := fun x => (m.lhs.read x).inst ρ)
    (τ := fun x => (m.rhs.read x).inst ρ) (by
      intro x
      by_cases hx : x ∈ m.keys
      · exact args x hx n hyp ρ hv
      · simp only [InstanceOf.keys,List.mem_append,not_or] at hx
        rw [off_keys _ _ hx.1,off_keys _ _ hx.2]
        exact data_refl (hv x) p q _)
  simpa only [← Tm.inst_comp,Tm.inst_read,m.eqL,m.eqR] using h

theorem back (hz : z ∈ g) : Claim p q g true z.1 z.2 := fun _ h => h z hz

/-- Simultaneous induction discharges all circular hypotheses. -/
theorem close (check : ∀ z ∈ g, Claim p q g false z.1 z.2) (z : GoalPair) (hz : z ∈ g) :
    ∀ n, NodeOK p q n z.1 z.2 := by
  intro n
  induction n generalizing z with
  | zero => intro ρ _; simp [Sim]
  | succ n ih => exact check z hz n ih

end Turchin.Graph
