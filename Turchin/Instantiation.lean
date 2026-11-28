import Turchin.Congruence

namespace Turchin

/-- Finite partial constructor trees. A free variable serves as an undefined leaf. -/
inductive PartialData : Tm → Prop where
  | hole : PartialData (.var x)
  | con : (∀ a ∈ as, PartialData a) → PartialData (.app (.con c) as)

namespace Sim

theorem pre (hs : Sim true p q n a b) (ht : Sim tight q r n b d) : Sim tight p r n a d := by
  induction n using Nat.strongRecOn generalizing a b d with
  | ind n ih =>
    cases n with
    | zero => simp [Sim]
    | succ n =>
      rw [Sim]
      intro c xs k h hk
      obtain ⟨ys,j,hy,cost,ps⟩ := hs.expose h (by omega)
      have le := cost rfl
      obtain ⟨zs,l,hz,cost',qs⟩ := ht.expose hy (by omega)
      refine ⟨zs,l,hz,fun b => Nat.le_trans (cost' b) le,
        .of_get (ps.length_eq.trans qs.length_eq) ?_⟩
      intro i hi
      exact ih (n-k) (by omega) ((ps.get i hi).mono (by omega))
        ((qs.get i (ps.length_eq ▸ hi)).mono (by omega))

theorem expose_all (h : ∀ n, Sim false p q n a b) (ev : HeadEval p a c xs k) :
    ∃ ys j, HeadEval q b c ys j ∧ Pairs (fun x y => ∀ n, Sim false p q n x y) xs ys := by
  obtain ⟨ys,j,hj,_,ps⟩ := (h (k+1)).expose ev (by omega)
  refine ⟨ys,j,hj,.of_get ps.length_eq ?_⟩
  intro i hi n
  obtain ⟨zs,l,hl,_,hs⟩ := (h (n+(k+1))).expose ev (by omega)
  obtain ⟨_,rfl,_⟩ := hj.deterministic hl
  simpa using hs.get i hi

theorem post (hs : Sim false p q n a b) (ht : ∀ m, Sim false q r m b d) : Sim false p r n a d := by
  induction n using Nat.strongRecOn generalizing a b d with
  | ind n ih =>
    cases n with
    | zero => simp [Sim]
    | succ n =>
      rw [Sim]
      intro c xs k h hk
      obtain ⟨ys,j,hy,_,ps⟩ := hs.expose h (by omega)
      obtain ⟨zs,l,hz,qs⟩ := expose_all ht hy
      refine ⟨zs,l,hz,by simp,.of_get (ps.length_eq.trans qs.length_eq) ?_⟩
      intro i hi
      exact ih (n-k) (by omega) ((ps.get i hi).mono (by omega)) (qs.get i (ps.length_eq ▸ hi))

/-- All the demands a clock can make on one argument fit into a finite partial tree.
    Reading it only improves source costs. Every demand it answers is available on
    the target, at arbitrarily large target observation depth. -/
theorem factor (h : Sim false p q n a b) :
    ∃ d, PartialData d ∧ Sim true p p n a d ∧ ∀ m, Sim false q q m d b := by
  induction n using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    by_cases head : ∃ c xs k, HeadEval p a c xs k ∧ k < n
    · obtain ⟨c,xs,k,hw,lt⟩ := head
      obtain ⟨ys,j,hr,_,ps⟩ := h.expose hw lt
      have smaller : n-(k+1) < n := by omega
      have witness (i : Fin xs.length) :=
        ih _ smaller (ps.get i.val i.isLt)
      classical
      let ds := List.ofFn (fun i : Fin xs.length => (witness i).choose)
      have len : ds.length = xs.length := List.length_ofFn
      have spec (i : Fin xs.length) := (witness i).choose_spec
      refine ⟨.app (.con c) ds,.con ?_,?_,?_⟩
      · intro z hz
        obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hz
        simpa [ds] using (spec ⟨i,len ▸ hi⟩).1
      · cases n with
        | zero => omega
        | succ n =>
          rw [Sim]
          intro tag args k' hx hk
          obtain ⟨rfl,rfl,rfl⟩ := hw.deterministic hx
          refine ⟨ds,0,.con,by simp,.of_get len.symm ?_⟩
          intro i hi
          simpa [ds] using (spec ⟨i,hi⟩).2.1
      · intro m
        cases m with
        | zero => simp [Sim]
        | succ m =>
          rw [Sim]
          intro tag fields k' ht _
          cases ht
          refine ⟨ys,j,hr,by simp,.of_get (len.trans ps.length_eq) ?_⟩
          intro i hi
          simpa [ds] using (spec ⟨i,len ▸ hi⟩).2.2 m
    · refine ⟨.var "",.hole,?_,?_⟩
      · cases n with
        | zero => simp [Sim]
        | succ n =>
          rw [Sim]
          intro c xs k he hk
          exact False.elim (head ⟨c,xs,k,he,by omega⟩)
      · intro m
        cases m with
        | zero => simp [Sim]
        | succ m => rw [Sim]; intro _ _ _ he; cases he

end Sim

/-- Only finite partial data need be considered at a schematic node, even when
    actual arguments at a fold or generalisation are arbitrary suspended programs. -/
def NodeOK (p q : Prog) (n : Nat) (s t : Tm) : Prop :=
  ∀ ρ : Env, (∀ x, PartialData (ρ x)) → Sim false p q n (s.inst ρ) (t.inst ρ)

theorem NodeOK.instantiate (h : NodeOK p q n s t) (args : ∀ x, Sim false p q n (σ x) (τ x)) :
    Sim false p q n (s.inst σ) (t.inst τ) := by
  classical
  let ρ : Env := fun x => (Sim.factor (args x)).choose
  have prop (x) := (Sim.factor (args x)).choose_spec
  apply Sim.post (b := t.inst ρ)
  · exact Sim.pre (s.inst_compatible (Sim.compatible true p n) (fun x => (prop x).2.1))
      (h ρ fun x => (prop x).1)
  · intro m
    exact t.inst_compatible (Sim.compatible false q m) (fun x => (prop x).2.2 m)

end Turchin
