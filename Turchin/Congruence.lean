import Turchin.Simulation

namespace Turchin

abbrev Env := String → Tm

def Subst.read (σ : Subst) (x : String) := (σ.lookup x).getD (.var x)

mutual
  def Tm.inst (ρ : Env) : Tm → Tm
    | .var x => ρ x
    | .app h xs => .app h (Tm.instArgs ρ xs)
  def Tm.instArgs (ρ : Env) : List Tm → List Tm
    | [] => []
    | x :: xs => x.inst ρ :: Tm.instArgs ρ xs
end

mutual
  theorem Tm.inst_read (s : Tm) (σ : Subst) : s.inst σ.read = s.subst σ := by
    cases s <;> simp [inst, subst, instArgs_read, Subst.read]
  theorem Tm.instArgs_read (xs : List Tm) (σ : Subst) : instArgs σ.read xs = substList σ xs := by
    cases xs <;> simp [instArgs, substList, inst_read, instArgs_read]
end

mutual
  theorem Tm.inst_comp (s : Tm) (ρ τ : Env) : (s.inst ρ).inst τ = s.inst (fun x => (ρ x).inst τ) := by
    cases s <;> simp [inst,instArgs_comp]
  theorem Tm.instArgs_comp (xs : List Tm) (ρ τ : Env) :
      instArgs τ (instArgs ρ xs) = instArgs (fun x => (ρ x).inst τ) xs := by
    cases xs <;> simp [instArgs,inst_comp,instArgs_comp]
end

def Compatible (R : Tm → Tm → Prop) := ∀ h as bs, Pairs R as bs → R (.app h as) (.app h bs)

mutual
  theorem Tm.inst_compatible (s : Tm) (hom : Compatible R) (h : ∀ x, R (ρ x) (τ x)) :
      R (s.inst ρ) (s.inst τ) := by
    cases s with
    | var => apply h
    | app => apply hom; apply instArgs_compatible _ hom h
  theorem Tm.instArgs_compatible (xs : List Tm) (hom : Compatible R) (h : ∀ x, R (ρ x) (τ x)) :
      Pairs R (instArgs ρ xs) (instArgs τ xs) := by
    cases xs with
    | nil => constructor
    | cons => exact .cons (inst_compatible _ hom h) (instArgs_compatible _ hom h)
end

private theorem read_zip (h : Pairs R as bs)
    (tail : ∀ x, R (Subst.read σ x) (Subst.read τ x)) (xs : List String) (x) :
    R (Subst.read (xs.zip as ++ σ) x) (Subst.read (xs.zip bs ++ τ) x) := by
  induction h generalizing xs with
  | nil => simpa using tail x
  | cons hv _ ih =>
    cases xs with
    | nil => exact tail x
    | cons y ys =>
      by_cases eq : x = y
      · subst y; simpa [Subst.read,List.lookup] using hv
      · simpa [Subst.read,List.lookup,beq_eq_false_iff_ne.mpr eq] using ih ys

namespace Sim

theorem expose (h : Sim b p q n s t) (ev : HeadEval p s c xs k) (hk : k < n) :
    ∃ ys j, HeadEval q t c ys j ∧ (b = true → j ≤ k) ∧ Pairs (Sim b p q (n-(k+1))) xs ys := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Sim] at h
    simpa using h _ _ _ ev (by omega)

private theorem unfold_f {u : Tm} (hom : Compatible (Sim b p p n)) (ps : Pairs (Sim b p p n) as bs)
    (he : fBody p f as = some u) :
    ∃ w, fBody p f bs = some w ∧ Sim b p p n u w := by
  unfold fBody at he ⊢
  cases hr : p.first f <;> simp [hr] at he
  obtain ⟨⟨hp,len⟩,rfl⟩ := he
  rename_i r
  refine ⟨r.body.subst (r.params.zip bs),by simp [hp,len,ps.length_eq],?_⟩
  rw [← Tm.inst_read, ← Tm.inst_read]
  apply Tm.inst_compatible _ hom
  simpa using read_zip ps (σ := []) (τ := []) (fun x => Sim.refl b p n (.var x)) _

private theorem unfold_g {u : Tm} (hom : Compatible (Sim b p p n)) (fields : Pairs (Sim b p p n) as bs)
    (args : Pairs (Sim b p p n) rs ss) (he : gBody p f c as rs = some u) :
    ∃ w, gBody p f c bs ss = some w ∧ Sim b p p n u w := by
  unfold gBody at he ⊢
  cases hr : p.clause f c <;> simp [hr] at he
  rename_i r
  rcases r with ⟨name,_ | ⟨d,ys⟩,ps,body⟩ <;> try contradiction
  simp at he
  obtain ⟨⟨len,arity⟩,rfl⟩ := he
  refine ⟨body.subst (ys.zip bs ++ ps.zip ss),by simp [len,arity,fields.length_eq,args.length_eq],?_⟩
  rw [← Tm.inst_read, ← Tm.inst_read]
  apply Tm.inst_compatible _ hom
  apply read_zip fields
  simpa using read_zip args (σ := []) (τ := []) (fun x => Sim.refl b p n (.var x)) ps

theorem con (xs : Pairs (Sim b p q n) as bs) : Sim b p q n (.app (.con c) as) (.app (.con c) bs) := by
  cases n with
  | zero => simp [Sim]
  | succ n =>
    rw [Sim]
    intro d ds k he hk
    cases he
    exact ⟨bs,0,.con,fun _ => by omega,xs.imp (Sim.mono (by omega))⟩

theorem test (ha : Sim tight p q n a a') (hb : Sim tight p q n b b')
    (ht : Sim tight p q n t t') (he : Sim tight p q n e e') :
    Sim tight p q n (.app .ifEq [a,b,t,e]) (.app .ifEq [a',b',t',e']) := by
  cases n with
  | zero => simp [Sim]
  | succ n =>
    rw [Sim]
    intro c cs k hw bound
    cases hw with
    | eqOther h1 h2 =>
      obtain ⟨ys,j,hy,cost,hs⟩ := ha.expose h1 (by omega)
      cases hs with
      | cons =>
        obtain ⟨zs,l,hz,cost',hs'⟩ := he.expose h2 (by omega)
        refine ⟨_,_,.eqOther hy hz,fun h => by have := cost h; have := cost' h; omega,?_⟩
        exact hs'.imp (Sim.mono (by omega))
    | @eqAtom _ d i _ f fs j _ _ _ _ l h1 h2 h3 =>
      obtain ⟨ys,k1,hy,cost,hs⟩ := ha.expose h1 (by omega)
      cases hs
      obtain ⟨zs,k2,hz,cost',hs'⟩ := hb.expose h2 (by omega)
      have cond : sameAtom (atom d) (.app (.con f) fs) = sameAtom (atom d) (.app (.con f) zs) := by
        cases hs' <;> rfl
      have br : Sim tight p q (n+1) (if sameAtom (atom d) (.app (.con f) fs) then t else e)
          (if sameAtom (atom d) (.app (.con f) zs) then t' else e') := by rw [cond]; split <;> assumption
      obtain ⟨ws,k3,hw,cost3,align⟩ := br.expose h3 (by omega)
      refine ⟨_,_,.eqAtom hy hz hw,fun h => by
        have := cost h; have := cost' h; have := cost3 h; omega,align.imp (Sim.mono (by omega))⟩

theorem compatible (b p n) : Compatible (Sim b p p n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hd as bs pairs
    cases n with
    | zero => simp [Sim]
    | succ n =>
      cases hd with
      | con => exact Sim.con pairs
      | ifEq =>
        match as with
        | [a,b,t,e] =>
          cases pairs with | cons ha ps =>
            cases ps with | cons hb ps =>
              cases ps with | cons ht ps =>
                cases ps with | cons he ps => cases ps; exact test ha hb ht he
        | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ =>
          rw [Sim]; intro _ _ _ he; cases he
      | fn f =>
        rw [Sim]
        intro c cs k hw bound
        cases hw with
        | fn step child =>
          obtain ⟨w,step',hs⟩ := unfold_f (ih n (by omega)) (pairs.imp (mono (by omega))) step
          obtain ⟨ys,l,hy,cost,hf⟩ := hs.expose child (by omega)
          refine ⟨_,_,.fn step' hy,fun h => by have := cost h; omega,hf.imp (mono (by omega))⟩
        | @gn _ a d ds i rest u _ _ k hg arg step child =>
          cases pairs with
          | cons harg hr =>
            obtain ⟨fs,j,hj,co,fields⟩ := harg.expose arg (by omega)
            have small : n+1-(i+1) < n+1 := by omega
            obtain ⟨w,step',hs⟩ := unfold_g (ih _ small) fields (hr.imp (mono (by omega))) step
            obtain ⟨ys,l,hy,cost,hf⟩ := hs.expose child (by omega)
            exact ⟨_,_,.gn hg hj step' hy,fun h => by have := co h; have := cost h; omega,
              hf.imp (mono (by omega))⟩

end Sim
end Turchin
