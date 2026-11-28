import Turchin.Branches

namespace Turchin

def dataTest : Tm → Tm → Option Bool
  | .app (.con _) (_::_), _ => some false
  | .app (.con d) [], .app (.con f) fs => some (sameAtom (atom d) (.app (.con f) fs))
  | _,_ => none

private theorem dataTest_contract (h : dataTest a b = some k) :
    Contracts p (.app .ifEq [a,b,t,e]) (if k then t else e) := by
  unfold dataTest at h
  split at h <;> try contradiction
  · cases h; exact contract_if_other
  · cases h; exact contract_if_atom

private theorem dataTest_eq (h : dataTest a b = some true) : a = b := by
  unfold dataTest at h
  split at h <;> try contradiction
  rename_i d f fs
  cases fs <;> simp [sameAtom,atom] at h
  subst f; rfl

def mayBeAtom : Tm → Bool
  | .app (.con _) (_::_) => false
  | _ => true

theorem mayBeAtom_of_test (b : Tm) (ρ : Env) (h : dataTest a (b.inst ρ) = some true) :
    mayBeAtom b = true := by
  cases b with
  | var => rfl
  | app hd bs =>
    cases hd <;> try rfl
    cases bs <;> try rfl
    rcases a with _ | ⟨(_ | _ | _),as⟩ <;> try contradiction
    cases as <;> simp [dataTest,Tm.inst,Tm.instArgs,sameAtom,atom] at h

theorem test_flip (d) (a : Tm) : dataTest (atom d) a = dataTest a (atom d) := by
  cases a with
  | var => rfl
  | app h as =>
    cases h <;> try rfl
    cases as <;> simp [dataTest,atom,sameAtom,Bool.beq_eq_decide_eq,eq_comm]

private def Stable : Tm → Prop
  | .var _ | .app (.con _) _ => True
  | _ => False

private theorem stable_data (h : PartialData a) : Stable a := by cases h <;> trivial

private theorem stable_head (stable : Stable a) (h : HeadEval p a d ds i) : a = .app (.con d) ds := by
  cases a with
  | var => cases h
  | app hd as => cases hd with
    | con => cases h; rfl
    | fn | ifEq => exact False.elim stable

private theorem dataTest_defined (ha : Stable a) (hb : Stable b) (h : Returns p (.app .ifEq [a,b,t,e])) :
    (dataTest a b).isSome := by
  obtain ⟨c,xs,k,ev⟩ := h
  cases ev with
  | eqOther he _ => rw [stable_head ha he]; rfl
  | eqAtom h1 h2 _ => rw [stable_head ha h1,stable_head hb h2]; rfl

private theorem inst_known (s : Tm) (he : ρ x = b.inst ρ) :
    (s.inst (replaceVar x b)).inst ρ = s.inst ρ := by
  rw [Tm.inst_comp]
  apply Tm.inst_eq_on
  intro z _
  by_cases hx : x = z <;> simp_all [replaceVar,Tm.inst]

structure TestSite (p : Prog) (s : Tm) where
  x : String
  operand : Tm
  yes : Tm
  no : Tm
  defined : ∀ ρ, (∀ y, PartialData (ρ y)) → Returns p (s.inst ρ) →
    (dataTest (ρ x) (operand.inst ρ)).isSome
  contract : ∀ ρ k, dataTest (ρ x) (operand.inst ρ) = some k →
    Contracts p (s.inst ρ) ((if k then yes else no).inst ρ)

private def testSite (loc : Site p s) (x : String) (b t e : Tm)
    (valid : ∀ ρ, (∀ y, PartialData (ρ y)) → Stable (b.inst ρ))
    (localStep : ∀ ρ k, dataTest (ρ x) (b.inst ρ) = some k →
      Contracts p (loc.redex.inst ρ) ((if k then t else e).inst ρ))
    (localDemand : ∀ ρ, Stable (ρ x) → Stable (b.inst ρ) → Returns p (loc.redex.inst ρ) →
      (dataTest (ρ x) (b.inst ρ)).isSome) : TestSite p s where
  x := x
  operand := b
  yes := (loc.ctx.fill t).inst (replaceVar x b)
  no := loc.ctx.fill e
  defined ρ hv h := by
    have src := h
    rw [← loc.eqn,Context.inst_fill] at src
    exact localDemand ρ (stable_data (hv x)) (valid ρ hv)
      (Context.demand _ (by rw [Context.inst_valid]; exact loc.valid) src)
  contract ρ k h := by
    have hf : (loc.ctx.map (Frame.inst ρ)).all (Frame.valid p) := by rw [Context.inst_valid]; exact loc.valid
    have hc := Context.contract _ hf (localStep ρ k h)
    rw [← Context.inst_fill,loc.eqn] at hc
    cases k with
    | false => simpa only [Bool.false_eq_true,ite_false,Context.inst_fill] using hc
    | true =>
      simp only [ite_true, inst_known _ (dataTest_eq h)]
      simpa only [ite_true,Context.inst_fill] using hc

def asTest (loc : Site p s) : Option (TestSite p s) :=
  match hr : loc.redex with
  | .app .ifEq [.var x,b,t,e] =>
    if ok : !isCall b then
      some (testSite loc x b t e (fun ρ h => by
        cases b with
        | var x => exact stable_data (h x)
        | app hd as => cases hd <;> first | trivial | contradiction)
        (fun ρ k h => by rw [hr]; cases k <;> exact dataTest_contract h)
        (fun ρ ha hb h => by rw [hr] at h; exact dataTest_defined ha hb h))
    else none
  | .app .ifEq [.app (.con d) [],.var x,t,e] =>
    some (testSite loc x (atom d) t e (fun _ _ => trivial)
      (fun ρ k h => by
        rw [hr]
        have hv : dataTest (atom d) (ρ x) = some k := (test_flip ..).trans h
        cases k <;> exact dataTest_contract hv)
      (fun ρ ha hb h => by
        rw [hr] at h
        change (dataTest (ρ x) (atom d)).isSome
        rw [← test_flip]
        exact dataTest_defined hb ha h))
  | _ => none

end Turchin
