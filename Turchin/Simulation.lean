import Turchin.Reduction

namespace Turchin

inductive Pairs (R : α → β → Prop) : List α → List β → Prop where
  | nil : Pairs R [] []
  | cons : R x y → Pairs R xs ys → Pairs R (x::xs) (y::ys)

namespace Pairs

theorem imp (f : ∀ {x y}, R x y → S x y) (h : Pairs R xs ys) : Pairs S xs ys := by
  induction h with
  | nil => constructor
  | cons h _ ih => exact .cons (f h) ih

theorem length_eq (h : Pairs R xs ys) : xs.length = ys.length := by induction h <;> simp_all

theorem refl (h : ∀ x, R x x) (xs) : Pairs R xs xs := by
  induction xs with
  | nil => constructor
  | cons x _ ih => exact .cons (h x) ih

end Pairs

/-- A clock on observations. The source pays for its contractions and for descending
    into a constructor. In an improvement judgment the target may only get cheaper. -/
def Sim (tight : Bool) (p q : Prog) : Nat → Tm → Tm → Prop
  | 0, _, _ => True
  | n+1, s, t => ∀ c xs k, HeadEval p s c xs k → k ≤ n →
      ∃ ys j, HeadEval q t c ys j ∧ (tight = true → j ≤ k) ∧ Pairs (Sim tight p q (n-k)) xs ys
termination_by n _ _ => n

namespace Sim

theorem mono {i j} (le : i ≤ j) (h : Sim b p q j s t) : Sim b p q i s t := by
  induction i using Nat.strongRecOn generalizing j s t with
  | ind i ih =>
    cases i with
    | zero => simp [Sim]
    | succ i =>
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
      rw [Nat.succ_add, Sim] at h
      rw [Sim]
      intro c xs k ev hk
      obtain ⟨ys,l,hy,cost,hs⟩ := h c xs k ev (by omega)
      exact ⟨ys,l,hy,cost,hs.imp (ih (i-k) (by omega) (by omega))⟩

theorem refl (b p n t) : Sim b p p n t t := by
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    cases n with
    | zero => simp [Sim]
    | succ n =>
      rw [Sim]
      intro c xs k ev _
      exact ⟨xs,k,ev,fun _ => Nat.le_refl _,Pairs.refl (ih (n-k) (by omega)) xs⟩

end Sim

theorem HeadEval.deterministic (h : HeadEval p t c xs k) (h' : HeadEval p t d ys j) :
    c = d ∧ xs = ys ∧ k = j := by
  obtain ⟨n,hn⟩ := h.to_whnf
  obtain ⟨m,hm⟩ := h'.to_whnf
  have a := Need.reference_mono (q := (.head,t)) (Nat.le_max_left n m) hn
  rw [Need.reference_mono (q := (.head,t)) (Nat.le_max_right n m) hm] at a
  cases a
  exact ⟨rfl,rfl,rfl⟩

/-- Arbitrary finite constructor observations, including complete normal forms. -/
inductive Normal (p : Prog) : Tm → Tm → Prop where
  | con : HeadEval p t c xs k → (∀ i (hi : i < xs.length), Normal p xs[i] (vs[i]?.getD default)) →
      xs.length = vs.length → Normal p t (.app (.con c) vs)

private theorem mapM_some {f : α → Option β} {xs : List α} {ys : List β} :
    xs.mapM f = some ys ↔ Pairs (fun x y => f x = some y) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [List.mapM] <;> constructor <;> intro h <;> cases h <;> constructor
  | cons x xs ih =>
    rw [List.mapM_cons]
    constructor
    · intro h
      obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ys,ht,he⟩ := Option.bind_eq_some_iff.mp h
      cases he
      exact .cons hy (ih.mp ht)
    · intro h
      cases h with
      | cons hy ht => exact Option.bind_eq_some_iff.mpr ⟨_,hy,Option.bind_eq_some_iff.mpr ⟨_,ih.mpr ht,rfl⟩⟩

theorem Pairs.get (h : Pairs R xs ys) (i) (hi : i < xs.length) :
    R xs[i] (ys.get ⟨i,h.length_eq ▸ hi⟩) := by
  induction h generalizing i with
  | nil => contradiction
  | cons h _ ih => cases i with
    | zero => exact h
    | succ i => exact ih i (by simpa using hi)

theorem normal_of_eval {n p t v} (he : eval n p t = some v) : Normal p t v := by
  obtain ⟨⟨v,k⟩,hc,rfl⟩ := Option.map_eq_some_iff.mp he
  clear he
  induction n generalizing t v k with
  | zero => contradiction
  | succ n ih =>
    simp only [evalC] at hc
    split at hc <;> try contradiction
    rename_i c as j hw
    obtain ⟨rs,hr,eq⟩ := Option.map_eq_some_iff.mp hc
    cases eq
    have pairs := mapM_some.mp hr
    apply Normal.con (HeadEval.of_whnf hw)
    · intro i hi
      have hi' := pairs.length_eq ▸ hi
      simpa [List.getElem?_map,List.getElem?_eq_getElem hi'] using ih _ _ (pairs.get i hi)
    · simp [pairs.length_eq]

private theorem evals_list (p : Prog) {as vs} (h : Pairs (Evaluates p) as vs) :
    ∃ n rs, as.mapM (evalC n p) = some rs ∧ rs.map Prod.fst = vs := by
  induction h with
  | nil => exact ⟨0,[],rfl,rfl⟩
  | @cons a v as vs he _ ih =>
    obtain ⟨n,hn⟩ := he
    obtain ⟨⟨_,k⟩,hv,rfl⟩ := Option.map_eq_some_iff.mp hn
    obtain ⟨m,ms,hm,rfl⟩ := ih
    have ha := Need.reference_mono (q := (.normal,a)) (Nat.le_max_left n m) hv
    have hs := (mapM_some.mp hm).imp (fun {a v} h =>
      Need.reference_mono (q := (.normal,a)) (Nat.le_max_right n m) h)
    exact ⟨_,_,mapM_some.mpr (.cons ha hs),rfl⟩

theorem Pairs.of_get {xs : List α} {ys : List β} {R : α → β → Prop} (len : xs.length = ys.length)
    (h : ∀ i (hi : i < xs.length), R xs[i] (ys.get ⟨i,len ▸ hi⟩)) : Pairs R xs ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => constructor
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      exact .cons (h 0 (by simp)) (ih (by simpa using len)
        (fun i hi => h (i+1) (by simpa using hi)))

theorem Normal.evaluates {v : Tm} (h : Normal p t v) : Evaluates p t v := by
  induction h with
  | @con t c as k vs hw _ len ih =>
    obtain ⟨n,hn⟩ := hw.to_whnf
    have hs : Pairs (Evaluates p) as vs := .of_get len fun i hi => by
      simpa [List.getElem?_eq_getElem (len ▸ hi)] using ih i hi
    obtain ⟨m,rs,hm,rfl⟩ := evals_list p hs
    have ha := Need.reference_mono (q := (.head,_)) (Nat.le_max_left n m) hn
    have hb := (mapM_some.mp hm).imp (fun {a v} h =>
      Need.reference_mono (q := (.normal,a)) (Nat.le_max_right n m) h)
    simp only [Need.reference] at ha hb
    exact ⟨max n m + 1, by simp [eval,evalC,ha,mapM_some.mpr hb]⟩

theorem Sim.evaluates {v : Tm} (h : ∀ n, Sim b p q n s t) (he : Evaluates p s v) :
    Evaluates q t v := by
  obtain ⟨n,hn⟩ := he
  apply Normal.evaluates
  have hnorm := normal_of_eval hn
  clear hn n
  induction hnorm generalizing t with
  | @con s c xs k vs ev _ len ih =>
    have lift (m : Nat) := h (m+k+1)
    simp only [Sim] at lift
    obtain ⟨ys,l,ht,_,ps⟩ := lift 0 c xs k ev (by omega)
    apply Normal.con ht _ (ps.length_eq.symm.trans len)
    intro i hi
    have hx := ps.length_eq ▸ hi
    apply ih i hx
    intro m
    obtain ⟨zs,l',hz,_,hs⟩ := lift m c xs k ev (by omega)
    obtain ⟨_,rfl,_⟩ := ht.deterministic hz
    simpa using hs.get i hx

end Turchin
