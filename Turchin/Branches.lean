import Turchin.Open

namespace Turchin

abbrev Returns (p : Prog) (t : Tm) := ∃ c xs k, HeadEval p t c xs k

theorem Frame.demand (fr : Frame) (hv : fr.valid p) (h : Returns p (fr.plug a)) : Returns p a := by
  obtain ⟨c,xs,k,h⟩ := h
  cases fr with
  | g =>
    cases h with
    | fn he _ => change isG _ _ = true at hv; rw [fBody_not_g he] at hv; contradiction
    | gn _ ha _ _ => exact ⟨_,_,_,ha⟩
  | left =>
    cases h with
    | eqAtom ha _ _ | eqOther ha _ => exact ⟨_,_,_,ha⟩
  | right =>
    cases h with
    | eqAtom _ hb _ => exact ⟨_,_,_,hb⟩
    | eqOther ha _ => cases ha

theorem Context.demand (fs : Context) (hv : fs.all (Frame.valid p)) (h : Returns p (fs.fill a)) : Returns p a := by
  induction fs with
  | nil => exact h
  | cons f fs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hv
    exact ih hv.2 (f.demand hv.1 h)

structure Site (p : Prog) (t : Tm) where
  ctx : Context
  redex : Tm
  valid : ctx.all (Frame.valid p)
  eqn : ctx.fill redex = t

def locate (p : Prog) : Nat → Tm → Context × Tm
  | 0, t => ([],t)
  | n+1, s =>
    let under := fun (f : Frame) (a : Tm) =>
      let (fs,t) := locate p n a
      (f::fs,t)
    match s with
    | .app (.fn f) (a::rs) => if isG p f && isCall a then under (.g f rs) a else ([],s)
    | .app .ifEq [a,b,t,e] =>
      if isCall a then under (.left b t e) a
      else match a with
      | .app (.con d) [] => if isCall b then under (.right d t e) b else ([],s)
      | _ => ([],s)
    | _ => ([],s)

def site (p : Prog) (t : Tm) : Option (Site p t) :=
  let (ctx,redex) := locate p t.size t
  if hv : ctx.all (Frame.valid p) then
    if he : Context.fill ctx redex == t then some ⟨ctx,redex,hv,eq_of_beq he⟩ else none
  else none

def Site.reduce (loc : Site p t) : Option (Reduct p t) := do
  let ⟨fs,r,hf,he⟩ := loc
  let ⟨u,hu⟩ ← redRoot p r
  return ⟨fs.fill u,fun ρ => by
    rw [← he, Context.inst_fill,Context.inst_fill]
    apply Context.contract _ _ (hu ρ)
    rwa [Context.inst_valid]
  ⟩

abbrev GoalPair := Tm × Tm

def replaceVar (x : String) (u : Tm) : Env := fun y => if x == y then u else .var y

private theorem partial_returns (h : PartialData a) (he : HeadEval p a c xs k) :
    a = .app (.con c) xs ∧ ∀ x ∈ xs, PartialData x := by
  cases h with
  | hole => cases he
  | con hp => cases he; exact ⟨rfl,hp⟩

/-- Possible tags and arities of the scrutinised value. Clause order and duplicated
    clauses are harmless, since contraction still checks the actual selected rule. -/
def shapes (p : Prog) (f : String) (argc : Nat) : List (String × Nat) :=
  p.filterMap fun r => do
    guard (r.name == f && r.params.length == argc)
    let (d,ys) ← r.pat
    return (d,ys.length)

private theorem shape_mem (h : gBody p f c xs rs = some u) : (c,xs.length) ∈ shapes p f rs.length := by
  unfold gBody at h
  cases hr : p.clause f c <;> simp [hr] at h
  rename_i rule
  rcases rule with ⟨name,_ | ⟨d,ys⟩,ps,body⟩ <;> try contradiction
  simp at h
  have ok := List.find?_some (p := fun r : Rule => r.name == f && r.pat.map Prod.fst == some c) hr
  simp at ok
  apply List.mem_filterMap.mpr
  refine ⟨_,List.mem_of_find?_eq_some hr,?_⟩
  simp [ok.1,ok.2,h.1.1,h.1.2,guard]

private def extend (ys : List String) (ds : List Tm) (ρ : Env) : Env := fun x =>
  ((ys.zip ds).lookup x).getD (ρ x)

private theorem extend_other (hx : x ∉ ys) : extend ys ds ρ x = ρ x := by
  have h : (ys.zip ds).lookup x = none := List.lookup_eq_none_iff.mpr fun z hz => by
    have ne : x ≠ z.1 := fun he => hx (he ▸ (List.of_mem_zip hz).1)
    simpa using ne
  simp [extend,h]

private theorem extend_fields {ys : List String} {ds : List Tm} {ρ : Env} (dup : ys.Nodup) (hl : ys.length = ds.length) :
    ys.map (extend ys ds ρ) = ds := by
  induction ys generalizing ds with
  | nil => cases ds <;> first | rfl | contradiction
  | cons y ys ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      simp only [List.nodup_cons] at dup
      simp only [List.map_cons,List.cons.injEq]
      refine ⟨by simp [extend],?_⟩
      refine (List.map_congr_left ?_).trans (ih dup.2 (by simpa using hl))
      intro z hz
      have ne : z ≠ y := by intro eq; exact dup.1 (eq ▸ hz)
      simp [extend,List.lookup,beq_eq_false_iff_ne.mpr ne]

private theorem extend_partial (hρ : ∀ x, PartialData (ρ x)) (hd : ∀ d ∈ ds, PartialData d) :
    ∀ x, PartialData (extend ys ds ρ x) := by
  intro x
  unfold extend
  cases h : (ys.zip ds).lookup x with
  | none => exact hρ x
  | some d =>
    obtain ⟨pre,post,eq,_⟩ := List.lookup_eq_some_iff.mp h
    exact hd d (List.of_mem_zip (show (x,d) ∈ ys.zip ds by rw [eq]; simp)).2

private theorem inst_shape (s : Tm) (x c : String) (ys : List String)
    (fresh : ∀ z ∈ s.vars, z ∉ ys) (dup : ys.Nodup) (len : ys.length = ds.length)
    (eq : ρ x = .app (.con c) ds) :
    (s.inst (replaceVar x (.app (.con c) (ys.map .var)))).inst (extend ys ds ρ) = s.inst ρ := by
  rw [Tm.inst_comp]
  apply Tm.inst_eq_on
  intro z hz
  by_cases hx : x = z
  · subst z
    simp only [replaceVar,beq_self_eq_true,ite_true,Tm.inst,Tm.instArgs_map,List.map_map,eq]
    exact congrArg (Tm.app (.con c)) (extend_fields (ρ := ρ) dup len)
  · simpa [replaceVar,hx,Tm.inst] using extend_other (ds := ds) (ρ := ρ) (fresh z hz)

structure Cover (p : Prog) (s t : Tm) where
  goals : List GoalPair
  covers : ∀ ρ, (∀ x, PartialData (ρ x)) → Returns p (s.inst ρ) →
    ∃ g ∈ goals, ∃ η, (∀ x, PartialData (η x)) ∧ g.1.inst η = s.inst ρ ∧ g.2.inst η = t.inst ρ

def caseCover (p : Prog) (s t : Tm) (loc : Site p s) (seed : Nat) : Option (Cover p s t) := do
  match hr : loc.redex with
  | .app (.fn f) (.var x :: rs) =>
    if hg : isG p f then
      let tags := shapes p f rs.length
      let names := fun k => (List.range k).map fun i => s!"?{seed}.{i}"
      if safe : tags.all (fun (_,k) => decide (names k).Nodup &&
          (s.vars ++ t.vars).all (fun z => !(names k).contains z)) then
        let branch := fun (ck : String × Nat) =>
          let σ := replaceVar x (.app (.con ck.1) ((names ck.2).map .var))
          (s.inst σ,t.inst σ)
        return ⟨tags.map branch,by
          intro ρ hρ h
          have src := h
          rw [← loc.eqn,Context.inst_fill] at src
          obtain ⟨c,as,k,ev⟩ := Context.demand _ (by rw [Context.inst_valid]; exact loc.valid) src
          rw [hr] at ev
          cases ev with
          | fn he _ => rw [fBody_not_g he] at hg; contradiction
          | @gn _ _ d ds _ _ _ _ _ _ _ hx he _ =>
            obtain ⟨valeq,hds⟩ := partial_returns (hρ x) hx
            have mem : (d,ds.length) ∈ tags := by simpa [tags] using shape_mem he
            have chk := List.all_eq_true.mp safe _ mem
            simp at chk
            have len : (names ds.length).length = ds.length := by simp [names]
            have dup : (names ds.length).Nodup := chk.1
            refine ⟨branch (d,ds.length),List.mem_map.mpr ⟨_,mem,rfl⟩,extend (names ds.length) ds ρ,extend_partial hρ hds,?_,?_⟩
            · exact inst_shape s x d _ chk.2.1 dup len valeq
            · exact inst_shape t x d _ chk.2.2 dup len valeq
        ⟩
      else none
    else none
  | _ => none

end Turchin
