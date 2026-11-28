import Turchin.Contraction

namespace Turchin

mutual
  def Tm.vars : Tm → List String
    | .var x => [x]
    | .app _ xs => Tm.varsArgs xs
  def Tm.varsArgs : List Tm → List String
    | [] => []
    | x::xs => x.vars ++ Tm.varsArgs xs
end

mutual
  theorem Tm.inst_eq_on (t : Tm) (h : ∀ x ∈ t.vars, σ x = τ x) : t.inst σ = t.inst τ := by
    cases t with
    | var x => exact h x (by simp [vars])
    | app hd xs => exact congrArg (Tm.app hd) (instArgs_eq_on xs h)
  theorem Tm.instArgs_eq_on (xs : List Tm) (h : ∀ x ∈ varsArgs xs, σ x = τ x) :
      instArgs σ xs = instArgs τ xs := by
    cases xs with
    | nil => rfl
    | cons a as =>
      exact List.cons.injEq .. |>.mpr
        ⟨a.inst_eq_on (fun x hx => h x (by simp [varsArgs,hx])),
         instArgs_eq_on as (fun x hx => h x (by simp [varsArgs,hx]))⟩
end

@[simp] theorem Tm.instArgs_map (σ : Env) (xs) : Tm.instArgs σ xs = xs.map (Tm.inst σ) := by
  induction xs <;> simp_all [Tm.instArgs]

def Subst.under (ρ : Env) (σ : Subst) : Subst := σ.map fun (x,u) => (x,u.inst ρ)

theorem Subst.lookup_under (ρ : Env) (σ : Subst) (x : String) :
    (σ.under ρ).lookup x = (σ.lookup x).map (Tm.inst ρ) := by
  induction σ with
  | nil => rfl
  | cons a σ ih =>
    rcases a with ⟨y,u⟩
    by_cases eq : x = y
    · subst y; simp [under,List.lookup]
    · simpa [under,List.lookup,beq_eq_false_iff_ne.mpr eq] using ih

theorem inst_subst_bound (body : Tm) (σ : Subst) (bound : ∀ x ∈ body.vars, (σ.lookup x).isSome)
    (ρ : Env) : (body.subst σ).inst ρ = body.subst (σ.under ρ) := by
  rw [← Tm.inst_read, Tm.inst_comp, ← Tm.inst_read]
  apply Tm.inst_eq_on
  intro x hx
  have h := bound x hx
  simp only [Subst.read,Subst.lookup_under]
  cases he : σ.lookup x <;> simp [he] at h ⊢

@[simp] theorem Subst.under_zip (xs : List String) (as : List Tm) (ρ : Env) :
    (show Subst from xs.zip as).under ρ = xs.zip (as.map (Tm.inst ρ)) := by
  induction xs generalizing as with
  | nil => rfl
  | cons x xs ih => cases as <;> simp [under,List.zip_cons_cons] at *
                    apply ih

def Frame.inst (ρ : Env) : Frame → Frame
  | .g f rs => .g f (Tm.instArgs ρ rs)
  | .left b t e => .left (b.inst ρ) (t.inst ρ) (e.inst ρ)
  | .right d t e => .right d (t.inst ρ) (e.inst ρ)

theorem Frame.inst_plug (f : Frame) (s : Tm) (ρ : Env) :
    (f.plug s).inst ρ = (f.inst ρ).plug (s.inst ρ) := by cases f <;> rfl

theorem Context.inst_fill (fs : Context) (s : Tm) (ρ : Env) :
    (fs.fill s).inst ρ = Context.fill (fs.map (Frame.inst ρ)) (s.inst ρ) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => exact (f.inst_plug _ _).trans (congrArg _ ih)

theorem Context.inst_valid (fs : Context) (ρ : Env) :
    (fs.map (Frame.inst ρ)).all (Frame.valid p) = fs.all (Frame.valid p) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [Frame.inst,Frame.valid,ih]

/-- A symbolic contraction carries its universal commuting property. -/
abbrev Reduct (p : Prog) (t : Tm) := { u : Tm // ∀ ρ : Env, Contracts p (t.inst ρ) (u.inst ρ) }

def redFn (p : Prog) (f : String) (as : List Tm) : Option (Reduct p (call f as)) := do
  match hr : p.first f with
  | none => none
  | some r =>
    match hp : r.pat with
    | none =>
      if hl : r.params.length = as.length then
        let σ : Subst := r.params.zip as
        if hb : r.body.vars.all (fun x => (σ.lookup x).isSome) then
          return ⟨r.body.subst σ, fun ρ => by
            rw [inst_subst_bound _ _ (List.all_eq_true.mp hb), Subst.under_zip]
            apply contract_f
            simp [fBody,hr,hp,hl]⟩
        else none
      else none
    | some _ =>
      match ha : as with
      | .app (.con d) ds :: rs =>
        match hc : p.clause f d with
        | some ⟨_,some (_,ys),ps,body⟩ =>
          if hl : ys.length = ds.length ∧ ps.length = rs.length then
            let σ : Subst := ys.zip ds ++ ps.zip rs
            if hb : body.vars.all (fun x => (σ.lookup x).isSome) then
              return ⟨body.subst σ, fun ρ => by
                rw [inst_subst_bound _ _ (List.all_eq_true.mp hb)]
                have eq : σ.under ρ = ys.zip (ds.map (Tm.inst ρ)) ++ ps.zip (rs.map (Tm.inst ρ)) := by
                  change (ys.zip ds ++ ps.zip rs).map _ = _
                  rw [List.map_append]
                  exact congr (congrArg List.append (Subst.under_zip ys ds ρ)) (Subst.under_zip ps rs ρ)
                rw [eq,ha]
                apply contract_g (by simp [isG,hr,hp])
                simp [gBody,hc,hl.1,hl.2]⟩
            else none
          else none
        | _ => none
      | _ => none

def redRoot (p : Prog) : (t : Tm) → Option (Reduct p t)
  | .app (.fn f) as => redFn p f as
  | .app .ifEq [.app (.con d) (a::as),b,t,e] => some ⟨e,fun _ => contract_if_other⟩
  | .app .ifEq [.app (.con d) [],.app (.con f) fs,t,e] =>
    some ⟨if sameAtom (atom d) (.app (.con f) fs) then t else e,fun ρ => by
      cases fs with
      | nil =>
        change Contracts p _ ((if d == f then t else e).inst ρ)
        split <;> rename_i h <;> simpa [sameAtom,atom,h,Tm.inst,Tm.instArgs] using
          (contract_if_atom (p := p) (d := d) (f := f) (fs := []) (t := t.inst ρ) (e := e.inst ρ))
      | cons => exact contract_if_atom⟩
  | _ => none

end Turchin
