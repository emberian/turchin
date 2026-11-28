import Turchin.Compiler
import Turchin.Graph
import Turchin.Drive
import Std.Data.String.ToNat

/-! # Correctness of the hand-written compiler for `interp` (Q10)

Two objects, two levels of evidence.

* The Lean function `Compiler.compileInterp`. `compileInterp_related` and
  `compileInterp_preserves` hold for every `IsExpr` source: the residual term in the residual
  program evaluates to `w` exactly when `int(e, x)` does in `interp`.
  `closed_thunk_counterexample` shows why the input must be a value or be related across the
  two programs: a suspended input may call `int`, which the residual program does not define.
* The 51-rule object program `Compiler.compilerCore`. Proved here: on a literal it returns
  the quotation of `compileInterp`'s output (`compilerCore_literal`, every numeral); on the one
  expression `Add(X, Lit(Z))` it returns a program that equals `compileInterp`'s after renaming
  `_g0` to `_c0`, and not the same quotation (`compilerCore_names`). No theorem says that
  `compilerCore` computes `compileInterp` on every expression, so the two theorems above do
  not transfer to it; the comparison on the ten samples is a `#guard` in `Compiler.lean`. -/

namespace Turchin
namespace CompilerSound

private abbrev succT (u : Tm) := Tm.app (.con "S") [u]
private abbrev num (k : Nat) := wrapS k (atom "Z")

theorem normal_iff_evaluates : Normal p t w ↔ Evaluates p t w :=
  ⟨Normal.evaluates, fun ⟨_,h⟩ => normal_of_eval h⟩

private theorem normal_head : Normal p t w ↔
    ∃ c as k vs, HeadEval p t c as k ∧ w = .app (.con c) vs ∧ Pairs (Normal p) as vs := by
  constructor
  · rintro ⟨he,h,len⟩
    exact ⟨_,_,_,_,he,rfl,.of_get len fun i hi => by
      simpa [List.getElem?_eq_getElem (len ▸ hi)] using h i hi⟩
  · rintro ⟨_,_,_,_,he,rfl,h⟩
    exact .con he (fun i hi => by simpa [List.getElem?_eq_getElem (h.length_eq ▸ hi)] using h.get i hi) h.length_eq

private theorem normal_g (hg : isG p f = true) :
    Normal p (call f (a :: rs)) w ↔
    ∃ d ds i u, HeadEval p a d ds i ∧ gBody p f d ds rs = some u ∧ Normal p u w := by
  constructor
  · rintro h
    obtain ⟨_,_,_,_,he,rfl,hs⟩ := normal_head.mp h
    cases he with
    | fn step _ => rw [fBody_not_g step] at hg; contradiction
    | gn _ ha step child => exact ⟨_,_,_,_,ha,step,normal_head.mpr ⟨_,_,_,_,child,rfl,hs⟩⟩
  · rintro ⟨_,_,_,_,ha,step,h⟩
    obtain ⟨_,_,_,_,child,rfl,hs⟩ := normal_head.mp h
    exact normal_head.mpr ⟨_,_,_,_,.gn hg ha step child,rfl,hs⟩

private theorem contract_normal (h : Contracts p t u) : Normal p t w ↔ Normal p u w := by
  simp only [normal_head]
  constructor
  · rintro ⟨_,_,_,_,he,eq,ps⟩
    obtain ⟨_,_,he'⟩ := (h ..).mp he
    exact ⟨_,_,_,_,he',eq,ps⟩
  · rintro ⟨_,_,_,_,he,eq,ps⟩
    exact ⟨_,_,_,_,(h ..).mpr ⟨_,rfl,he⟩,eq,ps⟩

private theorem normal_atom : Normal p a (atom c) ↔ ∃ k, HeadEval p a c [] k := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,he,eq,ps⟩ := normal_head.mp h
    cases eq; cases ps; exact ⟨_,he⟩
  · rintro ⟨_,he⟩; exact normal_head.mpr ⟨_,_,_,_,he,rfl,.nil⟩

private theorem normal_succ : Normal p a (succT w) ↔
    ∃ m k, HeadEval p a "S" [m] k ∧ Normal p m w := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,he,eq,ps⟩ := normal_head.mp h
    cases eq; cases ps with | cons hm hs => cases hs; exact ⟨_,_,he,hm⟩
  · rintro ⟨_,_,he,hm⟩; exact normal_head.mpr ⟨_,_,_,_,he,rfl,.cons hm .nil⟩

private theorem normal_wrap (k : Nat) (a w : Tm) : Normal p (wrapS k a) w ↔
    ∃ u, Normal p a u ∧ w = wrapS k u := by
  induction k generalizing w with
  | zero => simp [wrapS]
  | succ k ih =>
    constructor
    · intro h
      obtain ⟨_,_,_,_,he,rfl,ps⟩ := normal_head.mp h
      cases he
      cases ps with | cons child hs =>
        cases hs
        obtain ⟨u,hu,rfl⟩ := (ih _).mp (by assumption)
        exact ⟨u,hu,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact normal_succ.mpr ⟨_,_,.con,(ih _).mpr ⟨_,hu,rfl⟩⟩

/-- Runtime interface shared by the interpreter's addition and each emitted pair of clauses.
    The scrutinee can be a suspended computation, including one stuck inside an S field. -/
private structure Copy (p : Prog) (f : String) (args : List Tm) (rhs : Tm) : Prop where
  dispatch : isG p f = true
  body : ∀ c ds, gBody p f c ds args =
    match c, ds with
    | "Z", [] => some rhs
    | "S", [m] => some (succT (call f (m :: args)))
    | _, _ => none

private def Sum (l r : Tm → Prop) (w : Tm) :=
  ∃ n u, l (num n) ∧ r u ∧ w = wrapS n u

private theorem copy_forward (cp : Copy p f args rhs) (a w : Tm)
    (h : Normal p (call f (a :: args)) w) : Sum (Normal p a) (Normal p rhs) w := by
  obtain ⟨c,ds,_,u,ha,hb,hu⟩ := (normal_g cp.dispatch).mp h
  rw [cp.body] at hb
  split at hb <;> try contradiction
  · cases hb
    exact ⟨0,w,normal_atom.mpr ⟨_,ha⟩,hu,rfl⟩
  · cases hb
    obtain ⟨v,hv,rfl⟩ := (normal_wrap (p := p) 1 _ _).mp hu
    obtain ⟨n,u,hm,hr,rfl⟩ := copy_forward cp _ v hv
    exact ⟨n+1,u,normal_succ.mpr ⟨_,_,ha,hm⟩,hr,rfl⟩
termination_by w.size
decreasing_by subst_vars; change v.size < 1 + (v.size + 0); omega

private theorem copy_normal (cp : Copy p f args rhs) :
    Normal p (call f (a :: args)) w ↔ Sum (Normal p a) (Normal p rhs) w := by
  refine ⟨copy_forward cp a w, ?_⟩
  rintro ⟨n,u,ha,hu,rfl⟩
  induction n generalizing a with
  | zero =>
    obtain ⟨_,hz⟩ := normal_atom.mp ha
    exact (normal_g cp.dispatch).mpr ⟨_,_,_,_,hz,cp.body "Z" [],hu⟩
  | succ n ih =>
    obtain ⟨m,_,hs,hm⟩ := normal_succ.mp ha
    exact (normal_g cp.dispatch).mpr ⟨_,_,_,_,hs,cp.body "S" [m],
      normal_succ.mpr ⟨_,_,.con,ih hm⟩⟩

private theorem interp_copy (b : Tm) : Copy interp "add" [b] b where
  dispatch := rfl
  body c ds := by
    by_cases hz : c = "Z"
    · subst c; cases ds <;> rfl
    by_cases hs : c = "S"
    · subst c; cases ds with
      | nil => rfl
      | cons a ds => cases ds <;> rfl
    simp [gBody,interp,Prog.clause,List.find?,hz,hs,beq_eq_false_iff_ne.mpr (Ne.symm hz),
      beq_eq_false_iff_ne.mpr (Ne.symm hs)]

private abbrev interpret (s x : Tm) := call "int" [s,x]

private theorem int_lit (n x : Tm) : Contracts interp (interpret (.app (.con "Lit") [n]) x) n :=
  contract_g rfl rfl
private theorem int_x (x : Tm) : Contracts interp (interpret (atom "X") x) x :=
  contract_g rfl rfl
private theorem int_add (a b x : Tm) : Contracts interp (interpret (.app (.con "Add") [a,b]) x)
    (call "add" [interpret a x,interpret b x]) := contract_g rfl rfl

private theorem sum_zero : Sum (Normal p (atom "Z")) r w ↔ r w := by
  constructor
  · rintro ⟨n,u,h,hr,rfl⟩
    cases n with
    | zero => exact hr
    | succ n => obtain ⟨_,_,he,_⟩ := normal_succ.mp h; have := he.deterministic .con; simp at this
  · intro hr; exact ⟨0,w,normal_atom.mpr ⟨_,.con⟩,hr,rfl⟩

private theorem lift_sum (k : Nat) (h : ∀ u, Sum (Normal p a) r u ↔ Normal p b u) :
    Sum (Normal p (wrapS k a)) r w ↔ Normal p (wrapS k b) w := by
  induction k generalizing w with
  | zero => exact h w
  | succ k ih =>
    constructor
    · rintro ⟨n,u,ha,hr,rfl⟩
      cases n with
      | zero => obtain ⟨_,he⟩ := normal_atom.mp ha; have := he.deterministic .con; simp at this
      | succ n =>
        obtain ⟨_,_,he,hm⟩ := normal_succ.mp ha
        cases he
        exact normal_succ.mpr ⟨_,_,.con,ih.mp ⟨n,u,hm,hr,rfl⟩⟩
    · intro hw
      obtain ⟨v,hv,rfl⟩ := (normal_wrap (p := p) 1 _ _).mp hw
      obtain ⟨n,u,hm,hr,rfl⟩ := ih.mpr hv
      exact ⟨n+1,u,normal_succ.mpr ⟨_,_,.con,hm⟩,hr,rfl⟩

private theorem inst_wrap (ρ : Env) (k : Nat) (t : Tm) :
    (wrapS k t).inst ρ = wrapS k (t.inst ρ) := by
  induction k <;> simp_all [wrapS,Tm.inst,Tm.instArgs]

private theorem peel_rebuild (t : Tm) : wrapS (peelS t).1 (peelS t).2 = t := by
  fun_induction peelS t with
  | case1 => simp_all [wrapS]
  | case2 => rfl

private abbrev OnlyX (t : Tm) := ∀ x ∈ t.vars, x = "x"

private theorem only_wrap (k : Nat) (t : Tm) : OnlyX (wrapS k t) ↔ OnlyX t := by
  induction k <;> simp_all [OnlyX,wrapS,Tm.vars,Tm.varsArgs]

mutual
  private theorem fv_mem (t : Tm) (acc : List String) (x) :
      x ∈ t.fvAcc acc ↔ x ∈ acc ∨ x ∈ t.vars := by
    cases t with
    | var y => simp only [Tm.fvAcc,Tm.vars]; split <;> simp_all
    | app _ as => exact fvs_mem as acc x
  private theorem fvs_mem (ts : List Tm) (acc : List String) (x) :
      x ∈ Tm.fvAccList ts acc ↔ x ∈ acc ∨ x ∈ Tm.varsArgs ts := by
    cases ts <;> simp [Tm.fvAccList,Tm.varsArgs,fvs_mem,fv_mem,or_assoc]
end

private theorem fv_iff (t : Tm) (x) : x ∈ t.fv ↔ x ∈ t.vars := by simp [Tm.fv,fv_mem]

private theorem vars_params (xs : List String) : Tm.varsArgs (xs.map .var) = xs := by
  induction xs <;> simp_all [Tm.varsArgs,Tm.vars]

private theorem num_facts (hn : IsNum t) : t.vars = [] ∧ (∀ ρ, t.inst ρ = t) ∧ t.isValue := by
  induction hn <;> simp_all [Tm.vars,Tm.varsArgs,Tm.inst,Tm.instArgs,Tm.isValue,Tm.isValueList]

private theorem expr_inst (he : IsExpr s) (ρ : Env) : s.inst ρ = s := by
  induction he with
  | lit hn => simp [Tm.inst,Tm.instArgs,(num_facts hn).2.1]
  | varX => rfl
  | add _ _ ha hb => simp [Tm.inst,Tm.instArgs,ha,hb]

private def rules (i : Nat) (b : Tm) : Prog :=
  let (_,z,s) := emitAddCopy i (.var "x") b
  [z,s]

private abbrev Installed (q : Prog) (i : Nat) (b : Tm) :=
  q.filter (·.name == gFnName i) = rules i b

private theorem first_filter (q : Prog) (f : String) :
    q.first f = (q.filter (·.name == f)).head? := by
  induction q with
  | nil => rfl
  | cons a q ih => by_cases e : a.name = f <;> simp_all [Prog.first]

private theorem clause_filter (q : Prog) (f c : String) :
    q.clause f c = (q.filter (·.name == f)).find? (fun r => r.pat.map Prod.fst == some c) := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    by_cases e : a.name = f <;> simp_all [Prog.clause,List.find?_cons]

private theorem lookup_args (xs : List String) (ρ : Env) (hx : x ∈ xs) :
    (xs.zip (xs.map ρ)).lookup x = some (ρ x) := by
  induction xs with
  | nil => contradiction
  | cons y xs ih =>
    by_cases eq : x = y
    · subst y; simp
    · simp [List.lookup,beq_eq_false_iff_ne.mpr eq,ih (by simpa [eq] using hx)]

private theorem actuals (ys : List String) (ρ : Env) :
    Tm.instArgs ρ (ys.map .var) = ys.map ρ := by simp [List.map_map,Tm.inst,Function.comp_def]

private theorem emitted_copy (installed : Installed q i b) (hx : OnlyX b) (ρ : Env) :
    Copy q (gFnName i) (b.fv.map ρ) (b.inst ρ) := by
  let ys := b.fv
  let m := mVarName i
  let env := ys.zip (ys.map ρ)
  have fresh (z) (hz : z ∈ ys) : z ≠ m := by
    rw [hx z ((fv_iff b z).mp hz)]
    intro he
    have := congrArg String.toList he
    simp [m,mVarName,String.toList_append] at this
  have zeroBody : b.subst env = b.inst ρ := by
    rw [← Tm.inst_read]
    exact b.inst_eq_on fun x h => by
      change ((ys.zip (ys.map ρ)).lookup x).getD _ = _
      rw [lookup_args ys ρ ((fv_iff b x).mpr h)]
      rfl
  have mapped (u : Tm) :
      Tm.substList ((m,u) :: env) (ys.map .var) = ys.map ρ := by
    rw [← Tm.instArgs_read,actuals]
    apply List.map_congr_left
    intro x hx
    simp [Subst.read,List.lookup,beq_eq_false_iff_ne.mpr (fresh x hx),env,lookup_args _ _ hx]
  constructor
  · simp [isG,first_filter,installed,rules,emitAddCopy]
  · intro c ds
    rw [gBody,clause_filter,installed]
    by_cases hz : c = "Z"
    · subst c; cases ds with
      | nil => simpa [rules,emitAddCopy] using zeroBody
      | cons => simp [rules,emitAddCopy]
    by_cases hs : c = "S"
    · subst c; cases ds with
      | nil => simp [rules,emitAddCopy,List.find?]
      | cons a ds =>
        cases ds with
        | nil =>
          simp [rules,emitAddCopy,List.find?,Tm.subst,Tm.substList,call] at *
          exact mapped a
        | cons => simp [rules,emitAddCopy]
    simp [rules,emitAddCopy,List.find?,beq_eq_false_iff_ne.mpr (Ne.symm hz),
      beq_eq_false_iff_ne.mpr (Ne.symm hs),hz,hs]

private theorem name_inj {i j : Nat} (h : gFnName i = gFnName j) : i = j := by
  apply Nat.repr_injective
  exact (String.append_right_inj "_c").mp h

private abbrev Specs := List (Nat × Tm)
private def code (xs : Specs) := xs.flatMap fun (i,b) => rules i b

private theorem code_installed (xs : Specs) (unique : xs.Pairwise (fun a b => a.1 ≠ b.1))
    (mem : (i,b) ∈ xs) : Installed (code xs) i b := by
  have filt (ss : Specs) (absent : ∀ s ∈ ss, s.1 ≠ i) :
      (code ss).filter (·.name == gFnName i) = [] := by
    induction ss with
    | nil => rfl
    | cons x xs ih =>
      have ne := mt name_inj (absent x (by simp))
      simpa [code,rules,emitAddCopy,ne] using ih (fun s hs => absent s (by simp [hs]))
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨distinct,unique⟩ := List.pairwise_cons.mp unique
    rcases List.mem_cons.mp mem with rfl | mem
    · have hn := filt xs fun s hs => Ne.symm (distinct s hs)
      simp [Installed,code,rules,emitAddCopy,code] at hn ⊢
      exact hn
    · have ne := mt name_inj (distinct _ mem)
      simpa [Installed,code,rules,emitAddCopy,ne] using ih unique mem

/-- Distinct index intervals make the lookup proof independent of the order in which
    evaluation demands the left and right subexpressions. -/
private structure Layout (i j : Nat) (ss : Specs) : Prop where
  le : i ≤ j
  range : ∀ s ∈ ss, i ≤ s.1 ∧ s.1 < j
  unique : ss.Pairwise (fun a b => a.1 ≠ b.1)

private theorem layout_empty (i : Nat) : Layout i i [] := ⟨Nat.le_refl _,by simp,by simp⟩
private theorem layout_one (i : Nat) (b : Tm) : Layout i (i+1) [(i,b)] :=
  ⟨by omega,by simp,by simp⟩
private theorem Layout.append (a : Layout i j ss) (b : Layout j k ts) : Layout i k (ss ++ ts) := by
  refine ⟨Nat.le_trans a.le b.le,?_,List.pairwise_append.mpr ⟨a.unique,b.unique,?_⟩⟩
  · intro s hs
    rcases List.mem_append.mp hs with ha | hb
    · exact ⟨(a.range s ha).1,Nat.lt_of_lt_of_le (a.range s ha).2 b.le⟩
    · exact ⟨Nat.le_trans a.le (b.range s hb).1,(b.range s hb).2⟩
  · intro s hs t ht
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (a.range s hs).2 (b.range t ht).1)

private def Realizes (ss : Specs) (e t : Tm) := ∀ q : Prog,
    (∀ s ∈ ss, Installed q s.1 s.2) → ∀ (x : Tm) (ρ : Env),
    (∀ v, Normal interp x v ↔ Normal q (ρ "x") v) →
    ∀ w, Normal interp (interpret e x) w ↔ Normal q (t.inst ρ) w

mutual
  private theorem value_data (t : Tm) (h : t.isValue) : PartialData t := by
    match t with
    | .app (.con _) as => exact .con (values_data as h)
    | .var _ | .app (.fn _) _ | .app .ifEq _ => contradiction
  private theorem values_data (as : List Tm) (h : Tm.isValueList as) : ∀ x ∈ as, PartialData x := by
    cases as with
    | nil => simp
    | cons a as =>
      simp only [Tm.isValueList,Bool.and_eq_true] at h
      exact List.forall_mem_cons.mpr ⟨value_data a h.1,values_data as h.2⟩
end

private theorem value_sim (h : t.isValue) (n : Nat) : Sim false p q n t t :=
  Graph.data_refl (value_data t h) p q n

private theorem normal_value_same (h : t.isValue) : Normal p t w ↔ Normal q t w := by
  simp only [normal_iff_evaluates]
  exact ⟨Sim.evaluates (value_sim h),Sim.evaluates (value_sim h)⟩

private theorem fragment {e : Tm} (he : IsExpr e) (i : Nat) (defs : Prog) :
    let (t,j,ds) := compileAux e i defs
    ∃ ss : Specs, Layout i j ss ∧ ds = (code ss).reverse ++ defs ∧ OnlyX t ∧ Realizes ss e t := by
  induction he generalizing i defs with
  | lit hn =>
    simp only [compileAux]
    obtain ⟨vars,inst,val⟩ := num_facts hn
    refine ⟨[],layout_empty i,rfl,by simp [OnlyX,vars],?_⟩
    intro q _ x ρ _ w
    rw [inst]
    exact (contract_normal (int_lit _ _)).trans (normal_value_same val)
  | varX =>
    simp only [compileAux]
    refine ⟨[],layout_empty i,rfl,by simp [OnlyX,Tm.vars],?_⟩
    intro q _ x ρ hx w
    exact (contract_normal (int_x x)).trans (hx w)
  | @add a b _ _ iha ihb =>
    simp only [compileAux]
    rcases ha : compileAux a i defs with ⟨ta,i₁,ds₁⟩
    rcases hb : compileAux b i₁ ds₁ with ⟨tb,i₂,ds₂⟩
    have aa := iha i defs
    have bb := ihb i₁ ds₁
    rw [ha] at aa
    rw [hb] at bb
    obtain ⟨sa,la,da,xa,ra⟩ := aa
    obtain ⟨sb,lb,db,xb,rb⟩ := bb
    have layout := la.append lb
    have cat : ds₂ = (code (sa ++ sb)).reverse ++ defs := by simp [code,da,db]
    rcases hp : peelS ta with ⟨k,base⟩
    have rebuild := peel_rebuild ta
    rw [hp] at rebuild
    change wrapS k base = ta at rebuild
    have xbase := (only_wrap k base).mp (rebuild ▸ xa)
    have common (q : Prog) (ok : ∀ s ∈ sa ++ sb, Installed q s.1 s.2)
        (x : Tm) (ρ : Env) (hx : ∀ v, Normal interp x v ↔ Normal q (ρ "x") v) (w) :
        Normal interp (interpret (.app (.con "Add") [a,b]) x) w ↔
        Sum (Normal q (wrapS k (base.inst ρ))) (Normal q (tb.inst ρ)) w := by
      rw [← inst_wrap,rebuild, contract_normal (int_add a b x),copy_normal (interp_copy _)]
      unfold Sum
      simp only [ra q (fun s hs => ok s (List.mem_append_left _ hs)) x ρ hx,
        rb q (fun s hs => ok s (List.mem_append_right _ hs)) x ρ hx]
    by_cases hz : base == atom "Z"
    · simp only [hz,ite_true]
      refine ⟨sa ++ sb,layout,cat,(only_wrap ..).mpr xb,?_⟩
      intro q ok x ρ hx w
      rw [inst_wrap,common q ok x ρ hx w,eq_of_beq hz]
      exact lift_sum k fun _ => sum_zero
    · simp only [hz,Bool.false_eq_true,ite_false,emitAddCopy]
      refine ⟨(sa ++ sb) ++ [(i₂,tb)],layout.append (layout_one ..),?_,?_,?_⟩
      · simp [code,rules,emitAddCopy] at cat ⊢
        exact cat
      · apply (only_wrap ..).mpr
        simp only [OnlyX,call,Tm.vars,Tm.varsArgs,vars_params,List.mem_append]
        exact fun z h => h.elim (xbase z) (fun hz => xb z ((fv_iff ..).mp hz))
      · intro q ok x ρ hx w
        have inst := ok (i₂,tb) (by simp)
        rw [common q (fun s hs => ok s (List.mem_append_left _ hs)) x ρ hx w,inst_wrap]
        apply lift_sum
        intro u
        simpa only [call,Tm.inst,Tm.instArgs,actuals] using
          (copy_normal (a := base.inst ρ) (w := u) (emitted_copy inst xb ρ)).symm

/-- Different suspended input terms are allowed on the two sides. Only their complete
    values matter, since every successful addition consumes a complete unary left spine. -/
theorem compileInterp_related {e : Tm} (he : IsExpr e) (x : Tm) (σ : Subst)
    (input : ∀ u, Evaluates interp x u ↔ Evaluates (compileInterp e).1 (σ.read "x") u) (w : Tm) :
    Evaluates interp (call "int" [e,x]) w ↔
      Evaluates (compileInterp e).1 ((compileInterp e).2.subst σ) w := by
  have h := fragment he 0 []
  unfold compileInterp at *
  rcases hc : compileAux e 0 [] with ⟨t,j,ds⟩
  rw [hc] at h input
  obtain ⟨ss,ls,hd,_,sem⟩ := h
  simp only [List.append_nil] at hd
  subst ds
  simp only [List.reverse_reverse] at *
  rw [← normal_iff_evaluates,← normal_iff_evaluates,← Tm.inst_read]
  exact sem _ (fun s hs => code_installed ss ls.unique hs) x σ.read
    (fun u => normal_iff_evaluates.trans ((input u).trans normal_iff_evaluates.symm)) w

/-- The same closing-value contract as the supercompiler's preservation question. -/
theorem compileInterp_preserves {e : Tm} (he : IsExpr e) (σ : Subst) (w : Tm)
    (cl : Closes σ (call "int" [e,v "x"])) :
    Evaluates interp ((call "int" [e,v "x"]).subst σ) w ↔
      Evaluates (compileInterp e).1 ((compileInterp e).2.subst σ) w := by
  obtain ⟨u,lookup,val⟩ := cl "x" ((fv_iff ..).mpr (by simp [call,v,Tm.vars,Tm.varsArgs]))
  have eq : σ.read "x" = u := by simp [Subst.read,lookup]
  rw [← Tm.inst_read]
  change Evaluates interp (call "int" [e.inst σ.read,σ.read "x"]) w ↔ _
  rw [expr_inst he]
  apply compileInterp_related he
  rw [eq]
  exact fun _ => ⟨Sim.evaluates (value_sim val),Sim.evaluates (value_sim val)⟩

/-- A closed computation can call an interpreter function that has been eliminated. -/
theorem closed_thunk_counterexample :
    ∃ e x w, IsExpr e ∧ x.fv = [] ∧ Evaluates interp (interpret e x) w ∧
      ¬ Evaluates (compileInterp e).1 ((compileInterp e).2.subst [("x",x)]) w := by
  let x := interpret (.app (.con "Lit") [atom "Z"]) (atom "A")
  refine ⟨atom "X",x,atom "Z",.varX,rfl,⟨5,rfl⟩,?_⟩
  rintro ⟨n,hn⟩
  obtain ⟨_,_,_,_,he,_,_⟩ := normal_head.mp (normal_of_eval hn)
  exact no_head_of_missing (p := []) (f := "int") rfl he

private theorem normal_con (ps : Pairs (Normal p) xs ys) :
    Normal p (.app (.con c) xs) (.app (.con c) ys) :=
  normal_head.mpr ⟨_,_,_,_,.con,rfl,ps⟩

private theorem core_quote_num (hn : IsNum n) :
    Normal compilerCore (call "cQuoteNum" [n]) (quoteTm n) := by
  induction hn with
  | zero => exact normal_of_eval (n := 6) rfl
  | @succ n _ ih =>
    apply (contract_normal (contract_g (p := compilerCore) (f := "cQuoteNum")
      (d := "S") (ds := [n]) (rs := []) rfl rfl)).mpr
    apply normal_con
    exact .cons (normal_of_eval (n := 7) rfl)
      (.cons (normal_con (.cons ih (.cons (normal_con .nil) .nil))) .nil)

/-- The object-language compiler returns the exact quotation on every literal. -/
theorem compilerCore_literal (hn : IsNum n) :
    Evaluates compilerCore (call "compileTop" [.app (.con "Lit") [n]])
      (quoteOut (some (compileInterp (.app (.con "Lit") [n])))) := by
  apply Normal.evaluates
  let lit := Tm.app (.con "Lit") [n]
  apply (contract_normal (contract_f (p := compilerCore) (f := "compileTop") (as := [lit]) rfl)).mpr
  have inner := contract_g (p := compilerCore) (f := "cComp") (d := "Lit") (ds := [n])
    (rs := [atom "BZ",nil]) rfl (u := .app (.con "Triple") [call "cQuoteNum" [n],atom "BZ",nil]) rfl
  apply (contract_normal ((Frame.g "cFinish" []).contract (p := compilerCore) rfl inner)).mpr
  apply (contract_normal (contract_g (p := compilerCore) (f := "cFinish") (d := "Triple")
    (ds := [call "cQuoteNum" [n],atom "BZ",nil]) (rs := []) rfl rfl)).mpr
  apply normal_con
  exact .cons (normal_con (.cons (normal_of_eval (n := 6) rfl) (.cons (core_quote_num hn) .nil))) .nil

private theorem eval_unique {p : Prog} {s u v : Tm}
    (h : Evaluates p s u) (h' : Evaluates p s v) : u = v := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := h'
  obtain ⟨⟨_,i⟩,h₁,rfl⟩ := Option.map_eq_some_iff.mp hn
  obtain ⟨⟨_,j⟩,h₂,rfl⟩ := Option.map_eq_some_iff.mp hm
  have e := Need.reference_mono (q := (.normal,s)) (Nat.le_max_left n m) h₁
  rw [Need.reference_mono (q := (.normal,s)) (Nat.le_max_right n m) h₂] at e
  cases e; rfl

private def dynamicExpr := Tm.app (.con "Add") [atom "X",.app (.con "Lit") [atom "Z"]]
private def coreResult : Prog × Tm :=
  ([⟨"_g0",some ("Z",[]),[],atom "Z"⟩,
    ⟨"_g0",some ("S",["_0"]),[],succT (call "_g0" [v "_0"])⟩],call "_g0" [v "x"])

set_option maxRecDepth 8192 in
/-- The object code emits FnG/GenV names. The Lean compiler emits _c/_m names.
    Their first dynamic copy already distinguishes the literal quotations. -/
theorem compilerCore_names :
    IsExpr dynamicExpr ∧
    Evaluates compilerCore (call "compileTop" [dynamicExpr]) (quoteOut (some coreResult)) ∧
    (coreResult.1.map (canonRule [("_g0","_c0")]), renameFnsTm [("_g0","_c0")] coreResult.2) =
      ((compileInterp dynamicExpr).1.map (canonRule []), (compileInterp dynamicExpr).2) ∧
    ¬ Evaluates compilerCore (call "compileTop" [dynamicExpr]) (quoteOut (some (compileInterp dynamicExpr))) := by
  have run : Evaluates compilerCore (call "compileTop" [dynamicExpr]) (quoteOut (some coreResult)) :=
    by
      have agrees : (eval 100 compilerCore (call "compileTop" [dynamicExpr])).any
          (· == quoteOut (some coreResult)) := by decide +kernel
      cases eq : eval 100 compilerCore (call "compileTop" [dynamicExpr]) with
      | none => rw [eq] at agrees; contradiction
      | some u => rw [eq] at agrees; exact ⟨100,eq.trans (congrArg some (eq_of_beq agrees))⟩
  refine ⟨.add .varX (.lit .zero),run,rfl,fun h => ?_⟩
  have sep : (quoteOut (some coreResult) == quoteOut (some (compileInterp dynamicExpr))) = false :=
    by decide +kernel
  rw [← eval_unique run h,beq_self_eq_true] at sep
  contradiction

#print axioms compileInterp_related
#print axioms compileInterp_preserves
#print axioms compilerCore_literal
#print axioms compilerCore_names

end CompilerSound
end Turchin
