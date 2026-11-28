import Turchin.Examples

/-! # What the translation validator does not cover (Q1)

Three separate things live here.

* `not_checkGraph_complete`: one run of the repaired driver (`guardProg`, `guardSource`) whose
  output `Check.checkGraph` rejects at every fuel and with every set of hints.
* `hoist_head`: moving an `ifEq` out of a stack of strict frames changes neither the head
  constructor nor the contraction count. It is a lemma about `HeadEval`. It is not a rule of
  `checkGraph`, and `checkGraph` is unchanged by this file.
* `driveSound` and `rewriteRules_preserves`: a small rewriter that returns each result with
  its proof of improvement. It contracts, hoists (by `hoist_head`) and folds to rules that
  already exist; it never splits on a variable and never creates a function, so it is not
  `Positive.sc` and proves nothing about `sc`'s output in general. `guard_preserves` uses it
  to settle the one rejected run.

Open, and stated as `Prop`s below: `PreservesFixed` (every successful run of the repaired
driver preserves meaning) and `CheckerCovers check` (a validator accepts every successful
run). A sound validator that covers every run would give `PreservesFixed`; adding the
hoisting rule to `checkGraph` makes it accept `guardSource`, and nothing here shows it would
then cover every run. -/

namespace Turchin

/-- Open: `Positive.Preserves` for the repaired driver. Neither proved nor refuted. -/
def PreservesFixed : Prop :=
  ∀ fuel p t q r, WellFormed p → Hygienic p t → supercompileFixed fuel p t = some (q,r) →
    ∀ σ v, Closes σ t → (Evaluates p (t.subst σ) v ↔ Evaluates q (r.subst σ) v)

namespace Completeness

/-- The strict g-frame surrounding the dynamic test disappears when the test is hoisted. -/
def guardProg : Prog :=
  [⟨"f",none,[],atom "A"⟩,⟨"g",some ("T",[]),[],atom "Y"⟩,⟨"g",some ("E",[]),[],atom "N"⟩]
def guardSource := call "g" [.app .ifEq [v "x",call "f" [],atom "T",atom "E"]]
def guardResidual := Tm.app .ifEq [v "x",atom "A",atom "Y",atom "N"]

theorem guard_wellFormed : WellFormed guardProg := by
  simp [WellFormed,guardProg,atom,Tm.fv,Tm.fvAcc,Tm.fvAccList] <;> decide
theorem guard_hygienic : Hygienic guardProg guardSource := by
  simp [Hygienic,guardProg,guardSource,v,call,atom,Tm.names,Tm.namesList,reserved] <;> decide
theorem guard_compiled : compileWithGraph 6 guardProg guardSource = some ([],guardResidual,[]) := rfl

/-- At the unpaid root the source has no static contraction, no stable test site, and no
    g-case on a variable. The two outer heads differ, so structural test congruence also fails. -/
theorem guard_rejected (fuel : Nat) (hints : List GoalPair) :
    checkGraph fuel guardProg guardSource [] guardResidual hints = false := by
  cases fuel <;> rfl

/-- A validator covers the repaired driver if it accepts every successful run on a
    well-formed, hygienic input at some search depth and with some hints. -/
def CheckerCovers (check : Nat → Prog → Tm → Prog → Tm → List GoalPair → Bool) : Prop :=
  ∀ n p t q r g, WellFormed p → Hygienic p t →
    compileWithGraph n p t = some (q,r,g) →
    ∃ fuel hints, check fuel p t q r hints = true

/-- No choice of search depth or additional graph equations can validate every fixed run
    using the existing Boolean checker. The witness is the single run `guard_compiled`. -/
theorem not_checkGraph_complete : ¬ CheckerCovers checkGraph := by
  intro h
  obtain ⟨fuel,hints,ok⟩ := h 6 _ _ _ _ _ guard_wellFormed guard_hygienic guard_compiled
  rw [guard_rejected] at ok
  contradiction


/-- Improvement is measured in the program in which the driving and folding equations
    were derived. The other direction reflects every finite observation. -/
structure Improves (p : Prog) (s t : Tm) : Prop where
  forward : ∀ ρ n, Sim true p p n (s.inst ρ) (t.inst ρ)
  backward : ∀ ρ n, Sim false p p n (t.inst ρ) (s.inst ρ)

private theorem Improves.id (s : Tm) : Improves p s s :=
  ⟨fun _ _ => Sim.refl ..,fun _ _ => Sim.refl ..⟩

private theorem Improves.seq (a : Improves p s t) (b : Improves p t u) : Improves p s u :=
  ⟨fun ρ n => Sim.pre (a.forward ρ n) (b.forward ρ n),
   fun ρ n => Sim.post (b.backward ρ n) (a.backward ρ)⟩

private theorem Improves.app (h : Pairs (Improves p) xs ys) : Improves p (.app hd xs) (.app hd ys) := by
  constructor <;> intro ρ n <;> apply Sim.compatible <;> rw [Tm.instArgs_map,Tm.instArgs_map]
  · induction h with
    | nil => constructor
    | cons a _ ih => exact .cons (a.forward ρ n) ih
  · induction h with
    | nil => constructor
    | cons a _ ih => exact .cons (a.backward ρ n) ih

private theorem ImprovingStep (h : Reduct p s) : Improves p s h.val := by
  constructor
  · intro ρ n
    cases n with
    | zero => simp [Sim]
    | succ n =>
      rw [Sim]; intro c xs k he hk
      obtain ⟨j,rfl,hj⟩ := (h.property ρ ..).mp he
      exact ⟨xs,j,hj,by omega,Pairs.refl (Sim.refl true p _) xs⟩
  · exact fun ρ n => (h.property ρ).right (Sim.refl false p n _)

/-- Rewriting the bodies of mutually recursive functions requires the cost bound. A
    body may call any of the rewritten functions, including itself. -/
private structure RuleRel (p q : Prog) (a b : Rule) : Prop where
  name : a.name = b.name
  pat : a.pat = b.pat
  params : a.params = b.params
  body : ∀ n, Compatible (Sim false p q n) → NodeOK p q n a.body b.body

private theorem find_related (rs : Pairs (RuleRel p q) xs ys) (test : Rule → Bool)
    (invar : ∀ a b, RuleRel p q a b → test a = test b) (h : xs.find? test = some a) :
    ∃ b, ys.find? test = some b ∧ RuleRel p q a b := by
  induction rs with
  | nil => contradiction
  | @cons x y xs ys hr _ ih =>
    cases hx : test x
    · have hy := (invar x y hr).symm.trans hx
      simp [hx] at h
      simpa [List.find?_cons,hy] using ih h
    · have hy := (invar x y hr).symm.trans hx
      simp [hx] at h
      subst a; exact ⟨y,by simp [hy],hr⟩

private theorem pair_reads (ps : Pairs R as bs) (xs : List String)
    (tail : ∀ x, R (σ.read x) (τ.read x)) : ∀ x,
      R (Subst.read (xs.zip as ++ σ) x) (Subst.read (xs.zip bs ++ τ) x) := by
  intro x
  induction ps generalizing xs with
  | nil => simpa using tail x
  | cons h _ ih =>
    cases xs with
    | nil => simpa using tail x
    | cons y ys =>
      by_cases eq : x = y
      · subst y; simpa [Subst.read,List.lookup] using h
      · simpa [Subst.read,List.lookup,beq_eq_false_iff_ne.mpr eq] using ih ys

private theorem free_hole (x : String) : Sim false p q n (.var x) (.var x) :=
  Graph.data_refl .hole p q n

private theorem f_related (all : Pairs (RuleRel p q) p q) (hom : Compatible (Sim false p q n))
    (ps : Pairs (Sim false p q n) as bs) (h : fBody p f as = some u) :
    ∃ w, fBody q f bs = some w ∧ Sim false p q n u w := by
  unfold fBody at h
  cases h₁ : p.first f <;> simp [h₁] at h
  obtain ⟨⟨pat,len⟩,rfl⟩ := h
  obtain ⟨b,h₂,rel⟩ := find_related all (·.name == f) (fun a b r => by rw [r.name]) h₁
  refine ⟨b.body.subst (b.params.zip bs),?_,?_⟩
  · simp [fBody,Prog.first,h₂,← rel.pat,← rel.params,pat,len,ps.length_eq]
  · rw [← Tm.inst_read,← Tm.inst_read]
    apply (rel.body n hom).instantiate
    simpa [rel.params] using pair_reads (σ := []) (τ := []) ps b.params (fun x => free_hole x)

private theorem g_related (all : Pairs (RuleRel p q) p q) (hom : Compatible (Sim false p q n))
    (fields : Pairs (Sim false p q n) cs ds) (args : Pairs (Sim false p q n) as bs)
    (h : gBody p f c cs as = some u) :
    ∃ w, gBody q f c ds bs = some w ∧ Sim false p q n u w := by
  unfold gBody at h
  cases h₁ : p.clause f c <;> simp [h₁] at h
  obtain ⟨b,h₂,rel⟩ := find_related all (fun r => r.name == f && r.pat.map Prod.fst == some c)
    (fun a b r => by rw [r.name,r.pat]) h₁
  rename_i a
  cases a with | mk name pat params body =>
    cases pat with
    | none => contradiction
    | some pat =>
      obtain ⟨tag,ys⟩ := pat
      simp at h
      obtain ⟨⟨len,arity⟩,rfl⟩ := h
      obtain ⟨bn,bp,bps,bb⟩ := b
      obtain ⟨_,rfl,rfl,hr⟩ := rel
      refine ⟨bb.subst (ys.zip ds ++ params.zip bs),?_,?_⟩
      · simp [gBody,Prog.clause,h₂,len,arity,fields.length_eq,args.length_eq]
      · rw [← Tm.inst_read,← Tm.inst_read]
        apply (hr n hom).instantiate
        apply pair_reads fields
        simpa using pair_reads (σ := []) (τ := []) args params (fun z => free_hole z)

private theorem program_compatible (all : Pairs (RuleRel p q) p q) (n : Nat) :
    Compatible (Sim false p q n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hd as bs ps
    cases n with
    | zero => simp [Sim]
    | succ n =>
      cases hd with
      | con => exact Sim.con ps
      | ifEq =>
        match as with
        | [a,b,t,e] =>
          cases ps with | cons ha ps =>
            cases ps with | cons hb ps =>
              cases ps with | cons ht ps =>
                cases ps with | cons he ps => cases ps; exact Sim.test ha hb ht he
        | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => rw [Sim]; intro _ _ _ he; cases he
      | fn f =>
        rw [Sim]; intro c cs k he hk
        cases he with
        | fn step child =>
          obtain ⟨w,step',hs⟩ := f_related all (ih n (by omega)) (ps.imp (Sim.mono (by omega))) step
          obtain ⟨xs,j,ht,_,hp⟩ := hs.expose child (by omega)
          exact ⟨_,_,.fn step' ht,by simp,hp.imp (Sim.mono (by omega))⟩
        | @gn _ _ d ds i _ u _ _ k hg ha step child =>
          have hg' : isG q f := by
            unfold isG at hg ⊢
            cases h₁ : p.first f <;> simp [h₁] at hg
            obtain ⟨b,h₂,rel⟩ := find_related all (·.name == f) (fun a b r => by rw [r.name]) h₁
            simpa [Prog.first,h₂,← rel.pat] using hg
          cases ps with
          | cons arg rest =>
            obtain ⟨xs,j,ht,_,hp⟩ := arg.expose ha (by omega)
            obtain ⟨w,step',hs⟩ := g_related all (ih _ (by omega)) hp (rest.imp (Sim.mono (by omega))) step
            obtain ⟨zs,l,hw,_,hz⟩ := hs.expose child (by omega)
            exact ⟨_,_,.gn hg' ht step' hw,by simp,hz.imp (Sim.mono (by omega))⟩

abbrev Improved (p : Prog) (s : Tm) := { t : Tm // Improves p s t }

private def rewriteRules (p : Prog) (opt : ∀ s, Improved p s) : Prog :=
  p.map fun r => {r with body := (opt r.body).val}

private theorem rewrites_related (opt : ∀ s, Improved p s) :
    let q := rewriteRules p opt
    Pairs (RuleRel p q) p q ∧ Pairs (RuleRel q p) q p := by
  let q := rewriteRules p opt
  have nodes (rs : Prog) :
      Pairs (RuleRel p q) rs (rs.map fun r => {r with body := (opt r.body).val}) ∧
      Pairs (RuleRel q p) (rs.map fun r => {r with body := (opt r.body).val}) rs := by
    induction rs with
    | nil => exact ⟨.nil,.nil⟩
    | cons r rs ih =>
      refine ⟨.cons ⟨rfl,rfl,rfl,?_⟩ ih.1,.cons ⟨rfl,rfl,rfl,?_⟩ ih.2⟩
      · intro n hom ρ hv
        exact Sim.pre ((opt r.body).property.forward ρ n)
          ((opt r.body).val.inst_compatible hom (fun x => Graph.data_refl (hv x) p q n))
      · intro n hom ρ hv
        exact Sim.post ((opt r.body).val.inst_compatible hom (fun x => Graph.data_refl (hv x) q p n))
          ((opt r.body).property.backward ρ)
  exact nodes p

/-- A demand context can charge the cost of its hole before resuming with the
    exposed constructor. This works for the right equality operand only in an atom frame. -/
private def Prefix (p : Prog) (i : Nat) (s t : Tm) :=
  ∀ c cs k, HeadEval p s c cs k ↔ ∃ j, k = i+j ∧ HeadEval p t c cs j

private theorem frame_prefix (fr : Frame) (valid : fr.valid p) (pay : Prefix p i a b) :
    Prefix p i (fr.plug a) (fr.plug b) := by
  intro c cs k
  cases fr with
  | g f rs =>
    change isG p f = true at valid
    constructor
    · intro ev; cases ev with
      | fn hs _ => rw [fBody_not_g hs] at valid; contradiction
      | gn hg ha st hc =>
        obtain ⟨j,rfl,h⟩ := (pay ..).mp ha
        exact ⟨_,by omega,.gn hg h st hc⟩
    · rintro ⟨j,rfl,ev⟩; cases ev with
      | fn hs _ => rw [fBody_not_g hs] at valid; contradiction
      | gn hg hb st hc =>
        simpa only [Frame.plug,Nat.add_assoc] using HeadEval.gn hg ((pay ..).mpr ⟨_,rfl,hb⟩) st hc
  | left b t e =>
    constructor
    · intro ev; cases ev with
      | eqAtom ha hb hs =>
        obtain ⟨_,rfl,h⟩ := (pay ..).mp ha
        exact ⟨_,by omega,.eqAtom h hb hs⟩
      | eqOther ha hs =>
        obtain ⟨_,rfl,h⟩ := (pay ..).mp ha
        exact ⟨_,by omega,.eqOther h hs⟩
    · rintro ⟨_,rfl,ev⟩; cases ev with
      | eqAtom hb he hs =>
        simpa only [Frame.plug,Nat.add_assoc] using HeadEval.eqAtom (t := t) (e := e)
          ((pay ..).mpr ⟨_,rfl,hb⟩) he hs
      | eqOther hb hs =>
        simpa only [Frame.plug,Nat.add_assoc] using HeadEval.eqOther (t := t) (b := b)
          ((pay ..).mpr ⟨_,rfl,hb⟩) hs
  | right d t e =>
    constructor
    · intro ev; cases ev with
      | eqOther ha _ => cases ha
      | eqAtom ha hb hs =>
        cases ha
        obtain ⟨_,rfl,h⟩ := (pay ..).mp hb
        exact ⟨_,by omega,.eqAtom .con h hs⟩
    · rintro ⟨_,rfl,ev⟩; cases ev with
      | eqOther ha _ => cases ha
      | eqAtom ha hb hs =>
        cases ha
        simpa only [Frame.plug,atom,Nat.zero_add,Nat.add_assoc] using HeadEval.eqAtom (t := t) (e := e)
          (.con (c := d)) ((pay ..).mpr ⟨_,rfl,hb⟩) hs

private theorem context_prefix (fs : Context) (valid : fs.all (Frame.valid p)) (pay : Prefix p i a b) :
    Prefix p i (fs.fill a) (fs.fill b) := by
  induction fs with
  | nil => exact pay
  | cons f fs ih =>
    obtain ⟨hf,hs⟩ := Bool.and_eq_true_iff.mp valid
    exact frame_prefix f hf (ih hs)

private inductive Outcome (p : Prog) (a b : Tm) : Bool → Nat → Prop where
  | other : HeadEval p a c (x::xs) i → Outcome p a b false (i+1)
  | atom : HeadEval p a c [] i → HeadEval p b d ds j →
      Outcome p a b (sameAtom (atom c) (.app (.con d) ds)) (i+j+1)

private abbrev test (a b t e : Tm) := Tm.app .ifEq [a,b,t,e]

private theorem test_elim (h : HeadEval p (test a b t e) c cs k) :
    ∃ flag i j, Outcome p a b flag i ∧ k = i+j ∧ HeadEval p (if flag then t else e) c cs j := by
  cases h with
  | eqAtom ha hb hs => exact ⟨_,_,_,.atom ha hb,by omega,hs⟩
  | eqOther ha hs => exact ⟨_,_,_,.other ha,by omega,hs⟩

private theorem Outcome.unique (l : Outcome p a b flag i) (r : Outcome p a b flag' j) :
    flag = flag' ∧ i = j := by
  cases l with
  | other ha =>
    cases r with
    | other hb => obtain ⟨_,_,rfl⟩ := ha.deterministic hb; exact ⟨rfl,rfl⟩
    | atom hb _ => obtain ⟨_,bad,_⟩ := ha.deterministic hb; cases bad
  | atom ha hb =>
    cases r with
    | other hc => obtain ⟨_,bad,_⟩ := ha.deterministic hc; cases bad
    | atom hc hd =>
      obtain ⟨rfl,_,rfl⟩ := ha.deterministic hc
      obtain ⟨rfl,rfl,rfl⟩ := hb.deterministic hd
      exact ⟨rfl,rfl⟩

private theorem test_prefix (out : Outcome p a b flag i) :
    Prefix p i (test a b t e) (if flag then t else e) := by
  intro c cs k; constructor
  · intro h
    obtain ⟨_,_,j,other,rfl,hs⟩ := test_elim h
    obtain ⟨rfl,rfl⟩ := out.unique other
    exact ⟨j,rfl,hs⟩
  · rintro ⟨_,rfl,h⟩
    cases out with
    | other ha => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using HeadEval.eqOther (b := b) (t := t) ha h
    | atom ha hb => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using HeadEval.eqAtom (t := t) (e := e) ha hb h

/-- Hoisting a test out of strict frames: same head constructor, same fields, same count. -/
theorem hoist_head (fs : Context) (valid : fs.all (Frame.valid p)) :
    HeadEval p (fs.fill (test a b t e)) c cs k ↔
      HeadEval p (test a b (fs.fill t) (fs.fill e)) c cs k := by
  constructor
  · intro h
    obtain ⟨_,_,_,ht⟩ := Context.demand fs valid ⟨_,_,_,h⟩
    obtain ⟨flag,i,_,out,_,_⟩ := test_elim ht
    have localStep := test_prefix (t := t) (e := e) out
    obtain ⟨j,eq,hj⟩ := (context_prefix fs valid localStep ..).mp h
    apply (test_prefix out ..).mpr
    exact ⟨j,eq,by cases flag <;> exact hj⟩
  · intro h
    obtain ⟨flag,i,j,out,eq,hj⟩ := test_elim h
    apply (context_prefix fs valid (test_prefix (t := t) (e := e) out) ..).mpr
    exact ⟨j,eq,by cases flag <;> exact hj⟩

private theorem same_heads (eq : ∀ c cs k, HeadEval p a c cs k ↔ HeadEval p b c cs k)
    (tight : Bool) (n : Nat) : Sim tight p p n a b := by
  cases n with
  | zero => simp [Sim]
  | succ n =>
    rw [Sim]; intro c cs k he _
    exact ⟨cs,k,(eq ..).mp he,by simp,Pairs.refl (Sim.refl tight p _) cs⟩

private def hoist (loc : Site p s) : Option (Improved p s) := do
  if loc.ctx.isEmpty then none else
  match hr : loc.redex with
  | .app .ifEq [a,b,t,e] =>
    let r := test a b (loc.ctx.fill t) (loc.ctx.fill e)
    have eq (ρ : Env) c cs k : HeadEval p (s.inst ρ) c cs k ↔ HeadEval p (r.inst ρ) c cs k := by
      rw [← loc.eqn,hr,Context.inst_fill]
      simpa only [r,test,Tm.inst,Tm.instArgs,Context.inst_fill] using
        hoist_head (p := p) (a := a.inst ρ) (b := b.inst ρ) (t := t.inst ρ) (e := e.inst ρ)
          (loc.ctx.map (Frame.inst ρ)) (by rw [Context.inst_valid]; exact loc.valid)
    return ⟨r,⟨fun ρ n => same_heads (eq ρ) true n,
      fun ρ n => same_heads (fun c cs k => (eq ρ c cs k).symm) false n⟩⟩
  | _ => none

private def improvedArgs (rec : ∀ t, Improved p t) :
    (xs : List Tm) → {ys : List Tm // Pairs (Improves p) xs ys}
  | [] => ⟨[],.nil⟩
  | a::as =>
    let tail := improvedArgs rec as
    ⟨(rec a).val :: tail.val,.cons (rec a).property tail.property⟩

/-- A fold may pay for the new f-call with the contraction immediately preceding it.
    Both open contractions must have literally the same contractum. -/
private def paidFold (p : Prog) (rules : Prog) (u : Reduct p s) : Option (Improved p s) :=
  rules.findSome? fun r => do
    let θ ← matchTm r.body u.val []
    let args := r.params.map θ.read
    let target := call r.name args
    let back ← redFn p r.name args
    if eq : back.val == u.val then
      have same (ρ : Env) c cs k : HeadEval p (s.inst ρ) c cs k ↔ HeadEval p (target.inst ρ) c cs k := by
        rw [u.property ρ,back.property ρ,eq_of_beq eq]
      return ⟨target,⟨fun ρ n => same_heads (same ρ) true n,
        fun ρ n => same_heads (fun c cs k => (same ρ c cs k).symm) false n⟩⟩
    else none

/-- Rewrite `s` inside the fixed program `p`: contract, hoist a test out of its demand
    context, or fold to one of the given rules `folds`; a whistle leaves the call in place
    and still rewrites its arguments. Every branch returns its local proof. There is no split
    on a variable and no new function, so this is not the driver `Positive.sc`. -/
def driveSound (p : Prog) (folds : Prog) : Nat → List Tm → (s : Tm) → Improved p s
  | 0, _, s => ⟨s,.id s⟩
  | n+1, hist, s =>
    let descend := fun (h : Head) (xs : List Tm) =>
      let args := improvedArgs (driveSound p folds n hist) xs
      (⟨Tm.app h args.val,Improves.app args.property⟩ : Improved p (.app h xs))
    match s with
    | .var x => ⟨.var x,.id _⟩
    | .app (.con c) xs => descend (.con c) xs
    | .app h xs =>
      let s := Tm.app h xs
      if hist.any (fun a => embed a s) then descend h xs else Id.run do
        if let some loc := site p s then
          if let some u := loc.reduce then
            if let some fold := paidFold p folds u then return fold
            let next := driveSound p folds n (s :: hist) u.val
            return ⟨next.val,(ImprovingStep u).seq next.property⟩
          if let some lifted := hoist loc then
            let next := driveSound p folds n (s :: hist) lifted.val
            return ⟨next.val,lifted.property.seq next.property⟩
        return descend h xs

private theorem changed_program (opt : ∀ s, Improved p s) (t : Tm) (ρ : Env) (w : Tm)
    (args : ∀ x n, Sim false p (rewriteRules p opt) n (ρ x) (ρ x))
    (back : ∀ x n, Sim false (rewriteRules p opt) p n (ρ x) (ρ x)) :
    Evaluates p (t.inst ρ) w ↔ Evaluates (rewriteRules p opt) ((opt t).val.inst ρ) w := by
  obtain ⟨fwd,rev⟩ := rewrites_related opt
  constructor
  · apply Sim.evaluates (b := false)
    exact fun n => Sim.pre ((opt t).property.forward ρ n)
      ((opt t).val.inst_compatible (program_compatible fwd n) (fun x => args x n))
  · apply Sim.evaluates (b := false)
    exact fun n => Sim.post ((opt t).val.inst_compatible (program_compatible rev n) (fun x => back x n))
      ((opt t).property.backward ρ)

/-- Simultaneous optimization preserves every term in the language, including
    arbitrary suspended arguments, since it preserves the whole program interface. -/
theorem rewriteRules_preserves (opt : ∀ s, Improved p s) (t : Tm) (σ : Subst) (w : Tm) :
    Evaluates p (t.subst σ) w ↔ Evaluates (rewriteRules p opt) ((opt t).val.subst σ) w := by
  rw [← Tm.inst_read,← Tm.inst_read]
  apply changed_program opt
  all_goals
    intro x n
    let a := σ.read x
    have ident : a.inst Tm.var = a := by
      change a.inst (Subst.read []) = _
      rw [Tm.inst_read]
      exact Tm.rec (motive_1 := fun t => t.subst [] = t)
        (motive_2 := fun xs => Tm.substList [] xs = xs)
        (fun _ => rfl) (fun _ _ ih => congrArg _ ih) rfl
        (fun _ _ ha hs => by simp [Tm.substList, ha, hs]) a
    change Sim false _ _ n a a
    rw [← ident]
    apply Tm.inst_compatible
    · first | exact program_compatible (rewrites_related opt).1 n | exact program_compatible (rewrites_related opt).2 n
    · exact fun x => free_hole x

private theorem improves_evaluates (h : Improves p s t) (σ : Subst) (w : Tm) :
    Evaluates p (s.subst σ) w ↔ Evaluates p (t.subst σ) w := by
  rw [← Tm.inst_read,← Tm.inst_read]
  exact ⟨Sim.evaluates (h.forward _),Sim.evaluates (h.backward _)⟩

/-- The one compiler run that `checkGraph` rejects is correct on every closing substitution. -/
theorem guard_preserves (σ : Subst) (w : Tm) (cl : Closes σ guardSource) :
    Evaluates guardProg (guardSource.subst σ) w ↔ Evaluates [] (guardResidual.subst σ) w := by
  have step := improves_evaluates (driveSound guardProg [] 6 [] guardSource).property σ w
  have out : (driveSound guardProg [] 6 [] guardSource).val = guardResidual := by
    apply eq_of_beq; decide +kernel
  rw [out] at step
  exact step.trans (checkGraph_sound (p := guardProg) (q := []) (s := guardResidual)
    (t := guardResidual) (fuel := 8) (hints := []) (by decide +kernel) σ w cl)

#print axioms not_checkGraph_complete
#print axioms guard_preserves
#print axioms rewriteRules_preserves

end Completeness
end Turchin
