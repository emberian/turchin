import Turchin.Graph
import Turchin.Drive

namespace Turchin.Graph

private def pairsEvidence {R : Tm → Tm → Prop} (f : ∀ a b, Evidence (R a b)) :
    (as bs : List Tm) → Evidence (Pairs R as bs)
  | [],[] => some ⟨.nil⟩
  | a::as,b::bs => show Option _ from do
    let h ← f a b
    let hs ← pairsEvidence f as bs
    return ⟨.cons h.down hs.down⟩
  | _,_ => none

abbrev PlainProver (p q : Prog) (g : Graph) :=
  ∀ (paid : Bool) (s t : Tm), Evidence (Claim p q g paid s t)

abbrev Prover (p q : Prog) (g : Graph) :=
  ∀ (fs : List Fact) (paid : Bool) (s t : Tm), Evidence (ClaimF fs p q g paid s t)

private def foldTo (next : PlainProver p q g) (s t : Tm) (z : {z // z ∈ g}) :
    Evidence (Claim p q g true s t) := show Option _ from do
  let m ← instanceOf s t z.val
  let args ← allEvidence m.keys (fun x => next true (m.lhs.read x) (m.rhs.read x))
  return ⟨instantiate m (back z.property) args.down⟩

private theorem lookup_env (xs : List String) (ρ : Env) (x : String) (hx : x ∈ xs) :
    ((xs.map (fun y => (y,ρ y))).lookup x) = some (ρ x) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    by_cases he : x = y
    · subst y; simp
    · simpa [List.lookup,beq_eq_false_iff_ne.mpr he] using ih (by simpa [he] using hx)

private theorem dead (hc : isCall s) (stuck : drive p 0 s.size s = .stuck) : Claim p q g paid s t := by
  intro n _ ρ _
  apply if_returns
  rintro ⟨c,xs,k,he⟩
  let σ : Subst := s.vars.map fun x => (x,ρ x)
  have eq : s.subst σ = s.inst ρ := by
    rw [← Tm.inst_read]
    exact s.inst_eq_on (fun x hx => by simp [σ,Subst.read,lookup_env _ _ _ hx])
  have live := drive_live_of_head p p 0 s.size s σ (Nat.le_refl _) hc (.inl rfl) (eq ▸ he)
  rw [stuck] at live
  exact False.elim live

/-- Search depth bounds validation work. A conjectured instance must match both
    terms and recursively validate every pair of actual arguments.

    `fs` lists the tests that failed on the way to this node. It is extended in the `no`
    branch of a test, kept across contractions on either side, and used to contract a
    repeated test without a partner on the other side (`decideL`, `decideR`). Every other
    rule starts its premises with no facts. -/
def prove (p q : Prog) (g : Graph) (origLeft : Bool) : Nat → Prover p q g
  | 0, _, _, _, _ => none
  | fuel+1, fs, paid, s, t => show Option _ from do
    let next := prove p q g origLeft fuel
    let plain : PlainProver p q g := fun paid s t =>
      (next [] paid s t).map fun h => ⟨h.down.to_claim⟩
    match es : s, et : t with
    | .var x,.var y =>
      if h : x = y then return ⟨.of_claim (by rw [es,et,← h]; exact var_same x)⟩ else none
    | .app (.con c) as,.app (.con d) bs =>
      if h : c = d then
        let ps ← pairsEvidence (plain paid) as bs
        return ⟨.of_claim (by rw [es,et,← h]; exact constructors ps.down.length_eq ps.down)⟩
      else none
    | _,_ =>
      if hp : paid = true then
        if let some result := g.attach.findSome? (foldTo plain s t) then
          return ⟨.of_claim (hp ▸ result.down)⟩
      let a ← site p s
      let b ← site q t
      let ra := a.reduce
      let rb := b.reduce
      if origLeft then
        if let some u := ra then
          let h ← next fs true u.val t
          return ⟨leftF u h.down⟩
      if let some u := rb then
        if !(u.val == t) then
          let h ← next fs paid s u.val
          return ⟨rightF u h.down⟩
      if let some u := ra then
        let h ← next fs true u.val t
        return ⟨leftF u h.down⟩
      if let some l := asTest a then
        if let some m := findFact l.x l.operand fs then
          let h ← next fs true l.no t
          return ⟨decideL l m.down h.down⟩
      if let some r := asTest b then
        if let some m := findFact r.x r.operand fs then
          let h ← next fs paid s r.no
          return ⟨decideR r m.down h.down⟩
      if let some l := asTest a then
        if let some r := asTest b then
          if hx : l.x = r.x then
            if hb : l.operand == r.operand then
              let yes ← (if possible : mayBeAtom l.operand then
                (plain true l.yes r.yes).map (fun he => ⟨fun _ => he.down⟩)
                else some ⟨fun h => False.elim (possible h)⟩ :
                Evidence (mayBeAtom l.operand → Claim p q g true l.yes r.yes))
              let no ← next ((l.x,l.operand) :: fs) true l.no r.no
              return ⟨testF l r hx (eq_of_beq hb) yes.down no.down⟩
      if let some cv := caseCover p s t a fuel then
        let hs ← allEvidence cv.goals (fun z => plain paid z.1 z.2)
        return ⟨.of_claim (cover cv hs.down)⟩
      if hc : isCall s then
        match h : drive p 0 s.size s with
        | .stuck => return ⟨.of_claim (dead hc h)⟩
        | _ => pure ()
      match es : s, et : t with
      | .app .ifEq [a,b,c,d],.app .ifEq [w,x,y,z] =>
        let ha ← plain paid a w
        let hb ← plain paid b x
        let hc ← plain paid c y
        let hd ← plain paid d z
        return ⟨.of_claim (by rw [es,et]; exact tests ha.down hb.down hc.down hd.down)⟩
      | _,_ => none

def certify (fuel : Nat) (p q : Prog) (g : Graph) (origLeft : Bool) :
    Evidence (∀ z ∈ g, ∀ n, NodeOK p q n z.1 z.2) := show Option _ from do
  let h ← allEvidence g (fun z =>
    (prove p q g origLeft fuel [] false z.1 z.2).map fun h => ⟨h.down.to_claim⟩)
  return ⟨close h.down⟩

end Turchin.Graph

namespace Turchin

/-- Untrusted hints. A name and its formals give the residual side of each conjectured equation. -/
def Entry.goal (e : Entry) : GoalPair := (e.term,call e.fname (e.params.map .var))

def checkGraph (fuel : Nat) (p : Prog) (s : Tm) (q : Prog) (t : Tm) (hints : List GoalPair) : Bool :=
  let g := (s,t)::hints
  t.vars.all (fun x => s.vars.contains x) &&
    (Graph.certify fuel p q g true).isSome && (Graph.certify fuel q p (g.map Prod.swap) false).isSome

mutual
  private theorem fvAcc_mem (t : Tm) (xs : List String) (z) :
      z ∈ t.fvAcc xs ↔ z ∈ xs ∨ z ∈ t.vars := by
    cases t with
    | var x =>
      simp only [Tm.fvAcc,Tm.vars]
      split <;> simp_all
    | app h as => exact fvAccArgs_mem as xs z
  private theorem fvAccArgs_mem (as : List Tm) (xs : List String) (z) :
      z ∈ Tm.fvAccList as xs ↔ z ∈ xs ∨ z ∈ Tm.varsArgs as := by
    cases as with
    | nil => simp [Tm.fvAccList,Tm.varsArgs]
    | cons a as => simp [Tm.fvAccList,Tm.varsArgs,fvAccArgs_mem,fvAcc_mem,or_assoc]
end

mutual
  private theorem data_of_value (u : Tm) (hu : u.isValue) : PartialData u := by
    match u with
    | .app (.con c) as => exact .con (data_of_values as hu)
    | .var _ | .app (.fn _) _ | .app .ifEq _ => contradiction
  private theorem data_of_values (as : List Tm) (h : Tm.isValueList as) :
      ∀ u ∈ as, PartialData u := by
    cases as with
    | nil => simp
    | cons a as =>
      simp only [Tm.isValueList,Bool.and_eq_true] at h
      simpa using And.intro (data_of_value a h.1) (data_of_values as h.2)
end

theorem checkGraph_sound {fuel p s q t hints} (ok : checkGraph fuel p s q t hints)
    (σ : Subst) (v : Tm) (cl : Closes σ s) :
    Evaluates p (s.subst σ) v ↔ Evaluates q (t.subst σ) v := by
  simp only [checkGraph,Bool.and_eq_true,Option.isSome_iff_exists] at ok
  obtain ⟨⟨subset,⟨l,_⟩⟩,⟨r,_⟩⟩ := ok
  let ρ : Env := fun x => if x ∈ s.vars then σ.read x else .var x
  have pureEnv (x) : PartialData (ρ x) := by
    dsimp [ρ]
    split
    · rename_i hx
      obtain ⟨u,hu,hv⟩ := cl x (by simpa [Tm.fv,fvAcc_mem] using hx)
      simpa [Subst.read,hu] using data_of_value u hv
    · exact .hole
  have heq (u : Tm) (hs : ∀ x ∈ u.vars, x ∈ s.vars) : u.subst σ = u.inst ρ := by
    rw [← Tm.inst_read]
    exact u.inst_eq_on (fun x hx => by simp [ρ,hs x hx])
  rw [heq s (fun _ => id),heq t (by simpa using subset)]
  constructor
  · exact Sim.evaluates (fun n => l.down (s,t) (by simp) n ρ pureEnv)
  · exact Sim.evaluates (fun n => r.down (t,s) (by simp) n ρ pureEnv)

/-- Run the compiler and retain its candidate node equations. The checker accepts
    arbitrary hints and derives all semantic facts independently. -/
def compileWithGraph (fuel : Nat) (p : Prog) (s : Tm) (dynamicTests := true) :
    Option (Prog × Tm × List GoalPair) :=
  match (sc p fuel [] s).run { dynamicTests } with
  | .ok (r,st) => some (st.defs.reverse,r,st.entries.map Entry.goal)
  | .error _ => none

theorem compileWithGraph_original (fuel p s) :
    (compileWithGraph fuel p s false).map (fun (q,t,_) => (q,t)) = supercompile fuel p s := by
  unfold compileWithGraph supercompile
  cases (sc p fuel [] s).run {} <;> rfl

theorem compileWithGraph_fixed (fuel p s) :
    (compileWithGraph fuel p s true).map (fun (q,t,_) => (q,t)) = supercompileFixed fuel p s := by
  unfold compileWithGraph supercompileFixed
  cases (sc p fuel [] s).run {dynamicTests := true} <;> rfl

def checkedCompile (fuel checkFuel : Nat) (p : Prog) (s : Tm) : Option (Prog × Tm) := do
  let (q,t,g) ← compileWithGraph fuel p s
  if checkGraph checkFuel p s q t g then return (q,t) else none

theorem checkedCompile_preserves {fuel checkFuel p s q t}
    (ok : checkedCompile fuel checkFuel p s = some (q,t)) (σ v) (cl : Closes σ s) :
    Evaluates p (s.subst σ) v ↔ Evaluates q (t.subst σ) v := by
  obtain ⟨⟨q',t',g⟩,_,ho⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ho
  split at ho <;> try contradiction
  rename_i accept
  cases ho
  exact checkGraph_sound accept σ v cl

end Turchin
