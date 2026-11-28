import Turchin.Need

/-! Head reduction with a clock that counts contractions under demand contexts.
    This is the same count returned by `whnf`. -/
namespace Turchin

def fBody (p : Prog) (f : String) (as : List Tm) : Option Tm := do
  let r ← p.first f
  if r.pat.isNone && r.params.length == as.length then
    some (r.body.subst (r.params.zip as))
  else none

def isG (p : Prog) (f : String) : Bool := ((p.first f).bind Rule.pat).isSome

def gBody (p : Prog) (f c : String) (as rest : List Tm) : Option Tm := do
  let ⟨_, some (_,ys), ps, body⟩ ← p.clause f c | none
  if ys.length == as.length && ps.length == rest.length then
    some (body.subst (ys.zip as ++ ps.zip rest))
  else none

/-- Big-step head evaluation. Only contractions incur a cost. -/
inductive HeadEval (p : Prog) : Tm → String → List Tm → Nat → Prop where
  | con : HeadEval p (.app (.con c) as) c as 0
  | fn : fBody p f as = some u → HeadEval p u c cs k →
      HeadEval p (call f as) c cs (k+1)
  | gn : isG p f = true → HeadEval p a d ds i → gBody p f d ds rest = some u →
      HeadEval p u c cs k → HeadEval p (call f (a :: rest)) c cs (i+k+1)
  | eqAtom : HeadEval p a d [] i → HeadEval p b j bs k →
      HeadEval p (if sameAtom (atom d) (.app (.con j) bs) then t else e) c cs l →
      HeadEval p (.app .ifEq [a,b,t,e]) c cs (i+k+l+1)
  | eqOther : HeadEval p a d (x::xs) i → HeadEval p e c cs k →
      HeadEval p (.app .ifEq [a,b,t,e]) c cs (i+k+1)

namespace HeadEval

private theorem whnf_con {p t v k} (h : whnf n p t = some (v,k)) :
    ∃ c cs, v = .app (.con c) cs := by
  induction n generalizing t v k with
  | zero => contradiction
  | succ n ih =>
    cases t with
    | var => contradiction
    | app hd as =>
      cases hd with
      | con c => cases h; exact ⟨_,_,rfl⟩
      | fn f =>
        simp only [whnf] at h
        repeat' first | split at h | contradiction
        all_goals obtain ⟨⟨w,l⟩,hw,eq⟩ := Option.map_eq_some_iff.mp h; cases eq; exact ih hw
      | ifEq =>
        match as with
        | [a,b,t,e] =>
          simp only [whnf] at h
          repeat' first | split at h | contradiction
          all_goals obtain ⟨⟨w,l⟩,hw,eq⟩ := Option.map_eq_some_iff.mp h; cases eq; exact ih hw
        | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => contradiction

theorem of_whnf {n p t c cs k} (h : whnf n p t = some (.app (.con c) cs,k)) :
    HeadEval p t c cs k := by
  induction n generalizing t c cs k with
  | zero => contradiction
  | succ n ih =>
    cases t with
    | var => contradiction
    | app hd as =>
      cases hd with
      | con => cases h; constructor
      | fn f =>
        simp only [whnf] at h
        split at h <;> try contradiction
        rename_i r hr
        split at h
        · rename_i hp
          split at h <;> try contradiction
          rename_i len
          obtain ⟨⟨w,k⟩,hw,eq⟩ := Option.map_eq_some_iff.mp h
          cases eq
          exact .fn (by simp [fBody,hr,hp,eq_of_beq len]) (ih hw)
        · rename_i pat hp
          split at h <;> try contradiction
          split at h <;> try contradiction
          rename_i d ds i hd
          split at h <;> try contradiction
          rename_i name j ys ps body hg
          split at h <;> try contradiction
          rename_i len
          obtain ⟨⟨w,k⟩,hw,eq⟩ := Option.map_eq_some_iff.mp h
          cases eq
          exact .gn (by simp [isG,hr,hp]) (ih hd) (by simpa [gBody,hg] using (show _ ∧ _ from (Bool.and_eq_true_iff.mp len)) |> fun h => And.intro (eq_of_beq h.1) (eq_of_beq h.2)) (ih hw)
      | ifEq =>
        match as with
        | [a,b,t,e] =>
          simp only [whnf] at h
          split at h <;> try contradiction
          rename_i va i ha
          obtain ⟨d,ds,rfl⟩ := whnf_con ha
          cases ds with
          | nil =>
            simp only [isAtom, ite_true] at h
            split at h <;> try contradiction
            rename_i vb k hb
            obtain ⟨j,bs,rfl⟩ := whnf_con hb
            obtain ⟨⟨w,l⟩,hw,eq⟩ := Option.map_eq_some_iff.mp h
            cases eq
            exact .eqAtom (ih ha) (ih hb) (ih hw)
          | cons x xs =>
            simp only [isAtom, Bool.false_eq_true, ite_false] at h
            obtain ⟨⟨w,l⟩,hw,eq⟩ := Option.map_eq_some_iff.mp h
            cases eq
            exact .eqOther (ih ha) (ih hw)
        | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => contradiction

theorem to_whnf {p t c cs k} (h : HeadEval p t c cs k) :
    ∃ n, whnf n p t = some (.app (.con c) cs,k) := by
  induction h with
  | con => exact ⟨1,rfl⟩
  | @fn f as u c cs k he _ ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨n+1,?_⟩
    simp only [fBody] at he
    cases hr : p.first f <;> simp [hr] at he
    rcases he with ⟨⟨hp,len⟩,rfl⟩
    simp [call,whnf,hr,hp,len,hn]
  | @gn f a d ds i rest u c cs k hg _ he _ iha ihb =>
    obtain ⟨n,hn⟩ := iha
    obtain ⟨m,hm⟩ := ihb
    have ha := Need.reference_mono (q := (.head,_)) (Nat.le_max_left n m) hn
    have hb := Need.reference_mono (q := (.head,_)) (Nat.le_max_right n m) hm
    simp only [Need.reference] at ha hb
    refine ⟨max n m + 1,?_⟩
    simp only [isG] at hg
    cases hr : p.first f <;> simp [hr] at hg
    rename_i firstRule
    cases hp : firstRule.pat <;> simp [hp] at hg
    simp only [gBody] at he
    cases hc : p.clause f d <;> simp [hc] at he
    rename_i r
    rcases r with ⟨name,_ | ⟨j,ys⟩,ps,body⟩ <;> try contradiction
    simp at he
    rcases he with ⟨⟨len,arity⟩,rfl⟩
    simp [call,whnf,hr,hp,ha,hc,len,arity,hb]
  | eqOther _ _ iha ihe =>
    obtain ⟨n,hn⟩ := iha
    obtain ⟨m,hm⟩ := ihe
    have ha := Need.reference_mono (q := (.head,_)) (Nat.le_max_left n m) hn
    have hb := Need.reference_mono (q := (.head,_)) (Nat.le_max_right n m) hm
    simp only [Need.reference] at ha hb
    exact ⟨max n m + 1,by simp [whnf,ha,isAtom,hb]⟩
  | eqAtom _ _ _ iha ihb ihs =>
    obtain ⟨n,hn⟩ := iha
    obtain ⟨m,hm⟩ := ihb
    obtain ⟨l,hl⟩ := ihs
    let fuel := max (max n m) l
    have ha := Need.reference_mono (q := (.head,_)) (j := fuel) (by dsimp [fuel]; omega) hn
    have hb := Need.reference_mono (q := (.head,_)) (j := fuel) (by dsimp [fuel]; omega) hm
    have hs := Need.reference_mono (q := (.head,_)) (j := fuel) (by dsimp [fuel]; omega) hl
    simp only [Need.reference] at ha hb hs
    simp only [atom] at hs
    exact ⟨fuel+1,by simp [whnf,ha,hb,isAtom]; exact hs⟩

end HeadEval
end Turchin
