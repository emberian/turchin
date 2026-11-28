import Turchin.Reduction

namespace Turchin

@[simp] theorem substList_length (σ : Subst) (xs) : (Tm.substList σ xs).length = xs.length := by
  induction xs <;> simp_all [Tm.substList]

theorem no_head_of_missing (missing : p.first f = none) : ¬ HeadEval p (call f as) c cs k := by
  intro he
  cases he with
  | fn h _ => simp [fBody,missing] at h
  | gn h _ _ _ => simp [isG,missing] at h

theorem isG_has_clause (h : isG p f) : p.clauses f ≠ [] := by
  unfold isG at h
  cases hr : p.first f <;> simp [hr] at h
  rename_i r
  have hm := List.mem_of_find?_eq_some hr
  have hn := List.find?_some (p := fun r : Rule => r.name == f) hr
  have mem : r ∈ p.clauses f := List.mem_filter.mpr ⟨hm,by simp [hn,h]⟩
  intro he
  rw [he] at mem
  contradiction

def Step.live : Step → Prop
  | .transient .. | .caseVar .. | .ifEq .. => True
  | _ => False

/-- Sufficient context depth. This also covers a residual program in which all
    function names of the copied fragment are missing. Actuals may be suspended calls. -/
theorem drive_live_of_head (p q : Prog) (seed depth : Nat) (t : Tm) (σ : Subst)
    (enough : t.size ≤ depth) (hc : isCall t = true)
    (program : q = p ∨ ∀ f ∈ t.names, q.first f = none)
    (ev : HeadEval q (t.subst σ) c cs k) : (drive p seed depth t).live := by
  unfold Step.live
  induction depth generalizing t c cs k with
  | zero =>
    cases t <;> simp [Tm.size] at enough
  | succ depth ih =>
    rcases t with x | ⟨hd,as⟩
    · contradiction
    cases hd with
    | con => contradiction
    | fn f =>
      have heq : q = p := program.elim id fun miss =>
        False.elim (no_head_of_missing (miss f (by simp [Tm.names])) ev)
      subst q
      simp only [drive,driveWith]
      cases as with
      | nil =>
        cases ev with
        | fn he _ =>
          simp only [fBody] at he
          cases hr : p.first f <;> simp [hr] at he
          obtain ⟨⟨hp,hl⟩,_⟩ := he
          simp [hp,hl]
      | cons a rest =>
        cases ev with
        | fn he _ =>
          simp only [fBody] at he
          cases hr : p.first f <;> simp [hr] at he
          obtain ⟨⟨hp,hl⟩,_⟩ := he
          simp [hp,hl]
        | @gn _ _ tag _ _ _ _ _ _ _ hg ha hb _ =>
          simp only [isG] at hg
          cases hr : p.first f <;> simp [hr] at hg
          rename_i r
          cases hp : r.pat <;> simp [hp] at hg
          simp only [hp]
          cases a with
          | var => trivial
          | app h xs =>
            cases h with
            | con d =>
              cases ha
              simp only [gBody] at hb
              cases hc : p.clause f tag <;> simp [hc] at hb
              rename_i rule
              rcases rule with ⟨name,_ | ⟨j,ys⟩,ps,body⟩ <;> try contradiction
              simp at hb
              simp [hc,hb.1.1,hb.1.2]
            | fn | ifEq =>
              have live := ih (t := .app _ xs) (by
                simp [Tm.size,Tm.sizeList] at enough ⊢; omega) rfl (.inl rfl) ha
              split at live <;> simp_all [Step.plug]
    | ifEq =>
      match as with
      | [a,b,t,e] =>
        simp only [drive,driveWith]
        have narrow (z : Tm) (hz : ∀ w ∈ z.names, w ∈ (Tm.app .ifEq [a,b,t,e]).names) :
            q = p ∨ ∀ f ∈ z.names, q.first f = none :=
          program.imp_right fun h f hf => h f (hz f hf)
        have pa := narrow a (by intro w hw; simp [Tm.names,Tm.namesList,hw])
        have pb := narrow b (by intro w hw; simp [Tm.names,Tm.namesList,hw])
        cases a with
        | var x => cases b with
          | var => trivial
          | app h xs => cases h <;> cases xs <;> trivial
        | app h xs =>
          cases h with
          | fn | ifEq =>
            cases ev <;>
              (have live := ih (t := .app _ xs) (by
                 simp [Tm.size,Tm.sizeList] at enough ⊢; omega) rfl pa (by assumption)
               split at live <;> simp_all [drive,Step.plug,isCall])
          | con d =>
            cases xs with
            | cons => trivial
            | nil =>
              cases b with
              | var => trivial
              | app h ys =>
                cases h with
                | con => trivial
                | fn | ifEq =>
                  cases ev with
                  | eqOther ha _ => cases ha
                  | eqAtom ha hb _ =>
                    have live := ih (t := .app _ ys) (by
                      simp [Tm.size,Tm.sizeList] at enough ⊢; omega) rfl pb hb
                    split at live <;> simp_all [drive,Step.plug,isCall]
      | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => cases ev

/-- Increasing the context-depth budget past the size of the configuration cannot
    change even an unsuccessful driving step. Each descent is into a proper operand. -/
theorem drive_saturated (p seed) (t : Tm) {i j : Nat} (hi : t.size ≤ i) (hj : t.size ≤ j) :
    driveWith mode p seed i t = driveWith mode p seed j t := by
  induction i generalizing j t with
  | zero => cases t <;> simp [Tm.size] at hi
  | succ i ih =>
    cases j with
    | zero => cases t <;> simp [Tm.size] at hj
    | succ j =>
      cases t with
      | var => rfl
      | app hd as =>
        cases hd with
        | con => rfl
        | fn f =>
          simp only [driveWith]
          cases p.first f with
          | none => rfl
          | some r =>
            cases hp : r.pat with
            | none => simp [hp]
            | some pat =>
              simp only [hp]
              cases as with
              | nil => rfl
              | cons a rs =>
                cases a with
                | var => rfl
                | app h xs =>
                  cases h <;> try rfl
                  all_goals
                    apply congrArg (Step.plug (.fn f) [] rs)
                    apply ih <;> simp [Tm.size,Tm.sizeList] at hi hj ⊢ <;> omega
        | ifEq =>
          match as with
          | [a,b,t,e] =>
            simp only [driveWith]
            have eqA := ih (t := a) (j := j) (by simp [Tm.size,Tm.sizeList] at hi; omega)
              (by simp [Tm.size,Tm.sizeList] at hj; omega)
            have eqB := ih (t := b) (j := j) (by simp [Tm.size,Tm.sizeList] at hi; omega)
              (by simp [Tm.size,Tm.sizeList] at hj; omega)
            rw [eqA,eqB]
          | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => rfl

end Turchin
