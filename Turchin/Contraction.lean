import Turchin.Instantiation

namespace Turchin

def Contracts (p : Prog) (s t : Tm) : Prop := ∀ c xs k,
  HeadEval p s c xs k ↔ ∃ j, k = j+1 ∧ HeadEval p t c xs j

theorem fBody_not_g (he : fBody p f as = some u) : isG p f = false := by
  simp only [fBody] at he
  cases hr : p.first f <;> simp [hr] at he
  simp [isG,hr,he.1.1]

theorem contract_f (step : fBody p f as = some u) : Contracts p (call f as) u := by
  intro c xs k
  constructor
  · intro h
    cases h with
    | fn he child => rw [step] at he; cases he; exact ⟨_,by omega,child⟩
    | gn hg _ _ _ => rw [fBody_not_g step] at hg; contradiction
  · rintro ⟨j,rfl,h⟩; exact .fn step h

theorem contract_g (hg : isG p f = true) (step : gBody p f d ds rs = some u) :
    Contracts p (call f (.app (.con d) ds :: rs)) u := by
  intro c xs k
  constructor
  · intro h
    cases h with
    | fn he _ => rw [fBody_not_g he] at hg; contradiction
    | gn _ ha he child =>
      cases ha
      rw [step] at he
      cases he
      exact ⟨_,by omega,child⟩
  · rintro ⟨j,rfl,h⟩; simpa using HeadEval.gn hg .con step h

theorem contract_if_other :
    Contracts p (.app .ifEq [.app (.con d) (a::as),b,t,e]) e := by
  intro c xs k
  constructor
  · intro h; cases h with
    | eqAtom ha _ _ => cases ha
    | eqOther ha he => cases ha; exact ⟨_,by omega,he⟩
  · rintro ⟨j,rfl,h⟩; simpa using HeadEval.eqOther (c := c) (d := d) (x := a) (xs := as) (b := b) (t := t) .con h

theorem contract_if_atom :
    Contracts p (.app .ifEq [atom d,.app (.con f) fs,t,e])
      (if sameAtom (atom d) (.app (.con f) fs) then t else e) := by
  intro c xs k
  constructor
  · intro h; cases h with
    | eqAtom ha hb he => cases ha; cases hb; exact ⟨_,by omega,he⟩
    | eqOther ha _ => cases ha
  · rintro ⟨j,rfl,h⟩; simpa [atom] using HeadEval.eqAtom (d := d) (j := f) (bs := fs) (t := t) (e := e) .con .con h

inductive Frame where
  | g (f : String) (args : List Tm)
  | left (b t e : Tm)
  | right (d : String) (t e : Tm)
  deriving Repr

def Frame.plug : Frame → Tm → Tm
  | .g f rs, a => call f (a::rs)
  | .left b t e, a => .app .ifEq [a,b,t,e]
  | .right d t e, b => .app .ifEq [atom d,b,t,e]

def Frame.valid (p : Prog) : Frame → Bool
  | .g f _ => isG p f
  | _ => true

theorem Frame.contract (fr : Frame) (hf : fr.valid p) (step : Contracts p a b) :
    Contracts p (fr.plug a) (fr.plug b) := by
  intro c xs k
  cases fr with
  | g f rs =>
    change isG p f = true at hf
    constructor
    · intro h; cases h with
      | fn he _ => rw [fBody_not_g he] at hf; contradiction
      | gn hg ha he hr =>
        obtain ⟨i,rfl,hi⟩ := (step ..).mp ha
        exact ⟨_,by omega,.gn hg hi he hr⟩
    · rintro ⟨j,rfl,h⟩; cases h with
      | fn he _ => rw [fBody_not_g he] at hf; contradiction
      | gn hg ha he hr =>
        have h := (step ..).mpr ⟨_,rfl,ha⟩
        simpa [plug, atom, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using HeadEval.gn hg h he hr
  | left b t e =>
    constructor
    · intro h; cases h with
      | eqAtom ha hb hr =>
        obtain ⟨i,rfl,hi⟩ := (step ..).mp ha
        exact ⟨_,by omega,.eqAtom hi hb hr⟩
      | eqOther ha hr =>
        obtain ⟨i,rfl,hi⟩ := (step ..).mp ha
        exact ⟨_,by omega,.eqOther hi hr⟩
    · rintro ⟨j,rfl,h⟩; cases h with
      | eqAtom ha hb hr =>
        have h := (step ..).mpr ⟨_,rfl,ha⟩
        simpa [plug, atom, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using HeadEval.eqAtom (t := t) (e := e) h hb hr
      | eqOther ha hr =>
        have h := (step ..).mpr ⟨_,rfl,ha⟩
        simpa [plug, atom, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using HeadEval.eqOther (t := t) (b := b) h hr
  | right d t e =>
    constructor
    · intro h; cases h with
      | eqAtom ha hb hr =>
        cases ha
        obtain ⟨i,rfl,hi⟩ := (step ..).mp hb
        exact ⟨_,by omega,.eqAtom .con hi hr⟩
      | eqOther ha _ => cases ha
    · rintro ⟨j,rfl,h⟩; cases h with
      | eqAtom ha hb hr =>
        cases ha
        have h := (step ..).mpr ⟨_,rfl,hb⟩
        simpa [plug, atom, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using HeadEval.eqAtom (t := t) (e := e) (.con (c := d)) h hr
      | eqOther ha _ => cases ha

abbrev Context := List Frame

def Context.fill (fs : Context) (t : Tm) := fs.foldr Frame.plug t

theorem Context.contract (fs : Context) (hf : fs.all (Frame.valid p) = true) (step : Contracts p a b) :
    Contracts p (fs.fill a) (fs.fill b) := by
  induction fs with
  | nil => exact step
  | cons f fs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hf
    exact f.contract hf.1 (ih hf.2)

theorem Contracts.left (step : Contracts p a b) (hs : Sim false p q n b t) :
    Sim false p q (n+1) a t := by
  rw [Sim]
  intro c xs k hw hk
  obtain ⟨j,rfl,he⟩ := (step ..).mp hw
  obtain ⟨ys,l,hy,_,ps⟩ := hs.expose he (by omega)
  exact ⟨ys,l,hy,by simp,ps⟩

theorem Contracts.right (step : Contracts q a b) (hs : Sim false p q n t b) :
    Sim false p q n t a := by
  cases n with
  | zero => simp [Sim]
  | succ n =>
    rw [Sim] at hs ⊢
    intro c xs k h hk
    obtain ⟨ys,j,hy,_,ps⟩ := hs _ _ _ h hk
    exact ⟨ys,j+1,(step ..).mpr ⟨j,rfl,hy⟩,by simp,ps⟩

end Turchin
