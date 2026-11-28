import Turchin.Onion

/-! # Kernel-checked facts about `scBtCore`

Separate from `Turchin/Onion.lean` because the `decide +kernel` below needs about 5 GB. -/

namespace Turchin.Onion
open CoreDSL

/-- A certificate for the quadratic pair test in `Self.checkWellFormed`. Every rule checks
its own binding discipline, its head's mode, and its full text at its (head, tag) address.
Two rules with the same address therefore equal the same text. The lookup functions need
no correctness theorem or trust assumption. -/
private def checkAt (mode : String → Option Bool)
    (lookup : String × Option String → Option Rule) (r : Rule) : Bool :=
  let bound := r.params ++ (r.pat.map Prod.snd).getD []
  (checkNodup bound && r.body.fv.all bound.contains) &&
    (mode r.name == some r.pat.isSome) &&
    ((lookup (r.name, r.pat.map Prod.fst)).any (ruleBeq r))

private theorem checkAt_sound {p : Prog} {mode lookup}
    (h : p.all (checkAt mode lookup) = true) : checkWellFormed p = true := by
  have hs := List.all_eq_true.mp h
  simp only [checkAt, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hs
  simp only [checkWellFormed, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun r hr => (hs r hr).1.1, ?_⟩
  intro r hr s hs' 
  by_cases hn : r.name = s.name
  · simp only [hn, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
    have hm := (hs r hr).1.2
    rw [hn, (hs s hs').1.2] at hm
    refine ⟨(Option.some.inj hm).symm, ?_⟩
    split
    · rename_i ht
      have a := (hs r hr).2
      have b := (hs s hs').2
      rw [hn, ht] at a
      cases hi : lookup (s.name, s.pat.map Prod.fst) with
      | none => simp [hi] at b
      | some witness =>
        rw [hi] at a b
        have heq := Rule.eq_of_ruleBeq b
        change ruleBeq r witness = true at a
        rwa [← heq] at a
    · rfl
  · simp [hn]

private def ruleKey : String × Option String → String
  | (f, none) => "0:" ++ f
  | (f, some c) => "1:" ++ f ++ ":" ++ c

private def scBtModes : Std.TreeMap String Bool Ord.compare :=
  scBtCore.foldl (fun m r => m.insert r.name r.pat.isSome) {}

private def scBtRules : Std.TreeMap String Rule Ord.compare :=
  scBtCore.foldl (fun m r => m.insert (ruleKey (r.name, r.pat.map Prod.fst)) r) {}

set_option maxHeartbeats 2000000 in
theorem scBtCore_wellFormed : WellFormed scBtCore := by
  apply checkWellFormed_sound
  apply checkAt_sound (mode := scBtModes.get?) (lookup := fun k => scBtRules.get? (ruleKey k))
  decide +kernel


/-- With an arbitrary (even open or stuck) view and accumulator, the result is obtained
without forcing the view. One counted contraction is the `fvRev/QStatic` clause. -/
theorem fv_sealed (view : Tm) :
    whnf 3 scBtCore (f "fvRev" [sealedData view, c "Nil"]) = some (c "Nil", 1) := by
  rfl

/-- Each syntactic step of the driver needs just the next active frame. In particular the
number of frames already on the stack is not bounded by the size of the five-rule interpreter. -/
def addFrames : Nat → Tm → Tm
  | 0, t => t
  | n+1, t => call "add" [addFrames n t, v "x"]

theorem frames_stuck (n k : Nat) :
    drive interp k n (addFrames n (call "int" [atom "X",v "x"])) = .stuck := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      change (drive interp k (m+1) (addFrames (m+1) (call "int" [atom "X",v "x"]))).plug _ [] _ = _
      rw [ih]
      rfl

/-- A binary split of the name supply encodes the lexical child or next sibling in one
bijective digit. These equations also explain how to decode names in the quoted output. -/
example (n : Nat) : tmToNat (c "B1" [natToTm n]) = some (2*n+1) ∧
    tmToNat (c "B2" [natToTm n]) = some (2*n+2) := by
  simp [c,tmToNat,tmToNat_natToTm]

end Turchin.Onion
