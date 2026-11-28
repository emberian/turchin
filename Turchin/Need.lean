import Turchin.Positive
import Std.Data.HashMap.Lemmas

namespace Turchin.Need

-- A request to expose a constructor or to normalize all its fields.
inductive Mode where | head | normal
  deriving BEq, DecidableEq, Hashable, ReflBEq, LawfulBEq
abbrev Key := Mode × Tm
abbrev Answer := Tm × Nat

mutual
  private theorem beq_eq (a b : Tm) : Tm.beq a b = true ↔ a = b := by
    cases a with
    | var x => cases b <;> simp [Tm.beq]
    | app h xs =>
      cases b with
      | var => simp [Tm.beq]
      | app k ys => cases h <;> cases k <;> simp [Tm.beq, beqList_eq, reduceBEq]
  private theorem beqList_eq (xs ys : List Tm) : Tm.beqList xs ys = true ↔ xs = ys := by
    cases xs with
    | nil => cases ys <;> simp [Tm.beqList]
    | cons a xs => cases ys <;> simp [Tm.beqList, beq_eq, beqList_eq]
end

instance : LawfulBEq Tm where
  eq_of_beq := (beq_eq ..).mp
  rfl := (beq_eq ..).mpr rfl

/-- A single evaluator equation can request several premises in sequence. The next
    premise can depend on the constructor returned by the preceding one. -/
inductive Requests (α : Type) where
  | fail
  | done (a : α)
  | ask (key : Key) (next : Answer → Requests α)

namespace Requests

def bind (s : Requests α) (f : α → Requests β) : Requests β :=
  match s with
  | .fail => .fail
  | .done a => f a
  | .ask q k => .ask q (fun a => (k a).bind f)

instance : Monad Requests where
  pure := .done
  bind := bind

def read (q : Key) : Requests Answer := .ask q .done

def run (f : Key → Option Answer) : Requests α → Option α
  | .fail => none
  | .done a => some a
  | .ask q k => (f q).bind (fun a => (k a).run f)

@[simp] theorem run_bind (s : Requests α) (k : α → Requests β) (f) :
    (s >>= k).run f = (s.run f).bind (fun a => (k a).run f) := by
  induction s with
  | fail => rfl
  | done => rfl
  | ask q cont ih =>
    change ((f q).bind _) = ((f q).bind _).bind _
    cases f q with
    | none => rfl
    | some a => exact ih a

@[simp] theorem run_read (f) (q) : (read q).run f = f q := by cases h : f q <;> simp [read, run, h]
@[simp] theorem run_pure (f) (a : α) : (pure a : Requests α).run f = some a := rfl

def children : List Tm → Requests (List Answer)
  | [] => pure []
  | x :: xs => do
    let v ← read (.normal, x)
    let vs ← children xs
    return v :: vs

@[simp] theorem run_children (f) (xs) :
    (children xs).run f = xs.mapM (fun t => f (.normal, t)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [children, run_bind, run_read, ih, run_pure, List.mapM_cons]
    cases f (.normal, x) <;> rfl

end Requests

open Requests (read)

private def bumped (t : Tm) (count : Nat) : Requests Answer := do
  let (u, k) ← read (.head, t)
  return (u, count + k + 1)

def equation (p : Prog) : Key → Requests Answer
  | (.normal, t) => do
    let (.app (.con c) xs, k) ← read (.head, t) | .fail
    let rs ← Requests.children xs
    return (.app (.con c) (rs.map (·.1)), k + (rs.map (·.2)).sum)
  | (.head, .var _) => .fail
  | (.head, .app (.con c) xs) => pure (.app (.con c) xs, 0)
  | (.head, .app (.fn f) xs) => do
    let some r := p.first f | .fail
    match r.pat with
    | none =>
      if r.params.length == xs.length then bumped (r.body.subst (r.params.zip xs)) 0 else .fail
    | some _ =>
      let a :: rest := xs | .fail
      let (.app (.con c) cs, k) ← read (.head, a) | .fail
      let some ⟨_, some (_, ys), params, body⟩ := p.clause f c | .fail
      if ys.length == cs.length && params.length == rest.length then
        bumped (body.subst (ys.zip cs ++ params.zip rest)) k
      else .fail
  | (.head, .app .ifEq [a,b,t,e]) => do
    let (va, k) ← read (.head, a)
    if isAtom va then
      let (vb, j) ← read (.head, b)
      bumped (if sameAtom va vb then t else e) (k + j)
    else bumped e k
  | (.head, .app .ifEq _) => .fail

def reference (p : Prog) (n : Nat) : Key → Option Answer
  | (.head, t) => whnf n p t
  | (.normal, t) => evalC n p t

private theorem run_bumped (p n t k) :
    (bumped t k).run (reference p n) =
    (whnf n p t).map (fun (v, j) => (v, k + j + 1)) := by
  simp [bumped, reference]
  cases whnf n p t <;> rfl

theorem reference_succ (p n q) :
    reference p (n+1) q = (equation p q).run (reference p n) := by
  rcases q with ⟨mode, t⟩
  cases mode with
  | normal =>
    simp only [reference, evalC, equation, Requests.run_bind, Requests.run_read]
    cases whnf n p t with
    | none => rfl
    | some a =>
      rcases a with ⟨u,k⟩
      cases u with
      | var => rfl
      | app h xs =>
        cases h <;> try rfl
        simp [Requests.run_bind, reference]
        cases xs.mapM (evalC n p) <;> rfl
  | head =>
    cases t with
    | var => rfl
    | app h xs =>
      cases h with
      | con => rfl
      | fn f =>
        simp only [reference, whnf, equation]
        cases p.first f with
        | none => rfl
        | some r =>
          rcases r with ⟨name, _ | pat, ps, body⟩
          · dsimp only
            split <;> simp [run_bumped, Requests.run]
          · dsimp only
            cases xs with
            | nil => rfl
            | cons a rest =>
              simp only [Requests.run_bind, Requests.run_read, reference]
              cases whnf n p a with
              | none => rfl
              | some ans =>
                rcases ans with ⟨u,k⟩
                cases u with
                | var => rfl
                | app h cs =>
                  cases h <;> try rfl
                  rename_i c
                  dsimp only [Option.bind_some]
                  cases p.clause f c with
                  | none => rfl
                  | some r =>
                    rcases r with ⟨name, _ | ⟨d,ys⟩, ps, body⟩
                    · rfl
                    · dsimp only [Option.bind_some]
                      split <;> simp [run_bumped, Requests.run]
      | ifEq =>
        match xs with
        | [a,b,t,e] =>
          simp only [reference, whnf, equation, Requests.run_bind, Requests.run_read]
          cases ha : whnf n p a with
          | none => rfl
          | some pair =>
            rcases pair with ⟨va,k⟩
            simp only [Option.bind_some]
            split <;> simp_all only [Requests.run_bind, Requests.run_read, reference, run_bumped]
            cases hb : whnf n p b <;> simp [Option.bind]
        | [] | [_] | [_,_] | [_,_,_] | _ :: _ :: _ :: _ :: _ :: _ => rfl

theorem Requests.mono {f g : Key → Option Answer}
    (le : ∀ q a, f q = some a → g q = some a) (s : Requests α) :
    s.run f = some a → s.run g = some a := by
  induction s with
  | fail => simp [run]
  | done => exact id
  | ask q k ih =>
    intro h
    obtain ⟨b,hq,hk⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨b, le q b hq, ih b hk⟩

private theorem reference_step (p n q a) :
    reference p n q = some a → reference p (n+1) q = some a := by
  induction n generalizing q a with
  | zero => rcases q with ⟨_ | _,t⟩ <;> intro h <;> contradiction
  | succ n ih =>
    rw [reference_succ p (n+1), reference_succ p n]
    exact Requests.mono ih _

theorem reference_mono {p i j q a} (le : i ≤ j) (h : reference p i q = some a) :
    reference p j q = some a := by
  induction le with
  | refl => exact h
  | step _ ih => exact reference_step _ _ _ _ ih

/-- The least fuel at which a request succeeds. Reusing an expensive thunk at a
    shallower call site must respect that site's remaining fuel. -/
structure Ranked (α : Type) where
  value : α
  depth : Nat

def Exact (spec : Nat → Option α) (a : Ranked α) :=
  ∀ n, spec n = if a.depth ≤ n then some a.value else none

private theorem Exact.unique (ha : Exact spec a) (hb : Exact spec b) : a = b := by
  have h₁ := ha a.depth
  have h₂ := hb b.depth
  rw [hb] at h₁
  rw [ha] at h₂
  simp only [Nat.le_refl,ite_true] at h₁ h₂
  split at h₁ <;> try contradiction
  split at h₂ <;> try contradiction
  cases a; cases b; congr 1 <;> simp_all <;> omega

abbrev Slots := Std.HashMap (Mode × USize) (Tm × Ranked Answer)

structure Store (p : Prog) where
  slots : Slots
  valid : ∀ (m : Mode) (ptr : USize) t a, slots[(m,ptr)]? = some (t,a) → Exact (fun n => reference p n (m,t)) a

/-- Clients can observe answers and ranks. The placement of thunks in the private
    heap is immaterial. Quotient elimination lets the kernel enforce this when a
    physical pointer is used as a hash key. -/
abbrev Heap (p : Prog) := Quot (fun (_ _ : Store p) => True)

instance : Subsingleton (Heap p) where
  allEq a b := Quot.inductionOn a (fun _ => Quot.inductionOn b (fun _ => Quot.sound trivial))

private def withStore [Subsingleton β] (h : Heap p) (f : Store p → β) : β :=
  Quot.lift f (fun _ _ _ => Subsingleton.elim ..) h

def emptyHeap (p : Prog) : Heap p := Quot.mk _ ⟨∅,by simp⟩

private def insert (heap : Heap p) (m : Mode) (ptr : USize) (t : Tm) (a : Ranked Answer) (ev : Exact (fun n => reference p n (m,t)) a) : Heap p :=
  withStore heap fun s => Quot.mk _ ⟨s.slots.insert (m,ptr) (t,a),by
    intro m' ptr' t' a' h
    rw [Std.HashMap.getElem?_insert] at h
    split at h
    · rename_i key
      cases eq_of_beq key
      cases h
      exact ev
    · exact s.valid _ _ _ _ h⟩

/-- A result at one clock, with a reusable threshold on success. -/
structure Result (p : Prog) (n : Nat) (spec : Nat → Option α) where
  out : Option (Ranked α × Heap p)
  agrees : out.map (fun x => x.1.value) = spec n
  exactRank : ∀ a h, out = some (a,h) → Exact spec a

instance : Subsingleton (Result p n spec) where
  allEq a b := by
    rcases a with ⟨out₁,h₁,e₁⟩
    rcases b with ⟨out₂,h₂,e₂⟩
    suffices out₁ = out₂ by cases this; rfl
    have eq := h₁.trans h₂.symm
    cases out₁ with
    | none => cases out₂ <;> first | rfl | cases eq
    | some u =>
      rcases u with ⟨x,hx⟩
      cases out₂ with
      | none => cases eq
      | some v =>
        rcases v with ⟨y,hy⟩
        rw [(e₁ x hx rfl).unique (e₂ y hy rfl),Subsingleton.elim hx hy]

private def failed (h : spec n = none) : Result p n spec := ⟨none,h.symm,by simp⟩

private def finished (heap : Heap p) (a : Ranked α) (he : Exact spec a) (le : a.depth ≤ n) :
    Result p n spec := ⟨some (a,heap),by simp [he n,le],by rintro b h eq; cases eq; exact he⟩

private theorem Result.in_range (r : Result p n spec) (h : r.out = some (a,heap)) : a.depth ≤ n := by
  have ha := r.agrees
  rw [h,r.exactRank a heap h n] at ha
  split at ha <;> first | assumption | contradiction

private abbrev treeSpec (p : Prog) (s : Requests α) := fun n => s.run (reference p n)

private def Requests.force (f : ∀ q, Heap p → Result p n (fun m => reference p m q)) :
    (s : Requests α) → Heap p → Result p n (treeSpec p s)
  | .fail, _ => failed rfl
  | .done a, h => finished h ⟨a,0⟩ (by intro m; simp [treeSpec,run]) (Nat.zero_le _)
  | .ask q cont, h => Id.run do
    let lhs := f q h
    match hl : lhs.out with
    | none => return failed (by simp [treeSpec,run,← lhs.agrees,hl])
    | some (a,h₁) =>
      let rhs := (cont a.value).force f h₁
      match hr : rhs.out with
      | none => return failed (by
          have hf := lhs.agrees
          rw [hl] at hf
          simp [treeSpec,run,← hf]
          simpa [treeSpec,hr] using rhs.agrees.symm)
      | some (b,h₂) =>
        return finished h₂ ⟨b.value,max a.depth b.depth⟩ (by
          intro i
          simp only [treeSpec,run,lhs.exactRank _ _ hl i]
          by_cases ha : a.depth ≤ i
          · simpa [ha,Nat.max_le] using rhs.exactRank _ _ hr i
          · simp [ha,Nat.max_le]) (Nat.max_le.mpr ⟨lhs.in_range hl,rhs.in_range hr⟩)

private theorem succ_rank (a : Ranked Answer) (h : Exact (treeSpec p (equation p q)) a) :
    Exact (fun m => reference p m q) ⟨a.value,a.depth+1⟩ := by
  intro m
  cases m with
  | zero => rcases q with ⟨_ | _,t⟩ <;> rfl
  | succ m => simpa [treeSpec,reference_succ] using h m

/-- Evaluate each demand at its physical address. The stored term keeps that
    address live. The equality guard also makes a collision sound for *any*
    choice of address. On a repeated reference Lean's safe pointer test is O(1). -/
def memo (p : Prog) : (n : Nat) → (q : Key) → Heap p → Result p n (fun m => reference p m q)
  | 0, (mode,t), _ => failed (by cases mode <;> rfl)
  | n+1, (mode,t), heap =>
    withPtrAddr t (fun ptr => withStore heap fun s => Id.run do
      match hit : s.slots[(mode,ptr)]? with
      | some (saved,a) =>
        if eq : withPtrEq t saved (fun _ => t == saved) (fun e => by simp [e]) then
          have same : t = saved := eq_of_beq (show (t == saved) = true from eq)
          have he : Exact (fun m => reference p m (mode,t)) a := same ▸ s.valid _ _ _ _ hit
          if le : a.depth ≤ n+1 then return finished heap a he le
          else return failed (by simp [he _,le])
      | none => pure ()
      let result := (equation p (mode,t)).force (memo p n) heap
      match hr : result.out with
      | none => return failed (by
          rw [reference_succ]
          simpa [treeSpec,hr] using result.agrees.symm)
      | some (a,h') =>
        let b : Ranked Answer := ⟨a.value,a.depth+1⟩
        have hb := succ_rank a (result.exactRank _ _ hr)
        return finished (insert h' mode ptr t b hb) b hb (Nat.succ_le_succ (result.in_range hr)))
      (fun _ _ => Subsingleton.elim ..)

end Turchin.Need

namespace Turchin

/-- The count is the call-by-name cost of the value, including costs reused from the heap. -/
def evalNeedC (n : Nat) (p : Prog) (t : Tm) : Option (Tm × Nat) :=
  (Need.memo p n (.normal,t) (Need.emptyHeap p)).out.map (fun x => x.1.value)

theorem evalNeedC_eq_evalC (n p t) : evalNeedC n p t = evalC n p t :=
  (Need.memo p n (.normal,t) (Need.emptyHeap p)).agrees

/-- Call-by-need WHNF and full normalization. The two phases share one heap. -/
def evalNeed (n : Nat) (p : Prog) (t : Tm) : Option Tm := (evalNeedC n p t).map Prod.fst

theorem evalNeed_eq_eval (n p t) : evalNeed n p t = eval n p t :=
  congrArg (Option.map Prod.fst) (evalNeedC_eq_evalC n p t)

theorem evalNeed_sound {n p t v} (h : evalNeed n p t = some v) :
    ∃ m, eval m p t = some v := ⟨n,evalNeed_eq_eval .. ▸ h⟩

theorem evalNeed_complete_sameFuel {m p t v} (h : eval m p t = some v) :
    evalNeed m p t = some v := evalNeed_eq_eval .. |>.trans h

theorem evalNeed_complete {m p t v} (h : eval m p t = some v) :
    ∃ n, evalNeed n p t = some v := ⟨m,evalNeed_complete_sameFuel h⟩

end Turchin
