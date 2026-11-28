import Turchin.Positive

/-! Higman's lemma and ranked Kruskal for the executable positive-supercompiler whistle. -/

namespace Turchin

namespace Wqo

variable {α β : Type}

def Good (R : α → α → Prop) (f : Nat → α) := ∃ i j, i < j ∧ R (f i) (f j)
def Wqo (R : α → α → Prop) := ∀ f, Good R f

private def Increasing (u : Nat → Nat) := ∀ ⦃i j⦄, i < j → u i < u j

private theorem increasing_of_succ {u : Nat → Nat} (h : ∀ i, u i < u (i+1)) : Increasing u := by
  intro i j lt
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with a | rfl
    · exact Nat.lt_trans (ih a) (h j)
    · exact h i

private theorem enumerate {P : Nat → Prop} (h : ∀ n, ∃ k, n ≤ k ∧ P k) :
    ∃ u, Increasing u ∧ ∀ n, P (u n) := by
  let u : Nat → Nat := Nat.rec (h 0).choose (fun _ k => (h (k+1)).choose)
  exact ⟨u, increasing_of_succ (fun i => (h (u i + 1)).choose_spec.1),
    fun n => by cases n with
                | zero => exact (h 0).choose_spec.2
                | succ i => exact (h (u i+1)).choose_spec.2⟩

private theorem monoColor (L : List α) (f : Nat → α) (mem : ∀ i, f i ∈ L) :
    ∃ a u, Increasing u ∧ ∀ i, f (u i) = a := by
  classical
  induction L generalizing f with
  | nil => simpa using mem 0
  | cons a L ih =>
    by_cases h : ∀ n, ∃ k, n ≤ k ∧ f k = a
    · obtain ⟨u,hu,hf⟩ := enumerate h
      exact ⟨a,u,hu,hf⟩
    · simp only [Classical.not_forall, not_exists, not_and] at h
      obtain ⟨n,hn⟩ := h
      obtain ⟨b,u,hu,hb⟩ := ih (fun i => f (n+i)) fun i =>
        (List.mem_cons.mp (mem _)).resolve_left (hn _ (by omega))
      exact ⟨b,fun i => n+u i,fun _ _ lt => Nat.add_lt_add_left (hu lt) _,hb⟩

/-- Infinite two-colour Ramsey thinning. Each row retains a monochromatic tail of
the preceding row. The diagonal colour occurs infinitely often in one colour. -/
private theorem homogeneous (P : Nat → Nat → Prop) :
    ∃ u, Increasing u ∧ ((∀ i j, i < j → P (u i) (u j)) ∨
                          (∀ i j, i < j → ¬ P (u i) (u j))) := by
  classical
  let color i j := decide (P i j)
  have thin (r : Nat → Nat) := monoColor [true,false] (fun k => color (r 0) (r (k+1)))
    (fun _ => by cases color _ _ <;> simp)
  let pick r := (thin r).choose_spec.choose
  let rows : Nat → Nat → Nat := Nat.rec (fun i : Nat => i) (fun _ r i => r (pick r i + 1))
  let diag i := rows i 0
  have inc (n : Nat) : Increasing (rows n) := by
    induction n with
    | zero => exact fun _ _ h => h
    | succ n ih => exact fun _ _ h => ih (Nat.succ_lt_succ ((thin _).choose_spec.choose_spec.1 h))
  have later (i j : Nat) (h : i < j) (k : Nat) :
      rows i 0 < rows j k ∧ color (rows i 0) (rows j k) = (thin (rows i)).choose := by
    induction j generalizing k with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with lt | rfl
      · exact ih lt (pick (rows j) k + 1)
      · exact ⟨inc i (Nat.zero_lt_succ _), (thin _).choose_spec.choose_spec.2 k⟩
  obtain ⟨c,u,hu,hc⟩ := monoColor [true,false] (fun i => (thin (rows i)).choose)
    (fun i => by cases (thin (rows i)).choose <;> simp)
  refine ⟨fun i => diag (u i), fun _ _ h => (later _ _ (hu h) 0).1, ?_⟩
  have eqc i j (h : i < j) := (later _ _ (hu h) 0).2.trans (hc i)
  cases c with
  | false => exact Or.inr fun i j h => of_decide_eq_false (eqc i j h)
  | true => exact Or.inl fun i j h => of_decide_eq_true (eqc i j h)

theorem product {R : α → α → Prop} {S : β → β → Prop} (r : Wqo R) (s : Wqo S) :
    Wqo (fun (a b : α × β) => R a.1 b.1 ∧ S a.2 b.2) := by
  intro f
  obtain ⟨u,hu,yes | no⟩ := homogeneous fun i j => R (f i).1 (f j).1
  · obtain ⟨i,j,h,q⟩ := s fun k => (f (u k)).2
    exact ⟨_,_,hu h,yes i j h,q⟩
  · obtain ⟨i,j,h,q⟩ := r fun k => (f (u k)).1
    exact False.elim (no i j h q)

theorem finite_eq (L : List α) : Wqo (fun (a b : {x // x ∈ L}) => a.val = b.val) := by
  intro f
  obtain ⟨_,u,hu,h⟩ := monoColor L (fun i => (f i).val) fun i => (f i).property
  exact ⟨_,_,hu (Nat.zero_lt_succ 0),(h 0).trans (h 1).symm⟩

theorem fin_eq (n : Nat) : Wqo (fun (a b : Fin n) => a = b) := by
  intro f
  obtain ⟨i,j,lt,h⟩ := finite_eq (List.range n)
    (fun i => ⟨(f i).val,List.mem_range.mpr (f i).isLt⟩)
  exact ⟨i,j,lt,Fin.ext h⟩

theorem sum {R : α → α → Prop} {S : β → β → Prop} (r : Wqo R) (s : Wqo S) :
    Wqo (fun (a b : Sum α β) => match a,b with
      | .inl x,.inl y => R x y | .inr x,.inr y => S x y | _,_ => False) := by
  intro f
  obtain ⟨c,u,hu,h⟩ := monoColor [true,false] (fun i => (f i).isLeft)
    (fun i => by cases (f i).isLeft <;> simp)
  cases c
  · have ex (i) : ∃ y, f (u i) = .inr y := by
      have hh := h i; cases e : f (u i) <;> rw [e] at hh <;> first | contradiction | exact ⟨_,rfl⟩
    obtain ⟨i,j,lt,rel⟩ := s fun i => (ex i).choose
    exact ⟨_,_,hu lt,by rw [(ex i).choose_spec,(ex j).choose_spec]; exact rel⟩
  · have ex (i) : ∃ x, f (u i) = .inl x := by
      have hh := h i; cases e : f (u i) <;> rw [e] at hh <;> first | contradiction | exact ⟨_,rfl⟩
    obtain ⟨i,j,lt,rel⟩ := r fun i => (ex i).choose
    exact ⟨_,_,hu lt,by rw [(ex i).choose_spec,(ex j).choose_spec]; exact rel⟩

private theorem least {P : α → Prop} (weight : α → Nat) (ex : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → weight a ≤ weight b := by
  classical
  obtain ⟨a,ha⟩ := ex
  induction e : weight a using Nat.strongRecOn generalizing a with
  | ind n ih =>
    by_cases smaller : ∃ b, P b ∧ weight b < n
    · obtain ⟨b,hb,lt⟩ := smaller
      exact ih _ lt b hb rfl
    · exact ⟨a,ha,fun b hb => by rw [e]; exact Nat.le_of_not_lt (fun lt => smaller ⟨b,hb,lt⟩)⟩

private abbrev Agree (n : Nat) (f g : Nat → α) := ∀ i, i < n → f i = g i

/-- Minimise each position among *bad continuations* of the already chosen prefix. -/
private theorem minimal {R : α → α → Prop} (weight : α → Nat) (bad : ¬ Wqo R) :
    ∃ f, ¬ Good R f ∧ ∀ n g, Agree n f g → ¬ Good R g → weight (f n) ≤ weight (g n) := by
  classical
  obtain ⟨b,hb⟩ := Classical.not_forall.mp bad
  let BadSeq := {s : Nat → α // ¬ Good R s}
  have step (n : Nat) (s : BadSeq) := least (fun t : BadSeq => weight (t.val n))
    (P := fun t => Agree n s.val t.val) ⟨s,fun _ _ => rfl⟩
  let rows : Nat → BadSeq := Nat.rec (⟨b,hb⟩ : BadSeq) (fun n s => (step n s).choose)
  let f i := (rows (i+1)).val i
  have stable (i n) (lt : i < n) : f i = (rows n).val i := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with q | rfl
      · exact (ih q).trans ((step n (rows n)).choose_spec.1 i q)
      · rfl
  refine ⟨f,?_,?_⟩
  · rintro ⟨i,j,h,rel⟩
    rw [stable i (j+1) (by omega),stable j (j+1) (by omega)] at rel
    exact (rows (j+1)).property ⟨i,j,h,rel⟩
  · intro n g agree hg
    exact (step n (rows n)).choose_spec.2 ⟨g,hg⟩
      fun i hi => (stable i n hi).symm.trans (agree i hi)

/-- The smaller pieces of a minimal bad sequence form a WQO, provided
embedding into a piece implies embedding into its parent (diving). -/
private theorem pieces {R : α → α → Prop} {f : Nat → α} {weight : α → Nat}
    (bad : ¬ Good R f)
    (minim : ∀ n g, Agree n f g → ¬ Good R g → weight (f n) ≤ weight (g n))
    (piece : α → α → Prop)
    (small : ∀ {x y}, piece x y → weight x < weight y)
    (dive : ∀ {x y z}, R x y → piece y z → R x z) :
    Wqo (fun (a b : {x // ∃ n, piece x (f n)}) => R a.val b.val) := by
  classical
  intro s
  apply Classical.byContradiction
  intro hs
  let owner i := (s i).property.choose
  obtain ⟨k,_,hk⟩ := least owner (P := fun _ => True) ⟨0,trivial⟩
  let n := owner k
  let g i := if i < n then f i else (s (k + (i-n))).val
  have minimality := minim n g (fun i hi => by simp [g,hi])
  have hbad : ¬ Good R g := by
    rintro ⟨i,j,lt,rel⟩
    by_cases hj : j < n
    · exact bad ⟨i,j,lt,by simpa [g,hj,Nat.lt_trans lt hj] using rel⟩
    · by_cases hi : i < n
      · simp [g,hi,hj] at rel
        have hn := hk (k + (j-n)) trivial
        exact bad ⟨i,_,Nat.lt_of_lt_of_le hi hn,dive rel (s _).property.choose_spec⟩
      · exact hs ⟨k+(i-n),k+(j-n),by omega,by simpa [g,hi,hj] using rel⟩
  have le := minimality hbad
  have lt := small (s k).property.choose_spec
  exact (Nat.not_lt_of_ge (by simpa [g,n,owner] using le)) lt

inductive ListEmbed (R : α → α → Prop) : List α → List α → Prop where
  | nil : ListEmbed R [] bs
  | skip : ListEmbed R as bs → ListEmbed R as (b :: bs)
  | cons : R a b → ListEmbed R as bs → ListEmbed R (a :: as) (b :: bs)

/-- Higman's lemma for the subword relation over an arbitrary almost-full relation. -/
theorem higman {R : α → α → Prop} (w : Wqo R) : Wqo (ListEmbed R) := by
  classical
  apply Classical.byContradiction
  intro h
  obtain ⟨f,bad,m⟩ := minimal List.length h
  let tail (xs ys : List α) := ∃ a, ys = a :: xs
  have tails := pieces bad m tail (by rintro _ _ ⟨_,rfl⟩; simp)
    (by rintro _ _ _ r ⟨_,rfl⟩; exact .skip r)
  have nonempty (i) : ∃ a as, f i = a :: as := by
    cases e : f i with
    | nil => exact False.elim (bad ⟨i,i+1,by omega,e ▸ .nil⟩)
    | cons a as => exact ⟨a,as,rfl⟩
  let head i := (nonempty i).choose
  let rest i := (nonempty i).choose_spec.choose
  have eqn i : f i = head i :: rest i := (nonempty i).choose_spec.choose_spec
  obtain ⟨i,j,lt,hr,ht⟩ := product w tails
    (fun i => (head i,⟨rest i,i,head i,eqn i⟩))
  exact bad ⟨i,j,lt,by rw [eqn i,eqn j]; exact .cons hr ht⟩

/-- Membership in a possibly overloaded ranked signature. -/
inductive Over (S : Head → Nat → Prop) : Tm → Prop where
  | var : Over S (.var x)
  | app : S h as.length → (∀ t ∈ as, Over S t) → Over S (.app h as)

abbrev InSig (L : List Head) := Over (fun h _ => h ∈ L)
abbrev InRankedSig (L : List (Head × Nat)) := Over (fun h n => (h,n) ∈ L)

private def children : Tm → List Tm
  | .var _ => []
  | .app _ as => as

private def label : Tm → Option (Head × Nat)
  | .var _ => none
  | .app h as => some (h,as.length)

private theorem child_over (hy : Over S y) (hx : x ∈ children y) : Over S x := by
  cases hy with
  | var => contradiction
  | app _ h => exact h _ hx

private theorem any_of_mem (h : b ∈ bs) (emb : embed a b = true) : embedAny a bs = true := by
  induction bs with
  | nil => contradiction
  | cons t ts ih =>
    rcases List.mem_cons.mp h with rfl | mem
    · simp [embedAny,emb]
    · simp [embedAny,ih mem]

private theorem dives (rel : embed x y = true) (mem : y ∈ children z) : embed x z = true := by
  cases z with
  | var => contradiction
  | app h as =>
    change y ∈ as at mem
    cases x <;> simp [embed,any_of_mem mem rel]

private theorem length_le {R : α → α → Prop} (h : ListEmbed R xs ys) : xs.length ≤ ys.length := by
  induction h <;> simp_all <;> omega

private theorem embedAll_map (v : α → Tm)
    (h : ListEmbed (fun a b => embed (v a) (v b) = true) xs ys) (eqn : xs.length = ys.length) :
    embedAll (xs.map v) (ys.map v) = true := by
  induction h with
  | @nil bs => cases bs <;> simp_all [embedAll]
  | skip p ih => have := length_le p; simp at eqn; omega
  | cons r _ ih => simp_all [embedAll]

private theorem head_beq_self (h : Head) : (h == h) = true := by
  cases h <;> simp [reduceBEq]

private theorem couple (h : label x = label y)
    (rel : embedAll (children x) (children y) = true) : embed x y = true := by
  cases x <;> cases y <;> simp_all [label,children,embed]
  obtain ⟨rfl,_⟩ := h
  left
  exact head_beq_self _

private theorem ListEmbed.project (v : α → β) {R : β → β → Prop}
    (h : ListEmbed (fun x y => R (v x) (v y)) xs ys) : ListEmbed R (xs.map v) (ys.map v) := by
  induction h with
  | nil => exact .nil
  | skip _ ih => exact .skip ih
  | cons h _ ih => exact .cons h ih

/-- The common minimal-bad-tree argument. The root label says which nodes can couple.
The two concrete whistles below differ only in the arity information carried by that label. -/
private theorem tree_wqo {S : Head → Nat → Prop} {R : Tm → Tm → Prop}
    (key : Tm → α) (keys : List α) (keyMember : ∀ {t}, Over S t → key t ∈ keys)
    (diving : ∀ {x y z}, R x y → y ∈ children z → R x z)
    (coupling : ∀ {x y}, key x = key y → ListEmbed R (children x) (children y) → R x y) :
    Wqo (fun (a b : {t // Over S t}) => R a.val b.val) := by
  classical
  apply Classical.byContradiction
  intro h
  obtain ⟨f,bad,m⟩ := minimal (fun t => sizeOf t.val) h
  let piece (x y : {t // Over S t}) := x.val ∈ children y.val
  have small {x y} (mem : piece x y) : sizeOf x.val < sizeOf y.val := by
    cases y with | mk y hy =>
      cases y with
      | var => contradiction
      | app h as =>
        have lt := List.sizeOf_lt_of_mem (show x.val ∈ as from mem)
        simp +arith; omega
  have pool := pieces bad m piece small (fun hr hmem => diving hr hmem)
  let Pool := {x // ∃ i, piece x (f i)}
  let fields (i : Nat) : List Pool := (children (f i).val).attach.map fun a =>
    ⟨⟨a.val,child_over (f i).property a.property⟩,i,a.property⟩
  obtain ⟨i,j,lt,eqKey,args⟩ := product (finite_eq keys) (higman pool)
    (fun i => (⟨_,keyMember (f i).property⟩, fields i))
  have rel := args.project (fun a : Pool => a.val.val)
  exact bad ⟨i,j,lt,coupling eqKey (by simpa [fields,List.map_map,Function.comp_def] using rel)⟩

/-- Kruskal for the actual positional coupling test. Several arities may belong to the same head. -/
theorem embed_wqo_on_ranked_sig (L : List (Head × Nat)) :
    Wqo (fun a b : {t // InRankedSig L t} => embed a.val b.val = true) := by
  apply tree_wqo (S := fun h n => (h,n) ∈ L) (R := fun a b => embed a b = true)
    label (none :: L.map some) _ (fun r m => dives r m)
  · intro x y key args
    have len : (children x).length = (children y).length := by
      have eqn := congrArg (fun k : Option (Head × Nat) => (k.map Prod.snd).getD 0) key
      cases x <;> cases y <;> exact eqn
    exact couple key (by simpa using embedAll_map id args len)
  · intro t ht
    cases ht with
    | var => exact .head _
    | app mem _ => exact .tail _ (List.mem_map.mpr ⟨_,mem,rfl⟩)

/-- The bounded-arity formulation needs only a finite head alphabet and an upper bound
on each application's arity. There is no restriction on the size of a configuration. -/
theorem embed_wqo_on_sig (L : List Head) (bound : Nat) :
    Wqo (fun a b : {t // Over (fun h n => h ∈ L ∧ n ≤ bound) t} => embed a.val b.val = true) := by
  let ranked := L.flatMap (fun h => (List.range (bound+1)).map (fun n => (h,n)))
  have liftTerm {t} (ht : Over (fun h n => h ∈ L ∧ n ≤ bound) t) : InRankedSig ranked t := by
    induction ht with
    | var => exact .var
    | app mem _ ih =>
      exact .app (List.mem_flatMap.mpr ⟨_,mem.1,List.mem_map.mpr ⟨_,List.mem_range.mpr (by omega),rfl⟩⟩) ih
  intro f
  exact embed_wqo_on_ranked_sig ranked (fun i => ⟨(f i).val,liftTerm (f i).property⟩)

/-! The subword variant from the question also works with unbounded arity. -/
mutual
  def embedSubword : Tm → Tm → Bool
    | .var _, .var _ => true
    | .app _ _, .var _ => false
    | a, .app k bs =>
      (match a with
       | .var _ => false
       | .app h as => h == k && subwordArgs as bs) || subwordAny a bs
  def subwordArgs : List Tm → List Tm → Bool
    | [], _ => true
    | _::_, [] => false
    | a::as, b::bs => (embedSubword a b && subwordArgs as bs) || subwordArgs (a::as) bs
  def subwordAny : Tm → List Tm → Bool
    | _, [] => false
    | a, b::bs => embedSubword a b || subwordAny a bs
end

private theorem subword_args (h : ListEmbed (fun a b => embedSubword a b = true) xs ys) :
    subwordArgs xs ys = true := by
  induction h with
  | nil => simp [subwordArgs]
  | @skip as bs b h ih => cases as <;> simp_all [subwordArgs]
  | cons h _ ih => simp [subwordArgs,h,ih]

private def headLabel : Tm → Option Head
  | .var _ => none
  | .app h _ => some h

theorem embedSubword_wqo_on_sig (L : List Head) :
    Wqo (fun a b : {t // InSig L t} => embedSubword a.val b.val = true) := by
  apply tree_wqo (S := fun h _ => h ∈ L) (R := fun a b => embedSubword a b = true)
    headLabel (none :: L.map some)
  · intro t ht
    cases ht with
    | var => exact .head _
    | app mem _ => exact .tail _ (List.mem_map.mpr ⟨_,mem,rfl⟩)
  · intro x y z r mem
    cases z with
    | var => contradiction
    | app hd as =>
      change y ∈ as at mem
      have hit : subwordAny x as = true := by
        induction as with
        | nil => contradiction
        | cons a as ih =>
          rcases List.mem_cons.mp mem with rfl | h
          · simp [subwordAny,r]
          · simp [subwordAny,ih h]
      cases x <;> simp [embedSubword,hit]
  · intro x y key rel
    have args := subword_args rel
    cases x <;> cases y <;> simp_all [headLabel,children,embedSubword]
    subst_vars
    left
    exact head_beq_self _

private def star (n : Nat) := Tm.app (.con "C") (List.replicate n (.var "x"))

private theorem all_eq_length (h : embedAll xs ys = true) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [embedAll]
  | cons a as ih =>
    cases ys <;> simp_all [embedAll]
    exact ih h.2

private theorem star_no_dive (i n : Nat) : embedAny (star i) (List.replicate n (.var "x")) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,embedAny,star,embed] at ih ⊢; exact ih

/-- A single unranked constructor already admits an infinite antichain. -/
theorem not_embed_wqo_on_sig :
    ¬ Wqo (fun a b : {t // InSig [.con "C"] t} => embed a.val b.val = true) := by
  intro w
  have mem (i) : InSig [.con "C"] (star i) := .app (by simp) (by
    intro t ht
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp ht
    exact .var)
  obtain ⟨i,j,lt,h⟩ := w (fun i => ⟨star i,mem i⟩)
  change embed (star i) (star j) = true at h
  have eqn := star_no_dive i j
  unfold star at h eqn
  simp [embed,eqn] at h
  have eqLen := all_eq_length h.2
  simp at eqLen
  omega

#print axioms higman
#print axioms embed_wqo_on_ranked_sig
#print axioms embed_wqo_on_sig
#print axioms embedSubword_wqo_on_sig
#print axioms not_embed_wqo_on_sig

end Wqo
end Turchin
