import Turchin.Positive

/-!
# Q3: dead and duplicate parameters, with a proof of `Evaluates` preservation

The residual programs `sc` emits carry two kinds of useless parameters:

* **Dead parameters.** A parameter that no clause of its function uses, possibly only after
  other dead parameters are removed (`_g31(Z, _29) = S(Z)`, where `_29` was dropped from a
  call that then had nothing to feed it). Removed transitively by a fixpoint.
* **Duplicate parameters.** Two parameter positions `i < j` such that *every* call to the
  function passes syntactically identical arguments at `i` and `j`. Then `j` is dropped and
  its name rewritten to `i`'s in every body (`_g18(x, x)`-style duplicates, when the equality
  really does hold at every call site).

The pass is `postPass : Prog → Tm → Prog × Tm`; it computes masks per function name and applies
`txProg` / `txTm`. The correctness theorem at the end:

    postPass_correct : WellFormed p → (∀ r ∈ p, r.params = paramsOf p r.name) → ArityOk p t →
      (∀ x u, (x, u) ∈ σ → u.isValue = true) →
        ∀ v, Evaluates p (t.subst σ) v ↔ Evaluates (postPass p t).1 ((postPass p t).2.subst σ) v

The theorem is about `postPass` itself, for every program and term that satisfy the three
hypotheses: `WellFormed`, every clause of a function listing the same parameter names, and
every call having the arity of its definition (`ArityOk`). That the output of `sc` satisfies
the last two is not proved anywhere; on the examples below the pass is run by `#eval` only.

The proof is an *exact* simulation: `whnf n p' (tx s) = (whnf n p s).map (tx, id)`. No fuel
is lost or gained because the transform only deletes arguments; dead parameters never occur in
a transformed body and merged positions carry syntactically equal arguments at every call, so
both sides unfold into literally the same term after `tx`.
-/

namespace Turchin

/-! ## The transform -/

/-- Data deciding what happens to one function's parameters. `keep` marks the parameter
    positions still passed (kept representatives); `ren` maps a kept-but-merged parameter name
    to the representative name it is rewritten to. -/
structure FunTx where
  keep : List Bool
  ren : Subst  -- entries are always `(x, .var y)`
  deriving Repr

abbrev Spec := List (String × FunTx)

namespace PostPass

/-- Element-wise: the kept sub-list of a zipped list. -/
def keptF {α : Type} : List (α × Bool) → List α
  | [] => []
  | (a, k) :: rest => if k then a :: keptF rest else keptF rest

/- All calls `f(args)` occurring anywhere in a term, as `(f, args)` pairs. -/
mutual
  def callsOf : Tm → List (String × List Tm)
    | .var _ => []
    | .app (.fn f) as => (f, as) :: callsOfList as
    | .app _ as => callsOfList as
  def callsOfList : List Tm → List (String × List Tm)
    | [] => []
    | a :: as => callsOf a ++ callsOfList as
end

/-- All call sites in the program's bodies and the initial term. -/
def allCalls (p : Prog) (t : Tm) : List (String × List Tm) :=
  (p.flatMap fun r => callsOf r.body) ++ callsOf t

/-- Function names in order of first appearance. -/
def fnNames (p : Prog) : List String := (p.map (·.name)).eraseDups

/-- The parameter list a function's rules use (from its first rule). -/
def paramsOf (p : Prog) (f : String) : List String :=
  match p.first f with
  | some r => r.params
  | none => []

/-- Transform a term: filter `f`-call arguments by `keep`, leave everything else.
    `keep` covers *parameter* positions; for a g-function the scrutinee argument is always kept. -/
def keepArgs (spec : Spec) (isG : String → Bool) (f : String) (as : List Tm) : List Tm :=
  match spec.lookup f with
  | none => as
  | some fx =>
    if isG f then
      match as with
      | a :: rest =>
        if rest.length == fx.keep.length then
          a :: keptF (rest.zip fx.keep)
        else a :: rest
      | [] => []
    else
      if as.length == fx.keep.length then
        keptF (as.zip fx.keep)
      else as

mutual
  /-- The term transform. -/
  def txTm (spec : Spec) (isG : String → Bool) : Tm → Tm
    | .var x => .var x
    | .app (.fn f) as => .app (.fn f) (keepArgs spec isG f ((as.map (txTm spec isG))))
    | .app h as => .app h (as.map (txTm spec isG))
end

/-- Renaming attached to a function: merged parameters rewritten to their representative. -/
def renOf (spec : Spec) (f : String) : Subst :=
  (spec.lookup f).map (·.ren) |>.getD []

/-- Transform one rule: drop non-kept parameters; rename merged ones in the body
    (after argument filtering, so a merged name's occurrences are all that survive). -/
def txRule (spec : Spec) (isG : String → Bool) (r : Rule) : Rule :=
  match spec.lookup r.name with
  | none => r
  | some fx =>
    if r.params.length == fx.keep.length then
      { r with
        params := (r.params.zip fx.keep).filterMap fun (x, k) => if k then some x else none
        body := (txTm spec isG r.body).subst (renOf spec r.name) }
    else r

def txProg (spec : Spec) (isG : String → Bool) (p : Prog) : Prog := p.map (txRule spec isG)

/-- Whether `f` is a g-function (has a pattern clause) in `p`. -/
def isGOf (p : Prog) (f : String) : Bool :=
  match p.first f with
  | some r => r.pat.isSome
  | none => false

/-! ## Mask computation -/

/-- Filter call arguments by a Boolean mask over parameter positions (used in the liveness
    fixpoint). Same shape as `keepArgs` but taking the mask directly. -/
def maskArgs (isG : String → Bool) (live : List (String × List Bool)) (f : String) (as : List Tm) : List Tm :=
  keepArgs (live.map fun (g, m) => (g, { keep := m, ren := [] })) isG f as

mutual
  /-- Masked transform used inside the liveness fixpoint. -/
  def txMask (isG : String → Bool) (live : List (String × List Bool)) : Tm → Tm
    | .var x => .var x
    | .app (.fn f) as => .app (.fn f) (maskArgs isG live f (as.map (txMask isG live)))
    | .app h as => .app h (as.map (txMask isG live))
end

/-- One liveness step: parameter position `i` of `f` is live iff its name occurs in some
    `f`-rule body with dead arguments already filtered out. The set *grows*: starting from
    all-dead is required, since a dead parameter can occur in a call argument that is itself
    dropped only once the callee's mask marks it dead — from all-live such a parameter
    justifies itself and never gets removed. -/
def liveStep (p : Prog) (live : List (String × List Bool)) : List (String × List Bool) :=
  live.map fun (f, m) =>
    (f, m.mapIdx fun i old =>
      let x := (paramsOf p f).getD i ""
      old || (p.any fun r => r.name == f && (txMask (isGOf p) live r.body).fv.contains x))

/-- The liveness fixpoint: start from all-dead, iterate `liveStep` until stable.
    The mask grows monotonically, so `bound` iterations suffice. -/
def liveFix (p : Prog) (bound : Nat) : List (String × List Bool) :=
  let init := fnNames p |>.map fun f => (f, List.replicate (paramsOf p f).length false)
  let rec go : Nat → List (String × List Bool) → List (String × List Bool)
    | 0, m => m
    | k + 1, m =>
      let m' := liveStep p m
      if m' == m then m else go k m'
  go bound init

/-- For merge: the vector of arguments a call passes at parameter position `i`
    (for a g-function, position `i` is call argument `i + 1`). -/
def argVecs (p : Prog) (t : Tm) (f : String) (i : Nat) : List (Option Tm) :=
  ((allCalls p t).filter (·.1 == f)).map fun (_, as) =>
    if isGOf p f then as[i + 1]? else as[i]?

/-- Compute the merge representatives: for each live parameter position `i`, the least live
    position `j ≤ i` whose argument vector equals `i`'s at every call site. -/
def repOf (p : Prog) (t : Tm) (f : String) (live : List Bool) (i : Nat) : Option Nat :=
  let vec := argVecs p t f i
  (List.range i.succ).find? fun j =>
    live.getD j false && argVecs p t f j == vec

/-- The full spec per function: dead positions dropped, merge duplicates renamed. -/
def specOf (p : Prog) (t : Tm) : Spec :=
  let live := liveFix p ((p.map (·.params.length)).sum + 1)
  fnNames p |>.map fun f =>
    let m := live.lookup f |>.getD []
    let ps := paramsOf p f
    let reps := (List.range m.length).map fun i =>
      if m.getD i false then repOf p t f m i else none
    -- rep of a live position always exists (at least `i` itself: same vector)
    let keep := (List.range m.length).map fun i =>
      m.getD i false && reps[i]? == some (some i)
    let ren := ((List.range m.length).filterMap fun i =>
      match reps[i]? with
      | some (some j) => if j == i then none else some (ps.getD i "", .var (ps.getD j ""))
      | _ => none)
    (f, { keep := keep, ren := ren })

/-- The post-pass: compute masks from `p` and `t`, transform both. -/
def postPass (p : Prog) (t : Tm) : Prog × Tm :=
  let spec := specOf p t
  (txProg spec (isGOf p) p, txTm spec (isGOf p) t)

end PostPass

open PostPass

/-! ## Checks on the examples -/

/-- `int(Add(X, Add(X, Lit(S(Z)))), x)`: before, `_g18(x, x)` and `_g31(Z, _29) = S(Z)`. -/
def interpSc : Option (Prog × Tm) := supercompile 200 interp (call "int" [src, v "x"])

#eval match interpSc with
  | some (p, t) =>
    let (p', t') := postPass p t
    s!"{t.pp}\nwhere\n{p.pp}\n-- post-pass --\n{t'.pp}\nwhere\n{p'.pp}"
  | none => "sc failed"

/-- Agreement of original residual and post-passed program on unary inputs `x < n`. -/
def unaryOf : Nat → Tm
  | 0 => atom "Z"
  | n + 1 => .app (.con "S") [unaryOf n]

#eval match interpSc with
  | some (p, t) =>
    let (p', t') := postPass p t
    (List.range 8).map fun n =>
      let σ : Subst := [("x", unaryOf n)]
      (eval 500 p (t.subst σ), eval 500 p' (t'.subst σ))
  | none => []

/- The matcher residual: check nothing is lost (no dead/duplicate parameters there). -/
#eval match kmp with
  | some (p, t) =>
    let (p', t') := postPass p t
    s!"{t'.pp}\nwhere\n{p'.pp}"
  | none => "sc failed"

/-- A hand-made program exercising both rules: `h` has a dead parameter and `g` always gets
    identical arguments. -/
def dupProg : Prog :=
  [ { name := "f", pat := none, params := ["x"],
      body := call "g" [atom "Z", atom "Z", v "x"] }
  , { name := "g", pat := none, params := ["a", "b", "x"], body := v "x" }
  , { name := "u", pat := none, params := ["x"], body := call "h" [v "x", atom "A"] }
  , { name := "h", pat := none, params := ["x", "y"], body := v "x" } ]

#eval (let (p', t') := postPass dupProg (call "f" [v "w"])
      s!"{t'.pp}\nwhere\n{p'.pp}")
#eval (let (p', t') := postPass dupProg (call "f" [v "w"])
      let σ : Subst := [("w", unaryOf 3)]
      (eval 100 dupProg ((call "f" [v "w"]).subst σ), eval 100 p' (t'.subst σ)))

/-! ## Preservation proof

The simulation theorem. `tx` deletes arguments and renames merged variables; under the
invariants below the transformed program makes literally the same unfoldings, so
`whnf n p' (tx s)` is `(whnf n p s)` with `tx` applied to the value. The invariants:

* `arityOk f as`: every call in the term/program has exactly `arity f` arguments
  (`params` for an f-function, `1 + params` for a g-function).
* `mergeOk f as`: at every call, argument positions joined by `ren` carry equal terms.
* `deadOk`: a parameter position not kept and not renamed never occurs free in the
  transformed body of any of its function's rules. -/

namespace PostPass

/-- Positional lookup (proof-side; `List.get?` is not in this toolchain's core). -/
def nth {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: as, i + 1 => nth as i

theorem nth_map {α β : Type} (f : α → β) : ∀ (as : List α) (i : Nat),
    nth (as.map f) i = (nth as i).map f := by
  intro as i
  induction as generalizing i with
  | nil => cases i <;> rfl
  | cons a as' ih => cases i with
    | zero => rfl
    | succ i' => simp only [List.map_cons, nth]; exact ih i'

theorem nth_length {α : Type} {as : List α} {i : Nat} {a : α}
    (h : nth as i = some a) : i < as.length := by
  induction as generalizing i with
  | nil => simp [nth] at h
  | cons a' as' ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [nth] at h
      have := ih h
      simp [Nat.succ_lt_succ this]

theorem nth_eq_some {α : Type} {as : List α} {i : Nat} (h : i < as.length) :
    ∃ a, nth as i = some a := by
  induction as generalizing i with
  | nil => simp at h
  | cons a' as' ih =>
    cases i with
    | zero => exact ⟨a', rfl⟩
    | succ i' =>
      simp only [nth]
      exact ih (Nat.lt_of_succ_lt_succ h)

theorem nth_append_left {α : Type} (as bs : List α) {i : Nat} (h : i < as.length) :
    nth (as ++ bs) i = nth as i := by
  induction as generalizing i with
  | nil => simp at h
  | cons a' as' ih =>
    cases i with
    | zero => rfl
    | succ i' => simp only [List.cons_append, nth]; exact ih (Nat.lt_of_succ_lt_succ h)

theorem nth_zip {α β : Type} : ∀ (as : List α) (bs : List β) (i : Nat),
    nth (as.zip bs) i =
      match nth as i, nth bs i with
      | some a, some b => some (a, b)
      | _, _ => none := by
  intro as bs
  induction as generalizing bs with
  | nil => intro i; cases i <;> cases bs <;> rfl
  | cons a as' ih =>
    intro i
    cases bs with
    | nil => cases i <;> simp [List.zip, nth]
    | cons b bs' =>
      cases i with
      | zero => rfl
      | succ i' => simp only [List.zip_cons_cons, nth]; exact ih bs' i'

/-- First index of `x` in the list (0 if absent). -/
def posOf : List String → String → Nat
  | [], _ => 0
  | y :: ys, x => if x == y then 0 else posOf ys x + 1

theorem mem_tail_of_mem {x y : String} {ys : List String}
    (h : x ∈ y :: ys) (hne : x ≠ y) : x ∈ ys :=
  (List.mem_cons.mp h).resolve_left hne

theorem beq_ne {x y : String} (h : (x == y) = false) : x ≠ y :=
  fun e => by subst e; rw [beq_self_eq_true] at h; simp at h

theorem posOf_lt {ps : List String} {x : String} (h : x ∈ ps) : posOf ps x < ps.length := by
  induction ps with
  | nil => cases h
  | cons y ys ih =>
    show posOf (y :: ys) x < (y :: ys).length
    simp only [posOf]
    cases hb : x == y with
    | true => simp
    | false =>
      simp only [if_neg (by decide : ¬(false = true))]
      have hxin : x ∈ ys := mem_tail_of_mem h (beq_ne hb)
      have hpos := ih hxin
      simp only [List.length_cons]
      omega

theorem nth_mem {α : Type} {as : List α} {i : Nat} {a : α} (h : nth as i = some a) : a ∈ as := by
  induction as generalizing i with
  | nil => simp [nth] at h
  | cons a' as' ih =>
    cases i with
    | zero =>
      simp only [nth] at h
      exact Option.some.inj h ▸ List.mem_cons_self
    | succ i' =>
      simp only [nth] at h
      exact List.Mem.tail _ (ih h)

theorem posOf_get {ps : List String} {x : String} (h : x ∈ ps) :
    nth ps (posOf ps x) = some x := by
  induction ps with
  | nil => cases h
  | cons y ys ih =>
    show nth (y :: ys) (posOf (y :: ys) x) = some x
    simp only [posOf]
    cases hb : x == y with
    | true =>
      have e : x = y := eq_of_beq hb
      subst e
      simp [nth]
    | false =>
      simp only [if_neg (by decide : ¬(false = true))]
      have hxin : x ∈ ys := mem_tail_of_mem h (beq_ne hb)
      have := ih hxin
      exact this

theorem posOf_inj {ps : List String} (hnd : ps.Nodup) {x : String} {i : Nat}
    (hi : nth ps i = some x) : posOf ps x = i := by
  induction ps generalizing i with
  | nil => simp [nth] at hi
  | cons y ys ih =>
    simp only [List.nodup_cons] at hnd
    obtain ⟨hnotin, hnd'⟩ := hnd
    show posOf (y :: ys) x = i
    simp only [posOf]
    cases i with
    | zero =>
      simp only [nth] at hi
      have e : y = x := Option.some.inj hi
      subst e
      simp
    | succ i' =>
      simp only [nth] at hi
      have hxin : x ∈ ys := nth_mem hi
      cases hb : x == y with
      | true =>
        have e : x = y := eq_of_beq hb
        subst e
        exact absurd hxin hnotin
      | false =>
        simp only [if_neg (by decide : ¬(false = true))]
        have := ih hnd' hi
        omega

/-- `assoc`-list lookup in a zip list with unique keys. -/
theorem lookup_zip {ps : List String} {vs : List Tm} :
    ps.Nodup → ps.length = vs.length → x ∈ ps →
    (ps.zip vs).lookup x = nth vs (posOf ps x) := by
  intro hnd hlen hx
  induction ps generalizing vs with
  | nil => cases hx
  | cons y ys ih =>
    cases vs with
    | nil => simp at hlen
    | cons v0 vs' =>
      simp only [List.length_cons] at hlen
      simp only [List.nodup_cons] at hnd
      obtain ⟨hnotin, hnd'⟩ := hnd
      simp only [List.zip_cons_cons]
      by_cases hxy : (x == y) = true
      · have hy : x = y := eq_of_beq hxy
        subst hy
        have hyy : (x == x) = true := beq_self_eq_true x
        simp only [posOf, hyy, ↓reduceIte, List.lookup, nth]
      · have hb : (x == y) = false := Bool.eq_false_iff.mpr hxy
        have hxin : x ∈ ys := mem_tail_of_mem hx (beq_ne hb)
        simp only [posOf, hb, ↓reduceIte]
        show List.lookup x ((y, v0) :: ys.zip vs') = nth (v0 :: vs') (posOf ys x + 1)
        simp only [List.lookup, hb, nth]
        exact ih hnd' (Nat.succ.inj hlen) hxin

theorem lookup_zip_none {ps : List String} {vs : List Tm} {x : String}
    (hx : x ∉ ps) : (ps.zip vs).lookup x = none := by
  induction ps generalizing vs with
  | nil => rfl
  | cons y ys ih =>
    cases vs with
    | nil => simp [List.zip]
    | cons v0 vs' =>
      have hx' : x ∉ ys := fun hm => hx (List.mem_cons_of_mem _ hm)
      have hne : x ≠ y := fun e => hx (e ▸ List.Mem.head ys)
      simp only [List.zip_cons_cons]
      have hxy : (x == y) = false := Bool.eq_false_iff.mpr (fun e => hne (eq_of_beq e))
      simp only [List.lookup, hxy]
      exact ih hx'

theorem lookup_append_left {σ τ : Subst} {x : String} {u : Tm}
    (h : σ.lookup x = some u) : (σ ++ τ).lookup x = some u := by
  induction σ with
  | nil => simp [List.lookup] at h
  | cons p σ' ih =>
    obtain ⟨y, v⟩ := p
    by_cases hxy : x == y
    · have hy : x = y := eq_of_beq hxy
      subst hy
      simp only [List.cons_append, List.lookup, hxy] at h ⊢
      exact h
    · simp only [List.cons_append, List.lookup, hxy] at h ⊢
      exact ih h

theorem lookup_append_right {σ τ : Subst} {x : String}
    (h : σ.lookup x = none) : (σ ++ τ).lookup x = τ.lookup x := by
  induction σ with
  | nil => rfl
  | cons p σ' ih =>
    obtain ⟨y, v⟩ := p
    by_cases hxy : x == y
    · have hy : x = y := eq_of_beq hxy
      subst hy
      simp [List.lookup, hxy] at h
    · simp only [List.cons_append, List.lookup, hxy] at h ⊢
      exact ih h

theorem keptF_eq {α : Type} (xs : List (α × Bool)) :
    keptF xs = xs.filterMap fun (a, k) => if k then some a else none := by
  induction xs with
  | nil => rfl
  | cons p xs' ih =>
    obtain ⟨a, k⟩ := p
    cases k <;> simp [keptF, List.filterMap, ih]

theorem keptF_count {α : Type} :
    ∀ (as : List α) (keep : List Bool), as.length = keep.length →
    (keptF (as.zip keep)).length = keep.count true := by
  intro as keep
  induction as generalizing keep with
  | nil => intro h; cases keep <;> simp [keptF, List.count] at *
  | cons a as' ih =>
    intro h
    cases keep with
    | nil => simp at h
    | cons k0 ks =>
      have h' : as'.length = ks.length := Nat.succ.inj h
      cases k0 with
      | true =>
        simp only [List.zip_cons_cons, keptF, ite_true, List.length_cons]
        rw [List.count_cons, ih ks h']
        simp
      | false =>
        simp only [List.zip_cons_cons, keptF, ite_false]
        rw [List.count_cons]
        simp [ih ks h']

/-- The `i`-th element of `as` appears in the kept sub-list at position
    `#trues in keep[0..i)`, whenever `keep[i]` holds. -/
theorem nth_keptF {α : Type} :
    ∀ (as : List α) (keep : List Bool) (i : Nat),
    as.length = keep.length → nth keep i = some true →
    nth (keptF (as.zip keep)) ((keep.take i).count true) = nth as i := by
  intro as keep i
  induction as generalizing keep i with
  | nil =>
    intro hlen hk
    have : keep = [] := by
      cases keep with
      | nil => rfl
      | cons b bs => simp at hlen
    subst this
    have hn : nth ([] : List Bool) i = none := rfl
    rw [hn] at hk
    exact absurd hk (by decide)
  | cons a as' ih =>
    intro hlen hk
    cases keep with
    | nil => simp at hlen
    | cons k0 ks =>
      have hlen' : as'.length = ks.length := Nat.succ.inj hlen
      cases i with
      | zero =>
        simp only [nth] at hk
        have hk0 : k0 = true := Option.some.inj hk
        subst hk0
        simp [List.zip_cons_cons, keptF, List.take, List.count, nth]
      | succ i' =>
        simp only [nth] at hk
        cases k0 with
        | true =>
          simp only [List.zip_cons_cons, keptF, ite_true, List.take_succ_cons,
            List.count_cons, beq_self_eq_true, ite_true, nth]
          exact ih ks i' hlen' hk
        | false =>
          simp only [List.zip_cons_cons, keptF, ite_false, List.take_succ_cons,
            List.count_cons, nth]
          exact ih ks i' hlen' hk

theorem mem_keptF {α : Type} {x : α} {xs : List (α × Bool)}
    (h : x ∈ keptF xs) : ∃ a, (a, true) ∈ xs ∧ x = a := by
  induction xs with
  | nil => simp [keptF] at h
  | cons p xs' ih =>
    obtain ⟨a, k⟩ := p
    cases k with
    | true =>
      simp only [keptF, ite_true] at h
      rcases List.mem_cons.mp h with e | hm
      · exact ⟨a, List.mem_cons_self, e⟩
      · obtain ⟨b, hb, e⟩ := ih hm
        exact ⟨b, List.Mem.tail _ hb, e⟩
    | false =>
      simp only [keptF, ite_false] at h
      obtain ⟨b, hb, e⟩ := ih h
      exact ⟨b, List.Mem.tail _ hb, e⟩

theorem keptF_subset {α : Type} {xs : List (α × Bool)} : keptF xs ⊆ xs.map (·.1) := by
  intro x h
  obtain ⟨a, ha, e⟩ := mem_keptF h
  subst e
  exact List.mem_map_of_mem ha

theorem zip_fst_mem {α β : Type} {a : α} {b : β} {as : List α} {bs : List β}
    (h : (a, b) ∈ as.zip bs) : a ∈ as := by
  induction as generalizing bs with
  | nil => simp [List.zip] at h
  | cons x xs ih =>
    cases bs with
    | nil => simp [List.zip] at h
    | cons y ys =>
      simp only [List.zip_cons_cons, List.mem_cons] at h
      cases h with
      | inl e =>
        have : a = x := (Prod.ext_iff.mp e).1
        subst this
        exact List.mem_cons_self
      | inr hm => exact List.Mem.tail _ (ih hm)

theorem nodup_keptF {ps : List String} {keep : List Bool}
    (hnd : ps.Nodup) : (keptF (ps.zip keep)).Nodup := by
  induction ps generalizing keep with
  | nil => simp [keptF]
  | cons y ys ih =>
    simp only [List.nodup_cons] at hnd
    obtain ⟨hnotin, hnd'⟩ := hnd
    cases keep with
    | nil => simp [keptF]
    | cons k0 ks =>
      cases k0 with
      | true =>
        simp only [List.zip_cons_cons, keptF, ite_true, List.nodup_cons]
        refine ⟨?_, ih hnd'⟩
        intro hm
        obtain ⟨b, hb, e⟩ := mem_keptF hm
        subst e
        exact hnotin (zip_fst_mem hb)
      | false =>
        simp only [List.zip_cons_cons, keptF, ite_false]
        exact ih hnd'

/-! ### Term-level facts -/

theorem head_eq_of_beq {h1 h2 : Head} (h : (h1 == h2) = true) : h1 = h2 := by
  cases h1 <;> cases h2 <;>
    (first
      | (apply congrArg; exact eq_of_beq h)
      | (exact Bool.noConfusion h)
      | rfl)

mutual
  theorem Tm.beq_eq : ∀ a b, Tm.beq a b = true → a = b
    | .var x, .var y, h => by
        simp only [Tm.beq, beq_iff_eq] at h; subst h; rfl
    | .var _, .app _ _, h => by simp [Tm.beq] at h
    | .app _ _, .var _, h => by simp [Tm.beq] at h
    | .app h1 as, .app h2 bs, h => by
        simp only [Tm.beq, Bool.and_eq_true] at h
        obtain ⟨hh, hls⟩ := h
        have he : h1 = h2 := head_eq_of_beq hh
        subst he
        have := Tm.beqList_eq as bs hls
        subst this; rfl
  theorem Tm.beqList_eq : ∀ as bs, Tm.beqList as bs = true → as = bs
    | [], [], _ => rfl
    | [], _ :: _, h => by simp [Tm.beqList] at h
    | _ :: _, [], h => by simp [Tm.beqList] at h
    | a :: as, b :: bs, h => by
        simp only [Tm.beqList, Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        have e1 := Tm.beq_eq a b h1
        have e2 := Tm.beqList_eq as bs h2
        subst e1; subst e2; rfl
end

theorem beq_eq (a b : Tm) : (a == b) = true → a = b := Tm.beq_eq a b

theorem head_beq_refl : ∀ h : Head, (h == h) = true := by
  intro h
  cases h with
  | con c => exact beq_self_eq_true c
  | fn f => exact beq_self_eq_true f
  | ifEq => rfl

mutual
  theorem Tm.beq_refl : ∀ a, Tm.beq a a = true
    | .var x => by simp [Tm.beq]
    | .app h as => by simp [Tm.beq, head_beq_refl, Tm.beqList_refl]
  theorem Tm.beqList_refl : ∀ as, Tm.beqList as as = true
    | [] => rfl
    | a :: as => by simp [Tm.beqList, Tm.beq_refl, Tm.beqList_refl]
end

theorem contains_mem {l : List String} {x : String} (h : l.contains x = true) : x ∈ l :=
  List.mem_of_elem_eq_true h

/-- Membership in the accumulating free-variable lists (term level, via `Tm.rec`). -/
theorem mem_fvAcc : ∀ (u : Tm) (acc y), (y ∈ u.fvAcc acc ↔ y ∈ acc ∨ y ∈ u.fv) := by
  intro u
  exact Tm.rec
    (motive_1 := fun u => ∀ acc y, (y ∈ u.fvAcc acc ↔ y ∈ acc ∨ y ∈ u.fv))
    (motive_2 := fun us => ∀ acc y, (y ∈ Tm.fvAccList us acc ↔ y ∈ acc ∨ ∃ a ∈ us, y ∈ a.fv))
    (by
      intro x acc y
      show y ∈ (if acc.contains x then acc else acc ++ [x]) ↔
        y ∈ acc ∨ y ∈ Tm.fvAcc (Tm.var x) []
      cases hx : acc.contains x with
      | true =>
        simp only [hx, ite_true]
        constructor
        · intro h; exact Or.inl h
        · intro h
          cases h with
          | inl h => exact h
          | inr h =>
            have e : Tm.fvAcc (Tm.var x) [] = [x] := rfl
            rw [e] at h
            have hy : y = x := by simpa using h
            subst hy
            exact contains_mem hx
      | false =>
        show y ∈ acc ++ [x] ↔ y ∈ acc ∨ y ∈ [x]
        constructor
        · intro h
          rcases List.mem_append.mp h with h1 | h2
          · exact Or.inl h1
          · simp at h2; subst h2; exact Or.inr (List.mem_cons_self)
        · intro h
          cases h with
          | inl h => exact List.mem_append_left _ h
          | inr h =>
            have : y = x := by simpa using h
            subst this
            exact List.mem_append_right _ (List.mem_cons_self))
    (by
      intro h as ihs acc y
      show y ∈ Tm.fvAccList as acc ↔ y ∈ acc ∨ y ∈ Tm.fvAccList as []
      rw [ihs acc y, ihs [] y]
      simp)
    (by intro acc y; simp [Tm.fvAccList])
    (by
      intro a as' iha ihs' acc y
      show y ∈ Tm.fvAccList as' (Tm.fvAcc a acc) ↔ y ∈ acc ∨ ∃ b ∈ a :: as', y ∈ b.fv
      rw [ihs' (Tm.fvAcc a acc) y, iha acc y]
      constructor
      · intro h
        rcases h with (h | hmem) | hrest
        · exact Or.inl h
        · exact Or.inr ⟨a, List.mem_cons_self, hmem⟩
        · obtain ⟨b, hb, hfv⟩ := hrest
          exact Or.inr ⟨b, List.Mem.tail _ hb, hfv⟩
      · intro h
        cases h with
        | inl h => exact Or.inl (Or.inl h)
        | inr h =>
          obtain ⟨b, hb, hfv⟩ := h
          cases hb with
          | head => exact Or.inl (Or.inr hfv)
          | tail _ hb' => exact Or.inr ⟨b, hb', hfv⟩)
    u

theorem mem_fvAccList : ∀ (us : List Tm) (acc y),
    (y ∈ Tm.fvAccList us acc ↔ y ∈ acc ∨ ∃ a ∈ us, y ∈ a.fv) := by
  intro us
  induction us with
  | nil => intro acc y; simp [Tm.fvAccList]
  | cons a as' ih =>
    intro acc y
    show y ∈ Tm.fvAccList as' (Tm.fvAcc a acc) ↔ y ∈ acc ∨ ∃ b ∈ a :: as', y ∈ b.fv
    rw [ih (Tm.fvAcc a acc) y, mem_fvAcc a acc y]
    constructor
    · intro h
      rcases h with (h | hmem) | hrest
      · exact Or.inl h
      · exact Or.inr ⟨a, List.mem_cons_self, hmem⟩
      · obtain ⟨b, hb, hfv⟩ := hrest
        exact Or.inr ⟨b, List.Mem.tail _ hb, hfv⟩
    · intro h
      cases h with
      | inl h => exact Or.inl (Or.inl h)
      | inr h =>
        obtain ⟨b, hb, hfv⟩ := h
        cases hb with
        | head => exact Or.inl (Or.inr hfv)
        | tail _ hb' => exact Or.inr ⟨b, hb', hfv⟩

theorem mem_fv_app {h : Head} {as : List Tm} {y : String} :
    y ∈ (Tm.app h as).fv ↔ ∃ a ∈ as, y ∈ a.fv := by
  show y ∈ Tm.fvAccList as [] ↔ ∃ a ∈ as, y ∈ a.fv
  rw [mem_fvAccList]
  simp

theorem mem_fv_var {x y : String} : y ∈ (Tm.var x).fv ↔ y = x := by
  show y ∈ Tm.fvAcc (Tm.var x) [] ↔ y = x
  simp [Tm.fvAcc]

theorem substList_eq_map (σ : Subst) (as : List Tm) :
    Tm.substList σ as = as.map (Tm.subst σ) := by
  induction as with
  | nil => rfl
  | cons a as' ih => simp [Tm.substList, ih]

/-- Substitution depends only on the free variables (term level). -/
theorem subst_congr_tm : ∀ (u : Tm) (σ1 σ2 : Subst),
    (∀ x, x ∈ u.fv → (σ1.lookup x).getD (.var x) = (σ2.lookup x).getD (.var x)) →
      u.subst σ1 = u.subst σ2 := by
  intro u
  exact Tm.rec
    (motive_1 := fun u => ∀ (σ1 σ2 : Subst),
      (∀ x, x ∈ u.fv → (σ1.lookup x).getD (.var x) = (σ2.lookup x).getD (.var x)) →
        u.subst σ1 = u.subst σ2)
    (motive_2 := fun us => ∀ (σ1 σ2 : Subst),
      (∀ x a, a ∈ us → x ∈ a.fv →
        (σ1.lookup x).getD (.var x) = (σ2.lookup x).getD (.var x)) →
        us.map (Tm.subst σ1) = us.map (Tm.subst σ2))
    (by
      intro x σ1 σ2 h
      simp only [Tm.subst]
      exact h x (mem_fv_var.mpr rfl))
    (by
      intro hd as ihs σ1 σ2 h
      show Tm.app hd (Tm.substList σ1 as) = Tm.app hd (Tm.substList σ2 as)
      rw [substList_eq_map, substList_eq_map]
      apply congrArg
      exact ihs σ1 σ2 (fun x a ha hfv => h x (mem_fv_app.mpr ⟨a, ha, hfv⟩)))
    (by intro σ1 σ2 h; rfl)
    (by
      intro a as' iha ihs' σ1 σ2 h
      show Tm.subst σ1 a :: as'.map (Tm.subst σ1) = Tm.subst σ2 a :: as'.map (Tm.subst σ2)
      rw [iha σ1 σ2 (fun x hx => h x a (List.mem_cons_self) hx),
        ihs' σ1 σ2 (fun x b hb hx => h x b (List.Mem.tail _ hb) hx)])
    u

theorem subst_congr {u : Tm} {σ1 σ2 : Subst}
    (h : ∀ x, x ∈ u.fv → (σ1.lookup x).getD (.var x) = (σ2.lookup x).getD (.var x)) :
    u.subst σ1 = u.subst σ2 := subst_congr_tm u σ1 σ2 h

/-- Mapping over the values of an assoc list commutes with lookup. -/
theorem lookup_map_val {σ : Subst} {g : Tm → Tm} {x : String} :
    (σ.map fun (y, u) => (y, g u)).lookup x = (σ.lookup x).map g := by
  induction σ with
  | nil => rfl
  | cons p σ' ih =>
    obtain ⟨y, u⟩ := p
    simp only [List.map_cons]
    by_cases hxy : x == y
    · have hy : x = y := eq_of_beq (by simpa using hxy)
      subst hy
      simp [List.lookup]
    · simp only [List.lookup, hxy]
      exact ih

/-- Sequential substitution is a single composed substitution (term level). -/
theorem subst_subst (ρ σ : Subst) : ∀ u : Tm,
    (u.subst ρ).subst σ = u.subst (ρ.map (fun (x, t) => (x, t.subst σ)) ++ σ) := by
  intro u
  exact Tm.rec
    (motive_1 := fun u => (u.subst ρ).subst σ =
        u.subst (ρ.map (fun (x, t) => (x, t.subst σ)) ++ σ))
    (motive_2 := fun us => ((us.map (Tm.subst ρ)).map (Tm.subst σ) =
        us.map (Tm.subst (ρ.map (fun (x, t) => (x, t.subst σ)) ++ σ))))
    (by
      intro x
      simp only [Tm.subst]
      cases h : ρ.lookup x with
      | none =>
        have hm : (ρ.map (fun (x, t) => (x, t.subst σ))).lookup x = none := by
          rw [lookup_map_val, h]; rfl
        rw [lookup_append_right hm]
        simp [Tm.subst, h]
      | some v =>
        have hm : (ρ.map (fun (x, t) => (x, t.subst σ))).lookup x = some (v.subst σ) := by
          rw [lookup_map_val, h]; rfl
        rw [lookup_append_left hm]
        simp)
    (by
      intro hd as ihs
      show Tm.app hd (Tm.substList σ (Tm.substList ρ as)) =
        Tm.app hd (Tm.substList (ρ.map (fun (x, t) => (x, t.subst σ)) ++ σ) as)
      rw [substList_eq_map σ (Tm.substList ρ as), substList_eq_map ρ as,
        substList_eq_map _ as]
      exact congrArg _ ihs)
    (by rfl)
    (by
      intro a as' iha ihs'
      show Tm.subst σ (Tm.subst ρ a) :: (as'.map (Tm.subst ρ)).map (Tm.subst σ) =
        Tm.subst (ρ.map (fun (x, t) => (x, t.subst σ)) ++ σ) a ::
          as'.map (Tm.subst (ρ.map (fun (x, t) => (x, t.subst σ)) ++ σ))
      rw [iha, ihs'])
    u

theorem lookup_mem {σ : Subst} {x : String} {u : Tm} (h : σ.lookup x = some u) : (x, u) ∈ σ := by
  induction σ with
  | nil => simp [List.lookup] at h
  | cons p σ' ih =>
    obtain ⟨y, v⟩ := p
    by_cases hxy : x == y
    · have hy : x = y := eq_of_beq (by simpa using hxy)
      subst hy
      simp only [List.lookup, beq_self_eq_true, ite_true] at h
      have e : v = u := Option.some.inj h
      subst e
      exact List.mem_cons_self
    · simp only [List.lookup, hxy] at h
      exact List.Mem.tail _ (ih h)

/-- `tx` on a value is the identity (term level). -/
theorem tx_value (spec : Spec) (isG : String → Bool) :
    ∀ u : Tm, u.isValue = true → txTm spec isG u = u := by
  intro u
  exact Tm.rec
    (motive_1 := fun u => u.isValue = true → txTm spec isG u = u)
    (motive_2 := fun us => Tm.isValueList us = true → us.map (txTm spec isG) = us)
    (by intro x h; simp [Tm.isValue] at h)
    (by
      intro hd as ihs h
      cases hd with
      | con c =>
        simp only [Tm.isValue] at h
        simp only [txTm]
        rw [ihs h]
      | fn _ => simp [Tm.isValue] at h
      | ifEq => simp [Tm.isValue] at h)
    (by intro h; rfl)
    (by
      intro a as' iha ihs' h
      simp only [Tm.isValueList, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      simp only [List.map_cons]
      rw [iha h1, ihs' h2])
    u

/-- Constructor-only terms contain no calls (term level). -/
theorem callsOf_value : ∀ u : Tm, u.isValue = true → callsOf u = [] := by
  intro u
  exact Tm.rec
    (motive_1 := fun u => u.isValue = true → callsOf u = [])
    (motive_2 := fun us => Tm.isValueList us = true → callsOfList us = [])
    (by intro x h; rfl)
    (by
      intro hd as ihs h
      cases hd with
      | con c =>
        simp only [Tm.isValue] at h
        show callsOfList as = []
        exact ihs h
      | fn _ => simp [Tm.isValue] at h
      | ifEq => simp [Tm.isValue] at h)
    (by intro h; rfl)
    (by
      intro a as' iha ihs' h
      simp only [Tm.isValueList, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      show callsOf a ++ callsOfList as' = []
      rw [iha h1, ihs' h2]
      rfl)
    u

/-- The tx-image of a substitution. -/
def txS (spec : Spec) (isG : String → Bool) (σ : Subst) : Subst :=
  σ.map fun (y, u) => (y, txTm spec isG u)

/-- kept elements of a mapped list. -/
theorem keptF_map {α β : Type} (g : α → β) :
    ∀ (xs : List α) (keep : List Bool),
    keptF ((xs.map g).zip keep) = (keptF (xs.zip keep)).map g := by
  intro xs keep
  induction xs generalizing keep with
  | nil => cases keep <;> rfl
  | cons a as' ih =>
    cases keep with
    | nil => rfl
    | cons k0 ks =>
      cases k0 <;>
        simp [List.map_cons, List.zip_cons_cons, keptF, ih ks]

/-- `keepArgs` commutes with a map (positional filtering ignores the elements). -/
theorem keepArgs_map {spec : Spec} {isG : String → Bool} {f : String} {g : Tm → Tm} :
    ∀ as : List Tm,
    keepArgs spec isG f (as.map g) = (keepArgs spec isG f as).map g := by
  intro as
  cases hfl : spec.lookup f with
  | none => simp [keepArgs, hfl]
  | some fx =>
    cases hg : isG f with
    | true =>
      cases as with
      | nil => simp [keepArgs, hfl, hg]
      | cons a rest =>
        simp only [List.map_cons, keepArgs, hfl, hg]
        by_cases hl : rest.length = fx.keep.length
        · have h1 : (rest.length == fx.keep.length) = true := beq_iff_eq.mpr hl
          have h2 : ((rest.map g).length == fx.keep.length) = true := by
            rw [beq_iff_eq, List.length_map]; exact hl
          simp [h1, h2, keptF_map]
        · have h1 : (rest.length == fx.keep.length) = false := by
            cases hb : (rest.length == fx.keep.length)
            · rfl
            · exact absurd (beq_iff_eq.mp hb) hl
          have h2 : ((rest.map g).length == fx.keep.length) = false := by
            cases hb : ((rest.map g).length == fx.keep.length)
            · rfl
            · rw [beq_iff_eq, List.length_map] at hb
              exact absurd hb hl
          simp [h1, h2]
    | false =>
      simp only [keepArgs, hfl, hg]
      by_cases hl : as.length = fx.keep.length
      · have h1 : (as.length == fx.keep.length) = true := beq_iff_eq.mpr hl
        have h2 : ((as.map g).length == fx.keep.length) = true := by
          rw [beq_iff_eq, List.length_map]; exact hl
        simp [h1, h2, keptF_map]
      · have h1 : (as.length == fx.keep.length) = false := by
          cases hb : (as.length == fx.keep.length)
          · rfl
          · exact absurd (beq_iff_eq.mp hb) hl
        have h2 : ((as.map g).length == fx.keep.length) = false := by
          cases hb : ((as.map g).length == fx.keep.length)
          · rfl
          · rw [beq_iff_eq, List.length_map] at hb
            exact absurd hb hl
        simp [h1, h2]

/-- `tx` commutes with `subst` (term level). -/
theorem txTm_subst (spec : Spec) (isG : String → Bool) : ∀ (u : Tm) (σ : Subst),
    txTm spec isG (u.subst σ) = (txTm spec isG u).subst (txS spec isG σ) := by
  intro u
  exact Tm.rec
    (motive_1 := fun u => ∀ σ : Subst,
      txTm spec isG (u.subst σ) = (txTm spec isG u).subst (txS spec isG σ))
    (motive_2 := fun us => ∀ σ : Subst,
      (us.map (Tm.subst σ)).map (txTm spec isG) =
        (us.map (txTm spec isG)).map (Tm.subst (txS spec isG σ)))
    (by
      intro x σ
      cases h : σ.lookup x with
      | none =>
        have hm : (txS spec isG σ).lookup x = none := by
          rw [txS, lookup_map_val, h]; rfl
        simp only [Tm.subst, txTm, h, Option.getD_none, hm]
      | some v =>
        have hm : (txS spec isG σ).lookup x = some (txTm spec isG v) := by
          rw [txS, lookup_map_val, h]; rfl
        simp only [Tm.subst, txTm, h, Option.getD_some, hm])
    (by
      intro hd as ihs σ
      cases hd with
      | con c =>
        simp only [Tm.subst, substList_eq_map, txTm, ihs]
      | ifEq =>
        simp only [Tm.subst, substList_eq_map, txTm, ihs]
      | fn f =>
        simp only [Tm.subst, substList_eq_map, txTm, ihs, keepArgs_map])
    (by intro σ; rfl)
    (by
      intro a as' iha ihs' σ
      show ((a.subst σ) :: as'.map (Tm.subst σ)).map (txTm spec isG) =
        ((txTm spec isG a) :: as'.map (txTm spec isG)).map (Tm.subst (txS spec isG σ))
      simp only [List.map_cons, iha σ, ihs' σ])
    u

/-- calls in a substituted term: skeleton calls or calls inside σ-images. -/
theorem callsOf_subst : ∀ (u : Tm) (σ : Subst) (f : String) (as : List Tm),
    (f, as) ∈ callsOf (u.subst σ) →
    (∃ as0, as = Tm.substList σ as0 ∧ (f, as0) ∈ callsOf u) ∨
    (∃ x v, σ.lookup x = some v ∧ (f, as) ∈ callsOf v) := by
  intro u
  exact Tm.rec
    (motive_1 := fun u => ∀ (σ : Subst) (f : String) (as : List Tm),
      (f, as) ∈ callsOf (u.subst σ) →
      (∃ as0, as = Tm.substList σ as0 ∧ (f, as0) ∈ callsOf u) ∨
      (∃ x v, σ.lookup x = some v ∧ (f, as) ∈ callsOf v))
    (motive_2 := fun us => ∀ (σ : Subst) (f : String) (as : List Tm),
      (f, as) ∈ callsOfList (us.map (Tm.subst σ)) →
      (∃ as0, as = Tm.substList σ as0 ∧ (f, as0) ∈ callsOfList us) ∨
      (∃ x v, σ.lookup x = some v ∧ (f, as) ∈ callsOf v))
    (by
      intro x σ f as h
      cases hx : σ.lookup x with
      | none =>
        simp only [Tm.subst, hx, Option.getD_none, callsOf] at h
        cases h
      | some v =>
        right
        simp only [Tm.subst, hx, Option.getD_some] at h
        exact ⟨x, v, hx, h⟩)
    (by
      intro hd as' ihs σ f as h
      cases hd with
      | fn g =>
        simp only [Tm.subst, substList_eq_map, callsOf] at h
        cases h with
        | head =>
          left
          refine ⟨as', ?_, List.mem_cons_self⟩
          rw [substList_eq_map]
        | tail _ hmem =>
          rcases ihs σ f as hmem with ⟨as0, e, hc⟩ | ⟨x, v, hx, hc⟩
          · left; exact ⟨as0, e, List.Mem.tail _ hc⟩
          · right; exact ⟨x, v, hx, hc⟩
      | con c =>
        simp only [Tm.subst, substList_eq_map, callsOf] at h
        rcases ihs σ f as h with ⟨as0, e, hc⟩ | ⟨x, v, hx, hc⟩
        · left; exact ⟨as0, e, hc⟩
        · right; exact ⟨x, v, hx, hc⟩
      | ifEq =>
        simp only [Tm.subst, substList_eq_map, callsOf] at h
        rcases ihs σ f as h with ⟨as0, e, hc⟩ | ⟨x, v, hx, hc⟩
        · left; exact ⟨as0, e, hc⟩
        · right; exact ⟨x, v, hx, hc⟩)
    (by intro σ f as h; simp [callsOfList] at h)
    (by
      intro a as' iha ihs' σ f as h
      simp only [List.map_cons, callsOfList] at h
      rcases List.mem_append.mp h with hl | hr
      · rcases iha σ f as hl with ⟨as0, e, hc⟩ | ⟨x, v, hx, hc⟩
        · left; exact ⟨as0, e, List.mem_append_left _ hc⟩
        · right; exact ⟨x, v, hx, hc⟩
      · rcases ihs' σ f as hr with ⟨as0, e, hc⟩ | ⟨x, v, hx, hc⟩
        · left; exact ⟨as0, e, List.mem_append_right _ hc⟩
        · right; exact ⟨x, v, hx, hc⟩)
    u

/-- calls inside an argument of a call in `s` are calls of `s`. -/
theorem callsOf_arg : ∀ (s : Tm) (f : String) (as : List Tm),
    (f, as) ∈ callsOf s →
    ∀ (g : String) (bs : List Tm), (g, bs) ∈ callsOfList as → (g, bs) ∈ callsOf s := by
  intro s
  exact Tm.rec
    (motive_1 := fun s => ∀ (f : String) (as : List Tm),
      (f, as) ∈ callsOf s →
      ∀ (g : String) (bs : List Tm), (g, bs) ∈ callsOfList as → (g, bs) ∈ callsOf s)
    (motive_2 := fun ss => ∀ (f : String) (as : List Tm),
      (f, as) ∈ callsOfList ss →
      ∀ (g : String) (bs : List Tm), (g, bs) ∈ callsOfList as → (g, bs) ∈ callsOfList ss)
    (by intro x f as h g bs hbs; simp only [callsOf, List.mem_nil_iff] at h)
    (by
      intro hd as' ihs f as h g bs hbs
      cases hd with
      | fn g' =>
        simp only [callsOf] at h ⊢
        rw [List.mem_cons] at h
        rcases h with he | hmem
        · cases he
          exact List.Mem.tail _ hbs
        · exact List.Mem.tail _ (ihs f as hmem g bs hbs)
      | con c =>
        simp only [callsOf] at h
        exact ihs f as h g bs hbs
      | ifEq =>
        simp only [callsOf] at h
        exact ihs f as h g bs hbs)
    (by intro f as h g bs hbs; simp [callsOfList] at h)
    (by
      intro a as' iha ihs' f as h g bs hbs
      show (g, bs) ∈ callsOfList (a :: as')
      simp only [callsOfList]
      rcases List.mem_append.mp h with hl | hr
      · exact List.mem_append_left _ (iha f as hl g bs hbs)
      · exact List.mem_append_right _ (ihs' f as hr g bs hbs))
    s

/-- elements of `keepArgs` are elements of the input list. -/
theorem keepArgs_mem {spec : Spec} {isG : String → Bool} {f : String} {xs : List Tm} {b : Tm}
    (h : b ∈ keepArgs spec isG f xs) : b ∈ xs := by
  cases hfl : spec.lookup f with
  | none => rwa [keepArgs, hfl] at h
  | some fx =>
    cases hg : isG f with
    | true =>
      cases xs with
      | nil => simp only [keepArgs, hfl, hg] at h; cases h
      | cons a rest =>
        simp only [keepArgs, hfl, hg] at h
        by_cases hl : (rest.length == fx.keep.length)
        · simp only [hl, ite_true] at h
          rcases List.mem_cons.mp h with e | hm
          · exact e ▸ List.mem_cons_self
          · obtain ⟨u, hu, e⟩ := mem_keptF hm
            subst e
            exact List.Mem.tail _ (zip_fst_mem hu)
        · simp only [hl, ite_false] at h
          rcases List.mem_cons.mp h with e | hm
          · exact e ▸ List.mem_cons_self
          · exact List.Mem.tail _ hm
    | false =>
      simp only [keepArgs, hfl, hg] at h
      by_cases hl : (xs.length == fx.keep.length)
      · simp only [hl, ite_true] at h
        obtain ⟨u, hu, e⟩ := mem_keptF h
        subst e
        exact zip_fst_mem hu
      · simp only [hl, ite_false] at h
        exact h

/-- `tx` never introduces new free variables (term level). -/
theorem fv_tx_subset (spec : Spec) (isG : String → Bool) :
    ∀ (u : Tm) (y : String), y ∈ (txTm spec isG u).fv → y ∈ u.fv := by
  intro u
  exact Tm.rec
    (motive_1 := fun u => ∀ y : String, y ∈ (txTm spec isG u).fv → y ∈ u.fv)
    (motive_2 := fun us => ∀ (y : String) (b : Tm), b ∈ us →
      y ∈ (txTm spec isG b).fv → y ∈ b.fv)
    (by intro x y h; simp only [txTm] at h; exact h)
    (by
      intro hd as ihs y h
      cases hd with
      | fn f =>
        simp only [txTm] at h
        rw [mem_fv_app] at h
        obtain ⟨b, hb, hfv⟩ := h
        rw [mem_fv_app]
        have hbm : b ∈ as.map (txTm spec isG) := keepArgs_mem hb
        obtain ⟨a, ha, e⟩ := List.mem_map.mp hbm
        subst e
        exact ⟨a, ha, ihs y a ha hfv⟩
      | con c =>
        simp only [txTm] at h
        rw [mem_fv_app] at h
        obtain ⟨b, hb, hfv⟩ := h
        obtain ⟨a, ha, e⟩ := List.mem_map.mp hb
        subst e
        rw [mem_fv_app]
        exact ⟨a, ha, ihs y a ha hfv⟩
      | ifEq =>
        simp only [txTm] at h
        rw [mem_fv_app] at h
        obtain ⟨b, hb, hfv⟩ := h
        obtain ⟨a, ha, e⟩ := List.mem_map.mp hb
        subst e
        rw [mem_fv_app]
        exact ⟨a, ha, ihs y a ha hfv⟩)
    (by intro y b hb; cases hb)
    (by
      intro a as' iha ihs' y b hb hfv
      cases hb with
      | head => exact iha y hfv
      | tail _ hb' => exact ihs' y b hb' hfv)
    u

/-! ### Simulation: the transform preserves `whnf`, `evalC`, `Evaluates` -/

/-- The arity a call to `f` must have (`params`, plus scrutinee for g-functions). -/
def arityOf (p : Prog) (f : String) : Nat :=
  (paramsOf p f).length + (if isGOf p f then 1 else 0)

/-- At a call `f(as)`, merged parameter positions carry equal arguments. -/
def mergeOkAt (p : Prog) (spec : Spec) (isG : String → Bool) (f : String) (as : List Tm) : Prop :=
  ∀ x y, (x, .var y) ∈ renOf spec f →
    nth as (posOf (paramsOf p f) x + (if isG f then 1 else 0)) =
    nth as (posOf (paramsOf p f) y + (if isG f then 1 else 0))

/-- Every call inside `s` has correct arity and respects merges. -/
def CallInv (p : Prog) (spec : Spec) (isG : String → Bool) (s : Tm) : Prop :=
  ∀ f as, (f, as) ∈ callsOf s → as.length = arityOf p f ∧ mergeOkAt p spec isG f as

/-- All properties `spec` must satisfy for the transform of `(p, t)` to be semantics-preserving. -/
structure SpecOk (p : Prog) (t : Tm) (spec : Spec) : Prop where
  keepLen : ∀ f fx, spec.lookup f = some fx → (paramsOf p f).length = fx.keep.length
  uniform : ∀ r ∈ p, r.params = paramsOf p r.name
  callsP : ∀ r ∈ p, CallInv p spec (isGOf p) r.body
  callsT : CallInv p spec (isGOf p) t
  dead : ∀ f fx i x, spec.lookup f = some fx →
      nth fx.keep i = some false → nth (paramsOf p f) i = some x →
      (∀ u, (x, u) ∉ fx.ren) → ∀ r ∈ p, r.name = f →
        x ∉ (txTm spec (isGOf p) r.body).fv
  renVar : ∀ f fx x u, spec.lookup f = some fx → (x, u) ∈ fx.ren → ∃ y, u = .var y
  renDom : ∀ f fx x u, spec.lookup f = some fx → (x, u) ∈ fx.ren → x ∈ paramsOf p f
  renNodup : ∀ f fx, spec.lookup f = some fx → (fx.ren.map (·.1)).Nodup
  renKeep : ∀ f fx x y, spec.lookup f = some fx → (x, .var y) ∈ fx.ren →
      y ∈ paramsOf p f ∧
      nth fx.keep (posOf (paramsOf p f) y) = some true ∧
      nth fx.keep (posOf (paramsOf p f) x) = some false
  dom : ∀ r ∈ p, ∃ fx, spec.lookup r.name = some fx

theorem nth_of_lt {α : Type} : ∀ (as : List α) (i : Nat), i < as.length → ∃ a, nth as i = some a := by
  intro as i
  induction as generalizing i with
  | nil => intro h; exact absurd h (Nat.not_lt_zero _)
  | cons a as' ih =>
    intro h
    cases i with
    | zero => exact ⟨a, rfl⟩
    | succ i' =>
      obtain ⟨b, hb⟩ := ih i' (Nat.lt_of_succ_lt_succ h)
      exact ⟨b, hb⟩

/-- A bound key gives some value. -/
theorem lookup_some_of_mem {σ : Subst} {x : String} {u : Tm}
    (h : (x, u) ∈ σ) : ∃ v, σ.lookup x = some v := by
  induction σ with
  | nil => cases h
  | cons p σ' ih =>
    obtain ⟨y, v⟩ := p
    rcases List.mem_cons.mp h with he | hm
    · cases he
      exact ⟨u, by simp [List.lookup]⟩
    · have := ih hm
      by_cases hxy : (x == y) = true
      · exact ⟨v, by simp [List.lookup, hxy]⟩
      · have hb : (x == y) = false := by
          cases hx : x == y with
          | false => rfl
          | true => exact absurd hx hxy
        obtain ⟨v', hv'⟩ := this
        exact ⟨v', by simp [List.lookup, hb, hv']⟩

/-- A lookup miss means no binding. -/
theorem not_mem_of_lookup_none {σ : Subst} {x : String}
    (h : σ.lookup x = none) : ∀ u, (x, u) ∉ σ := by
  intro u hu
  obtain ⟨v, hv⟩ := lookup_some_of_mem hu
  rw [h] at hv
  exact absurd hv (by simp)

/-- In a key-nodup assoc list, membership determines lookup. -/
theorem lookup_of_mem_nodup {σ : Subst} {x : String} {u : Tm}
    (hnd : (σ.map (·.1)).Nodup) (h : (x, u) ∈ σ) : σ.lookup x = some u := by
  induction σ with
  | nil => cases h
  | cons p σ' ih =>
    obtain ⟨y, v⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnot, hnd'⟩ := hnd
    rcases List.mem_cons.mp h with he | hm
    · cases he
      simp only [List.lookup, beq_self_eq_true, ite_true]
    · have hne : (x == y) = false := by
        cases hb : x == y with
        | false => rfl
        | true =>
          have hx : x = y := eq_of_beq hb
          subst hx
          exact absurd (List.mem_map.mpr ⟨(x, u), hm, rfl⟩) hnot
      simp only [List.lookup, hne]
      exact ih hnd' hm

/-- `txRule` preserves name and pattern. -/
theorem txRule_name (spec : Spec) (isG : String → Bool) (r : Rule) :
    (txRule spec isG r).name = r.name := by
  unfold txRule
  split <;> (try split) <;> rfl

theorem txRule_pat (spec : Spec) (isG : String → Bool) (r : Rule) :
    (txRule spec isG r).pat = r.pat := by
  unfold txRule
  split <;> (try split) <;> rfl

theorem txRule_params (spec : Spec) (isG : String → Bool) (r : Rule) (fx : FunTx)
    (hfx : spec.lookup r.name = some fx) (hlen : r.params.length = fx.keep.length) :
    (txRule spec isG r).params = keptF (r.params.zip fx.keep) := by
  simp only [txRule, hfx]
  rw [if_pos (beq_iff_eq.mpr hlen)]
  rw [← keptF_eq]

theorem txRule_body (spec : Spec) (isG : String → Bool) (r : Rule) (fx : FunTx)
    (hfx : spec.lookup r.name = some fx) (hlen : r.params.length = fx.keep.length) :
    (txRule spec isG r).body = (txTm spec isG r.body).subst (renOf spec r.name) := by
  simp only [txRule, hfx]
  rw [if_pos (beq_iff_eq.mpr hlen)]

theorem txProg_first (spec : Spec) (isG : String → Bool) (p : Prog) (f : String) :
    (txProg spec isG p).first f = (p.first f).map (txRule spec isG) := by
  simp only [Prog.first, txProg, List.find?_map]
  congr 2
  funext r
  simp only [Function.comp_apply, txRule_name]

theorem txProg_clause (spec : Spec) (isG : String → Bool) (p : Prog) (f c : String) :
    (txProg spec isG p).clause f c = (p.clause f c).map (txRule spec isG) := by
  simp only [Prog.clause, txProg, List.find?_map]
  congr 2
  funext r
  simp only [Function.comp_apply, txRule_name, txRule_pat]

theorem find_none_all {α : Type} {p : α → Bool} {l : List α} :
    l.find? p = none → ∀ a ∈ l, p a = false := by
  induction l with
  | nil => intro h a ha; cases ha
  | cons b bs ih =>
    intro h a ha
    cases hb : p b with
    | true => simp [List.find?, hb] at h
    | false =>
      simp [List.find?, hb] at h
      rcases List.mem_cons.mp ha with e | hm
      · subst e; exact hb
      · exact h a hm

theorem find_some_mem {α : Type} {p : α → Bool} {l : List α} {a : α} :
    l.find? p = some a → a ∈ l ∧ p a = true := by
  induction l with
  | nil => intro h; simp [List.find?] at h
  | cons b bs ih =>
    intro h
    cases hb : p b with
    | true =>
      simp [List.find?, hb] at h
      subst h
      exact ⟨List.mem_cons_self, hb⟩
    | false =>
      simp [List.find?, hb] at h
      obtain ⟨hm, hp⟩ := ih h
      exact ⟨List.Mem.tail _ hm, hp⟩

/-- The first rule named `f` determines `isG`, and every `f`-rule agrees on `pat.isSome`. -/
theorem isGOf_eq (p : Prog) (hwf : WellFormed p) {r : Rule} (hr : r ∈ p) :
    isGOf p r.name = r.pat.isSome := by
  simp only [isGOf]
  cases hf : p.first r.name with
  | none =>
    exact absurd (find_none_all hf r hr) (by simp)
  | some r0 =>
    obtain ⟨hr0, hb⟩ := find_some_mem hf
    have hname : r0.name = r.name := eq_of_beq hb
    obtain ⟨hsame, _⟩ := hwf.2 r0 hr0 r hr hname
    exact hsame

theorem paramsOf_eq (p : Prog) {r : Rule} (hr : r ∈ p)
    (huni : ∀ r' ∈ p, r'.params = paramsOf p r'.name) : paramsOf p r.name = r.params := by
  rw [← huni r hr]

/-- `isAtom` is preserved. -/
theorem isAtom_tx (spec : Spec) (isG : String → Bool) : ∀ u : Tm,
    isAtom (txTm spec isG u) = isAtom u := by
  intro u
  cases u with
  | var x => simp [txTm, isAtom]
  | app hd as =>
    cases hd with
    | con c =>
      cases as with
      | nil => simp [txTm, isAtom]
      | cons a as' => simp [txTm, isAtom]
    | fn f => simp [txTm, isAtom]
    | ifEq => simp [txTm, isAtom]

/-- `sameAtom` is preserved. -/
theorem sameAtom_tx (spec : Spec) (isG : String → Bool) : ∀ a b : Tm,
    sameAtom (txTm spec isG a) (txTm spec isG b) = sameAtom a b := by
  intro a b
  cases a with
  | var x => simp [sameAtom, txTm]
  | app hd as =>
    cases hd with
    | con c =>
      cases as with
      | nil =>
        cases b with
        | var y => simp [sameAtom, txTm]
        | app hd2 bs =>
          cases hd2 with
          | con d =>
            cases bs with
            | nil => simp [sameAtom, txTm]
            | cons w ws => simp [sameAtom, txTm]
          | fn g => simp [sameAtom, txTm]
          | ifEq => simp [sameAtom, txTm]
      | cons a1 as1 => simp [sameAtom, txTm]
    | fn f => simp [sameAtom, txTm]
    | ifEq => simp [sameAtom, txTm]

/-- The call invariant extends across substitution. -/
theorem inv_subst {p : Prog} {spec : Spec} {σ : Subst}
    (hs : ∀ x v, σ.lookup x = some v → CallInv p spec (isGOf p) v) :
    ∀ u : Tm, CallInv p spec (isGOf p) u →
      CallInv p spec (isGOf p) (u.subst σ) := fun u hu f as h => by
  rcases callsOf_subst u σ f as h with ⟨as0, e, hc⟩ | ⟨x, v, hx, hc⟩
  · subst e
    obtain ⟨har, hm⟩ := hu f as0 hc
    constructor
    · rw [substList_eq_map, List.length_map]; exact har
    · intro x y hren
      have h1 := hm x y hren
      rw [substList_eq_map, nth_map, nth_map, h1]
  · exact hs x v hx f as hc

/-- `callsOf a ⊆ callsOfList as` when `a ∈ as`. -/
theorem callsOfList_mem {a : Tm} {as : List Tm} (ha : a ∈ as) :
    ∀ x, x ∈ callsOf a → x ∈ callsOfList as := by
  induction as with
  | nil => cases ha
  | cons b as' ih =>
    intro x hx
    rcases List.mem_cons.mp ha with e | hm
    · subst e
      exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (ih hm x hx)

/-- Calls in arguments of a call in `s` keep the invariant. -/
theorem callInv_arg {p : Prog} {spec : Spec} {s : Tm}
    (hinv : CallInv p spec (isGOf p) s)
    {f : String} {as : List Tm} (hcall : (f, as) ∈ callsOf s)
    {a : Tm} (ha : a ∈ as) : CallInv p spec (isGOf p) a := by
  intro g bs hbs
  exact hinv g bs (callsOf_arg s f as hcall g bs (callsOfList_mem ha (g, bs) hbs))

/-- The kept list at position `posOf`: the `i`-th name lands at `#trues below i`. -/
theorem posOf_eq_of_nth {ps : List String} (hnd : ps.Nodup) {i : Nat} {x : String}
    (h : nth ps i = some x) : posOf ps x = i := by
  induction ps generalizing i with
  | nil => simp [nth] at h
  | cons y ys ih =>
    simp only [List.nodup_cons] at hnd
    obtain ⟨hnot, hnd'⟩ := hnd
    cases i with
    | zero =>
      simp only [nth] at h
      cases h
      simp [posOf]
    | succ i' =>
      simp only [nth] at h
      have hne : (x == y) = false := by
        cases hb : x == y with
        | false => rfl
        | true =>
          have hxy : x = y := eq_of_beq hb
          subst hxy
          exact absurd (nth_mem h) hnot
      simp [posOf, hne]
      have := ih hnd' h
      omega

theorem mem_keptF_of_nth {α : Type} {as : List α} {keep : List Bool} {i : Nat} {x : α}
    (hlen : as.length = keep.length) (hi : nth keep i = some true) (hx : nth as i = some x) :
    x ∈ keptF (as.zip keep) := by
  have h := nth_keptF as keep i hlen hi
  rw [hx] at h
  exact nth_mem h

theorem posOf_keptF {ps : List String} {keep : List Bool} {i : Nat} {x : String}
    (hnd : ps.Nodup) (hlen : ps.length = keep.length)
    (hi : nth keep i = some true) (hx : nth ps i = some x) :
    posOf (keptF (ps.zip keep)) x = (keep.take i).count true := by
  apply posOf_eq_of_nth (nodup_keptF hnd)
  rw [nth_keptF ps keep i hlen hi, hx]

/-- `txS` on a parameter zip. -/
theorem txS_zip (spec : Spec) (isG : String → Bool) (ps : List String) (as : List Tm) :
    txS spec isG (ps.zip as) = ps.zip (as.map (txTm spec isG)) := by
  induction ps generalizing as with
  | nil => cases as <;> rfl
  | cons y ys ih =>
    cases as with
    | nil => rfl
    | cons a as' =>
      simp only [List.zip_cons_cons, txS, List.map_cons]
      exact congrArg _ (ih as')

/-- `keepArgs` on an f-call with matching arity is the kept list. -/
theorem keepArgs_eq_f {spec : Spec} {isG : String → Bool} {f : String} {fx : FunTx}
    (hl : spec.lookup f = some fx) (hg : isG f = false) {as : List Tm}
    (hlen : as.length = fx.keep.length) :
    keepArgs spec isG f as = keptF (as.zip fx.keep) := by
  simp [keepArgs, hl, hg, beq_iff_eq.mpr hlen]

/-- `keepArgs` on a g-call with matching arity keeps the scrutinee and the kept list. -/
theorem keepArgs_eq_g {spec : Spec} {isG : String → Bool} {f : String} {fx : FunTx}
    (hl : spec.lookup f = some fx) (hg : isG f = true) {a0 : Tm} {rest : List Tm}
    (hlen : rest.length = fx.keep.length) :
    keepArgs spec isG f (a0 :: rest) = a0 :: keptF (rest.zip fx.keep) := by
  simp [keepArgs, hl, hg, beq_iff_eq.mpr hlen]

/-- `keepArgs` leaves an arity-mismatched call alone (both fallback branches). -/
theorem keepArgs_eq_mismatch {spec : Spec} {isG : String → Bool} {f : String} {fx : FunTx}
    (hl : spec.lookup f = some fx) (hg : isG f = false) {as : List Tm}
    (hlen : as.length ≠ fx.keep.length) :
    keepArgs spec isG f as = as := by
  have hb : (as.length == fx.keep.length) = false := by
    cases h : (as.length == fx.keep.length)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hlen
  simp [keepArgs, hl, hg, hb]

theorem keepArgs_eq_mismatch_g {spec : Spec} {isG : String → Bool} {f : String} {fx : FunTx}
    (hl : spec.lookup f = some fx) (hg : isG f = true) {a0 : Tm} {rest : List Tm}
    (hlen : rest.length ≠ fx.keep.length) :
    keepArgs spec isG f (a0 :: rest) = a0 :: rest := by
  have hb : (rest.length == fx.keep.length) = false := by
    cases h : (rest.length == fx.keep.length)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hlen
  simp [keepArgs, hl, hg, hb]

theorem renOf_eq {spec : Spec} {f : String} {fx : FunTx}
    (h : spec.lookup f = some fx) : renOf spec f = fx.ren := by
  simp [renOf, h]

/-- Lookup in the kept-parameter substitution: the kept `i`-th param maps to `ws[i]`. -/
theorem sel_lookup {ps : List String} {keep : List Bool} {ws : List Tm} {x : String}
    (hnd : ps.Nodup) (hlen : ps.length = keep.length) (hwlen : ws.length = ps.length)
    (hx : x ∈ ps) (hk : nth keep (posOf ps x) = some true) :
    ((keptF (ps.zip keep)).zip (keptF (ws.zip keep))).lookup x =
      nth ws (posOf ps x) := by
  have hl1 : ps.length = keep.length := hlen
  have hl2 : ws.length = keep.length := by omega
  have hx' : x ∈ keptF (ps.zip keep) :=
    mem_keptF_of_nth hl1 hk (posOf_get hx)
  have hlen' : (keptF (ps.zip keep)).length = (keptF (ws.zip keep)).length := by
    rw [keptF_count ps keep hl1, keptF_count ws keep hl2]
  rw [lookup_zip (nodup_keptF hnd) hlen' hx']
  rw [posOf_keptF hnd hlen hk (posOf_get hx)]
  exact nth_keptF ws keep (posOf ps x) hl2 hk

/-- A lookup miss means a key has no binding. -/
theorem lookup_none_of_not_mem {σ : Subst} {x : String}
    (h : ∀ u, (x, u) ∉ σ) : σ.lookup x = none := by
  induction σ with
  | nil => rfl
  | cons p σ' ih =>
    obtain ⟨y, v⟩ := p
    have hne : (x == y) = false := by
      cases hb : x == y with
      | false => rfl
      | true =>
        have hxy : x = y := eq_of_beq hb
        subst hxy
        exact absurd (List.mem_cons_self) (h v)
    simp only [List.lookup, hne]
    exact ih (fun u hu => h u (List.Mem.tail _ hu))

/-- Positional equality of substitutions at a merged-or-kept parameter, relative to an
    arbitrary substitution `σ2'` that agrees with the kept-parameter zip on `r.params`.
    The core of the simulation: `r.params.zip ws` (the original substitution applied to
    already-transformed arguments) agrees with `fx.ren` mapped over `σ2'` on every
    parameter occurring free in the transformed body. -/
theorem key_param {p : Prog} {t : Tm} {spec : Spec} (h : SpecOk p t spec) (hwf : WellFormed p)
    {r : Rule} (hr : r ∈ p) {fx : FunTx} (hfx : spec.lookup r.name = some fx)
    {ws : List Tm} (hwlen : ws.length = r.params.length)
    (hmerge : ∀ x y, (x, .var y) ∈ fx.ren →
      nth ws (posOf r.params x) = nth ws (posOf r.params y))
    {σ2' : Subst}
    (hσ2' : ∀ z, z ∈ r.params →
      σ2'.lookup z =
        ((keptF (r.params.zip fx.keep)).zip (keptF (ws.zip fx.keep))).lookup z) :
    ∀ x, x ∈ (txTm spec (isGOf p) r.body).fv → x ∈ r.params →
      (r.params.zip ws).lookup x =
        ((((fx.ren.map fun (x, u) =>
            (x, Tm.subst σ2' u)) : Subst)
          ++ σ2').lookup x) := by
  intro x hxb hxp
  have hps : paramsOf p r.name = r.params := (h.uniform r hr).symm
  have hkl : r.params.length = fx.keep.length := by
    have hk := h.keepLen r.name fx hfx
    rw [hps] at hk
    exact hk
  have hnd : r.params.Nodup := by
    obtain ⟨hw, _⟩ := hwf
    obtain ⟨hndup, _⟩ := hw r hr
    exact (List.nodup_append.mp hndup).1
  have hpos : nth r.params (posOf r.params x) = some x := posOf_get hxp
  have hlt : posOf r.params x < r.params.length := posOf_lt hxp
  rw [lookup_zip hnd hwlen.symm hxp]
  cases hlk : (fx.ren).lookup x with
  | some u =>
    have hum : (x, u) ∈ fx.ren := lookup_mem hlk
    obtain ⟨y, hy⟩ := h.renVar r.name fx x u hfx hum
    subst hy
    obtain ⟨hyp, hky, hkx⟩ := h.renKeep r.name fx x y hfx hum
    have hσ' : σ2'.lookup y = nth ws (posOf r.params y) := by
      rw [hσ2' y (hps ▸ hyp)]
      apply sel_lookup hnd hkl hwlen (hps ▸ hyp)
      exact hps ▸ hky
    have hlk' : ((fx.ren.map fun (x, u) =>
          (x, Tm.subst σ2' u)) : Subst).lookup x =
        some ((Tm.var y).subst σ2') := by
      rw [lookup_map_val, hlk]
      rfl
    rw [lookup_append_left hlk']
    simp only [Tm.subst]
    rw [hσ']
    obtain ⟨aj, haj⟩ := nth_of_lt ws (posOf r.params y) (by
      have := posOf_lt hyp
      rw [hps] at this
      omega)
    rw [haj]
    simp only [Option.getD_some]
    have hm := hmerge x y hum
    rw [haj] at hm
    exact hm
  | none =>
    have hnotren : ∀ u, (x, u) ∉ fx.ren := not_mem_of_lookup_none hlk
    have hlk2 : ((fx.ren.map fun (x, u) =>
          (x, Tm.subst σ2' u)) : Subst).lookup x = none := by
      rw [lookup_map_val, hlk]
      rfl
    rw [lookup_append_right hlk2]
    cases hk : nth fx.keep (posOf r.params x) with
    | none =>
      have hlt' : posOf r.params x < fx.keep.length := by omega
      obtain ⟨b, hb⟩ := nth_of_lt fx.keep (posOf r.params x) hlt'
      rw [hb] at hk; exact absurd hk (by simp)
    | some k =>
      cases k with
      | true =>
        rw [hσ2' x hxp]
        exact (sel_lookup hnd hkl hwlen hxp hk).symm
      | false =>
        have hd := h.dead r.name fx (posOf r.params x) x hfx hk (hps ▸ hpos) hnotren r hr rfl
        exact absurd hxb hd

/-- f-case: transform distributes over the unfolding substitution. -/
theorem key_f {p : Prog} {t : Tm} {spec : Spec} (h : SpecOk p t spec) (hwf : WellFormed p)
    {r : Rule} (hr : r ∈ p) (hpat : r.pat = none) {fx : FunTx}
    (hfx : spec.lookup r.name = some fx) {as : List Tm}
    (hlen : as.length = r.params.length) (hm : mergeOkAt p spec (isGOf p) r.name as) :
    txTm spec (isGOf p) (r.body.subst (r.params.zip as)) =
      ((txTm spec (isGOf p) r.body).subst (renOf spec r.name)).subst
        ((keptF (r.params.zip fx.keep)).zip
          (keptF ((as.map (txTm spec (isGOf p))).zip fx.keep))) := by
  have hps : paramsOf p r.name = r.params := (h.uniform r hr).symm
  have hren : renOf spec r.name = fx.ren := renOf_eq hfx
  have e1 : txTm spec (isGOf p) (r.body.subst (r.params.zip as)) =
      (txTm spec (isGOf p) r.body).subst (r.params.zip (as.map (txTm spec (isGOf p)))) := by
    rw [txTm_subst, txS_zip]
  have e2 : ((txTm spec (isGOf p) r.body).subst (renOf spec r.name)).subst
        ((keptF (r.params.zip fx.keep)).zip (keptF ((as.map (txTm spec (isGOf p))).zip fx.keep))) =
      (txTm spec (isGOf p) r.body).subst
        ((renOf spec r.name).map (fun (x, u) =>
            (x, u.subst ((keptF (r.params.zip fx.keep)).zip
              (keptF ((as.map (txTm spec (isGOf p))).zip fx.keep)))))
          ++ (keptF (r.params.zip fx.keep)).zip
            (keptF ((as.map (txTm spec (isGOf p))).zip fx.keep))) := by
    rw [subst_subst]
  rw [e1, e2]
  apply subst_congr
  intro x hx
  have hxfv : x ∈ r.body.fv := fv_tx_subset spec (isGOf p) r.body x hx
  have hxp : x ∈ r.params := by
    obtain ⟨hw, _⟩ := hwf
    obtain ⟨_, hsub⟩ := hw r hr
    have := hsub x hxfv
    simpa [hpat] using this
  have hmrg : ∀ x y, (x, .var y) ∈ fx.ren →
      nth (as.map (txTm spec (isGOf p))) (posOf r.params x) =
      nth (as.map (txTm spec (isGOf p))) (posOf r.params y) := by
    intro x y hxy
    have hm' : nth as (posOf r.params x) = nth as (posOf r.params y) := by
      have hm0 := hm x y (hren ▸ hxy)
      simpa [hps, isGOf_eq p hwf hr, hpat] using hm0
    rw [nth_map, nth_map, hm']
  have hk := key_param h hwf hr hfx (by rw [List.length_map]; exact hlen) hmrg
    (fun z _ => rfl) x hx hxp
  rw [hren]
  exact congrArg (fun o => o.getD (.var x)) hk

/-- `map` of a zipped pair on the second component. -/
theorem zip_map_snd {α β γ : Type} (g : β → γ) (ps : List α) (as : List β) :
    (ps.zip as).map (fun (y, u) => (y, g u)) = ps.zip (as.map g) := by
  induction ps generalizing as with
  | nil => cases as <;> rfl
  | cons a ps' ih =>
    cases as with
    | nil => rfl
    | cons b as' => simp [List.zip_cons_cons, List.map_cons, ih as']

/-- g-case: transform distributes over the unfolding substitution. -/
theorem key_g {p : Prog} {t : Tm} {spec : Spec} (h : SpecOk p t spec) (hwf : WellFormed p)
    {r : Rule} (hr : r ∈ p) {cc : String} {ys : List String}
    (hpat : r.pat = some (cc, ys)) {fx : FunTx}
    (hfx : spec.lookup r.name = some fx) {a0 : Tm} {cs rest : List Tm}
    (hlen : rest.length = r.params.length) (hcslen : ys.length = cs.length)
    (hm : mergeOkAt p spec (isGOf p) r.name (a0 :: rest)) :
    txTm spec (isGOf p) (r.body.subst (ys.zip cs ++ r.params.zip rest)) =
      ((txTm spec (isGOf p) r.body).subst (renOf spec r.name)).subst
        (ys.zip (cs.map (txTm spec (isGOf p))) ++
          (keptF (r.params.zip fx.keep)).zip
            (keptF ((rest.map (txTm spec (isGOf p))).zip fx.keep))) := by
  have hps : paramsOf p r.name = r.params := (h.uniform r hr).symm
  have hren : renOf spec r.name = fx.ren := renOf_eq hfx
  obtain ⟨hndup, hsub⟩ := hwf.1 r hr
  have hpatv : (r.pat.map (·.2)).getD [] = ys := by simp [hpat]
  rw [hpatv] at hndup hsub
  obtain ⟨hndp, hndy, hdisj⟩ := List.nodup_append.mp hndup
  have e1 : txTm spec (isGOf p) (r.body.subst (ys.zip cs ++ r.params.zip rest)) =
      (txTm spec (isGOf p) r.body).subst
        (ys.zip (cs.map (txTm spec (isGOf p))) ++
          r.params.zip (rest.map (txTm spec (isGOf p)))) := by
    rw [txTm_subst]
    simp only [txS]
    rw [List.map_append, zip_map_snd, zip_map_snd]
  have e2 : ((txTm spec (isGOf p) r.body).subst (renOf spec r.name)).subst
        (ys.zip (cs.map (txTm spec (isGOf p))) ++
          (keptF (r.params.zip fx.keep)).zip
            (keptF ((rest.map (txTm spec (isGOf p))).zip fx.keep))) =
      (txTm spec (isGOf p) r.body).subst
        (((renOf spec r.name).map fun (x, t) =>
            (x, Tm.subst (ys.zip (cs.map (txTm spec (isGOf p))) ++
              (keptF (r.params.zip fx.keep)).zip
                (keptF ((rest.map (txTm spec (isGOf p))).zip fx.keep))) t))
          ++ ys.zip (cs.map (txTm spec (isGOf p))) ++
            (keptF (r.params.zip fx.keep)).zip
              (keptF ((rest.map (txTm spec (isGOf p))).zip fx.keep))) := by
    rw [subst_subst, List.append_assoc]
  rw [e1, e2]
  apply subst_congr
  intro x hx
  have hxfv : x ∈ r.body.fv := fv_tx_subset spec (isGOf p) r.body x hx
  have hxmem : x ∈ r.params ++ ys := hsub x hxfv
  rcases List.mem_append.mp hxmem with hxp | hxy
  · -- x ∈ r.params (hence x ∉ ys)
    have hxny : x ∉ ys := fun hyx => hdisj x hxp x hyx rfl
    have hmerge : ∀ x y, (x, .var y) ∈ fx.ren →
        nth (rest.map (txTm spec (isGOf p))) (posOf r.params x) =
        nth (rest.map (txTm spec (isGOf p))) (posOf r.params y) := by
      intro x y hxyr
      have hm' : nth rest (posOf r.params x) = nth rest (posOf r.params y) := by
        have hm0 := hm x y (hren ▸ hxyr)
        simpa [hps, isGOf_eq p hwf hr, hpat, nth] using hm0
      rw [nth_map, nth_map, hm']
    have hσ2' : ∀ z, z ∈ r.params →
        (ys.zip (cs.map (txTm spec (isGOf p))) ++
          (keptF (r.params.zip fx.keep)).zip
            (keptF ((rest.map (txTm spec (isGOf p))).zip fx.keep))).lookup z =
        ((keptF (r.params.zip fx.keep)).zip
          (keptF ((rest.map (txTm spec (isGOf p))).zip fx.keep))).lookup z := by
      intro z hz
      rw [lookup_append_right (lookup_zip_none (fun hyz => hdisj z hz z hyz rfl))]
    have hk := key_param h hwf hr hfx (by rw [List.length_map]; exact hlen) hmerge hσ2' x hx hxp
    rw [lookup_append_right (lookup_zip_none hxny), hren]
    simpa only [List.append_assoc] using congrArg (fun o => o.getD (.var x)) hk
  · -- x ∈ ys (hence x ∉ r.params)
    have hxnp : x ∉ r.params := fun hpx => hdisj x hpx x hxy rfl
    obtain ⟨cy, hcy⟩ := nth_of_lt (cs.map (txTm spec (isGOf p))) (posOf ys x) (by
      have := posOf_lt hxy
      rw [List.length_map]
      omega)
    have hyl : (ys.zip (cs.map (txTm spec (isGOf p)))).lookup x =
        nth (cs.map (txTm spec (isGOf p))) (posOf ys x) :=
      lookup_zip hndy (by rw [List.length_map]; exact hcslen) hxy
    rw [← hyl] at hcy
    -- LHS: append-left
    rw [lookup_append_left hcy]
    -- RHS: ren has no x-binding
    have hrennone : (fx.ren).lookup x = none := by
      apply lookup_none_of_not_mem
      intro u hum
      have hxdom := h.renDom r.name fx x u hfx hum
      rw [hps] at hxdom
      exact hxnp hxdom
    have hlk2 : (((renOf spec r.name).map fun (x, t) =>
          (x, Tm.subst (ys.zip (cs.map (txTm spec (isGOf p))) ++
            (keptF (r.params.zip fx.keep)).zip
              (keptF ((rest.map (txTm spec (isGOf p))).zip fx.keep))) t)) : Subst).lookup x =
        none := by
      rw [hren, lookup_map_val, hrennone]
      rfl
    have e2' : List.lookup x (((renOf spec r.name).map fun (x, t) =>
          (x, Tm.subst (ys.zip (cs.map (txTm spec (isGOf p))) ++
            (keptF (r.params.zip fx.keep)).zip
              (keptF ((rest.map (txTm spec (isGOf p))).zip fx.keep))) t)) ++
        ys.zip (cs.map (txTm spec (isGOf p))) ++
          (keptF (r.params.zip fx.keep)).zip
            (keptF ((rest.map (txTm spec (isGOf p))).zip fx.keep))) = some cy := by
      simpa only [List.append_assoc] using
        (lookup_append_right hlk2).trans (lookup_append_left hcy)
    simpa only [List.append_assoc] using
      (congrArg (fun o => o.getD (.var x)) e2').symm
/-- `CallInv` on an application gives `CallInv` on every argument. -/
theorem callInv_app_arg {p : Prog} {spec : Spec} {hd : Head}
    {as : List Tm} (hinv : CallInv p spec (isGOf p) (.app hd as))
    {a : Tm} (ha : a ∈ as) : CallInv p spec (isGOf p) a := by
  intro g bs hbs
  cases hd with
  | fn f =>
    apply hinv g bs
    exact List.mem_cons_of_mem _ (callsOfList_mem ha (g, bs) hbs)
  | _ => exact hinv g bs (callsOfList_mem ha (g, bs) hbs)

/-- A zip-lookup value is an argument. -/
theorem zip_lookup_mem {ps : List String} {as : List Tm} {x : String} {v : Tm}
    (h : (ps.zip as).lookup x = some v) : v ∈ as := by
  induction ps generalizing as with
  | nil => cases as <;> simp [List.zip] at h
  | cons y ys ih =>
    cases as with
    | nil => simp [List.zip] at h
    | cons a as' =>
      simp only [List.zip_cons_cons] at h
      by_cases hxy : x == y
      · simp only [List.lookup, hxy] at h
        cases h
        exact List.mem_cons_self
      · have hb : (x == y) = false := by
          cases hb2 : x == y with
          | false => rfl
          | true => exact absurd hb2 hxy
        simp only [List.lookup, hb] at h
        exact List.mem_cons_of_mem a (ih h)

/-- An append-lookup hit comes from one side. -/
theorem lookup_append_elim {σ τ : Subst} {x : String} {v : Tm}
    (h : (σ ++ τ).lookup x = some v) : σ.lookup x = some v ∨ τ.lookup x = some v := by
  cases hσ : σ.lookup x with
  | some u =>
    have e : u = v := Option.some.inj ((lookup_append_left hσ).symm.trans h)
    exact Or.inl (congrArg Option.some e)
  | none =>
    rw [lookup_append_right hσ] at h
    exact Or.inr h

/-- `CallInv` on the unfolding substitution of an f-call. -/
theorem callInv_f_subst {p : Prog} {t : Tm} {spec : Spec}
    (h : SpecOk p t spec) {r : Rule} (hr : r ∈ p)
    {as : List Tm} (hinv : CallInv p spec (isGOf p) (.app (.fn r.name) as)) :
    CallInv p spec (isGOf p) (r.body.subst (r.params.zip as)) := by
  apply inv_subst (σ := r.params.zip as)
  · intro x v hv
    exact callInv_app_arg hinv (zip_lookup_mem hv)
  · exact h.callsP r hr

/-- `CallInv` on the unfolding substitution of a g-call. -/
theorem callInv_g_subst {p : Prog} {t : Tm} {spec : Spec}
    (h : SpecOk p t spec) {r : Rule} (hr : r ∈ p)
    {a : Tm} {rest : List Tm}
    (hinv : CallInv p spec (isGOf p) (.app (.fn r.name) (a :: rest)))
    {ys : List String} {cs : List Tm}
    (hcs : ∀ v ∈ cs, CallInv p spec (isGOf p) v) :
    CallInv p spec (isGOf p) (r.body.subst (ys.zip cs ++ r.params.zip rest)) := by
  apply inv_subst (σ := ys.zip cs ++ r.params.zip rest)
  · intro x v hv
    rcases lookup_append_elim hv with hl | hr2
    · exact hcs v (zip_lookup_mem hl)
    · have ha : v ∈ (a :: rest) := List.mem_cons_of_mem a (zip_lookup_mem hr2)
      exact callInv_app_arg hinv ha
  · exact h.callsP r hr

/-- `whnf` preserves `CallInv` (the whnf of an invariant term is invariant). -/
theorem callInv_whnf {p : Prog} {t : Tm} {spec : Spec}
    (h : SpecOk p t spec) :
    ∀ n s v k, CallInv p spec (isGOf p) s → whnf n p s = some (v, k) →
      CallInv p spec (isGOf p) v := by
  intro n
  induction n with
  | zero => intro s v k _ hw; simp [whnf] at hw
  | succ n ih =>
    intro s v k hinv hw
    cases s with
    | var x => simp [whnf] at hw
    | app hd as =>
      cases hd with
      | con c =>
        simp only [whnf] at hw
        cases hw
        exact hinv
      | ifEq =>
        cases as with
        | nil => simp [whnf] at hw
        | cons a as1 =>
          cases as1 with
          | nil => simp [whnf] at hw
          | cons b as2 =>
            cases as2 with
            | nil => simp [whnf] at hw
            | cons t0 as3 =>
              cases as3 with
              | nil => simp [whnf] at hw
              | cons e as4 =>
                cases as4 with
                | cons w ws => simp [whnf] at hw
                | nil =>
                  simp only [whnf] at hw
                  cases hwa : whnf n p a with
                  | none => simp [hwa] at hw
                  | some pak =>
                    obtain ⟨va, k1⟩ := pak
                    simp only [hwa] at hw
                    cases hat : isAtom va with
                    | false =>
                      rw [hat, if_neg (by simp)] at hw
                      cases hwe : whnf n p e with
                      | none => simp [hwe] at hw
                      | some pek =>
                        simp only [hwe, Option.map_some] at hw
                        cases hw
                        exact ih e pek.1 pek.2
                          (callInv_app_arg hinv
                            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                              (List.mem_cons_of_mem _
                                List.mem_cons_self))))
                          hwe
                    | true =>
                      rw [hat, if_pos rfl] at hw
                      cases hwb : whnf n p b with
                      | none => simp [hwb] at hw
                      | some pbk =>
                        obtain ⟨vb, k2⟩ := pbk
                        simp only [hwb] at hw
                        cases hsab : sameAtom va vb with
                        | true =>
                          rw [hsab, if_pos rfl] at hw
                          cases hwt : whnf n p t0 with
                          | none => simp [hwt] at hw
                          | some ptk =>
                            simp only [hwt, Option.map_some] at hw
                            cases hw
                            exact ih t0 ptk.1 ptk.2
                              (callInv_app_arg hinv
                                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                                  List.mem_cons_self)))
                              hwt
                        | false =>
                          rw [hsab, if_neg (by simp)] at hw
                          cases hwe : whnf n p e with
                          | none => simp [hwe] at hw
                          | some pek =>
                            simp only [hwe, Option.map_some] at hw
                            cases hw
                            exact ih e pek.1 pek.2
                              (callInv_app_arg hinv
                                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                                  (List.mem_cons_of_mem _
                                    List.mem_cons_self))))
                              hwe
      | fn f =>
        simp only [whnf] at hw
        cases hf0 : p.first f with
        | none => simp [hf0] at hw
        | some r0 =>
          simp only [hf0] at hw
          obtain ⟨hr0, hb0⟩ := find_some_mem hf0
          have hname : r0.name = f := eq_of_beq hb0
          cases hpat : r0.pat with
          | none =>
            simp only [hpat] at hw
            by_cases hlen : r0.params.length == as.length
            · rw [hlen] at hw
              cases hwb : whnf n p (r0.body.subst (r0.params.zip as)) with
              | none => simp [hwb] at hw
              | some pbk =>
                simp only [hwb, Option.map_some] at hw
                cases hw
                have hinv' : CallInv p spec (isGOf p) (.app (.fn r0.name) as) :=
                  hname ▸ hinv
                exact ih _ pbk.1 pbk.2 (callInv_f_subst h hr0 hinv') hwb
            · simp [hlen] at hw
          | some pc =>
            obtain ⟨cc, ys⟩ := pc
            simp only [hpat] at hw
            cases as with
            | nil => simp at hw
            | cons a rest =>
              cases hwa : whnf n p a with
              | none => simp [hwa] at hw
              | some pak =>
                obtain ⟨va, k1⟩ := pak
                cases va with
                | app hd2 cs =>
                  cases hd2 with
                  | con c =>
                    simp only [hwa] at hw
                    cases hcl : p.clause f c with
                    | none => simp [hcl] at hw
                    | some r =>
                      rw [hcl] at hw
                      obtain ⟨hrmem, hbn⟩ := find_some_mem hcl
                      split at hw
                      · rename_i rn2 fst2 ysB paramsB bodyB hpeq
                        cases hpeq
                        by_cases hlen :
                            ysB.length == cs.length && paramsB.length == rest.length
                        · rw [if_pos hlen] at hw
                          cases hwb : whnf n p
                              (bodyB.subst (ysB.zip cs ++ paramsB.zip rest)) with
                          | none => simp [hwb] at hw
                          | some pbk =>
                            simp only [hwb, Option.map_some] at hw
                            cases hw
                            have hinvA : CallInv p spec (isGOf p) a :=
                              callInv_app_arg hinv List.mem_cons_self
                            have hinvCon : CallInv p spec (isGOf p) (.app (.con c) cs) :=
                              ih a (.app (.con c) cs) k1 hinvA hwa
                            have hcs : ∀ v ∈ cs, CallInv p spec (isGOf p) v :=
                              fun v hv => callInv_app_arg hinvCon hv
                            have hnr : rn2 = f := eq_of_beq (Bool.and_eq_true_iff.mp hbn).1
                            have hinv' : CallInv p spec (isGOf p)
                                (.app (.fn rn2) (a :: rest)) := hnr ▸ hinv
                            exact ih _ pbk.1 pbk.2
                              (callInv_g_subst h hrmem hinv' hcs) hwb
                        · rw [if_neg hlen] at hw
                          simp at hw
                      · simp at hw
                  | _ => simp [hwa] at hw
                | _ => simp [hwa] at hw

/-- `CallInv` of an `ifEq` argument list decomposes. -/
theorem callInv_ifEq_arg {p : Prog} {spec : Spec} {as : List Tm}
    (hinv : CallInv p spec (isGOf p) (.app .ifEq as))
    {a : Tm} (ha : a ∈ as) : CallInv p spec (isGOf p) a :=
  callInv_app_arg hinv ha

/-- The exact simulation: `whnf` of the transformed term in the transformed program
    is the transform of the original `whnf`. -/
theorem whnf_sim {p : Prog} {t : Tm} {spec : Spec}
    (h : SpecOk p t spec) (hwf : WellFormed p) :
    ∀ n s, CallInv p spec (isGOf p) s →
      whnf n (txProg spec (isGOf p) p) (txTm spec (isGOf p) s) =
        (whnf n p s).map fun (v, k) => (txTm spec (isGOf p) v, k) := by
  intro n
  induction n with
  | zero => intro s _; rfl
  | succ n ih =>
    intro s hinv
    cases s with
    | var x => simp only [txTm, whnf, Option.map, List.map_nil, List.map_cons]
    | app hd as =>
      cases hd with
      | con c => simp only [txTm, whnf, Option.map, List.map_nil, List.map_cons]
      | ifEq =>
        cases as with
        | nil => simp only [txTm, whnf, Option.map, List.map_nil, List.map_cons]
        | cons a as1 =>
          cases as1 with
          | nil => simp only [txTm, whnf, Option.map, List.map_nil, List.map_cons]
          | cons b as2 =>
            cases as2 with
            | nil => simp only [txTm, whnf, Option.map, List.map_nil, List.map_cons]
            | cons t0 as3 =>
              cases as3 with
              | nil => simp only [txTm, whnf, Option.map, List.map_nil, List.map_cons]
              | cons e as4 =>
                cases as4 with
                | cons w ws => simp only [txTm, whnf, Option.map, List.map_nil, List.map_cons]
                | nil =>
                  simp only [txTm, List.map_cons, List.map_nil, whnf]
                  rw [ih a (callInv_ifEq_arg hinv (by simp))]
                  cases hwa : whnf n p a with
                  | none => rfl
                  | some pak =>
                    obtain ⟨va, k1⟩ := pak
                    simp only [hwa, Option.map_some]
                    rw [isAtom_tx]
                    cases hat : isAtom va with
                    | false =>
                      rw [if_neg (by simp)]
                      rw [ih e (callInv_ifEq_arg hinv (by simp))]
                      cases hwe : whnf n p e with
                      | none => simp [hwe]
                      | some pek => simp [hwe]
                    | true =>
                      rw [if_pos rfl]
                      rw [ih b (callInv_ifEq_arg hinv
                        (by simp))]
                      cases hwb : whnf n p b with
                      | none => simp [hwb]
                      | some pbk =>
                        obtain ⟨vb, k2⟩ := pbk
                        simp only [hwb, Option.map_some]
                        rw [sameAtom_tx]
                        cases hsab : sameAtom va vb with
                        | true =>
                          rw [if_pos rfl]
                          rw [ih t0 (callInv_ifEq_arg hinv
                            (by simp))]
                          cases hwt : whnf n p t0 with
                          | none => simp [hwt]
                          | some ptk => simp [hwt]
                        | false =>
                          rw [if_neg (by simp)]
                          rw [ih e (callInv_ifEq_arg hinv (by simp))]
                          cases hwe : whnf n p e with
                          | none => simp [hwe]
                          | some pek => simp [hwe]
      | fn f =>
        obtain ⟨har, hmrg⟩ := hinv f as List.mem_cons_self
        simp only [txTm, whnf]
        rw [txProg_first]
        cases hf0 : p.first f with
        | none => simp [hf0]
        | some r0 =>
          simp only [hf0, Option.map_some]
          obtain ⟨hr0, hb0⟩ := find_some_mem hf0
          have hname : r0.name = f := eq_of_beq hb0
          obtain ⟨fx, hfx⟩ := h.dom r0 hr0
          have hfxf : spec.lookup f = some fx := hname ▸ hfx
          have hps : paramsOf p r0.name = r0.params := (h.uniform r0 hr0).symm
          have hlenr : r0.params.length = fx.keep.length := by
            rw [← hps]; exact h.keepLen _ _ hfx
          cases hpat : r0.pat with
          | none =>
            have hG : isGOf p r0.name = false := by
              rw [isGOf_eq p hwf hr0, hpat]; rfl
            have hGf : isGOf p f = false := hname ▸ hG
            have hpsf : paramsOf p f = r0.params := hname ▸ hps
            have har' : as.length = r0.params.length := by
              have h2 := har
              rw [arityOf, hpsf, hGf] at h2
              simpa using h2
            have hlen2 : (as.map (txTm spec (isGOf p))).length = fx.keep.length := by
              rw [List.length_map, har', hlenr]
            rw [txRule_pat spec (isGOf p) r0, hpat]
            rw [txRule_params spec (isGOf p) r0 fx hfx hlenr]
            rw [keepArgs_eq_f hfxf hGf hlen2]
            rw [keptF_count r0.params fx.keep hlenr,
                keptF_count (as.map (txTm spec (isGOf p))) fx.keep hlen2]
            rw [if_pos (beq_self_eq_true _), if_pos (beq_iff_eq.mpr har'.symm)]
            rw [txRule_body spec (isGOf p) r0 fx hfx hlenr]
            rw [← key_f h hwf hr0 hpat hfx har' (hname ▸ hmrg)]
            rw [ih _ (callInv_f_subst h hr0 (hname ▸ hinv))]
            simp only [Option.map_map]
            rfl
          | some pc =>
            obtain ⟨cc, ys0⟩ := pc
            have hG : isGOf p r0.name = true := by
              rw [isGOf_eq p hwf hr0, hpat]; rfl
            have hGf : isGOf p f = true := hname ▸ hG
            have hpsf : paramsOf p f = r0.params := hname ▸ hps
            have har' : as.length = r0.params.length + 1 := by
              have h2 := har
              rw [arityOf, hpsf, hGf] at h2
              simpa using h2
            rw [txRule_pat spec (isGOf p) r0, hpat]
            cases as with
            | nil => simp [txTm, keepArgs, hfxf, hGf]
            | cons a rest =>
              have hrest : rest.length = r0.params.length := Nat.succ.inj har'
              have hrest' : (rest.map (txTm spec (isGOf p))).length = fx.keep.length := by
                rw [List.length_map, hrest, hlenr]
              rw [List.map_cons, keepArgs_eq_g hfxf hGf hrest']
              dsimp only
              rw [ih a (callInv_app_arg hinv List.mem_cons_self)]
              cases hwa : whnf n p a with
              | none => simp [hwa]
              | some pak =>
                obtain ⟨va, k1⟩ := pak
                cases va with
                | var x => simp [hwa, txTm]
                | app hd2 cs =>
                  cases hd2 with
                  | fn g => simp [hwa, txTm]
                  | ifEq => simp [hwa, txTm]
                  | con c =>
                    simp only [hwa, Option.map_some, txTm]
                    rw [txProg_clause]
                    cases hcl : p.clause f c with
                    | none => simp only [hcl, Option.map_none]
                    | some r =>
                      simp only [hcl, Option.map_some]
                      obtain ⟨hrmem, hbn⟩ := find_some_mem hcl
                      have hnr : r.name = f := eq_of_beq (Bool.and_eq_true_iff.mp hbn).1
                      have hfx2 : spec.lookup r.name = some fx :=
                        (hname.trans hnr.symm) ▸ hfx
                      have hps2 : paramsOf p r.name = r.params :=
                        (h.uniform r hrmem).symm
                      have hlenr2 : r.params.length = fx.keep.length := by
                        rw [← hps2]; exact h.keepLen _ _ hfx2
                      have hpr : r.params.length = rest.length := by
                        rw [← hps2, hnr, hpsf]; exact hrest.symm
                      have htxr : txRule spec (isGOf p) r =
                          { name := r.name, pat := r.pat,
                            params := keptF (r.params.zip fx.keep),
                            body := (txTm spec (isGOf p) r.body).subst
                              (renOf spec r.name) } := by
                        simp only [txRule, hfx2]
                        rw [if_pos (beq_iff_eq.mpr hlenr2)]
                        congr 1
                        simp [keptF_eq]
                      rw [htxr]
                      cases r with
                      | mk rn rpat rps rbd =>
                        cases rpat with
                        | none => simp
                        | some pcy =>
                          obtain ⟨c2, ys2⟩ := pcy
                          dsimp only
                          rw [keptF_count rps fx.keep hlenr2,
                              keptF_count (rest.map (txTm spec (isGOf p))) fx.keep hrest',
                              List.length_map]
                          by_cases hlen : (ys2.length == cs.length &&
                              rps.length == rest.length) = true
                          · rw [if_pos hlen]
                            rw [if_pos (by
                              rw [beq_self_eq_true, Bool.and_true]
                              exact (Bool.and_eq_true_iff.mp hlen).1)]
                            rw [← key_g h hwf hrmem rfl hfx2 hpr.symm
                              (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hlen).1)
                              (hnr ▸ hmrg)]
                            have hinvA : CallInv p spec (isGOf p) a :=
                              callInv_app_arg hinv List.mem_cons_self
                            have hcs : ∀ v ∈ cs, CallInv p spec (isGOf p) v :=
                              fun v hv => callInv_app_arg
                                (callInv_whnf h n a (.app (.con c) cs) k1 hinvA hwa)
                                hv
                            rw [ih _ (callInv_g_subst h hrmem (hnr ▸ hinv) hcs)]
                            simp only [Option.map_map]
                            rfl
                          · rw [if_neg hlen]
                            rw [if_neg (by
                              intro hc
                              rw [beq_self_eq_true, Bool.and_true] at hc
                              exact hlen (Bool.and_eq_true_iff.mpr
                                ⟨hc, beq_iff_eq.mpr hpr⟩))]
                            rfl


theorem mapTx_fst {p : Prog} {spec : Spec} (rs : List (Tm × Nat)) :
    (rs.map fun x => (txTm spec (isGOf p) x.1, x.2)).map (·.1) =
      (rs.map (·.1)).map (txTm spec (isGOf p)) := by
  simp only [List.map_map]
  congr 1

theorem mapTx_snd {p : Prog} {spec : Spec} (rs : List (Tm × Nat)) :
    (rs.map fun x => (txTm spec (isGOf p) x.1, x.2)).map (·.2) =
      rs.map (·.2) := by
  simp only [List.map_map]
  congr 1

/-- `mapM` commutes with the simulation: evaluating the transformed argument list is the
    transformed evaluation of the original list. -/
theorem mapM_sim {p : Prog} {t : Tm} {spec : Spec}
    (h : SpecOk p t spec) (hwf : WellFormed p)
    {n : Nat}
    (ih : ∀ s, CallInv p spec (isGOf p) s →
      evalC n (txProg spec (isGOf p) p) (txTm spec (isGOf p) s) =
        (evalC n p s).map fun (v, k) => (txTm spec (isGOf p) v, k)) :
    ∀ (as : List Tm), (∀ a ∈ as, CallInv p spec (isGOf p) a) →
      ((as.map (txTm spec (isGOf p))).mapM
          (evalC n (txProg spec (isGOf p) p))) =
        (as.mapM (evalC n p)).map (·.map fun (v, k) =>
          (txTm spec (isGOf p) v, k)) := by
  intro as
  induction as with
  | nil => intro _; rfl
  | cons a as' iha =>
    intro hall
    simp only [List.map_cons, List.mapM_cons]
    rw [ih a (hall _ List.mem_cons_self)]
    rw [iha fun a2 ha2 => hall a2 (List.mem_cons_of_mem _ ha2)]
    cases hva : evalC n p a with
    | none => simp [hva]
    | some vk =>
      obtain ⟨v, k⟩ := vk
      simp only [hva, Option.map_some]
      cases hvs : as'.mapM (evalC n p) with
      | none => simp [hvs]
      | some rs =>
        simp [hvs, List.map_cons]

/-- `evalC` simulation: evaluating the transformed term in the transformed program is the
    transform of the original evaluation (same count). -/
theorem evalC_sim {p : Prog} {t : Tm} {spec : Spec}
    (h : SpecOk p t spec) (hwf : WellFormed p) :
    ∀ n s, CallInv p spec (isGOf p) s →
      evalC n (txProg spec (isGOf p) p) (txTm spec (isGOf p) s) =
        (evalC n p s).map fun (v, k) => (txTm spec (isGOf p) v, k) := by
  intro n
  induction n with
  | zero => intro s _; rfl
  | succ n ih =>
    intro s hinv
    simp only [evalC]
    rw [whnf_sim h hwf n s hinv]
    cases hw : whnf n p s with
    | none => simp
    | some vk =>
      obtain ⟨v, k⟩ := vk
      cases v with
      | var x => simp [hw, txTm]
      | app hd as =>
        cases hd with
        | fn g => simp [hw, txTm]
        | ifEq => simp [hw, txTm]
        | con c =>
          simp only [hw, Option.map_some, txTm]
          have hinvV : CallInv p spec (isGOf p) (.app (.con c) as) :=
            callInv_whnf h n s _ k hinv hw
          rw [mapM_sim h hwf ih as (fun a ha => callInv_app_arg hinvV ha)]
          simp only [Option.map_map]
          congr 1
          funext rs
          dsimp only [Function.comp]
          rw [mapTx_fst rs, mapTx_snd rs]
          simp only [txTm]

/-- `eval` simulation: the transformed program evaluates the transformed term to the
    transform of the original result. -/
theorem eval_sim {p : Prog} {t : Tm} {spec : Spec}
    (h : SpecOk p t spec) (hwf : WellFormed p)
    {n : Nat} {s : Tm} (hinv : CallInv p spec (isGOf p) s) :
    eval n (txProg spec (isGOf p) p) (txTm spec (isGOf p) s) =
      (eval n p s).map (txTm spec (isGOf p)) := by
  simp only [eval, evalC_sim h hwf n s hinv]
  cases evalC n p s with
  | none => rfl
  | some vk => obtain ⟨v, k⟩ := vk; rfl

/-- Preservation: if the original term evaluates to `v`, the transformed term evaluates to
    the transform of `v`. -/
theorem evaluates_tx {p : Prog} {t : Tm} {spec : Spec}
    (h : SpecOk p t spec) (hwf : WellFormed p)
    (hinv : CallInv p spec (isGOf p) t) {v : Tm}
    (hev : Evaluates p t v) :
    Evaluates (txProg spec (isGOf p) p) (txTm spec (isGOf p) t)
      (txTm spec (isGOf p) v) := by
  obtain ⟨n, hn⟩ := hev
  refine ⟨n, ?_⟩
  rw [eval_sim h hwf hinv, hn]
  rfl

/-- Reflection: if the transformed term evaluates to `v'`, the original term evaluates to a
    term whose transform is `v'` (the transform is not injective on dead arguments, so this
    existential form is the faithful converse). -/
theorem evaluates_of_tx {p : Prog} {t : Tm} {spec : Spec}
    (h : SpecOk p t spec) (hwf : WellFormed p)
    (hinv : CallInv p spec (isGOf p) t) {v' : Tm}
    (hev : Evaluates (txProg spec (isGOf p) p) (txTm spec (isGOf p) t) v') :
    ∃ v, Evaluates p t v ∧ txTm spec (isGOf p) v = v' := by
  obtain ⟨n, hn⟩ := hev
  rw [eval_sim h hwf hinv] at hn
  cases he : eval n p t with
  | none => simp [he] at hn
  | some v =>
    simp only [he, Option.map_some, Option.some.injEq] at hn
    exact ⟨v, ⟨n, he⟩, hn⟩

/-! ### Correctness of `specOf`

The computed specification satisfies `SpecOk` for well-formed inputs: clauses of a function
declare the same parameter list, all call sites have correct arity. The liveness fixpoint is
shown to terminate within `bound` because masks grow monotonically and are bounded in size. -/

theorem nth_eq_getElem {α : Type} : ∀ (l : List α) (i : Nat), nth l i = l[i]? := by
  intro l
  induction l with
  | nil => intro i; cases i <;> rfl
  | cons a as ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i' => exact ih i'

theorem getD_nth {α : Type} (l : List α) (i : Nat) (d : α) :
    l.getD i d = (nth l i).getD d := by
  unfold List.getD
  rw [← nth_eq_getElem]

theorem getD_mem {α : Type} (l : List α) {i : Nat} (hi : i < l.length) (d : α) :
    l.getD i d ∈ l := by
  rw [getD_nth]
  obtain ⟨a, ha⟩ := nth_of_lt l i hi
  rw [ha]
  simp only [Option.getD_some]
  exact nth_mem ha

theorem nth_range (n i : Nat) : nth (List.range n) i = if i < n then some i else none := by
  rw [nth_eq_getElem]
  by_cases hi : i < n
  · rw [if_pos hi]; exact List.getElem?_range hi
  · rw [if_neg hi]
    exact List.getElem?_eq_none (by simp only [List.length_range]; omega)

theorem posOf_getD {ps : List String} (hnd : ps.Nodup) {i : Nat} (hi : i < ps.length) (d : String) :
    posOf ps (ps.getD i d) = i := by
  obtain ⟨x, hx⟩ := nth_of_lt ps i hi
  have : ps.getD i d = x := by rw [getD_nth, hx]; rfl
  rw [this]
  exact posOf_inj hnd hx

theorem eraseDups_nodup_aux {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (n : Nat) (l : List α), l.length ≤ n → l.eraseDups.Nodup := by
  intro n
  induction n with
  | zero =>
    intro l hl
    cases l with
    | nil => simp
    | cons a as => simp only [List.length_cons] at hl; omega
  | succ n ihn =>
    intro l hl
    cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons]
      refine List.nodup_cons.mpr ⟨?_, ?_⟩
      · intro hm
        rw [List.mem_eraseDups] at hm
        obtain ⟨-, hna⟩ := List.mem_filter.mp hm
        simp at hna
      · apply ihn
        have hf : (as.filter fun b => !b == a).length ≤ as.length :=
          List.length_filter_le _ _
        simp only [List.length_cons] at hl
        omega

theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.Nodup := eraseDups_nodup_aux l.length l (Nat.le_refl _)

theorem mem_fnNames {p : Prog} {r : Rule} (hr : r ∈ p) : r.name ∈ fnNames p := by
  unfold fnNames
  rw [List.mem_eraseDups]
  exact List.mem_map.mpr ⟨r, hr, rfl⟩

/-- Names of a mapped pair-list are preserved by `eraseDups`-style reasoning. -/
theorem nodup_fst_eq {σ : Subst} (hnd : (σ.map (·.1)).Nodup) {x : String} {u u' : Tm}
    (h : (x, u) ∈ σ) (h' : (x, u') ∈ σ) : u = u' := by
  induction σ with
  | nil => cases h
  | cons p ps' ih =>
    obtain ⟨y, v⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnotin, hnd'⟩ := hnd
    rcases List.mem_cons.mp h with e | hm
    · rcases List.mem_cons.mp h' with e' | hm'
      · exact (Prod.mk.inj e).2.trans (Prod.mk.inj e').2.symm
      · have e1 : x = y := (Prod.mk.inj e).1
        have hxmem : y ∈ ps'.map (·.1) :=
          e1 ▸ List.mem_map.mpr ⟨(x, u'), hm', rfl⟩
        exact absurd hxmem hnotin
    · rcases List.mem_cons.mp h' with e' | hm'
      · have e1 : x = y := (Prod.mk.inj e').1
        have hxmem : y ∈ ps'.map (·.1) :=
          e1 ▸ List.mem_map.mpr ⟨(x, u), hm, rfl⟩
        exact absurd hxmem hnotin
      · exact ih hnd' hm hm'

/-- The liveness table used by `postPass`. -/
def liveOf (p : Prog) : List (String × List Bool) :=
  liveFix p ((p.map (·.params.length)).sum + 1)

/-- Lookup on a name-keyed pair list: membership plus nodup keys gives the value. -/
theorem pmap_lookup_of_mem_nodup {α : Type} {σ : List (String × α)}
    {x : String} {u : α} (hnd : (σ.map (·.1)).Nodup) (h : (x, u) ∈ σ) :
    σ.lookup x = some u := by
  induction σ with
  | nil => cases h
  | cons p σ' ih =>
    obtain ⟨y, v⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnot, hnd'⟩ := hnd
    rcases List.mem_cons.mp h with he | hm
    · cases he
      simp only [List.lookup, beq_self_eq_true, ite_true]
    · have hne : (x == y) = false := by
        cases hb : x == y with
        | false => rfl
        | true =>
          have hx : x = y := eq_of_beq hb
          subst hx
          exact absurd (List.mem_map.mpr ⟨(x, u), hm, rfl⟩) hnot
      simp only [List.lookup, hne]
      exact ih hnd' hm

/-- Lookup on a name-keyed pair list: absent keys give `none`. -/
theorem pmap_lookup_none {α : Type} {σ : List (String × α)} {x : String}
    (h : ∀ u, (x, u) ∉ σ) : σ.lookup x = none := by
  induction σ with
  | nil => rfl
  | cons p σ' ih =>
    obtain ⟨y, v⟩ := p
    have hne : (x == y) = false := by
      cases hb : x == y with
      | false => rfl
      | true =>
        have hxy : x = y := eq_of_beq hb
        subst hxy
        exact absurd (List.mem_cons_self) (h v)
    simp only [List.lookup, hne]
    exact ih (fun u hu => h u (List.Mem.tail _ hu))

/-- The representative vector of `f` under mask `m`. -/
def repsOf (p : Prog) (t : Tm) (m : List Bool) (f : String) : List (Option Nat) :=
  (List.range m.length).map fun i =>
    if m.getD i false then repOf p t f m i else none

/-- The keep mask `specOf` computes for `f` under mask `m`. -/
def keepOf (p : Prog) (t : Tm) (m : List Bool) (f : String) : List Bool :=
  let reps := repsOf p t m f
  (List.range m.length).map fun i =>
    m.getD i false && reps[i]? == some (some i)

/-- The renaming `specOf` computes for `f` under mask `m`. -/
def renOfSpec (p : Prog) (t : Tm) (m : List Bool) (f : String) : Subst :=
  let reps := repsOf p t m f
  let ps := paramsOf p f
  (List.range m.length).filterMap fun i =>
    match reps[i]? with
    | some (some j) => if j == i then none else
        some (ps.getD i "", .var (ps.getD j ""))
    | _ => none

/-- The per-function spec entry. -/
def mkEntry (p : Prog) (t : Tm) (live : List (String × List Bool)) (f : String) : FunTx :=
  let m := live.lookup f |>.getD []
  { keep := keepOf p t m f, ren := renOfSpec p t m f }

theorem specOf_eq (p : Prog) (t : Tm) :
    specOf p t = (fnNames p).map fun f => (f, mkEntry p t (liveOf p) f) := rfl

theorem map_fst_pair {α β : Type} : ∀ (l : List α) (g : α → β),
    (l.map fun x => (x, g x)).map (·.1) = l := by
  intro l
  induction l with
  | nil => intro g; rfl
  | cons a as ih =>
    intro g
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨trivial, ih g⟩

theorem spec_names (p : Prog) (t : Tm) :
    (specOf p t).map (·.1) = fnNames p := by
  rw [specOf_eq]
  exact map_fst_pair _ _

theorem fnNames_nodup (p : Prog) : (fnNames p).Nodup :=
  eraseDups_nodup _

theorem specOf_lookup {p : Prog} {t : Tm} {f : String} (hf : f ∈ fnNames p) :
    (specOf p t).lookup f = some (mkEntry p t (liveOf p) f) := by
  apply pmap_lookup_of_mem_nodup
  · rw [spec_names]; exact fnNames_nodup p
  · rw [specOf_eq]
    exact List.mem_map.mpr ⟨f, hf, rfl⟩

theorem specOf_lookup_none {p : Prog} {t : Tm} {f : String} (hf : f ∉ fnNames p) :
    (specOf p t).lookup f = none := by
  apply pmap_lookup_none
  intro u hu
  rw [specOf_eq] at hu
  obtain ⟨g, hg, he⟩ := List.mem_map.mp hu
  simp only [Prod.mk.injEq] at he
  exact hf (he.1 ▸ hg)

/-- Invariants of the liveness table: correct mask lengths, nodup names, all `fnNames`
    covered. -/
def liveInv (p : Prog) (l : List (String × List Bool)) : Prop :=
  (∀ f m, (f, m) ∈ l → m.length = (paramsOf p f).length) ∧
  (l.map (·.1)).Nodup ∧ l.map (·.1) = fnNames p

theorem map_fst_of : ∀ (l : List (String × List Bool))
    (g : String × List Bool → String × List Bool),
    (∀ x, (g x).1 = x.1) → (l.map g).map (·.1) = l.map (·.1) := by
  intro l
  induction l with
  | nil => intro g _; rfl
  | cons a as ih =>
    intro g hg
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨hg a, ih g hg⟩

theorem liveStep_fst {p : Prog} :
    ∀ (live : List (String × List Bool)),
      (liveStep p live).map (·.1) = live.map (·.1) := by
  intro live
  rw [liveStep]
  exact map_fst_of _ _ (fun x => by cases x; rfl)

theorem liveStep_inv {p : Prog} {live : List (String × List Bool)}
    (h : liveInv p live) : liveInv p (liveStep p live) := by
  obtain ⟨hlen, hnd, hnames⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro f m' hm'
    simp only [liveStep] at hm'
    obtain ⟨⟨f0, m0⟩, hm0, he⟩ := List.mem_map.mp hm'
    have he' : (f0, m0.mapIdx fun i old => old || p.any fun r =>
        r.name == f0 && (txMask (isGOf p) live r.body).fv.contains
          ((paramsOf p f0).getD i "")) = (f, m') := he
    simp only [Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    rw [List.length_mapIdx]
    exact hlen f0 m0 hm0
  · rw [liveStep_fst]; exact hnd
  · rw [liveStep_fst]; exact hnames

theorem liveInit_inv (p : Prog) :
    liveInv p ((fnNames p).map fun f =>
      (f, List.replicate (paramsOf p f).length false)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f m hm
    rw [List.mem_map] at hm
    obtain ⟨f0, hf0, he⟩ := hm
    have he' : (f0, List.replicate (paramsOf p f0).length false) = (f, m) := he
    simp only [Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    exact List.length_replicate
  · have e : ((fnNames p).map fun f =>
        (f, List.replicate (paramsOf p f).length false)).map (·.1) = fnNames p := by
      exact map_fst_pair _ _
    rw [e]
    exact fnNames_nodup p
  · exact map_fst_pair _ _

theorem liveFix_go_inv (p : Prog) :
    ∀ (k : Nat) (l : List (String × List Bool)),
      liveInv p l → liveInv p (liveFix.go p k l) := by
  intro k
  induction k with
  | zero => intro l h; exact h
  | succ k ih =>
    intro l h
    rw [liveFix.go]
    split
    · exact h
    · next he => exact ih _ (liveStep_inv h)

theorem liveOf_inv (p : Prog) : liveInv p (liveOf p) := by
  unfold liveOf liveFix
  exact liveFix_go_inv _ _ _ (liveInit_inv p)

/-- Count of still-dead positions in the table. -/
def countF (l : List (String × List Bool)) : Nat :=
  (l.map fun (_, m) => m.count false).sum

theorem mem_split {α : Type} {a : α} {l : List α} (h : a ∈ l) :
    ∃ l1 l2, l = l1 ++ a :: l2 := by
  induction l with
  | nil => cases h
  | cons b bs ih =>
    cases h with
    | head => exact ⟨[], bs, rfl⟩
    | tail _ hm =>
      obtain ⟨l1, l2, e⟩ := ih hm
      exact ⟨b :: l1, l2, e ▸ rfl⟩

theorem le_sum_of_mem {a : Nat} {l : List Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons b bs ih =>
    rw [List.sum_cons]
    cases h with
    | head => omega
    | tail _ hm => have := ih hm; omega

theorem count_pos_of_mem {a : Bool} {l : List Bool} (h : a ∈ l) :
    0 < l.count a := by
  induction l with
  | nil => cases h
  | cons b bs ih =>
    cases h with
    | head =>
      simp only [List.count_cons]
      rw [beq_self_eq_true]
      simp only [ite_true]
      omega
    | tail _ hm =>
      have hih := ih hm
      simp only [List.count_cons]
      cases hb : b == a with
      | true => simp
      | false => rw [if_neg (by decide)]; simpa using hih

theorem sum_le_of_mem {w : String × List Bool → Nat} :
    ∀ (sel l : List (String × List Bool)), sel.Nodup →
      (∀ s ∈ sel, s ∈ l) → (sel.map w).sum ≤ (l.map w).sum := by
  intro sel
  induction sel with
  | nil => intro l _ _; simp
  | cons s sel' ih =>
    intro l hnd hsub
    simp only [List.nodup_cons] at hnd
    obtain ⟨hnotin, hnd'⟩ := hnd
    obtain ⟨l1, l2, e⟩ := mem_split (hsub s List.mem_cons_self)
    have hsub' : ∀ s' ∈ sel', s' ∈ l1 ++ l2 := by
      intro s' hs'
      have hs'l := hsub s' (List.mem_cons_of_mem _ hs')
      rw [e] at hs'l
      rcases List.mem_append.mp hs'l with h1 | h2
      · exact List.mem_append_left l2 h1
      · rcases List.mem_cons.mp h2 with he | h3
        · exfalso
          exact hnotin (he ▸ hs')
        · exact List.mem_append_right l1 h3
    have ih' := ih (l1 ++ l2) hnd' hsub'
    rw [List.map_cons, List.sum_cons]
    rw [e, List.map_append, List.sum_append]
    rw [List.map_append, List.sum_append] at ih'
    simp only [List.map_cons, List.sum_cons]
    omega

theorem map_eq_self {α : Type} : ∀ (l : List α) (F : α → α),
    (∀ x ∈ l, F x = x) → l.map F = l := by
  intro l
  induction l with
  | nil => intro F _; rfl
  | cons a as ih =>
    intro F hF
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨hF a List.mem_cons_self, ih F (fun x hx => hF x (List.mem_cons_of_mem _ hx))⟩

theorem map_ne_self {α : Type} {l : List α} {F : α → α}
    (h : l.map F ≠ l) : ∃ x ∈ l, F x ≠ x := by
  induction l with
  | nil => exact absurd rfl h
  | cons a as ih =>
    simp only [List.map_cons] at h
    by_cases ha : F a = a
    · have : as.map F ≠ as := fun he => h (by rw [ha, he])
      obtain ⟨x, hx, hxF⟩ := ih this
      exact ⟨x, List.mem_cons_of_mem _ hx, hxF⟩
    · exact ⟨a, List.mem_cons_self, ha⟩

theorem count_false_cons (a : Bool) (l : List Bool) :
    (a :: l).count false = l.count false + (if a then 0 else 1) := by
  cases a <;> simp [List.count_cons]

/-- `mapIdx` with an `or`-update never increases the count of `false`. -/
theorem countF_mapIdx_le : ∀ (m : List Bool) (g : Nat → Bool → Bool)
    (c : Nat → Bool), (∀ i b, g i b = (b || c i)) →
    (m.mapIdx g).count false ≤ m.count false := by
  intro m
  induction m with
  | nil => intro g c _; exact Nat.le.refl
  | cons a as ih =>
    intro g c hg
    rw [List.mapIdx_cons, count_false_cons, count_false_cons]
    have hle := ih (fun i => g (i + 1)) (fun i => c (i + 1))
      (fun i b => hg (i + 1) b)
    cases a with
    | true =>
      rw [hg 0 true, Bool.true_or]
      simp
      omega
    | false =>
      rw [hg 0 false, Bool.false_or]
      cases hc : c 0 with
      | true => simp [hc]; omega
      | false => simp [hc]; omega

/-- If `mapIdx` changed position `i` from `false`, the false-count strictly drops. -/
theorem countF_mapIdx_lt : ∀ (m : List Bool) (g : Nat → Bool → Bool)
    (c : Nat → Bool), (∀ i b, g i b = (b || c i)) →
    ∀ i, m.getD i false = false → c i = true → i < m.length →
    (m.mapIdx g).count false < m.count false := by
  intro m
  induction m with
  | nil => intro g c _ i _ _ hi; simp at hi
  | cons a as ih =>
    intro g c hg i hf hc hi
    rw [List.mapIdx_cons, count_false_cons, count_false_cons]
    have hle := countF_mapIdx_le as (fun j => g (j + 1)) (fun j => c (j + 1))
      (fun j b => hg (j + 1) b)
    cases i with
    | zero =>
      have e : a = false := hf
      subst e
      rw [hg 0 false, Bool.false_or, hc]
      simp
      omega
    | succ i' =>
      have hf' : as.getD i' false = false := hf
      have hi' : i' < as.length := by
        simp only [List.length_cons] at hi; omega
      have hlt := ih (fun j => g (j + 1)) (fun j => c (j + 1))
        (fun j b => hg (j + 1) b) i' hf' hc hi'
      cases a with
      | true =>
        rw [hg 0 true, Bool.true_or]
        simp
        omega
      | false =>
        rw [hg 0 false, Bool.false_or]
        cases hc0 : c 0 with
        | true => simp [hc0]; omega
        | false => simp [hc0]; omega

/-- `mapIdx g m ≠ m` gives a position where `g` changed a `false` to `true`. -/
theorem mapIdx_ne_of : ∀ (m : List Bool) (g : Nat → Bool → Bool)
    (c : Nat → Bool), (∀ i b, g i b = (b || c i)) →
    m.mapIdx g ≠ m → ∃ i < m.length, m.getD i false = false ∧ c i = true := by
  intro m
  induction m with
  | nil => intro g c _ hne; exact absurd rfl hne
  | cons a as ih =>
    intro g c hg hne
    rw [List.mapIdx_cons] at hne
    by_cases ha : g 0 a = a
    · have hne' : as.mapIdx (fun i => g (i + 1)) ≠ as :=
        fun he => hne (by rw [ha, he])
      obtain ⟨i, hi, hf, hc⟩ := ih (fun i => g (i + 1)) (fun i => c (i + 1))
        (fun j b => hg (j + 1) b) hne'
      exact ⟨i + 1, by simp [hi], hf, hc⟩
    · cases a with
      | true =>
        rw [hg 0 true, Bool.true_or] at ha
        exact absurd rfl ha
      | false =>
        have hc0 : c 0 = true := by
          cases hcc : c 0 with
          | true => rfl
          | false =>
            rw [hg 0 false, hcc, Bool.false_or] at ha
            exact absurd rfl ha
        exact ⟨0, by simp, rfl, hc0⟩

/-- `mapIdx` is the identity when `g` fixes every stored value. -/
theorem mapIdx_eq_of_forall : ∀ (m : List Bool) (g : Nat → Bool → Bool),
    (∀ i v, m[i]? = some v → g i v = v) → m.mapIdx g = m := by
  intro m
  induction m with
  | nil => intro g _; rfl
  | cons a as ih =>
    intro g h
    rw [List.mapIdx_cons]
    have h0 : g 0 a = a := h 0 a rfl
    have ht : as.mapIdx (fun i => g (i + 1)) = as := ih (fun i => g (i + 1))
      (fun i v hv => h (i + 1) v hv)
    rw [h0, ht]

/-- `l.map F ≠ l` lifts to a changed entry of `liveStep`. -/
theorem liveStep_ne_mem {p : Prog} {live : List (String × List Bool)}
    (hne : liveStep p live ≠ live) :
    ∃ f m, (f, m) ∈ live ∧
      (m.mapIdx fun i old => old || p.any fun r =>
        r.name == f && (txMask (isGOf p) live r.body).fv.contains
          ((paramsOf p f).getD i "")) ≠ m := by
  rw [liveStep] at hne
  obtain ⟨⟨f, m⟩, hm, hF⟩ := map_ne_self hne
  refine ⟨f, m, hm, ?_⟩
  intro e
  apply hF
  show (f, m.mapIdx fun i old => old || p.any fun r =>
      r.name == f && (txMask (isGOf p) live r.body).fv.contains
        ((paramsOf p f).getD i "")) = (f, m)
  rw [e]

theorem sum_le_of_le : ∀ (l : List (String × List Bool))
    (f' f : String × List Bool → Nat),
    (∀ x ∈ l, f' x ≤ f x) → (l.map f').sum ≤ (l.map f).sum := by
  intro l
  induction l with
  | nil => intro _ _ _; simp
  | cons a as ih =>
    intro f' f h
    simp only [List.map_cons, List.sum_cons]
    have h1 := h _ List.mem_cons_self
    have h2 := ih f' f (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem sum_lt_of_le_of_lt : ∀ (l : List (String × List Bool))
    (f' f : String × List Bool → Nat),
    (∀ x ∈ l, f' x ≤ f x) → (∃ x ∈ l, f' x < f x) →
    (l.map f').sum < (l.map f).sum := by
  intro l
  induction l with
  | nil => intro _ _ _ ⟨x, hx, _⟩; cases hx
  | cons a as ih =>
    intro f' f hle ⟨x, hx, hlt⟩
    rcases List.mem_cons.mp hx with he | hm
    · subst he
      simp only [List.map_cons, List.sum_cons]
      have h1 := hle _ List.mem_cons_self
      have h2 := sum_le_of_le as f' f
        (fun y hy => hle y (List.mem_cons_of_mem _ hy))
      omega
    · simp only [List.map_cons, List.sum_cons]
      have h1 := hle _ List.mem_cons_self
      have h2 := ih f' f (fun y hy => hle y (List.mem_cons_of_mem _ hy))
        ⟨x, hm, hlt⟩
      omega

theorem countF_liveStep_le {p : Prog} {live : List (String × List Bool)} :
    countF (liveStep p live) ≤ countF live := by
  unfold countF
  rw [liveStep, List.map_map]
  apply sum_le_of_le
  intro x _
  cases x with | mk f m =>
  exact countF_mapIdx_le m
    (fun i old => old || p.any fun r =>
      r.name == f && (txMask (isGOf p) live r.body).fv.contains
        ((paramsOf p f).getD i ""))
    (fun j => p.any fun r =>
      r.name == f && (txMask (isGOf p) live r.body).fv.contains
        ((paramsOf p f).getD j ""))
    (fun i b => rfl)

theorem countF_liveStep_lt {p : Prog} {live : List (String × List Bool)}
    (hne : liveStep p live ≠ live) :
    countF (liveStep p live) < countF live := by
  obtain ⟨f, m, hm, hne'⟩ := liveStep_ne_mem hne
  obtain ⟨i, hi, hf, hc⟩ := mapIdx_ne_of m
    (fun i old => old || p.any fun r =>
      r.name == f && (txMask (isGOf p) live r.body).fv.contains
        ((paramsOf p f).getD i ""))
    (fun j => p.any fun r =>
      r.name == f && (txMask (isGOf p) live r.body).fv.contains
        ((paramsOf p f).getD j ""))
    (fun j b => rfl) hne'
  have hlt := countF_mapIdx_lt m
    (fun i old => old || p.any fun r =>
      r.name == f && (txMask (isGOf p) live r.body).fv.contains
        ((paramsOf p f).getD i ""))
    (fun j => p.any fun r =>
      r.name == f && (txMask (isGOf p) live r.body).fv.contains
        ((paramsOf p f).getD j ""))
    (fun j b => rfl) i hf hc hi
  unfold countF
  rw [liveStep, List.map_map]
  apply sum_lt_of_le_of_lt
  · intro x _
    cases x with | mk f' m' =>
    exact countF_mapIdx_le m'
      (fun i old => old || p.any fun r =>
        r.name == f' && (txMask (isGOf p) live r.body).fv.contains
          ((paramsOf p f').getD i ""))
      (fun j => p.any fun r =>
        r.name == f' && (txMask (isGOf p) live r.body).fv.contains
          ((paramsOf p f').getD j ""))
      (fun i b => rfl)
  · exact ⟨(f, m), hm, hlt⟩

/-- When the false-count is zero the table is already stable. -/
theorem countF_zero_stable {p : Prog} {live : List (String × List Bool)}
    (h : countF live = 0) : liveStep p live = live := by
  have hall : ∀ f m, (f, m) ∈ live → m.count false = 0 := by
    intro f m hm
    unfold countF at h
    have hmem : m.count false ∈ (live.map fun (_, m) => m.count false) :=
      List.mem_map.mpr ⟨(f, m), hm, rfl⟩
    have hle := le_sum_of_mem hmem
    omega
  rw [liveStep]
  apply map_eq_self
  intro x hx
  cases x with | mk f m =>
  have hc0 := hall f m hx
  show (f, m.mapIdx fun i old => old || p.any fun r =>
      r.name == f && (txMask (isGOf p) live r.body).fv.contains
        ((paramsOf p f).getD i "")) = (f, m)
  congr 1
  apply mapIdx_eq_of_forall
  intro i v hv
  have hi : i < m.length := by
    by_cases hlen : m.length ≤ i
    · have hnone : m[i]? = none := (List.getElem?_eq_none_iff).mpr hlen
      rw [hnone] at hv; cases hv
    · omega
  have hvT : v = true := by
    cases v with
    | true => rfl
    | false =>
      exfalso
      have hvm : false ∈ m := List.mem_of_getElem? hv
      have hpos := count_pos_of_mem hvm
      omega
  subst hvT
  exact Bool.true_or _

theorem pairlist_beq_self : ∀ (l : List (String × List Bool)),
    (l == l) = true := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x with | mk f m =>
    show ((f, m) == (f, m) && xs == xs) = true
    rw [Bool.and_eq_true_iff]
    refine ⟨?_, ih⟩
    show (f == f && m == m) = true
    rw [Bool.and_eq_true_iff]
    exact ⟨beq_self_eq_true f, beq_self_eq_true m⟩

theorem pairlist_beq_eq : ∀ (l1 l2 : List (String × List Bool)),
    (l1 == l2) = true → l1 = l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 h
    cases l2 with
    | nil => rfl
    | cons y ys => simp at h
  | cons x xs ih =>
    intro l2 h
    cases l2 with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨hxy, hxs⟩ := Bool.and_eq_true_iff.mp h
      cases x with | mk f m =>
      cases y with | mk g n =>
      obtain ⟨hf, hm⟩ := Bool.and_eq_true_iff.mp hxy
      rw [eq_of_beq hf, eq_of_beq hm, ih ys hxs]

theorem liveFix_go_stable {p : Prog} :
    ∀ (k : Nat) (l : List (String × List Bool)),
      countF l ≤ k → liveStep p (liveFix.go p k l) = liveFix.go p k l := by
  intro k
  induction k with
  | zero =>
    intro l hl
    have h0 : countF l = 0 := by omega
    show liveStep p (liveFix.go p 0 l) = liveFix.go p 0 l
    unfold liveFix.go
    exact countF_zero_stable h0
  | succ k ih =>
    intro l hl
    rw [liveFix.go]
    split
    · rename_i he
      exact pairlist_beq_eq _ _ he
    · rename_i he
      have hne : liveStep p l ≠ l := by
        intro e
        exact he (by rw [e]; exact pairlist_beq_self _)
      have hlt := countF_liveStep_lt hne
      exact ih (liveStep p l) (by omega)

theorem count_replicate_false : ∀ n, (List.replicate n false).count false = n := by
  intro n
  induction n with
  | zero => simp [List.replicate]
  | succ n ih =>
    simp [List.replicate_succ, List.count_cons, ih]

theorem find?_some_of_mem {α : Type} : ∀ {l : List α} {a : α} {q : α → Bool},
    a ∈ l → q a = true → ∃ a' ∈ l, l.find? q = some a' := by
  intro l
  induction l with
  | nil => intro a q h _; cases h
  | cons b bs ih =>
    intro a q h hq
    rw [List.find?_cons]
    split
    · rename_i _
      exact ⟨b, List.mem_cons_self, rfl⟩
    · rename_i hb
      rcases List.mem_cons.mp h with he | hm
      · subst he
        simp_all
      · obtain ⟨a', ha', heq⟩ := ih hm hq
        exact ⟨a', List.mem_cons_of_mem _ ha', heq⟩

/-- Membership in `p`'s rule names gives a rule lookup. -/
theorem first_some_of_mem {p : Prog} {f : String} (hf : f ∈ p.map (·.name)) :
    ∃ r ∈ p, p.first f = some r ∧ r.name = f := by
  rw [List.mem_map] at hf
  obtain ⟨r, hr, hrn⟩ := hf
  have hq : (fun r => r.name == f) r = true := by
    have e : (r.name == f) = true := by
      rw [← hrn]
      exact beq_self_eq_true _
    exact e
  obtain ⟨r', hr', hfr⟩ :=
    find?_some_of_mem (q := fun r => r.name == f) hr hq
  refine ⟨r', hr', ?_, ?_⟩
  · unfold Prog.first
    exact hfr
  · have h := (find_some_mem hfr).2
    exact beq_iff_eq.mp h

/-- The cover inequality: each `fnName` maps to a distinct rule of `p`. -/
theorem sum_le_of_cover {p : Prog} :
    ∀ (sel : List String) (l : Prog), sel.Nodup →
      (∀ f ∈ sel, ∃ r ∈ l, r.name = f ∧
        (paramsOf p f).length = r.params.length) →
      (sel.map fun f => (paramsOf p f).length).sum ≤
        (l.map (·.params.length)).sum := by
  intro sel
  induction sel with
  | nil => intro l _ _; simp
  | cons a as ih =>
    intro l hnd hcov
    obtain ⟨hnotin, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨r, hr, hrn, hw⟩ := hcov a List.mem_cons_self
    obtain ⟨l1, l2, e⟩ := mem_split hr
    have hsub : ∀ f ∈ as, ∃ r' ∈ l1 ++ l2, r'.name = f ∧
        (paramsOf p f).length = r'.params.length := by
      intro f hf
      obtain ⟨r', hr', hrn', hw'⟩ := hcov f (List.mem_cons_of_mem _ hf)
      rw [e] at hr'
      rcases List.mem_append.mp hr' with h1 | h2
      · exact ⟨r', List.mem_append_left l2 h1, hrn', hw'⟩
      · rcases List.mem_cons.mp h2 with he | h3
        · exfalso
          have e2 : r'.name = r.name := by rw [he]
          have hfa : f = a := (hrn'.symm.trans e2).trans hrn
          exact hnotin (hfa ▸ hf)
        · exact ⟨r', List.mem_append_right l1 h3, hrn', hw'⟩
    have ih' := ih (l1 ++ l2) hnd' hsub
    rw [List.map_cons, List.sum_cons]
    rw [e, List.map_append, List.sum_append]
    rw [List.map_append, List.sum_append] at ih'
    simp only [List.map_cons, List.sum_cons]
    omega

theorem countF_init (p : Prog)
    (huni : ∀ r ∈ p, r.params = paramsOf p r.name) :
    countF ((fnNames p).map fun f =>
      (f, List.replicate (paramsOf p f).length false))
        ≤ (p.map (·.params.length)).sum := by
  unfold countF
  rw [List.map_map]
  have e : (fun (x : String × List Bool) => x.2.count false) ∘
      (fun f => (f, List.replicate (paramsOf p f).length false)) =
      (fun f => (paramsOf p f).length) :=
    funext fun f => count_replicate_false _
  rw [e]
  apply sum_le_of_cover (fnNames p) p (fnNames_nodup p)
  intro f hf
  have hfm : f ∈ p.map (·.name) := (List.mem_eraseDups).mp hf
  obtain ⟨r, hr, hfirst, hrn⟩ := first_some_of_mem hfm
  refine ⟨r, hr, hrn, ?_⟩
  have hpe : paramsOf p r.name = r.params := paramsOf_eq p hr huni
  exact congrArg List.length (hrn ▸ hpe)

theorem liveFix_stable (p : Prog)
    (huni : ∀ r ∈ p, r.params = paramsOf p r.name) :
    liveStep p (liveOf p) = liveOf p := by
  unfold liveOf liveFix
  dsimp only
  apply liveFix_go_stable
  have h := countF_init p huni
  omega

theorem nth_append {α : Type} : ∀ (l1 l2 : List α) (i : Nat),
    nth (l1 ++ l2) i = if i < l1.length then nth l1 i else nth l2 (i - l1.length) := by
  intro l1
  induction l1 with
  | nil => intro l2 i; simp [nth, List.nil_append]
  | cons a as ih =>
    intro l2 i
    cases i with
    | zero => simp [nth]
    | succ i' =>
      show nth (as ++ l2) i' =
        if i' + 1 < as.length + 1 then nth as i' else nth l2 (i' + 1 - (as.length + 1))
      rw [ih l2 i']
      simp only [Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub]

theorem find?_append {α : Type} : ∀ (l1 l2 : List α) (q : α → Bool),
    (l1 ++ l2).find? q = (l1.find? q).or (l2.find? q) := by
  intro l1
  induction l1 with
  | nil => intro l2 q; simp [List.nil_append]
  | cons a as ih =>
    intro l2 q
    rw [List.cons_append, List.find?_cons, List.find?_cons]
    cases hq : q a with
    | true => simp [hq]
    | false => simp [hq, ih]

theorem find?_range_first {n : Nat} {q : Nat → Bool} {j : Nat}
    (h : (List.range n).find? q = some j) :
    j < n ∧ q j = true ∧ ∀ j' < j, q j' = false := by
  induction n with
  | zero =>
    have : List.range 0 = [] := rfl
    rw [this] at h
    simp at h
  | succ n ihn =>
    rw [List.range_succ, find?_append] at h
    cases hqn : q n with
    | true =>
      have hsn : ([n].find? q) = some n := by
        simp [List.find?_cons, hqn]
      rw [hsn] at h
      cases hf : (List.range n).find? q with
      | some j' =>
        rw [hf] at h
        have : (some j' : Option Nat).or (some n) = some j' := rfl
        rw [this] at h
        cases h
        obtain ⟨hjn, hqj, hmin⟩ := ihn hf
        exact ⟨by omega, hqj, fun j' hj' => hmin j' (by omega)⟩
      | none =>
        rw [hf] at h
        have : (none : Option Nat).or (some n) = some n := rfl
        rw [this] at h
        cases h
        refine ⟨by omega, hqn, fun j' hj' => ?_⟩
        exact find_none_all hf j' (List.mem_range.mpr hj')
    | false =>
      have hsn : ([n].find? q) = none := by
        simp [List.find?_cons, hqn]
      rw [hsn] at h
      have hor : ∀ x : Option Nat, x.or none = x := fun x => by cases x <;> rfl
      rw [hor] at h
      obtain ⟨hjn, hqj, hmin⟩ := ihn h
      exact ⟨by omega, hqj, fun j' hj' => hmin j' hj'⟩

theorem find?_range_eq {n : Nat} {q : Nat → Bool} {j : Nat}
    (hjn : j < n) (hq : q j = true) (hmin : ∀ j' < j, q j' = false) :
    (List.range n).find? q = some j := by
  induction n with
  | zero => simp at hjn
  | succ n ihn =>
    rw [List.range_succ, find?_append]
    by_cases hlt : j < n
    · rw [ihn hlt]
      rfl
    · have hn : j = n := by omega
      have hnone : (List.range n).find? q = none := by
        cases hf : (List.range n).find? q with
        | some j' =>
          obtain ⟨hjn', hq', _⟩ := find?_range_first hf
          exact absurd hq' (by simp [hmin j' (hn.symm ▸ hjn')])
        | none => rfl
      rw [hnone, List.find?_cons, ← hn, hq]
      rfl

theorem optTm_beq_self : ∀ (l : List (Option Tm)), (l == l) = true := by
  intro l
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | none => exact ih
    | some t =>
      show (t == t && (as == as)) = true
      have ht : (t == t) = true := Tm.beq_refl t
      rw [ht, ih]
      rfl

theorem optTm_beq_eq : ∀ (a b : Option Tm), (a == b) = true → a = b
  | none, none, _ => rfl
  | none, some _, h => by simp at h
  | some _, none, h => by simp at h
  | some a, some b, h =>
    have h' : (a == b) = true := h
    congrArg some (beq_eq a b h')

theorem optTmList_beq_eq : ∀ (l1 l2 : List (Option Tm)), (l1 == l2) = true → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    have h' : ((a == b) && (as == bs)) = true := h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h'
    have e1 : a = b := optTm_beq_eq a b h1
    have e2 : as = bs := optTmList_beq_eq as bs h2
    subst e1; subst e2; rfl

/-- `repOf`'s found index: bounded, live, same argument vector, and minimal. -/
theorem repOf_eq {p : Prog} {t : Tm} {f : String} {m : List Bool} {i j : Nat}
    (h : repOf p t f m i = some j) :
    j ≤ i ∧ (m.getD j false && argVecs p t f j == argVecs p t f i) = true ∧
    (∀ j' < j,
      (m.getD j' false && argVecs p t f j' == argVecs p t f i) = false) := by
  unfold repOf at h
  obtain ⟨hjn, hq, hmin⟩ := find?_range_first h
  exact ⟨Nat.le_of_lt_succ hjn, hq, hmin⟩

theorem repOf_some {p : Prog} {t : Tm} {f : String} {m : List Bool} {i : Nat}
    (hi : m.getD i false = true) : ∃ j, repOf p t f m i = some j := by
  unfold repOf
  cases h : (List.range i.succ).find? (fun j =>
      m.getD j false && argVecs p t f j == argVecs p t f i) with
  | some j => exact ⟨j, rfl⟩
  | none =>
    exfalso
    have hmem : i ∈ List.range i.succ := List.mem_range.mpr (Nat.lt_succ_self _)
    have hpf := find_none_all h i hmem
    simp only [hi, Bool.true_and] at hpf
    rw [optTm_beq_self] at hpf
    exact Bool.noConfusion hpf

/-- The representative of a representative is itself. -/
theorem repOf_self {p : Prog} {t : Tm} {f : String} {m : List Bool} {i j : Nat}
    (h : repOf p t f m i = some j) : repOf p t f m j = some j := by
  obtain ⟨hji, hlj, hmin⟩ := repOf_eq h
  obtain ⟨hljv, hvec⟩ := Bool.and_eq_true_iff.mp hlj
  have hvij : argVecs p t f j = argVecs p t f i := optTmList_beq_eq _ _ hvec
  have hpj : (m.getD j false && argVecs p t f j == argVecs p t f j) = true := by
    rw [hljv, optTm_beq_self]
    rfl
  have hmin' : ∀ j' < j,
      (m.getD j' false && argVecs p t f j' == argVecs p t f j) = false := by
    intro j' hlt
    rw [hvij]
    exact hmin j' hlt
  exact find?_range_eq (n := j.succ) (Nat.lt_succ_self j) hpj hmin' 

/-- Generic lookup: a present key maps to its associated value. -/
theorem pmap_lookup_mem {α : Type} {σ : List (String × α)} {x : String} {u : α}
    (h : σ.lookup x = some u) : (x, u) ∈ σ := by
  induction σ with
  | nil => simp [List.lookup] at h
  | cons p σ' ih =>
    obtain ⟨y, v⟩ := p
    simp only [List.lookup] at h
    cases hxy : x == y with
    | true =>
      rw [hxy] at h
      simp only [ite_true] at h
      cases h
      have e : x = y := eq_of_beq hxy
      subst e
      exact List.mem_cons_self
    | false =>
      rw [hxy] at h
      simp only [ite_false] at h
      exact List.Mem.tail _ (ih h)

theorem pmap_lookup_some_of_mem {α : Type} {σ : List (String × α)} {x : String}
    (h : x ∈ σ.map (·.1)) : ∃ u, σ.lookup x = some u := by
  induction σ with
  | nil => cases h
  | cons p σ' ih =>
    obtain ⟨y, v⟩ := p
    simp only [List.map_cons, List.mem_cons] at h
    simp only [List.lookup]
    cases hxy : x == y with
    | true => exact ⟨v, by simp [hxy]⟩
    | false =>
      simp only [hxy, ite_false]
      cases h with
      | inl he =>
        have : x = y := he
        rw [this, beq_self_eq_true] at hxy
        cases hxy
      | inr hm => exact ih hm

/-- `nth` at a valid index returns the `getD` value. -/
theorem nth_getD {α : Type} {l : List α} {i : Nat} {d : α} (hi : i < l.length) :
    nth l i = some (l.getD i d) := by
  rw [nth_eq_getElem]
  cases hv : l[i]? with
  | none => rw [List.getElem?_eq_none_iff] at hv; omega
  | some v =>
    unfold List.getD
    rw [hv]
    rfl

theorem mem_nth {α : Type} {a : α} {l : List α} (h : a ∈ l) :
    ∃ i, nth l i = some a := by
  induction l with
  | nil => cases h
  | cons b bs ih =>
    cases h with
    | head => exact ⟨0, rfl⟩
    | tail _ hm =>
      obtain ⟨i, hi⟩ := ih hm
      exact ⟨i + 1, hi⟩

/-- `getD` positions are injective on a nodup list. -/
theorem getD_inj {ps : List String} (hnd : ps.Nodup) {i j : Nat}
    (hi : i < ps.length) (hj : j < ps.length)
    (h : ps.getD i "" = ps.getD j "") : i = j := by
  have hpi : nth ps i = some (ps.getD i "") := nth_getD hi
  have hpj : nth ps j = some (ps.getD j "") := nth_getD hj
  have e1 := posOf_inj hnd hpi
  have e2 := posOf_inj hnd hpj
  rw [h] at e1
  omega

/-- Members of `l.any` failing: `any = false` means every element fails. -/
theorem any_eq_false_of {α : Type} : ∀ {l : List α} {q : α → Bool},
    l.any q = false → ∀ x ∈ l, q x = false := by
  intro l
  induction l with
  | nil => intro q _ x hx; cases hx
  | cons a as ih =>
    intro q h x hx
    simp only [List.any_cons] at h
    rw [Bool.or_eq_false_iff] at h
    obtain ⟨ha, htl⟩ := h
    rcases List.mem_cons.mp hx with he | hm
    · rw [he]; exact ha
    · exact ih htl x hm

/-- Membership gives `contains = true`. -/
theorem mem_contains {x : String} {l : List String} (h : x ∈ l) :
    l.contains x = true := by
  induction l with
  | nil => cases h
  | cons b bs ih =>
    cases h with
    | head =>
      have e : (x :: bs).contains x =
          (match x == x with | true => true | false => bs.contains x) := rfl
      rw [e, beq_self_eq_true]
    | tail _ hm =>
      have e : (b :: bs).contains x =
          (match x == b with | true => true | false => bs.contains x) := rfl
      rw [e]
      cases hx : x == b with
      | true => rfl
      | false => exact ih hm

/-- The mapped-table lookup used by `maskArgs`. -/
theorem liveSpec_lookup {live : List (String × List Bool)} {f : String} :
    (live.map fun (g, m) => (g, ({ keep := m, ren := [] } : FunTx))).lookup f =
      (live.lookup f).map fun m => ({ keep := m, ren := [] } : FunTx) := by
  induction live with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨g, m⟩ := a
    simp only [List.map_cons, List.lookup]
    cases hg : f == g with
    | true => rfl
    | false => exact ih

/-- An entry of `liveStep`'s output comes from a `mapIdx`-updated input entry. -/
theorem liveStep_entry {p : Prog} {live : List (String × List Bool)} {f : String}
    {m' : List Bool} (h' : (f, m') ∈ liveStep p live) :
    ∃ m0, (f, m0) ∈ live ∧ m' = m0.mapIdx (fun i old => old || p.any fun r =>
      r.name == f && (txMask (isGOf p) live r.body).fv.contains
        ((paramsOf p f).getD i "")) := by
  simp only [liveStep] at h'
  rw [List.mem_map] at h'
  obtain ⟨⟨f0, m0⟩, hm0, he⟩ := h'
  have he' : (f0, m0.mapIdx fun i old => old || p.any fun r =>
      r.name == f0 && (txMask (isGOf p) live r.body).fv.contains
        ((paramsOf p f0).getD i "")) = (f, m') := he
  simp only [Prod.mk.injEq] at he'
  obtain ⟨rfl, rfl⟩ := he'
  exact ⟨m0, hm0, rfl⟩

theorem getD_mapIdx {m : List Bool} {g : Nat → Bool → Bool} {i : Nat}
    (hi : i < m.length) :
    (m.mapIdx g).getD i false = g i (m.getD i false) := by
  unfold List.getD
  rw [List.getElem?_mapIdx]
  cases hv : m[i]? with
  | none => rw [List.getElem?_eq_none_iff] at hv; omega
  | some v =>
    simp only [Option.map_some]
    show g i v = g i v
    rfl

/-- At a fixpoint, a dead mask position means no rule body of that function
    mentions the parameter under `txMask`. -/
theorem liveStep_dead {p : Prog} {live : List (String × List Bool)}
    (hnd : (live.map (·.1)).Nodup)
    (hfix : liveStep p live = live) {f : String} {m : List Bool}
    (hm : (f, m) ∈ live) {i : Nat} (hi : i < m.length)
    (hdead : m.getD i false = false) {r : Rule} (hr : r ∈ p) (hrn : r.name = f) :
    ((txMask (isGOf p) live r.body).fv.contains
      ((paramsOf p f).getD i "")) = false := by
  have hm' : (f, m) ∈ liveStep p live := by rw [hfix]; exact hm
  obtain ⟨m0, hm0, he⟩ := liveStep_entry hm'
  have he0 : m0 = m := by
    have h1 := pmap_lookup_of_mem_nodup hnd hm0
    have h2 := pmap_lookup_of_mem_nodup hnd hm
    rw [h1] at h2
    exact Option.some.inj h2
  rw [he0] at he
  -- m.getD i = (m.mapIdx g).getD i = g i (m.getD i) = m.getD i || any
  have hget : m.getD i false =
      (m.getD i false || p.any fun r =>
        r.name == f && (txMask (isGOf p) live r.body).fv.contains
          ((paramsOf p f).getD i "")) := by
    have h1 := congrArg (fun l : List Bool => l.getD i false) he
    exact h1.trans (getD_mapIdx hi)
  rw [hdead] at hget
  have hany : (p.any fun r =>
      r.name == f && (txMask (isGOf p) live r.body).fv.contains
        ((paramsOf p f).getD i "")) = false := by
    simp only [Bool.false_or] at hget
    exact hget.symm
  have hall := any_eq_false_of hany r hr
  rw [hrn, beq_self_eq_true] at hall
  simp only [Bool.true_and] at hall
  exact hall

theorem range_get {n : Nat} {i : Nat} (h : i < n) : (List.range n)[i]? = some i := by
  rw [← nth_eq_getElem, nth_range]
  split
  next => rfl
  next hge => exact absurd h hge

theorem repsOf_get {p : Prog} {t : Tm} {m : List Bool} {f : String} {i : Nat}
    (hi : i < m.length) :
    (repsOf p t m f)[i]? =
      some (if m.getD i false then repOf p t f m i else none) := by
  show ((List.range m.length).map fun i =>
      if m.getD i false then repOf p t f m i else none)[i]? = _
  rw [List.getElem?_map, range_get hi]
  rfl

theorem keepOf_get {p : Prog} {t : Tm} {m : List Bool} {f : String} {i : Nat}
    (hi : i < m.length) :
    (keepOf p t m f)[i]? =
      some (m.getD i false && ((repsOf p t m f)[i]? == some (some i))) := by
  show ((List.range m.length).map fun i =>
      m.getD i false && (repsOf p t m f)[i]? == some (some i))[i]? = _
  rw [List.getElem?_map, range_get hi]
  rfl

theorem keepOf_length {p : Prog} {t : Tm} {m : List Bool} {f : String} :
    (keepOf p t m f).length = m.length := by
  show ((List.range m.length).map fun i =>
      m.getD i false && (repsOf p t m f)[i]? == some (some i)).length = m.length
  rw [List.length_map, List.length_range]

theorem nat_beq_ne {x y : Nat} (h : (x == y) = false) : x ≠ y :=
  fun e => by subst e; rw [beq_self_eq_true] at h; simp at h

theorem mem_renOfSpec {p : Prog} {t : Tm} {m : List Bool} {f : String}
    {x : String} {u : Tm} :
    (x, u) ∈ renOfSpec p t m f ↔
      ∃ i j, i < m.length ∧ (repsOf p t m f)[i]? = some (some j) ∧ j ≠ i ∧
        x = (paramsOf p f).getD i "" ∧ u = .var ((paramsOf p f).getD j "") := by
  show (x, u) ∈ ((List.range m.length).filterMap fun i =>
      match (repsOf p t m f)[i]? with
      | some (some j) => if j == i then none else
          some ((paramsOf p f).getD i "", .var ((paramsOf p f).getD j ""))
      | _ => none) ↔ _
  constructor
  · intro h
    rw [List.mem_filterMap] at h
    obtain ⟨i, hi, hfi⟩ := h
    have hilt : i < m.length := List.mem_range.mp hi
    cases hr : (repsOf p t m f)[i]? with
    | none => rw [hr] at hfi; cases hfi
    | some v =>
      cases v with
      | none => rw [hr] at hfi; cases hfi
      | some j =>
        rw [hr] at hfi
        cases hji : j == i with
        | true => simp [hji] at hfi
        | false =>
          simp [hji] at hfi
          obtain ⟨rfl, rfl⟩ := hfi
          exact ⟨i, j, hilt, hr, nat_beq_ne hji, rfl, rfl⟩
  · rintro ⟨i, j, hilt, hr, hne, rfl, rfl⟩
    rw [List.mem_filterMap]
    refine ⟨i, List.mem_range.mpr hilt, ?_⟩
    rw [hr]
    show (if j == i then none else
      some ((paramsOf p f).getD i "", Tm.var ((paramsOf p f).getD j ""))) = _
    have hji : (j == i) = false := by
      cases hc : j == i with
      | true => exact absurd (eq_of_beq hc) hne
      | false => rfl
    rw [hji]
    rfl

/-- The spec `maskArgs` consults: each live-mask entry `m` becomes `{keep := m, ren := []}`. -/
def liveSpecOf (live : List (String × List Bool)) : Spec :=
  live.map fun (g, m) => (g, ({ keep := m, ren := [] } : FunTx))

theorem liveSpecOf_lookup {live : List (String × List Bool)} {f : String} :
    (liveSpecOf live).lookup f =
      (live.lookup f).map fun m => ({ keep := m, ren := [] } : FunTx) := by
  induction live with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨g, m⟩ := a
    simp only [liveSpecOf, List.map_cons, List.lookup]
    cases hg : f == g with
    | true => rfl
    | false => exact ih

/-- The liveness entry for a function name in the program. -/
theorem live_entry_of_fnName {p : Prog} {f : String} (hf : f ∈ fnNames p) :
    ∃ m0, (liveOf p).lookup f = some m0 ∧ m0.length = (paramsOf p f).length := by
  obtain ⟨hlen, hnd, hnames⟩ := liveOf_inv p
  have hm : f ∈ (liveOf p).map (·.1) := hnames ▸ hf
  obtain ⟨m0, hlu⟩ := pmap_lookup_some_of_mem hm
  have hmem := pmap_lookup_mem hlu
  exact ⟨m0, hlu, hlen f m0 hmem⟩

/-- A `specOf` lookup decomposes into membership in `fnNames` plus the `mkEntry` form. -/
theorem spec_lookup_fx {p : Prog} {t : Tm} {f : String} {fx : FunTx}
    (h : (specOf p t).lookup f = some fx) :
    f ∈ fnNames p ∧ fx = mkEntry p t (liveOf p) f := by
  have hm := pmap_lookup_mem h
  have hf : f ∈ fnNames p := by
    have hm1 : f ∈ (specOf p t).map (·.1) := List.mem_map.mpr ⟨(f, fx), hm, rfl⟩
    rwa [spec_names] at hm1
  have hl := specOf_lookup (t := t) hf
  rw [h] at hl
  exact ⟨hf, Option.some.inj hl⟩

theorem mkEntry_keep {p : Prog} {t : Tm} {live : List (String × List Bool)}
    {f : String} {m0 : List Bool} (hlu : live.lookup f = some m0) :
    (mkEntry p t live f).keep = keepOf p t m0 f := by
  show keepOf p t (live.lookup f |>.getD []) f = _
  rw [hlu]
  rfl

theorem mkEntry_ren {p : Prog} {t : Tm} {live : List (String × List Bool)}
    {f : String} {m0 : List Bool} (hlu : live.lookup f = some m0) :
    (mkEntry p t live f).ren = renOfSpec p t m0 f := by
  show renOfSpec p t (live.lookup f |>.getD []) f = _
  rw [hlu]
  rfl
theorem zip_mem_pos {α β : Type} {a : α} {b : β} {as : List α} {bs : List β}
    (h : (a, b) ∈ as.zip bs) : ∃ i, nth as i = some a ∧ nth bs i = some b := by
  induction as generalizing bs with
  | nil => simp [List.zip] at h
  | cons x xs ih =>
    cases bs with
    | nil => simp [List.zip] at h
    | cons y ys =>
      simp only [List.zip_cons_cons] at h
      rcases List.mem_cons.mp h with he | hm
      · obtain ⟨rfl, rfl⟩ := he
        exact ⟨0, rfl, rfl⟩
      · obtain ⟨i, h1, h2⟩ := ih hm
        exact ⟨i + 1, h1, h2⟩

theorem keptF_mem_pos {α : Type} {b : α} {as : List α} {k : List Bool}
    (h : b ∈ keptF (as.zip k)) : ∃ i, nth as i = some b ∧ nth k i = some true := by
  obtain ⟨a, ha, rfl⟩ := mem_keptF h
  obtain ⟨i, h1, h2⟩ := zip_mem_pos ha
  exact ⟨i, h1, h2⟩

/-- `maskArgs` with a hit entry: f-function, correct length. -/
theorem maskArgs_eq_f {live : List (String × List Bool)} {isG : String → Bool}
    {f : String} {m : List Bool}
    (hlu : (liveSpecOf live).lookup f = some ({ keep := m, ren := [] } : FunTx))
    (hg : isG f = false) {as : List Tm} (hlen : as.length = m.length) :
    maskArgs isG live f as = keptF (as.zip m) := by
  show keepArgs (liveSpecOf live) isG f as = _
  simp [keepArgs, hlu, hg, beq_iff_eq.mpr hlen]

theorem maskArgs_ne_f {live : List (String × List Bool)} {isG : String → Bool}
    {f : String} {m : List Bool}
    (hlu : (liveSpecOf live).lookup f = some ({ keep := m, ren := [] } : FunTx))
    (hg : isG f = false) {as : List Tm} (hne : as.length ≠ m.length) :
    maskArgs isG live f as = as := by
  show keepArgs (liveSpecOf live) isG f as = _
  have hb : (as.length == m.length) = false :=
    Bool.eq_false_iff.mpr (fun h => hne (beq_iff_eq.mp h))
  simp [keepArgs, hlu, hg, hb]

theorem maskArgs_eq_g {live : List (String × List Bool)} {isG : String → Bool}
    {f : String} {m : List Bool}
    (hlu : (liveSpecOf live).lookup f = some ({ keep := m, ren := [] } : FunTx))
    (hg : isG f = true) {a0 : Tm} {rest : List Tm} (hlen : rest.length = m.length) :
    maskArgs isG live f (a0 :: rest) = a0 :: keptF (rest.zip m) := by
  show keepArgs (liveSpecOf live) isG f (a0 :: rest) = _
  simp [keepArgs, hlu, hg, beq_iff_eq.mpr hlen]

theorem maskArgs_ne_g {live : List (String × List Bool)} {isG : String → Bool}
    {f : String} {m : List Bool}
    (hlu : (liveSpecOf live).lookup f = some ({ keep := m, ren := [] } : FunTx))
    (hg : isG f = true) {a0 : Tm} {rest : List Tm} (hne : rest.length ≠ m.length) :
    maskArgs isG live f (a0 :: rest) = a0 :: rest := by
  show keepArgs (liveSpecOf live) isG f (a0 :: rest) = _
  have hb : (rest.length == m.length) = false :=
    Bool.eq_false_iff.mpr (fun h => hne (beq_iff_eq.mp h))
  simp [keepArgs, hlu, hg, hb]

theorem maskArgs_none {live : List (String × List Bool)} {isG : String → Bool}
    {f : String} (hlu : (liveSpecOf live).lookup f = none) {as : List Tm} :
    maskArgs isG live f as = as := by
  show keepArgs (liveSpecOf live) isG f as = _
  rw [keepArgs, hlu]

/-- Elements of `keepArgs` lifted to `maskArgs`: spec-kept positions are live, so
    `txMask a` survives in the masked argument list at a kept position, or the
    argument list is unfiltered on both sides. -/
theorem keepArgs_mask {spec : Spec} {isG : String → Bool}
    {live : List (String × List Bool)} {f : String} {as : List Tm} {b : Tm}
    (hspec : ∀ f, spec.lookup f = none → (liveSpecOf live).lookup f = none)
    (hsub : ∀ f fx m, spec.lookup f = some fx →
        (liveSpecOf live).lookup f = some ({ keep := m, ren := [] } : FunTx) →
        m.length = fx.keep.length ∧
        ∀ i, nth fx.keep i = some true → nth m i = some true)
    (hb : b ∈ keepArgs spec isG f (as.map (txTm spec isG))) :
    ∃ a ∈ as, b = txTm spec isG a ∧
      txMask isG live a ∈ maskArgs isG live f (as.map (txMask isG live)) := by
  cases hfl : spec.lookup f with
  | none =>
    have hbm : b ∈ as.map (txTm spec isG) := by
      rwa [keepArgs, hfl] at hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hbm
    exact ⟨a, ha, rfl, maskArgs_none (hspec f hfl) ▸ List.mem_map_of_mem ha⟩
  | some fx =>
    cases hll : (liveSpecOf live).lookup f with
    | none =>
      have hbm : b ∈ as.map (txTm spec isG) := keepArgs_mem hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hbm
      exact ⟨a, ha, rfl, maskArgs_none hll ▸ List.mem_map_of_mem ha⟩
    | some fm =>
      have hmem := pmap_lookup_mem hll
      obtain ⟨⟨g, m'⟩, hgm, he⟩ := List.mem_map.mp hmem
      simp only [Prod.mk.injEq] at he
      obtain ⟨_, hfm⟩ := he
      rw [← hfm] at hll
      obtain ⟨hlen, hsub'⟩ := hsub f fx m' hfl hll
      cases hg : isG f with
      | false =>
        cases hlen' : (as.map (txTm spec isG)).length == fx.keep.length with
        | false =>
          have hb' : b ∈ as.map (txTm spec isG) := by
            have hne : (as.map (txTm spec isG)).length ≠ fx.keep.length :=
              fun e => by rw [e, beq_self_eq_true] at hlen'; exact Bool.noConfusion hlen'
            have : keepArgs spec isG f (as.map (txTm spec isG)) =
                as.map (txTm spec isG) := by
              simp only [keepArgs, hfl, hg]
              rw [hlen']
              simp
            rwa [this] at hb
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb'
          refine ⟨a, ha, rfl, ?_⟩
          have hne : (as.map (txMask isG live)).length ≠ m'.length := by
            have e1 : (as.map (txMask isG live)).length = as.length := List.length_map _
            have e2 : (as.map (txTm spec isG)).length = as.length := List.length_map _
            rw [e1, ← e2, hlen]
            exact fun e => by rw [e, beq_self_eq_true] at hlen'; exact Bool.noConfusion hlen'
          rw [maskArgs_ne_f hll hg hne]
          exact List.mem_map_of_mem ha
        | true =>
          have hb' : b ∈ keptF ((as.map (txTm spec isG)).zip fx.keep) := by
            have : keepArgs spec isG f (as.map (txTm spec isG)) =
                keptF ((as.map (txTm spec isG)).zip fx.keep) :=
              keepArgs_eq_f hfl hg (beq_iff_eq.mp hlen')
            rwa [this] at hb
          obtain ⟨i, hi1, hi2⟩ := keptF_mem_pos hb'
          have hna : ∃ a', nth as i = some a' ∧ txTm spec isG a' = b := by
            have hmn := nth_map (txTm spec isG) as i
            rw [hi1] at hmn
            cases hna : nth as i with
            | none => rw [hna] at hmn; cases hmn
            | some a' =>
              rw [hna] at hmn
              simp only [Option.map_some] at hmn
              exact ⟨a', rfl, (Option.some.inj hmn).symm⟩
          obtain ⟨a, hna, hbt⟩ := hna
          refine ⟨a, nth_mem hna, hbt.symm, ?_⟩
          have hbl : (as.map (txMask isG live)).length = m'.length := by
            rw [List.length_map, hlen]
            exact (List.length_map _).symm.trans (beq_iff_eq.mp hlen')
          rw [maskArgs_eq_f hll hg hbl]
          exact mem_keptF_of_nth hbl (hsub' i hi2) (by rw [nth_map, hna]; rfl)
      | true =>
        cases as with
        | nil =>
          simp only [List.map_nil, keepArgs, hfl, hg] at hb
          cases hb
        | cons a0 rest =>
          cases hlen' : (rest.map (txTm spec isG)).length == fx.keep.length with
          | false =>
            have hb' : b ∈ txTm spec isG a0 :: rest.map (txTm spec isG) := by
              have hne : (rest.map (txTm spec isG)).length ≠ fx.keep.length :=
                fun e => by rw [e, beq_self_eq_true] at hlen'; exact Bool.noConfusion hlen'
              have : keepArgs spec isG f (txTm spec isG a0 :: rest.map (txTm spec isG)) =
                  txTm spec isG a0 :: rest.map (txTm spec isG) := by
                simp only [keepArgs, hfl, hg]
                rw [hlen']
                simp
              rwa [List.map_cons, this] at hb
            rcases List.mem_cons.mp hb' with he | hm
            · refine ⟨a0, List.mem_cons_self, he, ?_⟩
              rw [List.map_cons, maskArgs_ne_g hll hg (by
                have e1 : (rest.map (txMask isG live)).length = rest.length := List.length_map _
                have e2 : (rest.map (txTm spec isG)).length = rest.length := List.length_map _
                rw [e1, ← e2, hlen]
                exact fun e => by rw [e, beq_self_eq_true] at hlen'; exact Bool.noConfusion hlen')]
              exact List.mem_cons_self
            · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
              refine ⟨a, List.Mem.tail _ ha, rfl, ?_⟩
              rw [List.map_cons, maskArgs_ne_g hll hg (by
                have e1 : (rest.map (txMask isG live)).length = rest.length := List.length_map _
                have e2 : (rest.map (txTm spec isG)).length = rest.length := List.length_map _
                rw [e1, ← e2, hlen]
                exact fun e => by rw [e, beq_self_eq_true] at hlen'; exact Bool.noConfusion hlen')]
              exact List.Mem.tail _ (List.mem_map_of_mem ha)
          | true =>
            have hb' : b ∈ txTm spec isG a0 ::
                keptF ((rest.map (txTm spec isG)).zip fx.keep) := by
              have : keepArgs spec isG f (txTm spec isG a0 :: rest.map (txTm spec isG)) =
                  txTm spec isG a0 :: keptF ((rest.map (txTm spec isG)).zip fx.keep) :=
                keepArgs_eq_g hfl hg (beq_iff_eq.mp hlen')
              rwa [List.map_cons, this] at hb
            have hbl : (rest.map (txMask isG live)).length = m'.length := by
              rw [List.length_map, hlen]
              exact (List.length_map _).symm.trans (beq_iff_eq.mp hlen')
            rcases List.mem_cons.mp hb' with he | hm
            · refine ⟨a0, List.mem_cons_self, he, ?_⟩
              rw [List.map_cons, maskArgs_eq_g hll hg hbl]
              exact List.mem_cons_self
            · obtain ⟨i, hi1, hi2⟩ := keptF_mem_pos hm
              have hna : ∃ a', nth rest i = some a' ∧ txTm spec isG a' = b := by
                have hmn := nth_map (txTm spec isG) rest i
                rw [hi1] at hmn
                cases hna : nth rest i with
                | none => rw [hna] at hmn; cases hmn
                | some a' =>
                  rw [hna] at hmn
                  simp only [Option.map_some] at hmn
                  exact ⟨a', rfl, (Option.some.inj hmn).symm⟩
              obtain ⟨a, hna, hbt⟩ := hna
              refine ⟨a, List.Mem.tail _ (nth_mem hna), hbt.symm, ?_⟩
              rw [List.map_cons, maskArgs_eq_g hll hg hbl]
              exact List.Mem.tail _ (mem_keptF_of_nth hbl (hsub' i hi2)
                (by rw [nth_map, hna]; rfl))

/-- `txTm`'s free variables are contained in `txMask`'s when the spec's keep-mask is
    pointwise-implied by the liveness mask at every call. -/
theorem fv_tx_le (spec : Spec) (isG : String → Bool)
    (live : List (String × List Bool))
    (hspec : ∀ f, spec.lookup f = none → (liveSpecOf live).lookup f = none)
    (hsub : ∀ f fx m, spec.lookup f = some fx →
        (liveSpecOf live).lookup f = some ({ keep := m, ren := [] } : FunTx) →
        m.length = fx.keep.length ∧
        ∀ i, nth fx.keep i = some true → nth m i = some true) :
    ∀ (u : Tm) (y : String), y ∈ (txTm spec isG u).fv → y ∈ (txMask isG live u).fv := by
  intro u
  exact Tm.rec
    (motive_1 := fun u => ∀ y : String,
      y ∈ (txTm spec isG u).fv → y ∈ (txMask isG live u).fv)
    (motive_2 := fun us => ∀ (y : String) (a : Tm), a ∈ us →
      y ∈ (txTm spec isG a).fv → y ∈ (txMask isG live a).fv)
    (by intro x y h; simp only [txTm, txMask] at h ⊢; exact h)
    (by
      intro hd as ihs y h
      cases hd with
      | fn f =>
        simp only [txTm, txMask] at h ⊢
        rw [mem_fv_app] at h ⊢
        obtain ⟨b, hb, hfv⟩ := h
        obtain ⟨a, ha, rfl, hm⟩ := keepArgs_mask hspec hsub hb
        exact ⟨txMask isG live a, hm, ihs y a ha hfv⟩
      | con c =>
        simp only [txTm, txMask] at h ⊢
        rw [mem_fv_app] at h ⊢
        obtain ⟨b, hb, hfv⟩ := h
        obtain ⟨a, ha, e⟩ := List.mem_map.mp hb
        subst e
        exact ⟨txMask isG live a, List.mem_map_of_mem ha, ihs y a ha hfv⟩
      | ifEq =>
        simp only [txTm, txMask] at h ⊢
        rw [mem_fv_app] at h ⊢
        obtain ⟨b, hb, hfv⟩ := h
        obtain ⟨a, ha, e⟩ := List.mem_map.mp hb
        subst e
        exact ⟨txMask isG live a, List.mem_map_of_mem ha, ihs y a ha hfv⟩)
    (by intro y a ha; cases ha)
    (by
      intro a as' iha ihs' y b hb hfv
      cases hb with
      | head => exact iha y hfv
      | tail _ hb' => exact ihs' y b hb' hfv)
    u

theorem nth_lt {α : Type} : ∀ {l : List α} {i : Nat} {a : α},
    nth l i = some a → i < l.length := by
  intro l
  induction l with
  | nil => intro i a h; cases h
  | cons b bs ih =>
    intro i a h
    cases i with
    | zero => simp
    | succ i' =>
      simp only [nth] at h
      exact Nat.succ_lt_succ (ih h)

theorem nodup_map {α β : Type} {g : α → β} : ∀ {l : List α},
    l.Nodup → (∀ a ∈ l, ∀ b ∈ l, g a = g b → a = b) → (l.map g).Nodup := by
  intro l
  induction l with
  | nil => intro _ _; exact List.nodup_nil
  | cons a as ih =>
    intro hnd hinj
    obtain ⟨ha, htl⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih htl (fun x hx y hy e => hinj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy) e)⟩
    intro hc
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hc
    exact ha (hinj a (List.mem_cons_self) b (List.Mem.tail _ hb) he.symm ▸ hb)

theorem nodup_filterMap {α β : Type} {f : α → Option β} : ∀ {l : List α},
    l.Nodup → (∀ a b c, f a = some c → f b = some c → a = b) →
    (l.filterMap f).Nodup := by
  intro l
  induction l with
  | nil => intro _ _; exact List.nodup_nil
  | cons a as ih =>
    intro hnd hinj
    obtain ⟨ha, htl⟩ := List.nodup_cons.mp hnd
    rw [List.filterMap_cons]
    cases hfa : f a with
    | none =>
      exact ih htl (fun x y c hx hy => hinj x y c hx hy)
    | some b =>
      rw [List.nodup_cons]
      refine ⟨?_, ih htl (fun x y c hx hy => hinj x y c hx hy)⟩
      intro hc
      obtain ⟨x, hx, hfx⟩ := List.mem_filterMap.mp hc
      have : x = a := (hinj a x b hfa hfx).symm
      exact ha (this ▸ hx)

/-- `specOf`'s keep mask is pointwise weaker than the live mask. -/
theorem keep_le_live {p : Prog} {t : Tm} {m : List Bool} {f : String} {i : Nat}
    (hi : i < m.length) (hk : nth (keepOf p t m f) i = some true) :
    nth m i = some true := by
  have hg : (keepOf p t m f)[i]? =
      some (m.getD i false && ((repsOf p t m f)[i]? == some (some i))) :=
    keepOf_get hi
  rw [nth_eq_getElem] at hk
  rw [hg] at hk
  simp only [Option.some.injEq] at hk
  obtain ⟨hm', _⟩ := Bool.and_eq_true_iff.mp hk
  have hni : nth m i = some (m.getD i false) := nth_getD hi
  rw [hni]
  congr 1

/-- The `f`-entry of `liveOf` for a function name. -/
theorem live_mask_of_lookup {p : Prog} {f : String} {m0 : List Bool}
    (hlu : (liveOf p).lookup f = some m0) : (f, m0) ∈ liveOf p :=
  pmap_lookup_mem hlu

/-- `spec.lookup f = none` implies the live-table has no `f` either. -/
theorem liveSpecOf_none {p : Prog} {t : Tm} {f : String}
    (h : (specOf p t).lookup f = none) :
    (liveSpecOf (liveOf p)).lookup f = none := by
  rw [liveSpecOf_lookup]
  have hnf : f ∉ fnNames p := by
    intro hf
    rw [specOf_lookup hf] at h
    cases h
  have hnl : f ∉ (liveOf p).map (·.1) := by
    obtain ⟨_, _, hnames⟩ := liveOf_inv p
    rwa [hnames]
  have hlu : (liveOf p).lookup f = none := by
    apply pmap_lookup_none
    intro u hu
    exact hnl (List.mem_map.mpr ⟨(f, u), hu, rfl⟩)
  rw [hlu]
  rfl

/-- `spec.lookup f = some fx` implies the live entry, its length, and keep ⊆ live. -/
theorem spec_fx_live {p : Prog} {t : Tm} {f : String} {fx : FunTx}
    (h : (specOf p t).lookup f = some fx) :
    ∃ m0, (liveOf p).lookup f = some m0 ∧ (f, m0) ∈ liveOf p ∧
      fx.keep = keepOf p t m0 f ∧ fx.ren = renOfSpec p t m0 f ∧
      m0.length = (paramsOf p f).length := by
  obtain ⟨hf, hfx⟩ := spec_lookup_fx h
  obtain ⟨m0, hlu, hmlen⟩ := live_entry_of_fnName hf
  refine ⟨m0, hlu, pmap_lookup_mem hlu, ?_, ?_, hmlen⟩
  · rw [hfx]
    exact mkEntry_keep hlu
  · rw [hfx]
    exact mkEntry_ren hlu

/-- The parameters of a `fnNames` member are nodup (from `WellFormed`). -/
theorem paramsOf_nodup {p : Prog} {f : String} (hwf : WellFormed p)
    (huni : ∀ r ∈ p, r.params = paramsOf p r.name) (hf : f ∈ fnNames p) :
    (paramsOf p f).Nodup := by
  have hfm : f ∈ p.map (·.name) := (List.mem_eraseDups).mp hf
  obtain ⟨r0, hr0, hnm⟩ := List.mem_map.mp hfm
  rw [← hnm]
  rw [paramsOf_eq p hr0 huni]
  obtain ⟨hnd, _⟩ := hwf.1 r0 hr0
  exact (List.nodup_append.mp hnd).1

/-- The `argVecs` entry for a call `(f, as)` equals the call's own argument. -/
theorem argVecs_call {p : Prog} {t : Tm} {f : String} {as : List Tm}
    (h : (f, as) ∈ allCalls p t) :
    ∃ k, nth ((allCalls p t).filter (·.1 == f)) k = some (f, as) := by
  apply mem_nth
  apply List.mem_filter.mpr
  exact ⟨h, beq_self_eq_true f⟩

/-- At a call site, the `i`-th argument vector entry equals the call's argument. -/
theorem vec_eq_at_call {p : Prog} {t : Tm} {f : String} {as : List Tm}
    (h : (f, as) ∈ allCalls p t) {i j : Nat}
    (hvec : argVecs p t f i = argVecs p t f j) :
    nth as (i + (if isGOf p f then 1 else 0)) =
    nth as (j + (if isGOf p f then 1 else 0)) := by
  obtain ⟨k, hk⟩ := argVecs_call h
  have e := congrArg (fun v => nth v k) hvec
  simp only [argVecs, nth_map, hk, Option.map_some, Option.some.injEq] at e
  have e' : (if isGOf p f then as[i + 1]? else as[i]?) =
      (if isGOf p f then as[j + 1]? else as[j]?) := e
  cases hg : isGOf p f with
  | true =>
    rw [hg] at e'
    have e'' : as[i + 1]? = as[j + 1]? := e'
    show nth as (i + 1) = nth as (j + 1)
    rw [nth_eq_getElem, nth_eq_getElem]
    exact e''
  | false =>
    rw [hg] at e'
    have e'' : as[i]? = as[j]? := e'
    show nth as i = nth as j
    rw [nth_eq_getElem, nth_eq_getElem]
    exact e''

/-- Every call site in the input has the arity its target's parameter list demands.
    This is the input-side hypothesis `specOf`'s correctness needs: the supercompiler
    produces calls of correct arity. -/
def ArityOk (p : Prog) (t : Tm) : Prop :=
  ∀ f as, (f, as) ∈ allCalls p t → as.length = arityOf p f

/-- `contains = false` means not a member. -/
theorem not_mem_of_contains_false {x : String} {l : List String}
    (h : l.contains x = false) : x ∉ l :=
  fun hm => by rw [mem_contains hm] at h; exact Bool.noConfusion h

/-- Calls of a rule body are calls of the program. -/
theorem allCalls_of_body {p : Prog} {t : Tm} {r : Rule} {f : String} {as : List Tm}
    (hr : r ∈ p) (h : (f, as) ∈ callsOf r.body) : (f, as) ∈ allCalls p t :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr, h⟩)

/-- Calls of the initial term are calls of the program. -/
theorem allCalls_of_t {p : Prog} {t : Tm} {f : String} {as : List Tm}
    (h : (f, as) ∈ callsOf t) : (f, as) ∈ allCalls p t :=
  List.mem_append_right _ h

/-- A `renOf` entry is an entry of the function's `ren` table. -/
theorem renOf_mem {spec : Spec} {f : String} {x : String} {u : Tm}
    (h : (x, u) ∈ renOf spec f) :
    ∃ fx, spec.lookup f = some fx ∧ (x, u) ∈ fx.ren := by
  cases hfl : spec.lookup f with
  | none =>
    have : renOf spec f = [] := by simp [renOf, hfl]
    rw [this] at h; cases h
  | some fx =>
    have : renOf spec f = fx.ren := by simp [renOf, hfl]
    rw [this] at h
    exact ⟨fx, rfl, h⟩

/-- `repsOf[i]? = some (some j)` unpacks to a live `i` with representative `j`. -/
theorem repsOf_some {p : Prog} {t : Tm} {m : List Bool} {f : String} {i j : Nat}
    (hi : i < m.length) (h : (repsOf p t m f)[i]? = some (some j)) :
    m.getD i false = true ∧ repOf p t f m i = some j := by
  have hg := repsOf_get (p := p) (t := t) (f := f) hi
  rw [h] at hg
  cases hm : m.getD i false with
  | false => rw [hm] at hg; cases hg
  | true =>
    rw [hm] at hg
    exact ⟨rfl, (Option.some.inj hg).symm⟩

/-- Every element produced by `mapM` comes from an input element. -/
theorem mapM_mem_some {α β : Type} {g : α → Option β} : ∀ {as : List α} {rs : List β},
    as.mapM g = some rs → ∀ r ∈ rs, ∃ a ∈ as, g a = some r := by
  intro as
  induction as with
  | nil =>
      intro rs h r hr
      have h' : rs = [] := by
        have hm : List.mapM g ([] : List α) = some ([] : List β) := List.mapM_nil
        rw [hm] at h
        exact (Option.some.inj h).symm
      subst h'; cases hr
  | cons a as' ih =>
    intro rs h r hr
    rw [List.mapM_cons] at h
    cases ha : g a with
    | none => rw [ha] at h; cases h
    | some b =>
      rw [ha] at h
      cases hm : as'.mapM g with
      | none => rw [hm] at h; cases h
      | some rs' =>
        rw [hm] at h
        cases h
        rcases List.mem_cons.mp hr with he | hm'
        · subst he; exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨a', ha', hg⟩ := ih hm r hm'
          exact ⟨a', List.Mem.tail _ ha', hg⟩

theorem isValueList_map_fst {rs : List (Tm × Nat)}
    (H : ∀ r ∈ rs, r.1.isValue = true) : Tm.isValueList (rs.map (·.1)) = true := by
  induction rs with
  | nil => rfl
  | cons r rs' ih =>
    simp only [List.map_cons, Tm.isValueList, Bool.and_eq_true]
    exact ⟨H r (List.mem_cons_self), ih (fun r' hr' => H r' (List.Mem.tail _ hr'))⟩

/-- `evalC` produces only constructor values. -/
theorem evalC_value : ∀ {n : Nat} {p : Prog} {t : Tm} {v : Tm} {k : Nat},
    evalC n p t = some (v, k) → v.isValue = true := by
  intro n
  induction n with
  | zero => intro p t v k h; simp [evalC] at h
  | succ n ih =>
    intro p t v k h
    simp only [evalC] at h
    cases hw : whnf n p t with
    | none => rw [hw] at h; cases h
    | some w =>
      rw [hw] at h
      obtain ⟨tv, k0⟩ := w
      cases tv with
      | var x => cases h
      | app hd as =>
        cases hd with
        | fn f => cases h
        | ifEq => cases h
        | con c =>
          cases hm : as.mapM (evalC n p) with
          | none => simp [hm] at h
          | some rs =>
            simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, _⟩ := h
            show Tm.isValueList (rs.map (·.1)) = true
            apply isValueList_map_fst
            intro r hr
            obtain ⟨a, _, ha⟩ := mapM_mem_some hm r hr
            exact ih ha

/-- `eval` produces only constructor values. -/
theorem eval_value {n : Nat} {p : Prog} {t v : Tm}
    (h : eval n p t = some v) : v.isValue = true := by
  simp only [eval] at h
  cases he : evalC n p t with
  | none => rw [he] at h; cases h
  | some vk =>
    rw [he] at h
    obtain ⟨v', k⟩ := vk
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact evalC_value he

/-- `txS` is the identity on value-substitutions. -/
theorem txS_value (spec : Spec) (isG : String → Bool) {σ : Subst}
    (hσ : ∀ x u, (x, u) ∈ σ → u.isValue = true) :
    txS spec isG σ = σ := by
  induction σ with
  | nil => rfl
  | cons p σ' ih =>
    obtain ⟨x, u⟩ := p
    simp only [txS, List.map_cons]
    show (x, txTm spec isG u) :: txS spec isG σ' = (x, u) :: σ'
    rw [tx_value spec isG u (hσ x u (List.mem_cons_self)),
        ih (fun x' u' hm => hσ x' u' (List.Mem.tail _ hm))]

/-- The first components of a `filterMap` over `range` are nodup when the function's
    outputs are injective in the index on equal first components. -/
theorem nodup_fst_filterMap_range {g : Nat → Option (String × Tm)} : ∀ {n : Nat},
    (∀ i j x u u', i < n → j < n →
      g i = some (x, u) → g j = some (x, u') → i = j) →
    (((List.range n).filterMap g).map (·.1)).Nodup := by
  intro n
  induction n with
  | zero => intro _; exact List.nodup_nil
  | succ n ih =>
    intro hinj
    rw [List.range_succ, List.filterMap_append, List.map_append]
    have hih : (((List.range n).filterMap g).map (·.1)).Nodup :=
      ih (fun i j x u u' hi hj => hinj i j x u u' (Nat.lt_trans hi (Nat.lt_succ_self _))
        (Nat.lt_trans hj (Nat.lt_succ_self _)))
    cases hgn : g n with
    | none =>
      have e : List.filterMap g [n] = [] := by
        rw [List.filterMap_cons, hgn]; rfl
      rw [e, List.map_nil, List.append_nil]
      exact hih
    | some c =>
      obtain ⟨x, u⟩ := c
      have e : List.filterMap g [n] = [(x, u)] := by
        rw [List.filterMap_cons, hgn]; rfl
      rw [e, List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨hih, List.nodup_cons.mpr ⟨(fun h => nomatch h), List.nodup_nil⟩, ?_⟩
      intro y hy1 z hz
      simp at hz
      subst hz
      intro he
      subst he
      obtain ⟨p0, hp0, hp1⟩ := List.mem_map.mp hy1
      obtain ⟨j, hj, hgj⟩ := List.mem_filterMap.mp hp0
      obtain ⟨x0, u0⟩ := p0
      simp only at hp1
      subst hp1
      have hjl : j < n := List.mem_range.mp hj
      have := hinj j n x0 u0 u (Nat.lt_trans hjl (Nat.lt_succ_self _))
        (Nat.lt_succ_self _) hgj hgn
      omega

/-- The `fst` components of a computed `ren` table are nodup. -/
theorem renOfSpec_nodup_fst {p : Prog} {t : Tm} {m : List Bool} {f : String}
    (hnd : (paramsOf p f).Nodup) (hmlen : m.length = (paramsOf p f).length) :
    ((renOfSpec p t m f).map (·.1)).Nodup := by
  rw [show renOfSpec p t m f = ((List.range m.length).filterMap fun i =>
      match (repsOf p t m f)[i]? with
      | some (some j) => if j == i then none else
          some ((paramsOf p f).getD i "", .var ((paramsOf p f).getD j ""))
      | _ => none) from rfl]
  apply nodup_fst_filterMap_range
  intro i j x u u' hi hj hgi hgj
  have ei : x = (paramsOf p f).getD i "" := by
    cases hgi' : (repsOf p t m f)[i]? with
    | none => rw [hgi'] at hgi; cases hgi
    | some v =>
      cases v with
      | none => rw [hgi'] at hgi; cases hgi
      | some j0 =>
        rw [hgi'] at hgi
        dsimp only at hgi
        split at hgi
        · cases hgi
        · exact (Prod.mk.inj (Option.some.inj hgi)).1.symm
  have ej : x = (paramsOf p f).getD j "" := by
    cases hgj' : (repsOf p t m f)[j]? with
    | none => rw [hgj'] at hgj; cases hgj
    | some v =>
      cases v with
      | none => rw [hgj'] at hgj; cases hgj
      | some j0 =>
        rw [hgj'] at hgj
        dsimp only at hgj
        split at hgj
        · cases hgj
        · exact (Prod.mk.inj (Option.some.inj hgj)).1.symm
  have e : (paramsOf p f).getD i "" = (paramsOf p f).getD j "" := ei.symm.trans ej
  exact getD_inj hnd (hmlen ▸ hi) (hmlen ▸ hj) e

/-- At a real call site the merge equations hold: merged positions get equal arguments
    because their `repOf` representatives have equal argument vectors. -/
theorem mergeOk_of_call {p : Prog} {t : Tm} {f : String} {as : List Tm} {x y : String}
    (hc : (f, as) ∈ allCalls p t)
    (hren : (x, .var y) ∈ renOf (specOf p t) f)
    (hwf : WellFormed p)
    (huni : ∀ r ∈ p, r.params = paramsOf p r.name) :
    nth as (posOf (paramsOf p f) x + (if isGOf p f then 1 else 0)) =
    nth as (posOf (paramsOf p f) y + (if isGOf p f then 1 else 0)) := by
  obtain ⟨fx, hfl, hm⟩ := renOf_mem hren
  obtain ⟨m0, hlu, hmem, hkeep, hrenq, hmlen⟩ := spec_fx_live hfl
  obtain ⟨hf, _⟩ := spec_lookup_fx hfl
  have hps := paramsOf_nodup hwf huni hf
  have hm' : (x, .var y) ∈ renOfSpec p t m0 f := hrenq ▸ hm
  obtain ⟨i, j, hi, hrep, hne, ex, ey⟩ := mem_renOfSpec.mp hm'
  obtain ⟨hmlive, hrepof⟩ := repsOf_some (t := t) hi hrep
  obtain ⟨hji, hlj, _⟩ := repOf_eq hrepof
  have hvec : argVecs p t f i = argVecs p t f j := by
    have h2 := (Bool.and_eq_true_iff.mp hlj).2
    exact (optTmList_beq_eq _ _ h2).symm
  have hjl : j < m0.length := Nat.lt_of_le_of_lt hji hi
  have hpx : posOf (paramsOf p f) x = i := by
    apply posOf_eq_of_nth hps
    rw [nth_getD (d := "") (hmlen ▸ hi)]
    rw [← ex]
  have hpy : posOf (paramsOf p f) y = j := by
    apply posOf_eq_of_nth hps
    rw [nth_getD (d := "") (hmlen ▸ hjl)]
    cases ey
    rfl
  rw [hpx, hpy]
  exact vec_eq_at_call hc hvec

/-- The computed specification satisfies every `SpecOk` clause: `keep` agrees with the
    parameter list, dead positions vanish from transformed bodies, renamings are
    parameter-to-parameter, nodup, and target kept representatives. -/
theorem specOk_specOf {p : Prog} {t : Tm}
    (hwf : WellFormed p)
    (huni : ∀ r ∈ p, r.params = paramsOf p r.name)
    (har : ArityOk p t) :
    SpecOk p t (specOf p t) := by
  have hspecF : ∀ f, (specOf p t).lookup f = none →
      (liveSpecOf (liveOf p)).lookup f = none := fun _ h => liveSpecOf_none h
  have hsubF : ∀ f fx m, (specOf p t).lookup f = some fx →
      (liveSpecOf (liveOf p)).lookup f = some ({ keep := m, ren := [] } : FunTx) →
      m.length = fx.keep.length ∧
      ∀ i, nth fx.keep i = some true → nth m i = some true := by
    intro f fx m hfl hll
    obtain ⟨m0, hlu, hmem, hkeep, hren, hmlen⟩ := spec_fx_live hfl
    have hll' := liveSpecOf_lookup (live := liveOf p) (f := f)
    rw [hlu] at hll'
    rw [hll'] at hll
    have hm : m = m0 := by
      have := Option.some.inj hll
      exact (congrArg FunTx.keep this).symm
    subst hm
    constructor
    · rw [hkeep, keepOf_length]
    · intro i hk
      have hil : i < m.length := by
        have := nth_lt hk
        rwa [hkeep, keepOf_length] at this
      exact keep_le_live hil (hkeep ▸ hk)
  constructor
  · -- keepLen
    intro f fx hfl
    obtain ⟨m0, hlu, hmem, hkeep, hren, hmlen⟩ := spec_fx_live hfl
    rw [hkeep, keepOf_length, hmlen]
  · exact huni
  · -- callsP
    intro r hr f as hcall
    constructor
    · exact har f as (allCalls_of_body hr hcall)
    · intro x y hren
      exact mergeOk_of_call (allCalls_of_body hr hcall) hren hwf huni
  · -- callsT
    intro f as hcall
    constructor
    · exact har f as (allCalls_of_t hcall)
    · intro x y hren
      exact mergeOk_of_call (allCalls_of_t hcall) hren hwf huni
  · -- dead
    intro f fx i x hfl hk0 hx0 hnoren r hr hrn
    obtain ⟨m0, hlu, hmem, hkeep, hrenq, hmlen⟩ := spec_fx_live hfl
    have hps : (paramsOf p f).Nodup := by
      obtain ⟨hf, _⟩ := spec_lookup_fx hfl
      exact paramsOf_nodup hwf huni hf
    have hpslen : m0.length = (paramsOf p f).length := hmlen
    have hi0 : i < m0.length := by
      have := nth_lt hk0
      rwa [hkeep, keepOf_length] at this
    have hxi : (paramsOf p f).getD i "" = x := by
      have h1 := nth_getD (l := paramsOf p f) (d := "") (hpslen ▸ hi0)
      rw [hx0] at h1
      exact (Option.some.inj h1).symm
    have hkeepi : (keepOf p t m0 f)[i]? =
        some (m0.getD i false && ((repsOf p t m0 f)[i]? == some (some i))) :=
      keepOf_get hi0
    have hk0' : (keepOf p t m0 f)[i]? = some false := by
      rw [← nth_eq_getElem, ← hkeep]; exact hk0
    rw [hkeepi] at hk0'
    have hki : (m0.getD i false &&
        ((repsOf p t m0 f)[i]? == some (some i))) = false :=
      Option.some.inj hk0'
    cases hmi : m0.getD i false with
    | false =>
      -- dead position: x not free in the masked body, hence not in the transformed body
      obtain ⟨_, hnd', _⟩ := liveOf_inv p
      have hfix := liveFix_stable p huni
      have hcont := liveStep_dead hnd' hfix hmem hi0 hmi hr hrn
      have hnot : x ∉ (txMask (isGOf p) (liveOf p) r.body).fv := by
        have h1 : (paramsOf p f).getD i "" ∉
            (txMask (isGOf p) (liveOf p) r.body).fv :=
          not_mem_of_contains_false hcont
        rwa [hxi] at h1
      intro hin
      exact hnot (fv_tx_le (specOf p t) (isGOf p) (liveOf p) hspecF hsubF _ x hin)
    | true =>
      -- live but not self-representing: renamed, contradicting `hnoren`
      obtain ⟨j, hj⟩ := repOf_some hmi
      have hrep : (repsOf p t m0 f)[i]? = some (some j) := by
        have hg := repsOf_get (p := p) (t := t) (f := f) hi0
        rw [hmi] at hg
        rw [hj] at hg
        exact hg
      have hne : j ≠ i := fun e => by
        rw [e] at hrep
        rw [hrep, beq_self_eq_true, hmi] at hki
        cases hki
      have hmemr := mem_renOfSpec.mpr
        ⟨i, j, hi0, hrep, hne, rfl, rfl⟩
      have hin : ((paramsOf p f).getD i "", .var ((paramsOf p f).getD j "")) ∈ fx.ren := by
        rw [hrenq]; exact hmemr
      rw [hxi] at hin
      exact absurd hin (hnoren _)
  · -- renVar
    intro f fx x u hfl hm
    obtain ⟨m0, hlu, hmem, hkeep, hrenq, hmlen⟩ := spec_fx_live hfl
    have hm' : (x, u) ∈ renOfSpec p t m0 f := hrenq ▸ hm
    obtain ⟨i, j, _, _, _, _, e⟩ := mem_renOfSpec.mp hm'
    exact ⟨(paramsOf p f).getD j "", e⟩
  · -- renDom
    intro f fx x u hfl hm
    obtain ⟨m0, hlu, hmem, hkeep, hrenq, hmlen⟩ := spec_fx_live hfl
    have hm' : (x, u) ∈ renOfSpec p t m0 f := hrenq ▸ hm
    obtain ⟨i, j, hi, _, _, e, _⟩ := mem_renOfSpec.mp hm'
    rw [e]
    exact getD_mem _ (hmlen ▸ hi) _
  · -- renNodup
    intro f fx hfl
    obtain ⟨m0, hlu, hmem, hkeep, hrenq, hmlen⟩ := spec_fx_live hfl
    obtain ⟨hf, _⟩ := spec_lookup_fx hfl
    have hps := paramsOf_nodup hwf huni hf
    rw [hrenq]
    exact renOfSpec_nodup_fst hps hmlen
  · -- renKeep
    intro f fx x y hfl hm
    obtain ⟨m0, hlu, hmem, hkeep, hrenq, hmlen⟩ := spec_fx_live hfl
    have hm' : (x, .var y) ∈ renOfSpec p t m0 f := hrenq ▸ hm
    obtain ⟨i, j, hi, hrep, hne, ex, ey⟩ := mem_renOfSpec.mp hm'
    obtain ⟨hf, _⟩ := spec_lookup_fx hfl
    have hps := paramsOf_nodup hwf huni hf
    obtain ⟨hmlive, hrepof⟩ := repsOf_some (t := t) hi hrep
    obtain ⟨hji, hlj, _⟩ := repOf_eq hrepof
    have hjl : j < m0.length := Nat.lt_of_le_of_lt hji hi
    have hself := repOf_self hrepof
    constructor
    · cases ey; exact getD_mem _ (hmlen ▸ hjl) _
    constructor
    · have hpy : posOf (paramsOf p f) y = j := by
        apply posOf_eq_of_nth hps
        rw [nth_getD (d := "") (hmlen ▸ hjl)]
        cases ey
        rfl
      rw [hpy, hkeep]
      have hkj : (keepOf p t m0 f)[j]? =
          some (m0.getD j false && ((repsOf p t m0 f)[j]? == some (some j))) :=
        keepOf_get hjl
      have hmj : m0.getD j false = true := by
        have := Bool.and_eq_true_iff.mp hlj
        exact this.1
      have hrepj : (repsOf p t m0 f)[j]? = some (some j) := by
        have hg := repsOf_get (p := p) (t := t) (f := f) hjl
        rw [hmj, hself] at hg
        exact hg
      rw [nth_eq_getElem, hkj]
      simp only [hmj, hrepj, beq_self_eq_true, Bool.and_self]
    · have hpx : posOf (paramsOf p f) x = i := by
        apply posOf_eq_of_nth hps
        rw [nth_getD (d := "") (hmlen ▸ hi)]
        rw [← ex]
      rw [hpx, hkeep]
      have hki : (keepOf p t m0 f)[i]? =
          some (m0.getD i false && ((repsOf p t m0 f)[i]? == some (some i))) :=
        keepOf_get hi
      rw [nth_eq_getElem, hki]
      have hne' : (some (some j) == some (some i)) = false := by
        cases hc : some (some j) == some (some i) with
        | false => rfl
        | true =>
          have : some j = some i := eq_of_beq hc
          have : j = i := Option.some.inj this
          exact absurd this hne
      simp only [hrep, hne', Bool.and_false]
  · -- dom
    intro r hr
    have hf : r.name ∈ fnNames p := by
      show r.name ∈ (p.map (·.name)).eraseDups
      rw [List.mem_eraseDups]
      exact List.mem_map.mpr ⟨r, hr, rfl⟩
    exact ⟨mkEntry p t (liveOf p) r.name, specOf_lookup (t := t) hf⟩

/-- **Q3: semantic preservation of the dead/duplicate-parameter post-pass.** On a
    well-formed program whose calls all have correct arity, the transformed program and
    term evaluate to `v` under a value-substitution exactly when the original ones do. -/
theorem postPass_correct {p : Prog} {t : Tm} {σ : Subst}
    (hwf : WellFormed p)
    (huni : ∀ r ∈ p, r.params = paramsOf p r.name)
    (har : ArityOk p t)
    (hσ : ∀ x u, (x, u) ∈ σ → u.isValue = true) :
    ∀ v : Tm,
      Evaluates p (t.subst σ) v ↔
        Evaluates ((postPass p t).1) ((postPass p t).2.subst σ) v := by
  intro v
  have hspec := specOk_specOf hwf huni har
  have hsv : ∀ x v0, σ.lookup x = some v0 →
      CallInv p (specOf p t) (isGOf p) v0 := by
    intro x v0 hx f as h
    have hm : (x, v0) ∈ σ := pmap_lookup_mem hx
    rw [callsOf_value v0 (hσ x v0 hm)] at h
    cases h
  have hinv : CallInv p (specOf p t) (isGOf p) (t.subst σ) :=
    inv_subst hsv t hspec.callsT
  have hspec' : SpecOk p (t.subst σ) (specOf p t) := { hspec with callsT := hinv }
  have htxσ : (txTm (specOf p t) (isGOf p) t).subst σ =
      txTm (specOf p t) (isGOf p) (t.subst σ) := by
    rw [txTm_subst]
    have e : txS (specOf p t) (isGOf p) σ = σ := txS_value _ _ hσ
    rw [e]
  constructor
  · rintro ⟨n0, hn0⟩
    have hv : txTm (specOf p t) (isGOf p) v = v := tx_value _ _ _ (eval_value hn0)
    obtain ⟨n, hn⟩ := evaluates_tx hspec' hwf hinv ⟨n0, hn0⟩
    refine ⟨n, ?_⟩
    show eval n (txProg (specOf p t) (isGOf p) p)
        ((txTm (specOf p t) (isGOf p) t).subst σ) = some v
    rw [htxσ]
    rwa [hv] at hn
  · rintro ⟨n, hn⟩
    have hn' : eval n (txProg (specOf p t) (isGOf p) p)
        (txTm (specOf p t) (isGOf p) (t.subst σ)) = some v := by
      have : eval n (txProg (specOf p t) (isGOf p) p)
          ((txTm (specOf p t) (isGOf p) t).subst σ) = some v := hn
      rwa [htxσ] at this
    obtain ⟨v0, ⟨n0, hn0⟩, hveq⟩ := evaluates_of_tx hspec' hwf hinv ⟨n, hn'⟩
    have hv0 : v0.isValue = true := eval_value hn0
    have e : v0 = v := (tx_value _ _ _ hv0).symm.trans hveq
    subst e
    exact ⟨n0, hn0⟩


end PostPass

end Turchin
