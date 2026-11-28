import Turchin.Positive

/-
# Metacode for the first-order core (Q7)

Two injective encodings of `Tm` (and `Rule`, `Prog`) as ground constructor values (`Tm.isValue = true`):

1. **Uniform AST metacode** (`quoteTm` / `unquoteTm`): maps every term into the fixed finite constructor
   signature `{QVar, QApp, HCon, HFn, HIf, Nil, Cons, Sym, GenV, DrvV, SplV, FnF, FnG, BZ, B1, B2}`.
   Because its constructor signature is closed and finite, a supercompiler written as rules of the core
   (`scCore` in `Turchin/Self.lean`) can pattern-match every node of any quoted program and configuration
   with ordinary g-functions, while arbitrary user symbol atoms inside `Sym(atom)` are compared by `ifEq`.

2. **Degree-indexed metacode** (`quoteDeg` / `unquoteDeg`): adapts Turchin and Nemytykh's external/escaped
   degree-indexed metavariables (TR 95-012, Table 2) to `Tm`. Active constructs (`var`, `fn`, `ifEq`) and
   escaped `@`-constructors carry a bijective-base-2 degree `d : Nat` (`@Var`, `@Fn`, `@If`, `@Esc`);
   quoting an already-metacoded node increments `d` without re-wrapping its spine, while every constructor
   not beginning with `@` passes through unchanged (`c = 1` asymptotically on ground data and `+O(log k)`
   per active/variable node at level `k`).

Both round-trip identities (`unquoteTm (quoteTm t) = some t` and `unquoteDeg (quoteDeg t) = some t`) and
groundness (`isValue = true`) are proved below with no axioms and no `sorry`.
-/

namespace Turchin

/-! ## Bijective base-2 natural numbers (`BZ`, `B1`, `B2`) -/

/-- Canonical bijective base-2 representation of `Nat` as a ground `Tm`:
    `0 ↦ BZ`, `2q + 1 ↦ B1(q)`, `2q + 2 ↦ B2(q)`. Every term over `{BZ, B1, B2}` denotes a unique `Nat`. -/
def natToTm : Nat → Tm
  | 0 => atom "BZ"
  | n + 1 =>
    let q := n / 2
    if n % 2 == 0 then .app (.con "B1") [natToTm q]
    else .app (.con "B2") [natToTm q]
termination_by n => n

def tmToNat : Tm → Option Nat
  | .app (.con c) [] => if c == "BZ" then some 0 else none
  | .app (.con c) [u] =>
    if c == "B1" then (tmToNat u).map fun q => 2 * q + 1
    else if c == "B2" then (tmToNat u).map fun q => 2 * q + 2
    else none
  | _ => none

theorem natToTm_isValue : ∀ n : Nat, (natToTm n).isValue = true := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [natToTm]
      rfl
    | succ m =>
      rw [natToTm]
      have hq : m / 2 < m + 1 := by omega
      have ihq := ih (m / 2) hq
      cases (m % 2 == 0) <;> simp [Tm.isValue, Tm.isValueList, ihq]

theorem tmToNat_natToTm : ∀ n : Nat, tmToNat (natToTm n) = some n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [natToTm]
      rfl
    | succ m =>
      rw [natToTm]
      have hq : m / 2 < m + 1 := by omega
      have ihq := ih (m / 2) hq
      by_cases hmod : m % 2 = 0
      · simp [hmod, tmToNat, ihq]
        omega
      · have hne : (m % 2 == 0) = false := by
          cases h : (m % 2 == 0)
          · rfl
          · exact False.elim (hmod (eq_of_beq h))
        simp [hne, tmToNat, ihq]
        omega

private theorem natToTm_double_add_one (q : Nat) : natToTm (2 * q + 1) = .app (.con "B1") [natToTm q] := by
  conv => lhs; rw [natToTm]
  have hdiv : (2 * q) / 2 = q := by omega
  have hmod : (2 * q) % 2 = 0 := by omega
  simp [hdiv, hmod]

private theorem natToTm_double_add_two (q : Nat) : natToTm (2 * q + 2) = .app (.con "B2") [natToTm q] := by
  have heq : 2 * q + 2 = (2 * q + 1) + 1 := by omega
  rw [heq]
  conv => lhs; rw [natToTm]
  have hdiv : (2 * q + 1) / 2 = q := by omega
  have hmod : ¬ ((2 * q + 1) % 2 = 0) := by omega
  simp [hdiv]

theorem natToTm_tmToNat : ∀ (t : Tm) (n : Nat), tmToNat t = some n → natToTm n = t := by
  intro t
  suffices ∀ sz : Nat, ∀ u : Tm, u.size ≤ sz → ∀ n : Nat, tmToNat u = some n → natToTm n = u by
    exact this t.size t (Nat.le_refl _)
  intro sz
  induction sz with
  | zero =>
    intro u hsz
    cases u <;> simp [Tm.size] at hsz
  | succ sz ih =>
    intro u hsz n h
    cases u with
    | var _ => cases h
    | app hd args =>
      cases hd with
      | fn _ => cases h
      | ifEq => cases h
      | con c =>
        cases args with
        | nil =>
          simp [tmToNat] at h
          obtain ⟨hc, rfl⟩ := h
          subst hc
          rw [natToTm]
          rfl
        | cons a rest =>
          cases rest with
          | cons _ _ => cases h
          | nil =>
            have hasz : a.size ≤ sz := by
              simp [Tm.size, Tm.sizeList] at hsz
              omega
            simp only [tmToNat] at h
            cases hc1 : (c == "B1")
            · simp only [hc1] at h
              cases hc2 : (c == "B2")
              · simp [hc2] at h
              · simp [hc2] at h
                obtain ⟨q, hq, rfl⟩ := h
                rw [eq_of_beq hc2, natToTm_double_add_two, ih a hasz q hq]
            · simp [hc1] at h
              obtain ⟨q, hq, rfl⟩ := h
              rw [eq_of_beq hc1, natToTm_double_add_one, ih a hasz q hq]

/-! ## Structured names (`Sym`, `GenV`, `DrvV`, `SplV`, `FnF`, `FnG`) -/

inductive GenTag where
  | genV (n : Nat)
  | drvV (k i : Nat)
  | splV (b i : Nat)
  | fnF (id : Nat)
  | fnG (id : Nat)
  deriving DecidableEq, Repr

def genTagToString : GenTag → String
  | .genV n => s!"_{n}"
  | .drvV k i => s!"_{k}.{i}"
  | .splV b i => s!"_{b}.s{i}"
  | .fnF id => s!"_f{id}"
  | .fnG id => s!"_g{id}"

def genTagToTm : GenTag → Tm
  | .genV n => .app (.con "GenV") [natToTm n]
  | .drvV k i => .app (.con "DrvV") [natToTm k, natToTm i]
  | .splV b i => .app (.con "SplV") [natToTm b, natToTm i]
  | .fnF id => .app (.con "FnF") [natToTm id]
  | .fnG id => .app (.con "FnG") [natToTm id]

def tmToGenTag : Tm → Option GenTag
  | .app (.con c) [a] =>
    if c == "GenV" then (tmToNat a).map .genV
    else if c == "FnF" then (tmToNat a).map .fnF
    else if c == "FnG" then (tmToNat a).map .fnG
    else none
  | .app (.con c) [a, b] =>
    if c == "DrvV" then
      match tmToNat a, tmToNat b with
      | some k, some i => some (.drvV k i)
      | _, _ => none
    else if c == "SplV" then
      match tmToNat a, tmToNat b with
      | some b', some i => some (.splV b' i)
      | _, _ => none
    else none
  | _ => none

theorem genTagToTm_isValue (g : GenTag) : (genTagToTm g).isValue = true := by
  cases g <;> simp [genTagToTm, Tm.isValue, Tm.isValueList, natToTm_isValue]

theorem tmToGenTag_genTagToTm (g : GenTag) : tmToGenTag (genTagToTm g) = some g := by
  cases g <;> simp [genTagToTm, tmToGenTag, tmToNat_natToTm]

private def parseDigits : List Char → Nat → Option Nat
  | [], _ => none
  | [c], acc =>
    if '0' ≤ c && c ≤ '9' then some (acc * 10 + (c.toNat - '0'.toNat)) else none
  | c :: cs, acc =>
    if '0' ≤ c && c ≤ '9' then parseDigits cs (acc * 10 + (c.toNat - '0'.toNat)) else none

private def parseCanonicalNat (cs : List Char) : Option Nat :=
  match cs with
  | ['0'] => some 0
  | c :: _ => if '1' ≤ c && c ≤ '9' then parseDigits cs 0 else none
  | [] => none

private def splitOnDot : List Char → Option (List Char × List Char)
  | [] => none
  | '.' :: rest => some ([], rest)
  | c :: rest => (splitOnDot rest).map fun (l, r) => (c :: l, r)

private def rawParseGen (s : String) : Option GenTag :=
  match s.toList with
  | '_' :: 'f' :: rest => (parseCanonicalNat rest).map .fnF
  | '_' :: 'g' :: rest => (parseCanonicalNat rest).map .fnG
  | '_' :: rest =>
    match splitOnDot rest with
    | none => (parseCanonicalNat rest).map .genV
    | some (lhs, 's' :: rhs) =>
      match parseCanonicalNat lhs, parseCanonicalNat rhs with
      | some b, some i => some (.splV b i)
      | _, _ => none
    | some (lhs, rhs) =>
      match parseCanonicalNat lhs, parseCanonicalNat rhs with
      | some k, some i => some (.drvV k i)
      | _, _ => none
  | _ => none

/-- Encode any `String` identifier as a ground `Tm`. Canonical generated names (`_n`, `_k.i`, `_b.si`,
    `_fn`, `_gn`) map to structured constructors; all other names map to `Sym(atom s)`. -/
def quoteName (s : String) : Tm :=
  match rawParseGen s with
  | some g =>
    if genTagToString g == s then genTagToTm g
    else .app (.con "Sym") [.app (.con s) []]
  | none => .app (.con "Sym") [.app (.con s) []]

def unquoteSym : Tm → Option String
  | .app (.con c) args =>
    if c == "Sym" then
      match args with
      | [.app (.con s) []] => some s
      | _ => none
    else none
  | _ => none

def unquoteName (t : Tm) : Option String :=
  match unquoteSym t with
  | some s => some s
  | none => (tmToGenTag t).map genTagToString

theorem quoteName_isValue (s : String) : (quoteName s).isValue = true := by
  unfold quoteName
  cases rawParseGen s with
  | none => rfl
  | some g =>
    by_cases h : genTagToString g = s
    · simp [h, genTagToTm_isValue]
    · have hne : (genTagToString g == s) = false := by
        cases hb : (genTagToString g == s)
        · rfl
        · exact False.elim (h (eq_of_beq hb))
      simp [hne]
      rfl

private theorem unquoteSym_genTagToTm (g : GenTag) : unquoteSym (genTagToTm g) = none := by
  cases g <;> rfl

theorem unquoteName_quoteName (s : String) : unquoteName (quoteName s) = some s := by
  unfold quoteName
  cases hrg : rawParseGen s with
  | none => rfl
  | some g =>
    by_cases h : genTagToString g = s
    · simp [h, unquoteName, unquoteSym_genTagToTm, tmToGenTag_genTagToTm]
    · have hne : (genTagToString g == s) = false := by
        cases hb : (genTagToString g == s)
        · rfl
        · exact False.elim (h (eq_of_beq hb))
      simp [hne, unquoteName, unquoteSym]

/-! ## 1. Uniform AST metacode (`quoteTm`, `quoteRule`, `quoteProg`) -/

def quoteHead : Head → Tm
  | .con c => .app (.con "HCon") [quoteName c]
  | .fn f => .app (.con "HFn") [quoteName f]
  | .ifEq => atom "HIf"

def unquoteHead : Tm → Option Head
  | .app (.con c) [] => if c == "HIf" then some .ifEq else none
  | .app (.con c) [nc] =>
    if c == "HCon" then (unquoteName nc).map .con
    else if c == "HFn" then (unquoteName nc).map .fn
    else none
  | _ => none

theorem quoteHead_isValue (h : Head) : (quoteHead h).isValue = true := by
  cases h <;> simp [quoteHead, atom, Tm.isValue, Tm.isValueList, quoteName_isValue]

theorem unquoteHead_quoteHead (h : Head) : unquoteHead (quoteHead h) = some h := by
  cases h <;> simp [quoteHead, atom, unquoteHead, unquoteName_quoteName]

mutual
  def quoteTm : Tm → Tm
    | .var x => .app (.con "QVar") [quoteName x]
    | .app h as => .app (.con "QApp") [quoteHead h, quoteList as]

  def quoteList : List Tm → Tm
    | [] => atom "Nil"
    | a :: as => .app (.con "Cons") [quoteTm a, quoteList as]
end

mutual
  def unquoteTm : Tm → Option Tm
    | .app (.con c) [nx] =>
      if c == "QVar" then (unquoteName nx).map .var else none
    | .app (.con c) [qh, qas] =>
      if c == "QApp" then
        match unquoteHead qh, unquoteList qas with
        | some h, some as => some (.app h as)
        | _, _ => none
      else none
    | _ => none

  def unquoteList : Tm → Option (List Tm)
    | .app (.con c) [] =>
      if c == "Nil" then some [] else none
    | .app (.con c) [qa, qas] =>
      if c == "Cons" then
        match unquoteTm qa, unquoteList qas with
        | some a, some as => some (a :: as)
        | _, _ => none
      else none
    | _ => none
end

theorem quoteTm_isValue : ∀ t : Tm, (quoteTm t).isValue = true := by
  intro t
  exact Tm.rec
    (motive_1 := fun t => (quoteTm t).isValue = true)
    (motive_2 := fun as => (quoteList as).isValue = true)
    (fun x => by simp [quoteTm, Tm.isValue, Tm.isValueList, quoteName_isValue])
    (fun h as ihas => by simp [quoteTm, Tm.isValue, Tm.isValueList, quoteHead_isValue, ihas])
    rfl
    (fun a as iha ihas => by simp [quoteList, Tm.isValue, Tm.isValueList, iha, ihas])
    t

theorem unquoteTm_quoteTm : ∀ t : Tm, unquoteTm (quoteTm t) = some t := by
  intro t
  exact Tm.rec
    (motive_1 := fun t => unquoteTm (quoteTm t) = some t)
    (motive_2 := fun as => unquoteList (quoteList as) = some as)
    (fun x => by simp [quoteTm, unquoteTm, unquoteName_quoteName])
    (fun h as ihas => by simp [quoteTm, unquoteTm, unquoteHead_quoteHead, ihas])
    (by simp [quoteList, atom, unquoteList])
    (fun a as iha ihas => by simp [quoteList, unquoteList, iha, ihas])
    t

def quoteNames : List String → Tm
  | [] => atom "Nil"
  | x :: xs => .app (.con "Cons") [quoteName x, quoteNames xs]

def unquoteNames : Tm → Option (List String)
  | .app (.con c) [] =>
    if c == "Nil" then some [] else none
  | .app (.con c) [nx, nxs] =>
    if c == "Cons" then
      match unquoteName nx, unquoteNames nxs with
      | some x, some xs => some (x :: xs)
      | _, _ => none
    else none
  | _ => none

theorem quoteNames_isValue : ∀ xs : List String, (quoteNames xs).isValue = true
  | [] => rfl
  | x :: xs => by simp [quoteNames, Tm.isValue, Tm.isValueList, quoteName_isValue, quoteNames_isValue xs]

theorem unquoteNames_quoteNames : ∀ xs : List String, unquoteNames (quoteNames xs) = some xs
  | [] => by simp [quoteNames, atom, unquoteNames]
  | x :: xs => by simp [quoteNames, unquoteNames, unquoteName_quoteName, unquoteNames_quoteNames xs]

def quotePat : Option (String × List String) → Tm
  | none => atom "None"
  | some (c, ys) => .app (.con "Some") [.app (.con "Pair") [quoteName c, quoteNames ys]]

def unquotePat : Tm → Option (Option (String × List String))
  | .app (.con tag) [] =>
    if tag == "None" then some none else none
  | .app (.con tag) [.app (.con ptag) [nc, nys]] =>
    if tag == "Some" && ptag == "Pair" then
      match unquoteName nc, unquoteNames nys with
      | some c, some ys => some (some (c, ys))
      | _, _ => none
    else none
  | _ => none

theorem quotePat_isValue (pat : Option (String × List String)) : (quotePat pat).isValue = true := by
  cases pat with
  | none => rfl
  | some p =>
    rcases p with ⟨c, ys⟩
    simp [quotePat, Tm.isValue, Tm.isValueList, quoteName_isValue, quoteNames_isValue]

theorem unquotePat_quotePat (pat : Option (String × List String)) : unquotePat (quotePat pat) = some pat := by
  cases pat with
  | none => simp [quotePat, atom, unquotePat]
  | some p =>
    rcases p with ⟨c, ys⟩
    simp [quotePat, unquotePat, unquoteName_quoteName, unquoteNames_quoteNames]

def quoteRule (r : Rule) : Tm :=
  .app (.con "QRule") [quoteName r.name, quotePat r.pat, quoteNames r.params, quoteTm r.body]

def unquoteRule : Tm → Option Rule
  | .app (.con tag) [nf, qpat, qparams, qbody] =>
    if tag == "QRule" then
      match unquoteName nf, unquotePat qpat, unquoteNames qparams, unquoteTm qbody with
      | some f, some pat, some params, some body => some { name := f, pat, params, body }
      | _, _, _, _ => none
    else none
  | _ => none

theorem quoteRule_isValue (r : Rule) : (quoteRule r).isValue = true := by
  simp [quoteRule, Tm.isValue, Tm.isValueList, quoteName_isValue, quotePat_isValue, quoteNames_isValue, quoteTm_isValue]

theorem unquoteRule_quoteRule (r : Rule) : unquoteRule (quoteRule r) = some r := by
  cases r
  simp [quoteRule, unquoteRule, unquoteName_quoteName, unquotePat_quotePat, unquoteNames_quoteNames, unquoteTm_quoteTm]

def quoteProg : Prog → Tm
  | [] => atom "Nil"
  | r :: rs => .app (.con "Cons") [quoteRule r, quoteProg rs]

def unquoteProg : Tm → Option Prog
  | .app (.con c) [] =>
    if c == "Nil" then some [] else none
  | .app (.con c) [qr, qrs] =>
    if c == "Cons" then
      match unquoteRule qr, unquoteProg qrs with
      | some r, some rs => some (r :: rs)
      | _, _ => none
    else none
  | _ => none

theorem quoteProg_isValue : ∀ p : Prog, (quoteProg p).isValue = true
  | [] => rfl
  | r :: rs => by simp [quoteProg, Tm.isValue, Tm.isValueList, quoteRule_isValue, quoteProg_isValue rs]

theorem unquoteProg_quoteProg : ∀ p : Prog, unquoteProg (quoteProg p) = some p
  | [] => by simp [quoteProg, atom, unquoteProg]
  | r :: rs => by simp [quoteProg, unquoteProg, unquoteRule_quoteRule, unquoteProg_quoteProg rs]

def quoteOut : Option (Prog × Tm) → Tm
  | none => atom "None"
  | some (p, t) => .app (.con "Some") [.app (.con "Pair") [quoteProg p, quoteTm t]]

def unquoteOut : Tm → Option (Option (Prog × Tm))
  | .app (.con tag) [] =>
    if tag == "None" then some none else none
  | .app (.con tag) [.app (.con ptag) [qp, qt]] =>
    if tag == "Some" && ptag == "Pair" then
      match unquoteProg qp, unquoteTm qt with
      | some p, some t => some (some (p, t))
      | _, _ => none
    else none
  | _ => none

theorem unquoteOut_quoteOut (o : Option (Prog × Tm)) : unquoteOut (quoteOut o) = some o := by
  cases o with
  | none => simp [quoteOut, atom, unquoteOut]
  | some pt =>
    rcases pt with ⟨p, t⟩
    simp [quoteOut, unquoteOut, unquoteProg_quoteProg, unquoteTm_quoteTm]

/-! ## 2. Degree-indexed metacode (`quoteDeg` / `unquoteDeg`, asymptotic factor `c = 1`) -/

def isAtPrefix (s : String) : Bool :=
  match s.toList with
  | '@' :: _ => true
  | _ => false

def validDegTag (c : String) (rest : List Tm) : Bool :=
  if c == "@Var" then
    match rest with
    | [nm] => (unquoteName nm).isSome
    | _ => false
  else if c == "@Fn" then
    match rest with
    | nm :: _ => (unquoteName nm).isSome
    | [] => false
  else if c == "@If" then true
  else if c == "@Esc" then
    match rest with
    | nm :: _ => (unquoteName nm).any isAtPrefix
    | [] => false
  else false

mutual
  def quoteDeg : Tm → Tm
    | .var x => .app (.con "@Var") [natToTm 0, quoteName x]
    | .app (.fn f) as => .app (.con "@Fn") (natToTm 0 :: quoteName f :: quoteDegList as)
    | .app .ifEq as => .app (.con "@If") (natToTm 0 :: quoteDegList as)
    | .app (.con c) [] =>
      if isAtPrefix c then .app (.con "@Esc") [natToTm 0, quoteName c]
      else .app (.con c) []
    | .app (.con c) (d :: rest) =>
      let qd := quoteDeg d
      let qrest := quoteDegList rest
      match tmToNat d with
      | some k =>
        if validDegTag c rest then
          if c == "@Var" then .app (.con "@Var") (natToTm (k + 1) :: rest)
          else if c == "@Fn" then
            match rest, qrest with
            | nm :: _, _ :: qargs => .app (.con "@Fn") (natToTm (k + 1) :: nm :: qargs)
            | _, _ => .app (.con "@Esc") (natToTm 0 :: quoteName c :: qd :: qrest)
          else if c == "@If" then
            .app (.con "@If") (natToTm (k + 1) :: qrest)
          else
            match rest, qrest with
            | nm :: _, _ :: qargs => .app (.con "@Esc") (natToTm (k + 1) :: nm :: qargs)
            | _, _ => .app (.con "@Esc") (natToTm 0 :: quoteName c :: qd :: qrest)
        else if isAtPrefix c then
          .app (.con "@Esc") (natToTm 0 :: quoteName c :: qd :: qrest)
        else
          .app (.con c) (qd :: qrest)
      | none =>
        if isAtPrefix c then
          .app (.con "@Esc") (natToTm 0 :: quoteName c :: qd :: qrest)
        else
          .app (.con c) (qd :: qrest)

  def quoteDegList : List Tm → List Tm
    | [] => []
    | a :: as => quoteDeg a :: quoteDegList as
end

mutual
  def unquoteDeg : Tm → Option Tm
    | .app (.con c) [] =>
      if isAtPrefix c then none else some (.app (.con c) [])
    | .app (.con c) (d :: qrest) =>
      let uqd := unquoteDeg d
      let uqrest := unquoteDegList qrest
      match tmToNat d with
      | some k =>
        if validDegTag c qrest then
          match k with
          | 0 =>
            if c == "@Var" then
              match qrest with
              | [nm] => (unquoteName nm).map .var
              | _ => none
            else if c == "@Fn" then
              match qrest with
              | [] => none
              | nm :: qargs =>
                match unquoteName nm, unquoteDegList qargs with
                | some f, some args => some (.app (.fn f) args)
                | _, _ => none
            else if c == "@If" then
              uqrest.map (.app .ifEq)
            else
              match qrest with
              | [] => none
              | nm :: qargs =>
                match unquoteName nm, unquoteDegList qargs with
                | some origC, some args => some (.app (.con origC) args)
                | _, _ => none
          | k' + 1 =>
            if c == "@Var" then
              some (.app (.con "@Var") (natToTm k' :: qrest))
            else if c == "@Fn" then
              match qrest with
              | [] => none
              | nm :: qargs =>
                (unquoteDegList qargs).map fun args => .app (.con "@Fn") (natToTm k' :: nm :: args)
            else if c == "@If" then
              uqrest.map fun args => .app (.con "@If") (natToTm k' :: args)
            else
              match qrest with
              | [] => none
              | nm :: qargs =>
                (unquoteDegList qargs).map fun args => .app (.con "@Esc") (natToTm k' :: nm :: args)
        else if isAtPrefix c then none
        else
          match uqd, uqrest with
          | some a, some as => some (.app (.con c) (a :: as))
          | _, _ => none
      | none =>
        if isAtPrefix c then none
        else
          match uqd, uqrest with
          | some a, some as => some (.app (.con c) (a :: as))
          | _, _ => none
    | _ => none

  def unquoteDegList : List Tm → Option (List Tm)
    | [] => some []
    | qa :: qas =>
      match unquoteDeg qa, unquoteDegList qas with
      | some a, some as => some (a :: as)
      | _, _ => none
end

private theorem nm_isValue_of_unquoteName {nm : Tm} {s : String} (h : unquoteName nm = some s) :
    nm.isValue = true := by
  unfold unquoteName at h
  cases hs : unquoteSym nm with
  | some s' =>
    cases nm with
    | var _ => cases hs
    | app hd args =>
      cases hd with
      | fn _ => cases hs
      | ifEq => cases hs
      | con c =>
        simp only [unquoteSym] at hs
        cases hc : (c == "Sym")
        · simp [hc] at hs
        · simp [hc] at hs
          cases args with
          | nil => simp at hs
          | cons x rest =>
            cases rest with
            | cons _ _ => simp at hs
            | nil =>
              cases x with
              | var _ => simp at hs
              | app hd2 args2 =>
                cases hd2 with
                | fn _ => simp at hs
                | ifEq => simp at hs
                | con c2 =>
                  cases args2 with
                  | nil => rfl
                  | cons _ _ => simp at hs
  | none =>
    simp [hs] at h
    obtain ⟨g, hg, _⟩ := h
    have hgen : genTagToTm g = nm := by
      cases nm with
      | var _ => cases hg
      | app hd args =>
        cases hd with
        | fn _ => cases hg
        | ifEq => cases hg
        | con c =>
          cases args with
          | nil => cases hg
          | cons a rest =>
            cases rest with
            | nil =>
              simp only [tmToGenTag] at hg
              cases hc1 : (c == "GenV")
              · simp only [hc1] at hg
                cases hc2 : (c == "FnF")
                · simp only [hc2] at hg
                  cases hc3 : (c == "FnG")
                  · simp [hc3] at hg
                  · simp [hc3] at hg
                    obtain ⟨n, hn, rfl⟩ := hg
                    rw [eq_of_beq hc3]
                    simp [genTagToTm, natToTm_tmToNat a n hn]
                · simp [hc2] at hg
                  obtain ⟨n, hn, rfl⟩ := hg
                  rw [eq_of_beq hc2]
                  simp [genTagToTm, natToTm_tmToNat a n hn]
              · simp [hc1] at hg
                obtain ⟨n, hn, rfl⟩ := hg
                rw [eq_of_beq hc1]
                simp [genTagToTm, natToTm_tmToNat a n hn]
            | cons b rest2 =>
              cases rest2 with
              | cons _ _ => cases hg
              | nil =>
                simp only [tmToGenTag] at hg
                cases hc1 : (c == "DrvV")
                · simp only [hc1] at hg
                  cases hc2 : (c == "SplV")
                  · simp [hc2] at hg
                  · simp [hc2] at hg
                    cases ha : tmToNat a <;> cases hb : tmToNat b <;> simp [ha, hb] at hg
                    subst hg
                    rw [eq_of_beq hc2]
                    simp [genTagToTm, natToTm_tmToNat a _ ha, natToTm_tmToNat b _ hb]
                · simp [hc1] at hg
                  cases ha : tmToNat a <;> cases hb : tmToNat b <;> simp [ha, hb] at hg
                  subst hg
                  rw [eq_of_beq hc1]
                  simp [genTagToTm, natToTm_tmToNat a _ ha, natToTm_tmToNat b _ hb]
    rw [← hgen]
    exact genTagToTm_isValue g

theorem quoteDeg_isValue : ∀ t : Tm, (quoteDeg t).isValue = true := by
  intro t
  exact Tm.rec
    (motive_1 := fun u => (quoteDeg u).isValue = true)
    (motive_2 := fun us => Tm.isValueList (quoteDegList us) = true)
    (fun x => by simp [quoteDeg, Tm.isValue, Tm.isValueList, natToTm_isValue, quoteName_isValue])
    (fun hd as ihas => by
      cases hd with
      | fn f => simp [quoteDeg, Tm.isValue, Tm.isValueList, natToTm_isValue, quoteName_isValue, ihas]
      | ifEq => simp [quoteDeg, Tm.isValue, Tm.isValueList, natToTm_isValue, ihas]
      | con c =>
        cases as with
        | nil =>
          simp only [quoteDeg]
          cases isAtPrefix c <;> simp [Tm.isValue, Tm.isValueList, natToTm_isValue, quoteName_isValue]
        | cons d rest =>
          simp only [quoteDegList, Tm.isValueList, Bool.and_eq_true] at ihas
          rcases ihas with ⟨ihd, ihrest⟩
          simp only [quoteDeg]
          cases hk : tmToNat d with
          | none =>
            cases isAtPrefix c <;> simp [Tm.isValue, Tm.isValueList, natToTm_isValue, quoteName_isValue, ihd, ihrest]
          | some k =>
            cases hv : validDegTag c rest with
            | false =>
              cases isAtPrefix c <;> simp [Tm.isValue, Tm.isValueList, natToTm_isValue, quoteName_isValue, ihd, ihrest]
            | true =>
              cases hc1 : (c == "@Var")
              · cases hc2 : (c == "@Fn")
                · cases hc3 : (c == "@If")
                  · -- @Esc
                    simp only [validDegTag, hc1, hc2, hc3] at hv
                    cases hc4 : (c == "@Esc")
                    · simp [hc4] at hv
                    · simp only [hc4, ite_true] at hv
                      cases rest with
                      | nil => simp at hv
                      | cons nm args =>
                        simp only [quoteDegList, Tm.isValueList, Bool.and_eq_true] at ihrest
                        cases hnm : unquoteName nm with
                        | none => simp [hnm] at hv
                        | some s =>
                          simp [quoteDegList, Tm.isValue, Tm.isValueList,
                                natToTm_isValue, nm_isValue_of_unquoteName hnm, ihrest.2]
                  · simp [Tm.isValue, Tm.isValueList, natToTm_isValue, ihrest]
                · simp only [validDegTag, hc1, hc2, ite_true] at hv
                  cases rest with
                  | nil => simp at hv
                  | cons nm args =>
                    simp only [quoteDegList, Tm.isValueList, Bool.and_eq_true] at ihrest
                    simp [Option.isSome_iff_exists] at hv
                    rcases hv with ⟨s, hs⟩
                    simp [quoteDegList, Tm.isValue, Tm.isValueList,
                          natToTm_isValue, nm_isValue_of_unquoteName hs, ihrest.2]
              · simp only [validDegTag, hc1, ite_true] at hv
                cases rest with
                | nil => simp at hv
                | cons nm r2 =>
                  cases r2 with
                  | cons _ _ => simp at hv
                  | nil =>
                    simp [Option.isSome_iff_exists] at hv
                    rcases hv with ⟨s, hs⟩
                    simp [Tm.isValue, Tm.isValueList, natToTm_isValue, nm_isValue_of_unquoteName hs])
    rfl
    (fun a as iha ihas => by simp [quoteDegList, Tm.isValueList, iha, ihas])
    t

theorem unquoteDeg_quoteDeg : ∀ t : Tm, unquoteDeg (quoteDeg t) = some t := by
  intro t
  exact Tm.rec
    (motive_1 := fun u => unquoteDeg (quoteDeg u) = some u)
    (motive_2 := fun us => unquoteDegList (quoteDegList us) = some us)
    (fun x => by simp [quoteDeg, unquoteDeg, tmToNat_natToTm, validDegTag, unquoteName_quoteName])
    (fun hd as ihas => by
      cases hd with
      | fn f =>
        simp [quoteDeg, unquoteDeg, tmToNat_natToTm, validDegTag, unquoteName_quoteName, ihas]
      | ifEq =>
        simp [quoteDeg, unquoteDeg, tmToNat_natToTm, validDegTag, ihas]
      | con c =>
        cases as with
        | nil =>
          simp only [quoteDeg]
          cases hsw : isAtPrefix c
          · simp [unquoteDeg, hsw]
          · simp [unquoteDeg, tmToNat_natToTm, validDegTag, unquoteName_quoteName, hsw, unquoteDegList]
        | cons d rest =>
          simp only [quoteDegList, unquoteDegList] at ihas
          cases ihd : unquoteDeg (quoteDeg d) with
          | none => simp [ihd] at ihas
          | some d' =>
            cases ihrest : unquoteDegList (quoteDegList rest) with
            | none => simp [ihd, ihrest] at ihas
            | some rest' =>
              simp [ihd, ihrest] at ihas
              rcases ihas with ⟨hd', hrest'⟩
              subst d' rest'
              have hv_of_swF : isAtPrefix c = false → ∀ rs, validDegTag c rs = false := by
                intro hswF rs
                unfold validDegTag
                cases h1 : (c == "@Var")
                · cases h2 : (c == "@Fn")
                  · cases h3 : (c == "@If")
                    · cases h4 : (c == "@Esc")
                      · rfl
                      · rw [eq_of_beq h4] at hswF; cases hswF
                    · rw [eq_of_beq h3] at hswF; cases hswF
                  · rw [eq_of_beq h2] at hswF; cases hswF
                · rw [eq_of_beq h1] at hswF; cases hswF
              simp only [quoteDeg]
              cases hk : tmToNat d with
              | none =>
                cases hsw : isAtPrefix c
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  unfold unquoteDeg
                  cases tmToNat (quoteDeg d) with
                  | none => simp [hsw, ihd, ihrest]
                  | some k0 => simp [hv_of_swF hsw, hsw, ihd, ihrest]
                · simp only [↓reduceIte]
                  unfold unquoteDeg
                  simp [tmToNat_natToTm, validDegTag, unquoteName_quoteName, hsw, unquoteDegList, ihd, ihrest]
              | some k =>
                have hd_eq : natToTm k = d := natToTm_tmToNat d k hk
                cases hv : validDegTag c rest with
                | false =>
                  cases hsw : isAtPrefix c
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    unfold unquoteDeg
                    cases tmToNat (quoteDeg d) with
                    | none => simp [hsw, ihd, ihrest]
                    | some k0 => simp [hv_of_swF hsw, hsw, ihd, ihrest]
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    unfold unquoteDeg
                    simp [tmToNat_natToTm, validDegTag, unquoteName_quoteName, hsw, unquoteDegList, ihd, ihrest]
                | true =>
                  cases hc1 : (c == "@Var")
                  · cases hc2 : (c == "@Fn")
                    · cases hc3 : (c == "@If")
                      · -- @Esc
                        have hv' := hv
                        simp only [validDegTag, hc1, hc2, hc3, Bool.false_eq_true, ↓reduceIte] at hv'
                        cases hc4 : (c == "@Esc")
                        · simp [hc4] at hv'
                        · have hc4' : c = "@Esc" := eq_of_beq hc4
                          subst hc4'
                          simp [validDegTag] at hv
                          cases rest with
                          | nil => simp at hv'
                          | cons nm args =>
                            simp only [quoteDegList, unquoteDegList] at ihrest
                            cases hnm_uq : unquoteDeg (quoteDeg nm) with
                            | none => simp [hnm_uq] at ihrest
                            | some nm' =>
                              cases ihargs : unquoteDegList (quoteDegList args) with
                              | none => simp [hnm_uq, ihargs] at ihrest
                              | some args' =>
                                simp [hnm_uq, ihargs] at ihrest
                                rcases ihrest with ⟨_, hargs'⟩
                                subst args'
                                simp only [Bool.false_eq_true, ↓reduceIte, quoteDegList]
                                unfold unquoteDeg
                                simp [tmToNat_natToTm, validDegTag, hv, ihargs, hd_eq]
                      · have hc3' : c = "@If" := eq_of_beq hc3
                        subst hc3'
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        unfold unquoteDeg
                        simp [tmToNat_natToTm, validDegTag, ihrest, hd_eq]
                    · have hc2' : c = "@Fn" := eq_of_beq hc2
                      subst hc2'
                      cases rest with
                      | nil => simp [validDegTag] at hv
                      | cons nm args =>
                        simp [validDegTag, Option.isSome_iff_exists] at hv
                        rcases hv with ⟨s_fn, hs_fn⟩
                        simp only [quoteDegList, unquoteDegList] at ihrest
                        cases hnm_uq : unquoteDeg (quoteDeg nm) with
                        | none => simp [hnm_uq] at ihrest
                        | some nm' =>
                          cases ihargs : unquoteDegList (quoteDegList args) with
                          | none => simp [hnm_uq, ihargs] at ihrest
                          | some args' =>
                            simp [hnm_uq, ihargs] at ihrest
                            rcases ihrest with ⟨_, hargs'⟩
                            subst args'
                            simp only [Bool.false_eq_true, ↓reduceIte, quoteDegList]
                            unfold unquoteDeg
                            simp [tmToNat_natToTm, validDegTag, hs_fn, ihargs, hd_eq]
                  · have hc1' : c = "@Var" := eq_of_beq hc1
                    subst hc1'
                    simp only [↓reduceIte]
                    unfold unquoteDeg
                    simp [tmToNat_natToTm, hv, hd_eq])
    rfl
    (fun a as iha ihas => by simp [quoteDegList, unquoteDegList, iha, ihas])
    t

/-! ## Level-growth measurements on `matchAAB` and `naive` (Q7) -/

def iterQuote (f : Tm → Tm) : Nat → Tm → Tm
  | 0, t => t
  | n + 1, t => iterQuote f n (f t)

-- Sizes `[level 0, level 1, level 2, level 3]` on `matchAAB`:
-- uniform `quoteTm` grows by `c = 6` per level after level 1 (`[9, 51, 305, 1829]`);
-- degree-indexed `quoteDeg` stabilises (`c → 1`).
#eval (List.range 4).map (fun k => (iterQuote quoteTm k matchAAB).size)
#eval (List.range 4).map (fun k => (iterQuote quoteDeg k matchAAB).size)

end Turchin
