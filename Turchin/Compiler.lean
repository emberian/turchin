import Turchin.SelfApp

/-!
# The expected compiler for `interp`, and why it keeps no whistle (Q10)

`QUESTIONS.md` Q10 asks: what should `sc(sc, int)` contain — does the ideal compiler
for `Positive.lean`'s three-clause interpreter keep `embed` and `msg`, or are those
decided once from `int`?

Tracing `supercompile` on `int(src, x)` shows that on ground `src`, the whistle fires
at most once per dynamic `Add(a, b)`, always with the same generalisation:

  `add(v, C[v])`  embedded in  `add(m, C[S(m)])`  `↦`  `add(_a, C[_b])`

followed immediately by a renaming fold on `S(m)`. That outcome is a fixed property of
`add`'s two clauses (`Z` and `S`), independent of `src`. Consequently:

1. **Total structural Lean compiler (`compileInterp : Tm → Prog × Tm`)**: walks `src`
   once, peels static `S`/`Z` prefixes on left operands (`Add(Lit(2), X) ↦ S(S(x))` with
   0 rules), emits one 2-clause `add` specialization per dynamic left operand passing
   only `tb.fv` (eliminating `sc`'s dead parameter on `Add(X, Lit(1))`), and calls
   neither `embed` nor `msg`. `compileInterp_sourceFree` proves syntactic elimination of
   `int`, `Lit`, `X`, and `Add` on every `IsExpr` AST (semantic equivalence with `interp`
   is tested below and proved separately).
2. **Object-language compiler (`compilerCore : Prog`)**: the same compiler written as
   **51 rules** of `Positive.lean`'s core language (proved `WellFormed` via
   `compilerCore_wellFormed` and `#guard`-checked `Hygienic`). Under `eval` it produces the
   quotation of a program that equals `compileInterp src` up to the generated names; this
   is a `#guard` on the ten `interpSamples` below, not a theorem. `CompilerSound.lean`
   proves it for literals (`compilerCore_literal`) and for one dynamic sum
   (`compilerCore_names`, which also shows the names differ); the semantic theorems there
   are about the Lean function `compileInterp`. On `x + (x + 1)` it takes
   **173 unfoldings** against `scCore`'s **14,528 unfoldings** (~84× fewer steps) and
   emits no dead parameter (`#guard` below).
3. **Looping source language (`interpLoop`, `compileLoopProg`)**: even when the source
   language has loops (`Down` global, `Spin` transient), `Down` folds by instantiation
   with zero whistles and `Spin` (`ev(Spin, x) = ev(Spin, S(x))`) is missed by `sc`'s
   global-only whistle altogether (`none`), whereas the syntax-directed compiler emits
   `spin(x) = spin(S(x))` in one step without `embed` or `msg`.
-/

namespace Turchin

/-! ## 1. Total structural compiler for `interp` -/

/-- Well-formed numeral terms `S^k(Z)`. -/
inductive IsNum : Tm → Prop where
  | zero : IsNum (.app (.con "Z") [])
  | succ {n : Tm} : IsNum n → IsNum (.app (.con "S") [n])

/-- Well-formed source ASTs for `interp`: `Lit(n)`, `X`, and `Add(a, b)`. -/
inductive IsExpr : Tm → Prop where
  | lit {n : Tm} : IsNum n → IsExpr (.app (.con "Lit") [n])
  | varX : IsExpr (.app (.con "X") [])
  | add {a b : Tm} : IsExpr a → IsExpr b → IsExpr (.app (.con "Add") [a, b])

def okTargetHead : Head → Bool
  | .fn "int" | .con "Lit" | .con "X" | .con "Add" => false
  | _ => true

-- No residual occurrence of `int` or source AST constructors `Lit`, `X`, `Add`.
mutual
  def noInterpSyntax : Tm → Bool
    | .var _ => true
    | .app h as => okTargetHead h && noInterpSyntaxList as
  def noInterpSyntaxList : List Tm → Bool
    | [] => true
    | a :: as => noInterpSyntax a && noInterpSyntaxList as
end

def peelS : Tm → Nat × Tm
  | .app (.con "S") [t] =>
    let (k, base) := peelS t
    (k + 1, base)
  | t => (0, t)

def wrapS : Nat → Tm → Tm
  | 0, t => t
  | k + 1, t => .app (.con "S") [wrapS k t]

def gFnName (idx : Nat) : String := "_c" ++ toString idx
def mVarName (idx : Nat) : String := "_m" ++ toString idx

theorem okTargetHead_gFnName (idx : Nat) : okTargetHead (.fn (gFnName idx)) = true := by
  unfold okTargetHead gFnName
  split
  · rename_i h
    injection h with hs
    have hc := congrArg String.toList hs
    simp [String.toList_append] at hc
  · rename_i h; cases h
  · rename_i h; cases h
  · rename_i h; cases h
  · rfl

def emitAddCopy (idx : Nat) (scrut tb : Tm) : Tm × Rule × Rule :=
  let g := gFnName idx
  let m := mVarName idx
  let ys := tb.fv
  let zRule : Rule := { name := g, pat := some ("Z", []), params := ys, body := tb }
  let sRule : Rule :=
    { name := g, pat := some ("S", [m]), params := ys,
      body := .app (.con "S") [call g (.var m :: ys.map .var)] }
  (call g (scrut :: ys.map .var), zRule, sRule)

/-- Structural recursion on `src` threading `(freshIdx, reversedDefs)`. -/
def compileAux : Tm → Nat → Prog → Tm × Nat × Prog
  | .app (.con "Lit") [n], i, defs => (n, i, defs)
  | .app (.con "X") [], i, defs => (.var "x", i, defs)
  | .app (.con "Add") [a, b], i, defs =>
    let (ta, i1, defs1) := compileAux a i defs
    let (tb, i2, defs2) := compileAux b i1 defs1
    let (k, rest) := peelS ta
    if rest == atom "Z" then
      (wrapS k tb, i2, defs2)
    else
      let (callTm, zRule, sRule) := emitAddCopy i2 rest tb
      (wrapS k callTm, i2 + 1, sRule :: zRule :: defs2)
  | t, i, defs => (t, i, defs)

def compileInterp (src : Tm) : Prog × Tm :=
  let (t, _, defs) := compileAux src 0 []
  (defs.reverse, t)

/-! ### Proofs that `compileInterp` eliminates all interpreter syntax -/

theorem IsNum.noInterp {n : Tm} (h : IsNum n) : noInterpSyntax n = true := by
  induction h with
  | zero => rfl
  | succ _ ih => simpa [noInterpSyntax, noInterpSyntaxList, okTargetHead] using ih

theorem peelS_noInterp : ∀ (t : Tm), noInterpSyntax t = true → noInterpSyntax (peelS t).2 = true
  | .var _, _ => rfl
  | .app (.fn _) _, h => h
  | .app .ifEq _, h => h
  | .app (.con c) as, h => by
    by_cases hc : c = "S"
    · subst hc
      cases as with
      | nil => exact h
      | cons u us =>
        cases us with
        | nil =>
          simp only [peelS]
          apply peelS_noInterp u
          simpa [noInterpSyntax, noInterpSyntaxList, okTargetHead] using h
        | cons _ _ => exact h
    · simp [peelS, hc]; exact h

theorem wrapS_noInterp (k : Nat) {t : Tm} (h : noInterpSyntax t = true) :
    noInterpSyntax (wrapS k t) = true := by
  induction k with
  | zero => exact h
  | succ k ih => simpa [wrapS, noInterpSyntax, noInterpSyntaxList, okTargetHead] using ih

theorem vars_noInterpList : ∀ (ys : List String), noInterpSyntaxList (ys.map Tm.var) = true
  | [] => rfl
  | _ :: ys => by simpa [noInterpSyntaxList, noInterpSyntax] using vars_noInterpList ys

theorem gFnName_ne_int (idx : Nat) : gFnName idx ≠ "int" := by
  intro h
  have hc := congrArg String.toList h
  simp [gFnName, String.toList_append] at hc

theorem compileAux_sourceFree {e : Tm} (he : IsExpr e) :
    ∀ (i : Nat) (defs : Prog),
      (∀ r ∈ defs, r.name ≠ "int" ∧ noInterpSyntax r.body = true) →
      let (t, _, defs') := compileAux e i defs
      noInterpSyntax t = true ∧ (∀ r ∈ defs', r.name ≠ "int" ∧ noInterpSyntax r.body = true) := by
  induction he with
  | lit hn =>
    intro i defs hdefs
    exact ⟨hn.noInterp, hdefs⟩
  | varX =>
    intro i defs hdefs
    exact ⟨rfl, hdefs⟩
  | add _ _ iha ihb =>
    intro i defs hdefs
    simp only [compileAux]
    rcases he1 : compileAux _ i defs with ⟨ta, i1, defs1⟩
    have ha := iha i defs hdefs
    rw [he1] at ha
    rcases he2 : compileAux _ i1 defs1 with ⟨tb, i2, defs2⟩
    have hb := ihb i1 defs1 ha.2
    rw [he2] at hb
    rcases hp : peelS ta with ⟨k, rest⟩
    have hrest : noInterpSyntax rest = true := by
      have := peelS_noInterp ta ha.1
      rwa [hp] at this
    by_cases hz : rest == atom "Z"
    · simp [hz]
      exact ⟨wrapS_noInterp k hb.1, hb.2⟩
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, emitAddCopy]
      have hcall : noInterpSyntax (call (gFnName i2) (rest :: tb.fv.map Tm.var)) = true := by
        simp [call, noInterpSyntax, noInterpSyntaxList, okTargetHead_gFnName, hrest, vars_noInterpList]
      refine ⟨wrapS_noInterp k hcall, ?_⟩
      intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | hr2
      · refine ⟨gFnName_ne_int i2, ?_⟩
        have hS : okTargetHead (.con "S") = true := rfl
        simp [noInterpSyntax, noInterpSyntaxList, hS, call, okTargetHead_gFnName, vars_noInterpList]
      · exact ⟨gFnName_ne_int i2, hb.1⟩
      · exact hb.2 r hr2

theorem compileInterp_sourceFree {e : Tm} (he : IsExpr e) :
    noInterpSyntax (compileInterp e).2 = true ∧
    ∀ r ∈ (compileInterp e).1, r.name ≠ "int" ∧ noInterpSyntax r.body = true := by
  unfold compileInterp
  have h := compileAux_sourceFree he 0 [] (by intro _ hm; cases hm)
  rcases hc : compileAux e 0 [] with ⟨t, i', defs'⟩
  rw [hc] at h
  refine ⟨h.1, ?_⟩
  intro r hr
  exact h.2 r (List.mem_reverse.mp hr)

/-! ## 2. `compilerCore`: the ideal compiler as a core-language `Prog` -/

section CoreCompiler

private def vr (x : String) : Tm := .var x
private def co (tag : String) (as : List Tm := []) : Tm := .app (.con tag) as
private def fn (name : String) (as : List Tm) : Tm := .app (.fn name) as
private def fR (name : String) (ps : List String) (b : Tm) : Rule :=
  { name, pat := none, params := ps, body := b }
private def gR (name tag : String) (ys ps : List String) (b : Tm) : Rule :=
  { name, pat := some (tag, ys), params := ps, body := b }

private def qSymStr (s : String) : Tm := co "Sym" [atom s]
private def qCon0 (s : String) : Tm := co "QApp" [co "HCon" [qSymStr s], co "Nil"]
private def qCon1 (s : String) (a : Tm) : Tm :=
  co "QApp" [co "HCon" [qSymStr s], co "Cons" [a, co "Nil"]]

/-- 51-rule syntax-directed compiler in `Positive.lean`'s object language:
    compiles a source `Expr` (`Lit(n) | X | Add(a, b)`) into `Some(Pair(quoteProg p', quoteTm t'))`
    with zero `embed`, zero `msg`, and zero history list. -/
def compilerCore : Prog :=
  [ gR "cInc" "BZ" [] [] (co "B1" [co "BZ"])
  , gR "cInc" "B1" ["q"] [] (co "B2" [vr "q"])
  , gR "cInc" "B2" ["q"] [] (co "B1" [fn "cInc" [vr "q"]])
  , fR "cRev" ["xs"] (fn "cRevAcc" [vr "xs", co "Nil"])
  , gR "cRevAcc" "Nil" [] ["acc"] (vr "acc")
  , gR "cRevAcc" "Cons" ["h", "t"] ["acc"] (fn "cRevAcc" [vr "t", co "Cons" [vr "h", vr "acc"]])
  , gR "cEqSym" "Sym" ["a"] ["b"] (fn "cEqSym2" [vr "b", vr "a"])
  , gR "cEqSym2" "Sym" ["b"] ["a"] (.app .ifEq [vr "a", vr "b", co "True", co "False"])
  , gR "cMem" "Nil" [] ["x"] (co "False")
  , gR "cMem" "Cons" ["y", "ys"] ["x"] (fn "cMem1" [fn "cEqSym" [vr "y", vr "x"], vr "ys", vr "x"])
  , gR "cMem1" "True" [] ["ys", "x"] (co "True")
  , gR "cMem1" "False" [] ["ys", "x"] (fn "cMem" [vr "ys", vr "x"])
  , fR "cFv" ["t"] (fn "cRev" [fn "cFvRev" [vr "t", co "Nil"]])
  , gR "cFvRev" "QVar" ["x"] ["acc"] (fn "cFvAdd" [fn "cMem" [vr "acc", vr "x"], vr "x", vr "acc"])
  , gR "cFvAdd" "True" [] ["x", "acc"] (vr "acc")
  , gR "cFvAdd" "False" [] ["x", "acc"] (co "Cons" [vr "x", vr "acc"])
  , gR "cFvRev" "QApp" ["h", "as"] ["acc"] (fn "cFvList" [vr "as", vr "acc"])
  , gR "cFvList" "Nil" [] ["acc"] (vr "acc")
  , gR "cFvList" "Cons" ["a", "as"] ["acc"] (fn "cFvList" [vr "as", fn "cFvRev" [vr "a", vr "acc"]])
  , gR "cMapVar" "Nil" [] [] (co "Nil")
  , gR "cMapVar" "Cons" ["y", "ys"] [] (co "Cons" [co "QVar" [vr "y"], fn "cMapVar" [vr "ys"]])
  , gR "cQuoteNum" "Z" [] [] (qCon0 "Z")
  , gR "cQuoteNum" "S" ["n"] [] (qCon1 "S" (fn "cQuoteNum" [vr "n"]))
  , gR "cPeelS" "QVar" ["x"] [] (co "Pair" [co "Z", co "QVar" [vr "x"]])
  , gR "cPeelS" "QApp" ["h", "as"] [] (fn "cPeelHead" [vr "h", vr "as"])
  , gR "cPeelHead" "HFn" ["f"] ["as"] (co "Pair" [co "Z", co "QApp" [co "HFn" [vr "f"], vr "as"]])
  , gR "cPeelHead" "HIf" [] ["as"] (co "Pair" [co "Z", co "QApp" [co "HIf", vr "as"]])
  , gR "cPeelHead" "HCon" ["nm"] ["as"] (fn "cPeelCon" [vr "nm", vr "as"])
  , gR "cPeelCon" "Sym" ["tag"] ["as"]
      (.app .ifEq [vr "tag", atom "S", fn "cPeelSArgs" [vr "as"],
        co "Pair" [co "Z", co "QApp" [co "HCon" [co "Sym" [vr "tag"]], vr "as"]]])
  , gR "cPeelSArgs" "Cons" ["u", "rest"] [] (fn "cPeelSDone" [fn "cPeelS" [vr "u"]])
  , gR "cPeelSDone" "Pair" ["k", "base"] [] (co "Pair" [co "S" [vr "k"], vr "base"])
  , gR "cWrapS" "Z" [] ["t"] (vr "t")
  , gR "cWrapS" "S" ["k"] ["t"] (qCon1 "S" (fn "cWrapS" [vr "k", vr "t"]))
  , gR "cIsZeroQtm" "QVar" ["x"] [] (co "False")
  , gR "cIsZeroQtm" "QApp" ["h", "as"] [] (fn "cIsZeroHead" [vr "h", vr "as"])
  , gR "cIsZeroHead" "HFn" ["f"] ["as"] (co "False")
  , gR "cIsZeroHead" "HIf" [] ["as"] (co "False")
  , gR "cIsZeroHead" "HCon" ["nm"] ["as"] (fn "cIsZeroSym" [vr "nm"])
  , gR "cIsZeroSym" "Sym" ["tag"] [] (.app .ifEq [vr "tag", atom "Z", co "True", co "False"])
  , gR "cComp" "Lit" ["n"] ["i", "defs"]
      (co "Triple" [fn "cQuoteNum" [vr "n"], vr "i", vr "defs"])
  , gR "cComp" "X" [] ["i", "defs"]
      (co "Triple" [co "QVar" [qSymStr "x"], vr "i", vr "defs"])
  , gR "cComp" "Add" ["a", "b"] ["i", "defs"]
      (fn "cCompAdd1" [fn "cComp" [vr "a", vr "i", vr "defs"], vr "b"])
  , gR "cCompAdd1" "Triple" ["ta", "i1", "defs1"] ["b"]
      (fn "cCompAdd2" [fn "cComp" [vr "b", vr "i1", vr "defs1"], vr "ta"])
  , gR "cCompAdd2" "Triple" ["tb", "i2", "defs2"] ["ta"]
      (fn "cCompPeel" [fn "cPeelS" [vr "ta"], vr "tb", vr "i2", vr "defs2"])
  , gR "cCompPeel" "Pair" ["k", "rest"] ["tb", "i2", "defs2"]
      (fn "cCompBranch" [fn "cIsZeroQtm" [vr "rest"], vr "k", vr "rest", vr "tb", vr "i2", vr "defs2"])
  , gR "cCompBranch" "True" [] ["k", "rest", "tb", "i2", "defs2"]
      (co "Triple" [fn "cWrapS" [vr "k", vr "tb"], vr "i2", vr "defs2"])
  , gR "cCompBranch" "False" [] ["k", "rest", "tb", "i2", "defs2"]
      (fn "cEmit" [fn "cFv" [vr "tb"], vr "k", vr "rest", vr "tb", vr "i2", vr "defs2"])
  , fR "cEmit" ["ys", "k", "rest", "tb", "i", "defs"]
      (fn "cEmit1" [fn "cMapVar" [vr "ys"], vr "ys", vr "k", vr "rest", vr "tb", vr "i", vr "defs"])
  , fR "cEmit1" ["vys", "ys", "k", "rest", "tb", "i", "defs"]
      (let gName := co "FnG" [vr "i"]
       let mVar := co "GenV" [vr "i"]
       let zRule := co "QRule" [gName, co "Some" [co "Pair" [qSymStr "Z", co "Nil"]], vr "ys", vr "tb"]
       let sCall := co "QApp" [co "HFn" [gName], co "Cons" [co "QVar" [mVar], vr "vys"]]
       let sRule := co "QRule" [gName, co "Some" [co "Pair" [qSymStr "S", co "Cons" [mVar, co "Nil"]]],
                                vr "ys", qCon1 "S" sCall]
       let topCall := co "QApp" [co "HFn" [gName], co "Cons" [vr "rest", vr "vys"]]
       co "Triple" [fn "cWrapS" [vr "k", topCall], fn "cInc" [vr "i"],
                    co "Cons" [sRule, co "Cons" [zRule, vr "defs"]]])
  , fR "compileTop" ["src"] (fn "cFinish" [fn "cComp" [vr "src", co "BZ", co "Nil"]])
  , gR "cFinish" "Triple" ["t", "i", "defs"] []
      (co "Some" [co "Pair" [fn "cRev" [vr "defs"], vr "t"]])
  ]

end CoreCompiler

theorem compilerCore_wellFormed : WellFormed compilerCore := by
  apply checkWellFormed_sound
  decide +kernel

#guard checkHygienic compilerCore (.var "x")

/-! ## 3. Comparison of `compileInterp`, `compilerCore`, and `supercompile` across samples -/

private def unaryNat : Nat → Tm
  | 0 => atom "Z"
  | n + 1 => .app (.con "S") [unaryNat n]

private def litE (n : Nat) : Tm := .app (.con "Lit") [unaryNat n]
private def addE (a b : Tm) : Tm := .app (.con "Add") [a, b]

def interpSamples : List (String × Tm) :=
  [ ("X", atom "X")
  , ("Lit3", litE 3)
  , ("Add(X,X)", addE (atom "X") (atom "X"))
  , ("Add(X,Lit1)", addE (atom "X") (litE 1))
  , ("Add(Lit2,X)", addE (litE 2) (atom "X"))
  , ("Add(Lit2,Lit3)", addE (litE 2) (litE 3))
  , ("x+(x+1)", src)
  , ("(1+x)+x", addE (addE (litE 1) (atom "X")) (atom "X"))
  , ("(x+x)+x", addE (addE (atom "X") (atom "X")) (atom "X"))
  , ("(x+2)+(x+x)", addE (addE (atom "X") (litE 2)) (addE (atom "X") (atom "X")))
  ]

#guard interpSamples.all fun (_, e) =>
  match supercompile 400 interp (call "int" [e, v "x"]),
        (eval 5000 compilerCore (call "compileTop" [e])).bind unquoteOut with
  | some (pSc, tSc), some (some (pCore, tCore)) =>
    let (pH, tH) := compileInterp e
    canonOut (pCore, tCore) == canonOut (pH, tH) &&
    (List.range 7).all fun n =>
      let σ : Subst := [("x", unaryNat n)]
      let v0 := eval 2000 interp ((call "int" [e, v "x"]).subst σ)
      v0.isSome &&
      eval 2000 pSc (tSc.subst σ) == v0 &&
      eval 2000 pH (tH.subst σ) == v0 &&
      eval 2000 pCore (tCore.subst σ) == v0
  | _, _ => false

#guard
  ( compilerCore.length
  , (evalC 5000 compilerCore (call "compileTop" [src])).map Prod.snd
  , (evalC 50000 scCore (scCoreCall 20 interp (call "int" [src, v "x"]))).map Prod.snd
  ) == (51, some 173, some 14528)

/-! ## 4. Looping source language (`interpLoop`) -/

def interpLoop : Prog :=
  [ { name := "ev", pat := some ("Done", []), params := ["x"], body := v "x" }
  , { name := "ev", pat := some ("Inc", ["k"]), params := ["x"],
      body := call "ev" [v "k", .app (.con "S") [v "x"]] }
  , { name := "ev", pat := some ("Seq", ["a", "b"]), params := ["x"],
      body := call "ev" [v "b", call "ev" [v "a", v "x"]] }
  , { name := "ev", pat := some ("Spin", []), params := ["x"],
      body := call "ev" [atom "Spin", .app (.con "S") [v "x"]] }
  , { name := "ev", pat := some ("Down", []), params := ["x"],
      body := call "down" [v "x"] }
  , { name := "down", pat := some ("Z", []), params := [], body := atom "Z" }
  , { name := "down", pat := some ("S", ["m"]), params := [], body := call "down" [v "m"] }
  ]

def compileLoopTm : Tm → Tm
  | .app (.con "Done") [] => v "x"
  | .app (.con "Inc") [k] => (compileLoopTm k).subst [("x", .app (.con "S") [v "x"])]
  | .app (.con "Seq") [a, b] => (compileLoopTm b).subst [("x", compileLoopTm a)]
  | .app (.con "Down") [] => atom "Z"
  | .app (.con "Spin") [] => call "_spin" [v "x"]
  | t => t

def compileLoopProg (e : Tm) : Prog × Tm :=
  let t := compileLoopTm e
  let spinRule : Rule :=
    { name := "_spin", pat := none, params := ["x"], body := call "_spin" [.app (.con "S") [v "x"]] }
  if t.names.contains "_spin" then ([spinRule], t) else ([], t)

#guard (supercompile 40 interpLoop (call "ev" [atom "Spin", v "x"])).isNone
#guard (compileLoopProg (atom "Spin")).1.length == 1
#guard match supercompile 60 interpLoop (call "ev" [atom "Down", v "x"]) with
  | some (pSc, tSc) =>
    let (pH, tH) := compileLoopProg (atom "Down")
    (List.range 6).all fun n =>
      let σ : Subst := [("x", unaryNat n)]
      eval 500 interpLoop ((call "ev" [atom "Down", v "x"]).subst σ) == some (atom "Z") &&
      eval 500 pSc (tSc.subst σ) == some (atom "Z") &&
      eval 500 pH (tH.subst σ) == some (atom "Z")
  | none => false

end Turchin
