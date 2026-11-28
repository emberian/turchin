import Turchin.Metacode

/-
# The positive supercompiler written in its own first-order core (Q6)

`scCore : Prog` rewrites `Turchin.supercompile` from `Turchin/Positive.lean` as rules of the core
language itself:

* no `StateT`, no exceptions, no Lean strings;
* natural numbers are bijective base-2 constructor terms (`BZ`, `B1`, `B2`);
* identifiers are structured constructor terms (`Sym`, `GenV`, `DrvV`, `SplV`, `FnF`, `FnG`);
* state `St(fresh, defs, used)` is single-threaded through `ROk(tm, st)`, while `RFuel` and
  `RRollback(id, g, theta, fresh)` unwind without carrying discarded branch state, matching
  `StateT St (Except Exn)` to the letter;
* every rule is written in g-function A-normal form (every intermediate call is scrutinized as the
  first argument of a g-function, and constructors contain only ground-value variables), so plain
  call-by-name `eval` executes `scCore` with zero thunk duplication.

Exact acceptance check (`#eval` below): on all six examples in `Positive.lean` (`naive`/`matchAAB`,
`appApp`, `revNil`, `interp`, `walker`, `walkerForced`) plus the diverging transient `f(x) = f(S(x))`,
`eval` of `scCore` on `(quoteProg p, quoteTm t)` equals `some (quoteOut (supercompile fuel p t))`
bit-for-bit as a `Tm`. Both `WellFormed scCore` and `Hygienic scCore ...` are proved by executable
decision procedures (`checkWellFormed_sound`, `checkHygienic_sound`).
-/

namespace Turchin

namespace CoreDSL

def c (tag : String) (as : List Tm := []) : Tm := .app (.con tag) as
def f (fn : String) (as : List Tm) : Tm := .app (.fn fn) as
def vr (x : String) : Tm := .var x
def ifeq (a b th el : Tm) : Tm := .app .ifEq [a, b, th, el]

def fRule (name : String) (params : List String) (body : Tm) : Rule :=
  { name, pat := none, params, body }

def gRule (name : String) (con : String) (ys : List String) (params : List String) (body : Tm) : Rule :=
  { name, pat := some (con, ys), params, body }

end CoreDSL

open CoreDSL in
/-- The positive supercompiler as a program of its own object language. -/
def scCore : Prog :=
  let nameTags : List (String × List String) :=
    [ ("Sym", ["a2"]), ("GenV", ["k2"]), ("DrvV", ["k2", "i2"])
    , ("SplV", ["b2", "i2"]), ("FnF", ["id2"]), ("FnG", ["id2"]) ]
  let falseOtherNames (fn keep : String) (extraParams : List String) : List Rule :=
    (nameTags.filter (·.1 != keep)).map fun (tg, ys) =>
      gRule fn tg ys extraParams (c "False")
  -- 1. Booleans and lists
  [ gRule "notB" "True" [] [] (c "False")
  , gRule "notB" "False" [] [] (c "True")
  , gRule "andB" "True" [] ["b"] (vr "b")
  , gRule "andB" "False" [] ["b"] (c "False")
  , gRule "orB" "True" [] ["b"] (c "True")
  , gRule "orB" "False" [] ["b"] (vr "b")
  , gRule "isNil" "Nil" [] [] (c "True")
  , gRule "isNil" "Cons" ["h", "t"] [] (c "False")
  , gRule "consList" "Nil" [] ["hd"] (c "Cons" [vr "hd", c "Nil"])
  , gRule "consList" "Cons" ["a", "b"] ["hd"] (c "Cons" [vr "hd", c "Cons" [vr "a", vr "b"]])
  , gRule "revAcc" "Nil" [] ["acc"] (vr "acc")
  , gRule "revAcc" "Cons" ["x", "xs"] ["acc"] (f "revAcc" [vr "xs", c "Cons" [vr "x", vr "acc"]])
  , fRule "revList" ["xs"] (f "revAcc" [vr "xs", c "Nil"])
  , gRule "appendList" "Nil" [] ["ys"] (vr "ys")
  , gRule "appendList" "Cons" ["x", "xs"] ["ys"] (f "consList" [f "appendList" [vr "xs", vr "ys"], vr "x"])
  , gRule "eqLen" "Nil" [] ["ys"] (f "isNil" [vr "ys"])
  , gRule "eqLen" "Cons" ["x", "xs"] ["ys"] (f "eqLenCons" [vr "ys", vr "xs"])
  , gRule "eqLenCons" "Nil" [] ["xs"] (c "False")
  , gRule "eqLenCons" "Cons" ["y", "ys"] ["xs"] (f "eqLen" [vr "xs", vr "ys"])
  , gRule "zipLists" "Nil" [] ["ys"] (c "Nil")
  , gRule "zipLists" "Cons" ["x", "xs"] ["ys"] (f "zipCons" [vr "ys", vr "x", vr "xs"])
  , gRule "zipCons" "Nil" [] ["x", "xs"] (c "Nil")
  , gRule "zipCons" "Cons" ["y", "ys"] ["x", "xs"]
      (f "consList" [f "zipLists" [vr "xs", vr "ys"], c "Pair" [vr "x", vr "y"]])

  -- 2. Bijective base-2 Nat (`BZ`, `B1`, `B2`)
  , gRule "incNat" "BZ" [] [] (c "B1" [c "BZ"])
  , gRule "incNat" "B1" ["q"] [] (c "B2" [vr "q"])
  , gRule "incNat" "B2" ["q"] [] (f "wrapB1" [f "incNat" [vr "q"]])
  , gRule "wrapB1" "BZ" [] [] (c "B1" [c "BZ"])
  , gRule "wrapB1" "B1" ["r"] [] (c "B1" [c "B1" [vr "r"]])
  , gRule "wrapB1" "B2" ["r"] [] (c "B1" [c "B2" [vr "r"]])
  , gRule "stepNat" "BZ" [] [] (c "None")
  , gRule "stepNat" "B2" ["q"] [] (c "Some" [c "B1" [vr "q"]])
  , gRule "stepNat" "B1" ["q"] [] (f "stepNatB1" [f "stepNat" [vr "q"]])
  , gRule "stepNatB1" "None" [] [] (c "Some" [c "BZ"])
  , gRule "stepNatB1" "Some" ["qm"] [] (c "Some" [c "B2" [vr "qm"]])
  , gRule "eqNat" "BZ" [] ["b"] (f "eqNatBZ" [vr "b"])
  , gRule "eqNat" "B1" ["a"] ["b"] (f "eqNatB1" [vr "b", vr "a"])
  , gRule "eqNat" "B2" ["a"] ["b"] (f "eqNatB2" [vr "b", vr "a"])
  , gRule "eqNatBZ" "BZ" [] [] (c "True")
  , gRule "eqNatBZ" "B1" ["b"] [] (c "False")
  , gRule "eqNatBZ" "B2" ["b"] [] (c "False")
  , gRule "eqNatB1" "BZ" [] ["a"] (c "False")
  , gRule "eqNatB1" "B1" ["b"] ["a"] (f "eqNat" [vr "a", vr "b"])
  , gRule "eqNatB1" "B2" ["b"] ["a"] (c "False")
  , gRule "eqNatB2" "BZ" [] ["a"] (c "False")
  , gRule "eqNatB2" "B1" ["b"] ["a"] (c "False")
  , gRule "eqNatB2" "B2" ["b"] ["a"] (f "eqNat" [vr "a", vr "b"])
  , gRule "containsNat" "Nil" [] ["y"] (c "False")
  , gRule "containsNat" "Cons" ["x", "xs"] ["y"] (f "orB" [f "eqNat" [vr "x", vr "y"], f "containsNat" [vr "xs", vr "y"]])

  -- 3. Equality on Name, Head, Tm, and name-list helpers
  , gRule "eqName" "Sym" ["a1"] ["n2"] (f "eqNameSym" [vr "n2", vr "a1"])
  , gRule "eqName" "GenV" ["k1"] ["n2"] (f "eqNameGen" [vr "n2", vr "k1"])
  , gRule "eqName" "DrvV" ["k1", "i1"] ["n2"] (f "eqNameDrv" [vr "n2", vr "k1", vr "i1"])
  , gRule "eqName" "SplV" ["b1", "i1"] ["n2"] (f "eqNameSpl" [vr "n2", vr "b1", vr "i1"])
  , gRule "eqName" "FnF" ["id1"] ["n2"] (f "eqNameFnF" [vr "n2", vr "id1"])
  , gRule "eqName" "FnG" ["id1"] ["n2"] (f "eqNameFnG" [vr "n2", vr "id1"])
  , gRule "eqNameSym" "Sym" ["a2"] ["a1"] (ifeq (vr "a1") (vr "a2") (c "True") (c "False"))
  , gRule "eqNameGen" "GenV" ["k2"] ["k1"] (f "eqNat" [vr "k1", vr "k2"])
  , gRule "eqNameDrv" "DrvV" ["k2", "i2"] ["k1", "i1"]
      (f "andB" [f "eqNat" [vr "k1", vr "k2"], f "eqNat" [vr "i1", vr "i2"]])
  , gRule "eqNameSpl" "SplV" ["b2", "i2"] ["b1", "i1"]
      (f "andB" [f "eqNat" [vr "b1", vr "b2"], f "eqNat" [vr "i1", vr "i2"]])
  , gRule "eqNameFnF" "FnF" ["id2"] ["id1"] (f "eqNat" [vr "id1", vr "id2"])
  , gRule "eqNameFnG" "FnG" ["id2"] ["id1"] (f "eqNat" [vr "id1", vr "id2"]) ]
  ++ falseOtherNames "eqNameSym" "Sym" ["a1"]
  ++ falseOtherNames "eqNameGen" "GenV" ["k1"]
  ++ falseOtherNames "eqNameDrv" "DrvV" ["k1", "i1"]
  ++ falseOtherNames "eqNameSpl" "SplV" ["b1", "i1"]
  ++ falseOtherNames "eqNameFnF" "FnF" ["id1"]
  ++ falseOtherNames "eqNameFnG" "FnG" ["id1"]
  ++
  [ gRule "containsName" "Nil" [] ["x"] (c "False")
  , gRule "containsName" "Cons" ["y", "ys"] ["x"]
      (f "orB" [f "eqName" [vr "y", vr "x"], f "containsName" [vr "ys", vr "x"]])
  , gRule "filterNotName" "Nil" [] ["x"] (c "Nil")
  , gRule "filterNotName" "Cons" ["y", "ys"] ["x"]
      (f "filterNotStep" [f "eqName" [vr "y", vr "x"], vr "y", vr "ys", vr "x"])
  , gRule "filterNotStep" "True" [] ["y", "ys", "x"] (f "filterNotName" [vr "ys", vr "x"])
  , gRule "filterNotStep" "False" [] ["y", "ys", "x"]
      (f "consList" [f "filterNotName" [vr "ys", vr "x"], vr "y"])
  , gRule "mapQVar" "Nil" [] [] (c "Nil")
  , gRule "mapQVar" "Cons" ["x", "xs"] [] (f "consList" [f "mapQVar" [vr "xs"], c "QVar" [vr "x"]])

  , gRule "eqHead" "HCon" ["c1"] ["h2"] (f "eqHeadCon" [vr "h2", vr "c1"])
  , gRule "eqHead" "HFn" ["f1"] ["h2"] (f "eqHeadFn" [vr "h2", vr "f1"])
  , gRule "eqHead" "HIf" [] ["h2"] (f "eqHeadIf" [vr "h2"])
  , gRule "eqHeadCon" "HCon" ["c2"] ["c1"] (f "eqName" [vr "c1", vr "c2"])
  , gRule "eqHeadCon" "HFn" ["f2"] ["c1"] (c "False")
  , gRule "eqHeadCon" "HIf" [] ["c1"] (c "False")
  , gRule "eqHeadFn" "HCon" ["c2"] ["f1"] (c "False")
  , gRule "eqHeadFn" "HFn" ["f2"] ["f1"] (f "eqName" [vr "f1", vr "f2"])
  , gRule "eqHeadFn" "HIf" [] ["f1"] (c "False")
  , gRule "eqHeadIf" "HCon" ["c2"] [] (c "False")
  , gRule "eqHeadIf" "HFn" ["f2"] [] (c "False")
  , gRule "eqHeadIf" "HIf" [] [] (c "True")

  , gRule "eqTm" "QVar" ["x"] ["t2"] (f "eqTmVar" [vr "t2", vr "x"])
  , gRule "eqTm" "QApp" ["h", "as"] ["t2"] (f "eqTmApp" [vr "t2", vr "h", vr "as"])
  , gRule "eqTmVar" "QVar" ["y"] ["x"] (f "eqName" [vr "x", vr "y"])
  , gRule "eqTmVar" "QApp" ["k", "bs"] ["x"] (c "False")
  , gRule "eqTmApp" "QVar" ["y"] ["h", "as"] (c "False")
  , gRule "eqTmApp" "QApp" ["k", "bs"] ["h", "as"]
      (f "andB" [f "eqHead" [vr "h", vr "k"], f "eqTmList" [vr "as", vr "bs"]])
  , gRule "eqTmList" "Nil" [] ["bs"] (f "isNil" [vr "bs"])
  , gRule "eqTmList" "Cons" ["a", "as"] ["bs"] (f "eqTmListCons" [vr "bs", vr "a", vr "as"])
  , gRule "eqTmListCons" "Nil" [] ["a", "as"] (c "False")
  , gRule "eqTmListCons" "Cons" ["b", "bs"] ["a", "as"]
      (f "andB" [f "eqTm" [vr "a", vr "b"], f "eqTmList" [vr "as", vr "bs"]])

  -- 4. Substitution, size, free variables
  , gRule "lookupOpt" "Nil" [] ["x"] (c "None")
  , gRule "lookupOpt" "Cons" ["kv", "rest"] ["x"] (f "lookupOptPair" [vr "kv", vr "rest", vr "x"])
  , gRule "lookupOptPair" "Pair" ["k", "u"] ["rest", "x"]
      (f "lookupOptBranch" [f "eqName" [vr "x", vr "k"], vr "u", vr "rest", vr "x"])
  , gRule "lookupOptBranch" "True" [] ["u", "rest", "x"] (c "Some" [vr "u"])
  , gRule "lookupOptBranch" "False" [] ["u", "rest", "x"] (f "lookupOpt" [vr "rest", vr "x"])

  , fRule "lookupSubst" ["sig", "x"] (f "lookupSubstOpt" [f "lookupOpt" [vr "sig", vr "x"], vr "x"])
  , gRule "lookupSubstOpt" "None" [] ["x"] (c "QVar" [vr "x"])
  , gRule "lookupSubstOpt" "Some" ["u"] ["x"] (vr "u")

  , gRule "substTm" "QVar" ["x"] ["sig"] (f "lookupSubst" [vr "sig", vr "x"])
  , gRule "substTm" "QApp" ["h", "as"] ["sig"] (f "wrapQApp" [f "substList" [vr "as", vr "sig"], vr "h"])
  , gRule "wrapQApp" "Nil" [] ["h"] (c "QApp" [vr "h", c "Nil"])
  , gRule "wrapQApp" "Cons" ["a", "as"] ["h"] (c "QApp" [vr "h", c "Cons" [vr "a", vr "as"]])
  , gRule "substList" "Nil" [] ["sig"] (c "Nil")
  , gRule "substList" "Cons" ["a", "as"] ["sig"]
      (f "substListCons" [f "substTm" [vr "a", vr "sig"], vr "as", vr "sig"])
  , gRule "substListCons" "QVar" ["x"] ["as", "sig"]
      (f "consList" [f "substList" [vr "as", vr "sig"], c "QVar" [vr "x"]])
  , gRule "substListCons" "QApp" ["h", "xs"] ["as", "sig"]
      (f "consList" [f "substList" [vr "as", vr "sig"], c "QApp" [vr "h", vr "xs"]])

  , fRule "tmSize" ["t"] (f "sizeAcc" [vr "t", c "BZ"])
  , gRule "sizeAcc" "QVar" ["x"] ["acc"] (f "incNat" [vr "acc"])
  , gRule "sizeAcc" "QApp" ["h", "as"] ["acc"] (f "sizeAccAfterInc" [f "incNat" [vr "acc"], vr "as"])
  , gRule "sizeAccAfterInc" "BZ" [] ["as"] (f "sizeAccList" [vr "as", c "BZ"])
  , gRule "sizeAccAfterInc" "B1" ["q"] ["as"] (f "sizeAccList" [vr "as", c "B1" [vr "q"]])
  , gRule "sizeAccAfterInc" "B2" ["q"] ["as"] (f "sizeAccList" [vr "as", c "B2" [vr "q"]])
  , gRule "sizeAccList" "Nil" [] ["acc"] (vr "acc")
  , gRule "sizeAccList" "Cons" ["a", "as"] ["acc"] (f "sizeAccAfterInc" [f "sizeAcc" [vr "a", vr "acc"], vr "as"])

  , fRule "tmFv" ["t"] (f "revList" [f "fvRev" [vr "t", c "Nil"]])
  , gRule "fvRev" "QVar" ["x"] ["acc"] (f "fvAddVar" [f "containsName" [vr "acc", vr "x"], vr "x", vr "acc"])
  , gRule "fvAddVar" "True" [] ["x", "acc"] (vr "acc")
  , gRule "fvAddVar" "False" [] ["x", "acc"] (c "Cons" [vr "x", vr "acc"])
  , gRule "fvRev" "QApp" ["h", "as"] ["acc"] (f "fvRevList" [vr "as", vr "acc"])
  , gRule "fvRevList" "Nil" [] ["acc"] (vr "acc")
  , gRule "fvRevList" "Cons" ["a", "as"] ["acc"] (f "fvRevStep" [f "fvRev" [vr "a", vr "acc"], vr "as"])
  , gRule "fvRevStep" "Nil" [] ["as"] (f "fvRevList" [vr "as", c "Nil"])
  , gRule "fvRevStep" "Cons" ["v", "vs"] ["as"] (f "fvRevList" [vr "as", c "Cons" [vr "v", vr "vs"]])

  -- 5. Program lookup, Step.plug, and drive
  , gRule "progFirst" "Nil" [] ["fn"] (c "None")
  , gRule "progFirst" "Cons" ["r", "rs"] ["fn"] (f "progFirstRule" [vr "r", vr "rs", vr "fn"])
  , gRule "progFirstRule" "QRule" ["rn", "pat", "params", "body"] ["rs", "fn"]
      (f "progFirstBranch" [f "eqName" [vr "rn", vr "fn"],
                            c "QRule" [vr "rn", vr "pat", vr "params", vr "body"], vr "rs", vr "fn"])
  , gRule "progFirstBranch" "True" [] ["r", "rs", "fn"] (c "Some" [vr "r"])
  , gRule "progFirstBranch" "False" [] ["r", "rs", "fn"] (f "progFirst" [vr "rs", vr "fn"])

  , gRule "progClause" "Nil" [] ["fn", "cn"] (c "None")
  , gRule "progClause" "Cons" ["r", "rs"] ["fn", "cn"] (f "progClauseRule" [vr "r", vr "rs", vr "fn", vr "cn"])
  , gRule "progClauseRule" "QRule" ["rn", "pat", "params", "body"] ["rs", "fn", "cn"]
      (f "progClausePat" [vr "pat", vr "rn", vr "params", vr "body", vr "rs", vr "fn", vr "cn"])
  , gRule "progClausePat" "None" [] ["rn", "params", "body", "rs", "fn", "cn"]
      (f "progClause" [vr "rs", vr "fn", vr "cn"])
  , gRule "progClausePat" "Some" ["pc"] ["rn", "params", "body", "rs", "fn", "cn"]
      (f "progClausePair" [vr "pc", vr "rn", vr "params", vr "body", vr "rs", vr "fn", vr "cn"])
  , gRule "progClausePair" "Pair" ["rc", "ys"] ["rn", "params", "body", "rs", "fn", "cn"]
      (f "progClauseBranch"
        [f "andB" [f "eqName" [vr "rn", vr "fn"], f "eqName" [vr "rc", vr "cn"]],
         c "QRule" [vr "rn", c "Some" [c "Pair" [vr "rc", vr "ys"]], vr "params", vr "body"],
         vr "rs", vr "fn", vr "cn"])
  , gRule "progClauseBranch" "True" [] ["r", "rs", "fn", "cn"] (c "Some" [vr "r"])
  , gRule "progClauseBranch" "False" [] ["r", "rs", "fn", "cn"] (f "progClause" [vr "rs", vr "fn", vr "cn"])

  , gRule "progClauses" "Nil" [] ["fn"] (c "Nil")
  , gRule "progClauses" "Cons" ["r", "rs"] ["fn"] (f "progClausesRule" [vr "r", vr "rs", vr "fn"])
  , gRule "progClausesRule" "QRule" ["rn", "pat", "params", "body"] ["rs", "fn"]
      (f "progClausesPat" [vr "pat", vr "rn", vr "params", vr "body", vr "rs", vr "fn"])
  , gRule "progClausesPat" "None" [] ["rn", "params", "body", "rs", "fn"]
      (f "progClauses" [vr "rs", vr "fn"])
  , gRule "progClausesPat" "Some" ["pc"] ["rn", "params", "body", "rs", "fn"]
      (f "progClausesBranch"
        [f "eqName" [vr "rn", vr "fn"],
         c "QRule" [vr "rn", c "Some" [vr "pc"], vr "params", vr "body"],
         vr "rs", vr "fn"])
  , gRule "progClausesBranch" "True" [] ["r", "rs", "fn"]
      (f "consList" [f "progClauses" [vr "rs", vr "fn"], vr "r"])
  , gRule "progClausesBranch" "False" [] ["r", "rs", "fn"] (f "progClauses" [vr "rs", vr "fn"])

  , gRule "plugStep" "SStop" [] ["h", "pre", "post"] (c "SStuck")
  , gRule "plugStep" "SStuck" [] ["h", "pre", "post"] (c "SStuck")
  , gRule "plugStep" "SDecomp" ["cn", "as"] ["h", "pre", "post"] (c "SStuck")
  , gRule "plugStep" "STrans" ["t"] ["h", "pre", "post"]
      (f "plugTransWrap" [f "appendList" [vr "pre", c "Cons" [vr "t", vr "post"]], vr "h"])
  , gRule "plugTransWrap" "Nil" [] ["h"] (c "STrans" [c "QApp" [vr "h", c "Nil"]])
  , gRule "plugTransWrap" "Cons" ["a", "as"] ["h"] (c "STrans" [c "QApp" [vr "h", c "Cons" [vr "a", vr "as"]]])
  , gRule "plugStep" "SCase" ["x", "alts"] ["h", "pre", "post"]
      (f "plugCaseWrap" [f "plugAlts" [vr "alts", vr "x", vr "h", vr "pre", vr "post"], vr "x"])
  , gRule "plugCaseWrap" "Nil" [] ["x"] (c "SCase" [vr "x", c "Nil"])
  , gRule "plugCaseWrap" "Cons" ["a", "as"] ["x"] (c "SCase" [vr "x", c "Cons" [vr "a", vr "as"]])
  , gRule "plugAlts" "Nil" [] ["x", "h", "pre", "post"] (c "Nil")
  , gRule "plugAlts" "Cons" ["alt", "alts"] ["x", "h", "pre", "post"]
      (f "plugAltOne" [vr "alt", vr "alts", vr "x", vr "h", vr "pre", vr "post"])
  , gRule "plugAltOne" "Triple" ["cn", "ys", "t"] ["alts", "x", "h", "pre", "post"]
      (f "plugAltVys" [f "mapQVar" [vr "ys"], vr "cn", vr "ys", vr "t", vr "alts", vr "x", vr "h", vr "pre", vr "post"])
  , gRule "plugAltVys" "Nil" [] ["cn", "ys", "t", "alts", "x", "h", "pre", "post"]
      (f "plugAltBuild" [c "Cons" [c "Pair" [vr "x", c "QApp" [c "HCon" [vr "cn"], c "Nil"]], c "Nil"],
                         vr "cn", vr "ys", vr "t", vr "alts", vr "x", vr "h", vr "pre", vr "post"])
  , gRule "plugAltVys" "Cons" ["v0", "vs"] ["cn", "ys", "t", "alts", "x", "h", "pre", "post"]
      (f "plugAltBuild" [c "Cons" [c "Pair" [vr "x", c "QApp" [c "HCon" [vr "cn"], c "Cons" [vr "v0", vr "vs"]]], c "Nil"],
                         vr "cn", vr "ys", vr "t", vr "alts", vr "x", vr "h", vr "pre", vr "post"])
  , fRule "plugAltBuild" ["sig", "cn", "ys", "t", "alts", "x", "h", "pre", "post"]
      (f "plugAltPre" [f "substList" [vr "pre", vr "sig"], vr "sig", vr "cn", vr "ys", vr "t", vr "alts", vr "x", vr "h", vr "pre", vr "post"])
  , gRule "plugAltPre" "Nil" [] ["sig", "cn", "ys", "t", "alts", "x", "h", "pre", "post"]
      (f "plugAltPost" [f "substList" [vr "post", vr "sig"], c "Nil", vr "cn", vr "ys", vr "t", vr "alts", vr "x", vr "h", vr "pre", vr "post"])
  , gRule "plugAltPre" "Cons" ["p0", "ps"] ["sig", "cn", "ys", "t", "alts", "x", "h", "pre", "post"]
      (f "plugAltPost" [f "substList" [vr "post", vr "sig"], c "Cons" [vr "p0", vr "ps"], vr "cn", vr "ys", vr "t", vr "alts", vr "x", vr "h", vr "pre", vr "post"])
  , gRule "plugAltPost" "Nil" [] ["preS", "cn", "ys", "t", "alts", "x", "h", "pre", "post"]
      (f "plugAltArgs" [f "appendList" [vr "preS", c "Cons" [vr "t", c "Nil"]], vr "cn", vr "ys", vr "alts", vr "x", vr "h", vr "pre", vr "post"])
  , gRule "plugAltPost" "Cons" ["q0", "qs"] ["preS", "cn", "ys", "t", "alts", "x", "h", "pre", "post"]
      (f "plugAltArgs" [f "appendList" [vr "preS", c "Cons" [vr "t", c "Cons" [vr "q0", vr "qs"]]], vr "cn", vr "ys", vr "alts", vr "x", vr "h", vr "pre", vr "post"])
  , gRule "plugAltArgs" "Nil" [] ["cn", "ys", "alts", "x", "h", "pre", "post"]
      (f "consList" [f "plugAlts" [vr "alts", vr "x", vr "h", vr "pre", vr "post"],
                     c "Triple" [vr "cn", vr "ys", c "QApp" [vr "h", c "Nil"]]])
  , gRule "plugAltArgs" "Cons" ["a0", "as"] ["cn", "ys", "alts", "x", "h", "pre", "post"]
      (f "consList" [f "plugAlts" [vr "alts", vr "x", vr "h", vr "pre", vr "post"],
                     c "Triple" [vr "cn", vr "ys", c "QApp" [vr "h", c "Cons" [vr "a0", vr "as"]]]])

  , gRule "plugStep" "SIfEq" ["x", "b", "th", "el"] ["h", "pre", "post"]
      (f "plugIfPre" [f "substList" [vr "pre", c "Cons" [c "Pair" [vr "x", vr "b"], c "Nil"]],
                      vr "x", vr "b", vr "th", vr "el", vr "h", vr "pre", vr "post"])
  , gRule "plugIfPre" "Nil" [] ["x", "b", "th", "el", "h", "pre", "post"]
      (f "plugIfPost" [f "substList" [vr "post", c "Cons" [c "Pair" [vr "x", vr "b"], c "Nil"]],
                       c "Nil", vr "x", vr "b", vr "th", vr "el", vr "h", vr "pre", vr "post"])
  , gRule "plugIfPre" "Cons" ["p0", "ps"] ["x", "b", "th", "el", "h", "pre", "post"]
      (f "plugIfPost" [f "substList" [vr "post", c "Cons" [c "Pair" [vr "x", vr "b"], c "Nil"]],
                       c "Cons" [vr "p0", vr "ps"], vr "x", vr "b", vr "th", vr "el", vr "h", vr "pre", vr "post"])
  , gRule "plugIfPost" "Nil" [] ["preS", "x", "b", "th", "el", "h", "pre", "post"]
      (f "plugIfTh" [f "appendList" [vr "preS", c "Cons" [vr "th", c "Nil"]],
                     vr "x", vr "b", vr "el", vr "h", vr "pre", vr "post"])
  , gRule "plugIfPost" "Cons" ["q0", "qs"] ["preS", "x", "b", "th", "el", "h", "pre", "post"]
      (f "plugIfTh" [f "appendList" [vr "preS", c "Cons" [vr "th", c "Cons" [vr "q0", vr "qs"]]],
                     vr "x", vr "b", vr "el", vr "h", vr "pre", vr "post"])
  , gRule "plugIfTh" "Nil" [] ["x", "b", "el", "h", "pre", "post"]
      (f "plugIfEl" [f "appendList" [vr "pre", c "Cons" [vr "el", vr "post"]],
                     c "QApp" [vr "h", c "Nil"], vr "x", vr "b"])
  , gRule "plugIfTh" "Cons" ["a0", "as"] ["x", "b", "el", "h", "pre", "post"]
      (f "plugIfEl" [f "appendList" [vr "pre", c "Cons" [vr "el", vr "post"]],
                     c "QApp" [vr "h", c "Cons" [vr "a0", vr "as"]], vr "x", vr "b"])
  , gRule "plugIfEl" "Nil" [] ["thApp", "x", "b"]
      (c "SIfEq" [vr "x", vr "b", vr "thApp", c "QApp" [c "HIf", c "Nil"]])
  , gRule "plugIfEl" "Cons" ["e0", "es"] ["thApp", "x", "b"]
      (f "plugIfDone" [vr "thApp", c "Cons" [vr "e0", vr "es"], vr "x", vr "b"])
  , gRule "plugIfDone" "QApp" ["h", "thArgs"] ["elArgs", "x", "b"]
      (c "SIfEq" [vr "x", vr "b", c "QApp" [vr "h", vr "thArgs"], c "QApp" [vr "h", vr "elArgs"]])

  -- Fresh pattern/split variable list builders
  , gRule "mkDrvVars" "Nil" [] ["k", "idx"] (c "Nil")
  , gRule "mkDrvVars" "Cons" ["y", "ys"] ["k", "idx"]
      (f "mkDrvVarsStep" [f "incNat" [vr "idx"], vr "ys", vr "k", vr "idx"])
  , gRule "mkDrvVarsStep" "B1" ["q"] ["ys", "k", "idx"]
      (f "consList" [f "mkDrvVars" [vr "ys", vr "k", c "B1" [vr "q"]], c "DrvV" [vr "k", vr "idx"]])
  , gRule "mkDrvVarsStep" "B2" ["q"] ["ys", "k", "idx"]
      (f "consList" [f "mkDrvVars" [vr "ys", vr "k", c "B2" [vr "q"]], c "DrvV" [vr "k", vr "idx"]])

  , gRule "mkSplVars" "Nil" [] ["b", "idx"] (c "Nil")
  , gRule "mkSplVars" "Cons" ["y", "ys"] ["b", "idx"]
      (f "mkSplVarsStep" [f "incNat" [vr "idx"], vr "ys", vr "b", vr "idx"])
  , gRule "mkSplVarsStep" "B1" ["q"] ["ys", "b", "idx"]
      (f "consList" [f "mkSplVars" [vr "ys", vr "b", c "B1" [vr "q"]], c "SplV" [vr "b", vr "idx"]])
  , gRule "mkSplVarsStep" "B2" ["q"] ["ys", "b", "idx"]
      (f "consList" [f "mkSplVars" [vr "ys", vr "b", c "B2" [vr "q"]], c "SplV" [vr "b", vr "idx"]])

  -- drive
  , fRule "drive" ["p", "k", "d", "t"] (f "driveDepth" [f "stepNat" [vr "d"], vr "p", vr "k", vr "t"])
  , gRule "driveDepth" "None" [] ["p", "k", "t"] (c "SStuck")
  , gRule "driveDepth" "Some" ["dm"] ["p", "k", "t"] (f "driveTm" [vr "t", vr "p", vr "k", vr "dm"])
  , gRule "driveTm" "QVar" ["x"] ["p", "k", "dm"] (c "SStop")
  , gRule "driveTm" "QApp" ["hd", "as"] ["p", "k", "dm"] (f "driveHead" [vr "hd", vr "as", vr "p", vr "k", vr "dm"])
  , gRule "driveHead" "HCon" ["cn"] ["as", "p", "k", "dm"] (c "SDecomp" [vr "cn", vr "as"])
  , gRule "driveHead" "HFn" ["fn"] ["as", "p", "k", "dm"]
      (f "driveFnFirst" [f "progFirst" [vr "p", vr "fn"], vr "fn", vr "as", vr "p", vr "k", vr "dm"])
  , gRule "driveHead" "HIf" [] ["as", "p", "k", "dm"] (f "driveIfArgs" [vr "as", vr "p", vr "k", vr "dm"])

  , gRule "driveFnFirst" "None" [] ["fn", "as", "p", "k", "dm"] (c "SStuck")
  , gRule "driveFnFirst" "Some" ["r0"] ["fn", "as", "p", "k", "dm"]
      (f "driveFnRule0" [vr "r0", vr "fn", vr "as", vr "p", vr "k", vr "dm"])
  , gRule "driveFnRule0" "QRule" ["rn", "pat", "params", "body"] ["fn", "as", "p", "k", "dm"]
      (f "driveFnPat0" [vr "pat", vr "params", vr "body", vr "fn", vr "as", vr "p", vr "k", vr "dm"])
  , gRule "driveFnPat0" "None" [] ["params", "body", "fn", "as", "p", "k", "dm"]
      (f "driveFUnfold" [f "eqLen" [vr "params", vr "as"], vr "params", vr "body", vr "as"])
  , gRule "driveFUnfold" "False" [] ["params", "body", "as"] (c "SStuck")
  , gRule "driveFUnfold" "True" [] ["params", "body", "as"]
      (f "driveWrapTransSig" [f "zipLists" [vr "params", vr "as"], vr "body"])
  , gRule "driveWrapTransSig" "Nil" [] ["body"]
      (f "driveWrapTransTm" [f "substTm" [vr "body", c "Nil"]])
  , gRule "driveWrapTransSig" "Cons" ["kv", "kvs"] ["body"]
      (f "driveWrapTransTm" [f "substTm" [vr "body", c "Cons" [vr "kv", vr "kvs"]]])
  , gRule "driveWrapTransTm" "QVar" ["x"] [] (c "STrans" [c "QVar" [vr "x"]])
  , gRule "driveWrapTransTm" "QApp" ["h", "as"] [] (c "STrans" [c "QApp" [vr "h", vr "as"]])

  , gRule "driveFnPat0" "Some" ["pc"] ["params", "body", "fn", "as", "p", "k", "dm"]
      (f "driveGArgs" [vr "as", vr "fn", vr "p", vr "k", vr "dm"])
  , gRule "driveGArgs" "Nil" [] ["fn", "p", "k", "dm"] (c "SStuck")
  , gRule "driveGArgs" "Cons" ["a", "rest"] ["fn", "p", "k", "dm"]
      (f "driveGArg1" [vr "a", vr "rest", vr "fn", vr "p", vr "k", vr "dm"])
  , gRule "driveGArg1" "QVar" ["x"] ["rest", "fn", "p", "k", "dm"]
      (f "plugCaseWrap" [f "buildCaseAlts" [f "progClauses" [vr "p", vr "fn"], vr "k", vr "x", vr "rest"], vr "x"])
  , gRule "driveGArg1" "QApp" ["ah", "acs"] ["rest", "fn", "p", "k", "dm"]
      (f "driveGArgApp" [vr "ah", vr "acs", vr "rest", vr "fn", vr "p", vr "k", vr "dm"])
  , gRule "driveGArgApp" "HCon" ["cn"] ["acs", "rest", "fn", "p", "k", "dm"]
      (f "driveGClause" [f "progClause" [vr "p", vr "fn", vr "cn"], vr "acs", vr "rest"])
  , gRule "driveGArgApp" "HFn" ["g"] ["acs", "rest", "fn", "p", "k", "dm"]
      (f "plugStep" [f "drive" [vr "p", vr "k", vr "dm", c "QApp" [c "HFn" [vr "g"], vr "acs"]],
                     c "HFn" [vr "fn"], c "Nil", vr "rest"])
  , gRule "driveGArgApp" "HIf" [] ["acs", "rest", "fn", "p", "k", "dm"]
      (f "plugStep" [f "drive" [vr "p", vr "k", vr "dm", c "QApp" [c "HIf", vr "acs"]],
                     c "HFn" [vr "fn"], c "Nil", vr "rest"])

  , gRule "driveGClause" "None" [] ["acs", "rest"] (c "SStuck")
  , gRule "driveGClause" "Some" ["rl"] ["acs", "rest"] (f "driveGClauseRule" [vr "rl", vr "acs", vr "rest"])
  , gRule "driveGClauseRule" "QRule" ["rn", "pat", "params", "body"] ["acs", "rest"]
      (f "driveGClausePat" [vr "pat", vr "params", vr "body", vr "acs", vr "rest"])
  , gRule "driveGClausePat" "None" [] ["params", "body", "acs", "rest"] (c "SStuck")
  , gRule "driveGClausePat" "Some" ["pc"] ["params", "body", "acs", "rest"]
      (f "driveGClausePair" [vr "pc", vr "params", vr "body", vr "acs", vr "rest"])
  , gRule "driveGClausePair" "Pair" ["cn", "ys"] ["params", "body", "acs", "rest"]
      (f "driveGUnfold" [f "andB" [f "eqLen" [vr "ys", vr "acs"], f "eqLen" [vr "params", vr "rest"]],
                         vr "ys", vr "acs", vr "params", vr "rest", vr "body"])
  , gRule "driveGUnfold" "False" [] ["ys", "acs", "params", "rest", "body"] (c "SStuck")
  , gRule "driveGUnfold" "True" [] ["ys", "acs", "params", "rest", "body"]
      (f "driveGZip1" [f "zipLists" [vr "ys", vr "acs"], vr "params", vr "rest", vr "body"])
  , gRule "driveGZip1" "Nil" [] ["params", "rest", "body"]
      (f "driveWrapTransSig" [f "zipLists" [vr "params", vr "rest"], vr "body"])
  , gRule "driveGZip1" "Cons" ["p0", "ps"] ["params", "rest", "body"]
      (f "driveGZip2" [f "zipLists" [vr "params", vr "rest"], c "Cons" [vr "p0", vr "ps"], vr "body"])
  , gRule "driveGZip2" "Nil" [] ["sig1", "body"] (f "driveWrapTransSig" [vr "sig1", vr "body"])
  , gRule "driveGZip2" "Cons" ["q0", "qs"] ["sig1", "body"]
      (f "driveWrapTransSig" [f "appendList" [vr "sig1", c "Cons" [vr "q0", vr "qs"]], vr "body"])

  -- buildCaseAlts for caseVar
  , gRule "buildCaseAlts" "Nil" [] ["k", "x", "rest"] (c "Nil")
  , gRule "buildCaseAlts" "Cons" ["r", "rs"] ["k", "x", "rest"]
      (f "buildCaseRule" [vr "r", vr "rs", vr "k", vr "x", vr "rest"])
  , gRule "buildCaseRule" "QRule" ["rn", "pat", "params", "body"] ["rs", "k", "x", "rest"]
      (f "buildCasePat" [vr "pat", vr "params", vr "body", vr "rs", vr "k", vr "x", vr "rest"])
  , gRule "buildCasePat" "None" [] ["params", "body", "rs", "k", "x", "rest"]
      (f "buildCaseAlts" [vr "rs", vr "k", vr "x", vr "rest"])
  , gRule "buildCasePat" "Some" ["pc"] ["params", "body", "rs", "k", "x", "rest"]
      (f "buildCasePair" [vr "pc", vr "params", vr "body", vr "rs", vr "k", vr "x", vr "rest"])
  , gRule "buildCasePair" "Pair" ["cn", "ys"] ["params", "body", "rs", "k", "x", "rest"]
      (f "buildCaseLen" [f "eqLen" [vr "params", vr "rest"],
                         vr "cn", vr "ys", vr "params", vr "body", vr "rs", vr "k", vr "x", vr "rest"])
  , gRule "buildCaseLen" "False" [] ["cn", "ys", "params", "body", "rs", "k", "x", "rest"]
      (f "buildCaseAlts" [vr "rs", vr "k", vr "x", vr "rest"])
  , gRule "buildCaseLen" "True" [] ["cn", "ys", "params", "body", "rs", "k", "x", "rest"]
      (f "buildCaseYs" [f "mkDrvVars" [vr "ys", vr "k", c "BZ"],
                        vr "cn", vr "ys", vr "params", vr "body", vr "rs", vr "k", vr "x", vr "rest"])
  , gRule "buildCaseYs" "Nil" [] ["cn", "ys", "params", "body", "rs", "k", "x", "rest"]
      (f "buildCaseVys" [c "Nil", c "Nil", vr "cn", vr "ys", vr "params", vr "body", vr "rs", vr "k", vr "x", vr "rest"])
  , gRule "buildCaseYs" "Cons" ["y0", "ys1"] ["cn", "ys", "params", "body", "rs", "k", "x", "rest"]
      (f "buildCaseMapV" [f "mapQVar" [c "Cons" [vr "y0", vr "ys1"]],
                          c "Cons" [vr "y0", vr "ys1"], vr "cn", vr "ys", vr "params", vr "body", vr "rs", vr "k", vr "x", vr "rest"])
  , gRule "buildCaseMapV" "Nil" [] ["ysNew", "cn", "ys", "params", "body", "rs", "k", "x", "rest"]
      (f "buildCaseVys" [vr "ysNew", c "Nil", vr "cn", vr "ys", vr "params", vr "body", vr "rs", vr "k", vr "x", vr "rest"])
  , gRule "buildCaseMapV" "Cons" ["v0", "vs1"] ["ysNew", "cn", "ys", "params", "body", "rs", "k", "x", "rest"]
      (f "buildCaseVys" [vr "ysNew", c "Cons" [vr "v0", vr "vs1"], vr "cn", vr "ys", vr "params", vr "body", vr "rs", vr "k", vr "x", vr "rest"])
  , fRule "buildCaseVys" ["ysNew", "vysNew", "cn", "ys", "params", "body", "rs", "k", "x", "rest"]
      (f "buildCaseSig1" [f "zipLists" [vr "ys", vr "vysNew"],
                          vr "ysNew", vr "vysNew", vr "cn", vr "params", vr "body", vr "rs", vr "k", vr "x", vr "rest"])
  , gRule "buildCaseSig1" "Nil" [] ["ysNew", "vysNew", "cn", "params", "body", "rs", "k", "x", "rest"]
      (f "buildCaseSig2" [f "zipLists" [vr "params", vr "rest"],
                          vr "ysNew", vr "vysNew", vr "cn", vr "body", vr "rs", vr "k", vr "x", vr "rest"])
  , gRule "buildCaseSig1" "Cons" ["p0", "ps"] ["ysNew", "vysNew", "cn", "params", "body", "rs", "k", "x", "rest"]
      (f "buildCaseSig1b" [f "zipLists" [vr "params", vr "rest"], c "Cons" [vr "p0", vr "ps"],
                           vr "ysNew", vr "vysNew", vr "cn", vr "body", vr "rs", vr "k", vr "x", vr "rest"])
  , gRule "buildCaseSig1b" "Nil" [] ["sig1", "ysNew", "vysNew", "cn", "body", "rs", "k", "x", "rest"]
      (f "buildCaseSig2" [vr "sig1", vr "ysNew", vr "vysNew", vr "cn", vr "body", vr "rs", vr "k", vr "x", vr "rest"])
  , gRule "buildCaseSig1b" "Cons" ["q0", "qs"] ["sig1", "ysNew", "vysNew", "cn", "body", "rs", "k", "x", "rest"]
      (f "buildCaseSig2" [f "appendList" [vr "sig1", c "Cons" [vr "q0", vr "qs"]],
                          vr "ysNew", vr "vysNew", vr "cn", vr "body", vr "rs", vr "k", vr "x", vr "rest"])
  , gRule "buildCaseSig2" "Nil" [] ["ysNew", "vysNew", "cn", "body", "rs", "k", "x", "rest"]
      (f "buildCaseUnf" [f "substTm" [vr "body", c "Nil"],
                         vr "ysNew", vr "vysNew", vr "cn", vr "rs", vr "k", vr "x", vr "rest"])
  , gRule "buildCaseSig2" "Cons" ["s0", "ss"] ["ysNew", "vysNew", "cn", "body", "rs", "k", "x", "rest"]
      (f "buildCaseUnf" [f "substTm" [vr "body", c "Cons" [vr "s0", vr "ss"]],
                         vr "ysNew", vr "vysNew", vr "cn", vr "rs", vr "k", vr "x", vr "rest"])
  , gRule "buildCaseUnf" "QVar" ["u"] ["ysNew", "vysNew", "cn", "rs", "k", "x", "rest"]
      (f "buildCaseTa" [f "substTm" [c "QVar" [vr "u"],
                                     c "Cons" [c "Pair" [vr "x", c "QApp" [c "HCon" [vr "cn"], vr "vysNew"]], c "Nil"]],
                        vr "ysNew", vr "cn", vr "rs", vr "k", vr "x", vr "rest"])
  , gRule "buildCaseUnf" "QApp" ["uh", "uas"] ["ysNew", "vysNew", "cn", "rs", "k", "x", "rest"]
      (f "buildCaseTa" [f "substTm" [c "QApp" [vr "uh", vr "uas"],
                                     c "Cons" [c "Pair" [vr "x", c "QApp" [c "HCon" [vr "cn"], vr "vysNew"]], c "Nil"]],
                        vr "ysNew", vr "cn", vr "rs", vr "k", vr "x", vr "rest"])
  , gRule "buildCaseTa" "QVar" ["w"] ["ysNew", "cn", "rs", "k", "x", "rest"]
      (f "consList" [f "buildCaseAlts" [vr "rs", vr "k", vr "x", vr "rest"],
                     c "Triple" [vr "cn", vr "ysNew", c "QVar" [vr "w"]]])
  , gRule "buildCaseTa" "QApp" ["wh", "was"] ["ysNew", "cn", "rs", "k", "x", "rest"]
      (f "consList" [f "buildCaseAlts" [vr "rs", vr "k", vr "x", vr "rest"],
                     c "Triple" [vr "cn", vr "ysNew", c "QApp" [vr "wh", vr "was"]]])

  -- drive on ifEq
  , gRule "driveIfArgs" "Nil" [] ["p", "k", "dm"] (c "SStuck")
  , gRule "driveIfArgs" "Cons" ["a", "r1"] ["p", "k", "dm"] (f "driveIfArgs1" [vr "r1", vr "a", vr "p", vr "k", vr "dm"])
  , gRule "driveIfArgs1" "Nil" [] ["a", "p", "k", "dm"] (c "SStuck")
  , gRule "driveIfArgs1" "Cons" ["b", "r2"] ["a", "p", "k", "dm"]
      (f "driveIfArgs2" [vr "r2", vr "a", vr "b", vr "p", vr "k", vr "dm"])
  , gRule "driveIfArgs2" "Nil" [] ["a", "b", "p", "k", "dm"] (c "SStuck")
  , gRule "driveIfArgs2" "Cons" ["th", "r3"] ["a", "b", "p", "k", "dm"]
      (f "driveIfArgs3" [vr "r3", vr "a", vr "b", vr "th", vr "p", vr "k", vr "dm"])
  , gRule "driveIfArgs3" "Nil" [] ["a", "b", "th", "p", "k", "dm"] (c "SStuck")
  , gRule "driveIfArgs3" "Cons" ["el", "r4"] ["a", "b", "th", "p", "k", "dm"]
      (f "driveIfArgs4" [vr "r4", vr "a", vr "b", vr "th", vr "el", vr "p", vr "k", vr "dm"])
  , gRule "driveIfArgs4" "Cons" ["extra", "more"] ["a", "b", "th", "el", "p", "k", "dm"] (c "SStuck")
  , gRule "driveIfArgs4" "Nil" [] ["a", "b", "th", "el", "p", "k", "dm"]
      (f "driveIfA" [vr "a", vr "b", vr "th", vr "el", vr "p", vr "k", vr "dm"])

  , gRule "driveIfA" "QVar" ["x"] ["b", "th", "el", "p", "k", "dm"]
      (f "driveIfVarA" [vr "b", vr "x", vr "th", vr "el"])
  , gRule "driveIfA" "QApp" ["ah", "acs"] ["b", "th", "el", "p", "k", "dm"]
      (f "driveIfAppA" [vr "ah", vr "acs", vr "b", vr "th", vr "el", vr "p", vr "k", vr "dm"])

  , gRule "driveIfVarA" "QVar" ["y"] ["x", "th", "el"]
      (f "driveMkIfEq" [f "substTm" [vr "th", c "Cons" [c "Pair" [vr "x", c "QVar" [vr "y"]], c "Nil"]],
                        vr "x", c "QVar" [vr "y"], vr "el"])
  , gRule "driveIfVarA" "QApp" ["bh", "bcs"] ["x", "th", "el"]
      (f "driveIfVarAApp" [vr "bh", vr "bcs", vr "x", vr "th", vr "el"])
  , gRule "driveIfVarAApp" "HFn" ["fn"] ["bcs", "x", "th", "el"]
      (c "SIfEq" [vr "x", c "QApp" [c "HFn" [vr "fn"], vr "bcs"], vr "el", vr "el"])
  , gRule "driveIfVarAApp" "HIf" [] ["bcs", "x", "th", "el"]
      (c "SIfEq" [vr "x", c "QApp" [c "HIf", vr "bcs"], vr "el", vr "el"])
  , gRule "driveIfVarAApp" "HCon" ["cb"] ["bcs", "x", "th", "el"]
      (f "driveIfVarACon" [vr "bcs", vr "cb", vr "x", vr "th", vr "el"])
  , gRule "driveIfVarACon" "Nil" [] ["cb", "x", "th", "el"]
      (f "driveMkIfEq" [f "substTm" [vr "th", c "Cons" [c "Pair" [vr "x", c "QApp" [c "HCon" [vr "cb"], c "Nil"]], c "Nil"]],
                        vr "x", c "QApp" [c "HCon" [vr "cb"], c "Nil"], vr "el"])
  , gRule "driveIfVarACon" "Cons" ["u0", "us"] ["cb", "x", "th", "el"]
      (c "SIfEq" [vr "x", c "QApp" [c "HCon" [vr "cb"], c "Cons" [vr "u0", vr "us"]], vr "el", vr "el"])

  , gRule "driveMkIfEq" "QVar" ["w"] ["x", "b", "el"] (c "SIfEq" [vr "x", vr "b", c "QVar" [vr "w"], vr "el"])
  , gRule "driveMkIfEq" "QApp" ["wh", "was"] ["x", "b", "el"]
      (c "SIfEq" [vr "x", vr "b", c "QApp" [vr "wh", vr "was"], vr "el"])

  , gRule "driveIfAppA" "HFn" ["fn"] ["acs", "b", "th", "el", "p", "k", "dm"]
      (f "plugStep" [f "drive" [vr "p", vr "k", vr "dm", c "QApp" [c "HFn" [vr "fn"], vr "acs"]],
                     c "HIf", c "Nil", c "Cons" [vr "b", c "Cons" [vr "th", c "Cons" [vr "el", c "Nil"]]]])
  , gRule "driveIfAppA" "HIf" [] ["acs", "b", "th", "el", "p", "k", "dm"]
      (f "plugStep" [f "drive" [vr "p", vr "k", vr "dm", c "QApp" [c "HIf", vr "acs"]],
                     c "HIf", c "Nil", c "Cons" [vr "b", c "Cons" [vr "th", c "Cons" [vr "el", c "Nil"]]]])
  , gRule "driveIfAppA" "HCon" ["ca"] ["acs", "b", "th", "el", "p", "k", "dm"]
      (f "driveIfConA" [vr "acs", vr "ca", vr "b", vr "th", vr "el", vr "p", vr "k", vr "dm"])
  , gRule "driveIfConA" "Cons" ["u0", "us"] ["ca", "b", "th", "el", "p", "k", "dm"]
      (c "STrans" [vr "el"])
  , gRule "driveIfConA" "Nil" [] ["ca", "b", "th", "el", "p", "k", "dm"]
      (f "driveIfAtomAB" [vr "b", vr "ca", vr "th", vr "el", vr "p", vr "k", vr "dm"])

  , gRule "driveIfAtomAB" "QVar" ["y"] ["ca", "th", "el", "p", "k", "dm"]
      (f "driveMkIfEq" [f "substTm" [vr "th", c "Cons" [c "Pair" [vr "y", c "QApp" [c "HCon" [vr "ca"], c "Nil"]], c "Nil"]],
                        vr "y", c "QApp" [c "HCon" [vr "ca"], c "Nil"], vr "el"])
  , gRule "driveIfAtomAB" "QApp" ["bh", "bcs"] ["ca", "th", "el", "p", "k", "dm"]
      (f "driveIfAtomBApp" [vr "bh", vr "bcs", vr "ca", vr "th", vr "el", vr "p", vr "k", vr "dm"])
  , gRule "driveIfAtomBApp" "HFn" ["fn"] ["bcs", "ca", "th", "el", "p", "k", "dm"]
      (f "plugStep" [f "drive" [vr "p", vr "k", vr "dm", c "QApp" [c "HFn" [vr "fn"], vr "bcs"]],
                     c "HIf", c "Cons" [c "QApp" [c "HCon" [vr "ca"], c "Nil"], c "Nil"],
                     c "Cons" [vr "th", c "Cons" [vr "el", c "Nil"]]])
  , gRule "driveIfAtomBApp" "HIf" [] ["bcs", "ca", "th", "el", "p", "k", "dm"]
      (f "plugStep" [f "drive" [vr "p", vr "k", vr "dm", c "QApp" [c "HIf", vr "bcs"]],
                     c "HIf", c "Cons" [c "QApp" [c "HCon" [vr "ca"], c "Nil"], c "Nil"],
                     c "Cons" [vr "th", c "Cons" [vr "el", c "Nil"]]])
  , gRule "driveIfAtomBApp" "HCon" ["cb"] ["bcs", "ca", "th", "el", "p", "k", "dm"]
      (f "driveIfAtomBCon" [vr "bcs", vr "ca", vr "cb", vr "th", vr "el"])
  , gRule "driveIfAtomBCon" "Cons" ["u0", "us"] ["ca", "cb", "th", "el"] (c "STrans" [vr "el"])
  , gRule "driveIfAtomBCon" "Nil" [] ["ca", "cb", "th", "el"]
      (f "driveIfSameAtom" [f "eqName" [vr "ca", vr "cb"], vr "th", vr "el"])
  , gRule "driveIfSameAtom" "True" [] ["th", "el"] (c "STrans" [vr "th"])
  , gRule "driveIfSameAtom" "False" [] ["th", "el"] (c "STrans" [vr "el"])

  -- 6. Whistle (`embed`), matching (`matchTm`, `isRenaming`), and MSG (`msg`)
  , gRule "embed" "QVar" ["x"] ["b"] (f "embedVar" [vr "b", vr "x"])
  , gRule "embed" "QApp" ["h", "as"] ["b"] (f "embedApp" [vr "b", vr "h", vr "as"])
  , gRule "embedVar" "QVar" ["y"] ["x"] (c "True")
  , gRule "embedVar" "QApp" ["k", "bs"] ["x"] (f "embedAny" [vr "bs", c "QVar" [vr "x"]])
  , gRule "embedApp" "QVar" ["y"] ["h", "as"] (c "False")
  , gRule "embedApp" "QApp" ["k", "bs"] ["h", "as"]
      (f "orB" [f "andB" [f "eqHead" [vr "h", vr "k"], f "embedAll" [vr "as", vr "bs"]],
                f "embedAny" [vr "bs", c "QApp" [vr "h", vr "as"]]])
  , gRule "embedAll" "Nil" [] ["bs"] (f "isNil" [vr "bs"])
  , gRule "embedAll" "Cons" ["a", "as"] ["bs"] (f "embedAllCons" [vr "bs", vr "a", vr "as"])
  , gRule "embedAllCons" "Nil" [] ["a", "as"] (c "False")
  , gRule "embedAllCons" "Cons" ["b", "bs"] ["a", "as"]
      (f "andB" [f "embed" [vr "a", vr "b"], f "embedAll" [vr "as", vr "bs"]])
  , gRule "embedAny" "Nil" [] ["a"] (c "False")
  , gRule "embedAny" "Cons" ["b", "bs"] ["a"]
      (f "orB" [f "embed" [vr "a", vr "b"], f "embedAny" [vr "bs", vr "a"]])

  , gRule "matchTm" "QVar" ["x"] ["t", "sig"]
      (f "matchVarLookup" [f "lookupOpt" [vr "sig", vr "x"], vr "x", vr "t", vr "sig"])
  , gRule "matchVarLookup" "None" [] ["x", "t", "sig"]
      (c "Some" [c "Cons" [c "Pair" [vr "x", vr "t"], vr "sig"]])
  , gRule "matchVarLookup" "Some" ["u"] ["x", "t", "sig"]
      (f "matchVarEq" [f "eqTm" [vr "u", vr "t"], vr "sig"])
  , gRule "matchVarEq" "True" [] ["sig"] (c "Some" [vr "sig"])
  , gRule "matchVarEq" "False" [] ["sig"] (c "None")
  , gRule "matchTm" "QApp" ["h", "as"] ["t", "sig"]
      (f "matchApp" [vr "t", vr "h", vr "as", vr "sig"])
  , gRule "matchApp" "QVar" ["y"] ["h", "as", "sig"] (c "None")
  , gRule "matchApp" "QApp" ["k", "bs"] ["h", "as", "sig"]
      (f "matchAppHead" [f "eqHead" [vr "h", vr "k"], vr "as", vr "bs", vr "sig"])
  , gRule "matchAppHead" "False" [] ["as", "bs", "sig"] (c "None")
  , gRule "matchAppHead" "True" [] ["as", "bs", "sig"] (f "matchList" [vr "as", vr "bs", vr "sig"])
  , gRule "matchList" "Nil" [] ["bs", "sig"] (f "matchListNil" [vr "bs", vr "sig"])
  , gRule "matchListNil" "Nil" [] ["sig"] (c "Some" [vr "sig"])
  , gRule "matchListNil" "Cons" ["b", "bs"] ["sig"] (c "None")
  , gRule "matchList" "Cons" ["a", "as"] ["bs", "sig"]
      (f "matchListCons" [vr "bs", vr "a", vr "as", vr "sig"])
  , gRule "matchListCons" "Nil" [] ["a", "as", "sig"] (c "None")
  , gRule "matchListCons" "Cons" ["b", "bs"] ["a", "as", "sig"]
      (f "matchListBind" [f "matchTm" [vr "a", vr "b", vr "sig"], vr "as", vr "bs"])
  , gRule "matchListBind" "None" [] ["as", "bs"] (c "None")
  , gRule "matchListBind" "Some" ["sig1"] ["as", "bs"] (f "matchList" [vr "as", vr "bs", vr "sig1"])

  , fRule "isRenaming" ["sig"] (f "isRenLoop" [vr "sig", c "Nil"])
  , gRule "isRenLoop" "Nil" [] ["seen"] (c "True")
  , gRule "isRenLoop" "Cons" ["kv", "rest"] ["seen"] (f "isRenPair" [vr "kv", vr "rest", vr "seen"])
  , gRule "isRenPair" "Pair" ["k", "u"] ["rest", "seen"] (f "isRenVal" [vr "u", vr "rest", vr "seen"])
  , gRule "isRenVal" "QApp" ["h", "as"] ["rest", "seen"] (c "False")
  , gRule "isRenVal" "QVar" ["y"] ["rest", "seen"]
      (f "isRenSeen" [f "containsName" [vr "seen", vr "y"], vr "y", vr "rest", vr "seen"])
  , gRule "isRenSeen" "True" [] ["y", "rest", "seen"] (c "False")
  , gRule "isRenSeen" "False" [] ["y", "rest", "seen"]
      (f "isRenLoop" [vr "rest", c "Cons" [vr "y", vr "seen"]])

  -- msg
  , gRule "findMsgPair" "Nil" [] ["a", "b"] (c "None")
  , gRule "findMsgPair" "Cons" ["tr", "trs"] ["a", "b"]
      (f "findMsgTriple" [vr "tr", vr "trs", vr "a", vr "b"])
  , gRule "findMsgTriple" "Triple" ["a1", "b1", "vn"] ["trs", "a", "b"]
      (f "findMsgBranch" [f "andB" [f "eqTm" [vr "a1", vr "a"], f "eqTm" [vr "b1", vr "b"]],
                          vr "vn", vr "trs", vr "a", vr "b"])
  , gRule "findMsgBranch" "True" [] ["vn", "trs", "a", "b"] (c "Some" [vr "vn"])
  , gRule "findMsgBranch" "False" [] ["vn", "trs", "a", "b"] (f "findMsgPair" [vr "trs", vr "a", vr "b"])

  , gRule "msgVar" "Pair" ["fr", "prs"] ["a", "b"]
      (f "msgVarFound" [f "findMsgPair" [vr "prs", vr "a", vr "b"], vr "fr", vr "prs", vr "a", vr "b"])
  , gRule "msgVarFound" "Some" ["vn"] ["fr", "prs", "a", "b"]
      (c "Pair" [c "QVar" [vr "vn"], c "Pair" [vr "fr", vr "prs"]])
  , gRule "msgVarFound" "None" [] ["fr", "prs", "a", "b"]
      (f "msgVarInc" [f "incNat" [vr "fr"], vr "fr", vr "prs", vr "a", vr "b"])
  , gRule "msgVarInc" "B1" ["q"] ["fr", "prs", "a", "b"]
      (c "Pair" [c "QVar" [c "GenV" [vr "fr"]],
                 c "Pair" [c "B1" [vr "q"], c "Cons" [c "Triple" [vr "a", vr "b", c "GenV" [vr "fr"]], vr "prs"]]])
  , gRule "msgVarInc" "B2" ["q"] ["fr", "prs", "a", "b"]
      (c "Pair" [c "QVar" [c "GenV" [vr "fr"]],
                 c "Pair" [c "B2" [vr "q"], c "Cons" [c "Triple" [vr "a", vr "b", c "GenV" [vr "fr"]], vr "prs"]]])

  , gRule "msgTm" "QVar" ["x"] ["b", "ms"] (f "msgTmVar" [vr "b", vr "x", vr "ms"])
  , gRule "msgTmVar" "QVar" ["y"] ["x", "ms"]
      (f "msgTmSameVar" [f "eqName" [vr "x", vr "y"], vr "x", vr "y", vr "ms"])
  , gRule "msgTmSameVar" "True" [] ["x", "y", "ms"] (c "Pair" [c "QVar" [vr "x"], vr "ms"])
  , gRule "msgTmSameVar" "False" [] ["x", "y", "ms"]
      (f "msgVar" [vr "ms", c "QVar" [vr "x"], c "QVar" [vr "y"]])
  , gRule "msgTmVar" "QApp" ["k", "bs"] ["x", "ms"]
      (f "msgVar" [vr "ms", c "QVar" [vr "x"], c "QApp" [vr "k", vr "bs"]])
  , gRule "msgTm" "QApp" ["h", "as"] ["b", "ms"] (f "msgTmApp" [vr "b", vr "h", vr "as", vr "ms"])
  , gRule "msgTmApp" "QVar" ["y"] ["h", "as", "ms"]
      (f "msgVar" [vr "ms", c "QApp" [vr "h", vr "as"], c "QVar" [vr "y"]])
  , gRule "msgTmApp" "QApp" ["k", "bs"] ["h", "as", "ms"]
      (f "msgTmAppEq" [f "andB" [f "eqHead" [vr "h", vr "k"], f "eqLen" [vr "as", vr "bs"]],
                       vr "h", vr "as", vr "k", vr "bs", vr "ms"])
  , gRule "msgTmAppEq" "False" [] ["h", "as", "k", "bs", "ms"]
      (f "msgVar" [vr "ms", c "QApp" [vr "h", vr "as"], c "QApp" [vr "k", vr "bs"]])
  , gRule "msgTmAppEq" "True" [] ["h", "as", "k", "bs", "ms"]
      (f "msgTmAppWrap" [f "msgList" [vr "as", vr "bs", vr "ms"], vr "h"])
  , gRule "msgTmAppWrap" "Pair" ["cs", "ms1"] ["h"]
      (c "Pair" [c "QApp" [vr "h", vr "cs"], vr "ms1"])

  , gRule "msgList" "Nil" [] ["bs", "ms"] (c "Pair" [c "Nil", vr "ms"])
  , gRule "msgList" "Cons" ["a", "as"] ["bs", "ms"] (f "msgListCons" [vr "bs", vr "a", vr "as", vr "ms"])
  , gRule "msgListCons" "Nil" [] ["a", "as", "ms"] (c "Pair" [c "Nil", vr "ms"])
  , gRule "msgListCons" "Cons" ["b", "bs"] ["a", "as", "ms"]
      (f "msgListStep1" [f "msgTm" [vr "a", vr "b", vr "ms"], vr "as", vr "bs"])
  , gRule "msgListStep1" "Pair" ["c0", "ms1"] ["as", "bs"]
      (f "msgListStep2" [f "msgList" [vr "as", vr "bs", vr "ms1"], vr "c0"])
  , gRule "msgListStep2" "Pair" ["cs", "ms2"] ["c0"]
      (c "Pair" [c "Cons" [vr "c0", vr "cs"], vr "ms2"])

  , gRule "pairsLeft" "Nil" [] [] (c "Nil")
  , gRule "pairsLeft" "Cons" ["tr", "trs"] [] (f "pairsLeftOne" [vr "tr", vr "trs"])
  , gRule "pairsLeftOne" "Triple" ["a1", "b1", "vn"] ["trs"]
      (f "consList" [f "pairsLeft" [vr "trs"], c "Pair" [vr "vn", vr "a1"]])

  , fRule "msg" ["a", "b", "n"] (f "msgUnpack1" [f "msgTm" [vr "a", vr "b", c "Pair" [vr "n", c "Nil"]]])
  , gRule "msgUnpack1" "Pair" ["g", "ms"] [] (f "msgUnpack2" [vr "ms", vr "g"])
  , gRule "msgUnpack2" "Pair" ["fr1", "prs"] ["g"]
      (f "msgUnpack3" [f "pairsLeft" [vr "prs"], vr "g", vr "fr1"])
  , gRule "msgUnpack3" "Nil" [] ["g", "fr1"] (c "Triple" [vr "g", c "Nil", vr "fr1"])
  , gRule "msgUnpack3" "Cons" ["kv", "kvs"] ["g", "fr1"]
      (c "Triple" [vr "g", c "Cons" [vr "kv", vr "kvs"], vr "fr1"])

  -- 7. Process tree, folding, rollback, and supercompile
  , gRule "findFold" "Nil" [] ["t", "glob"] (c "None")
  , gRule "findFold" "Cons" ["ent", "rest"] ["t", "glob"]
      (f "findFoldEnt" [vr "ent", vr "rest", vr "t", vr "glob"])
  , gRule "findFoldEnt" "Entry" ["eid", "eterm", "efn", "eparams", "eglob"] ["rest", "t", "glob"]
      (f "findFoldMatch"
        [f "matchTm" [vr "eterm", vr "t", c "Nil"],
         c "Entry" [vr "eid", vr "eterm", vr "efn", vr "eparams", vr "eglob"],
         vr "eglob", vr "rest", vr "t", vr "glob"])
  , gRule "findFoldMatch" "None" [] ["ent", "eglob", "rest", "t", "glob"]
      (f "findFold" [vr "rest", vr "t", vr "glob"])
  , gRule "findFoldMatch" "Some" ["theta"] ["ent", "eglob", "rest", "t", "glob"]
      (f "findFoldOk"
        [f "orB" [f "andB" [vr "glob", vr "eglob"], f "isRenaming" [vr "theta"]],
         vr "ent", vr "theta", vr "rest", vr "t", vr "glob"])
  , gRule "findFoldOk" "True" [] ["ent", "theta", "rest", "t", "glob"]
      (c "Some" [c "Pair" [vr "ent", vr "theta"]])
  , gRule "findFoldOk" "False" [] ["ent", "theta", "rest", "t", "glob"]
      (f "findFold" [vr "rest", vr "t", vr "glob"])

  , gRule "findWhistle" "Nil" [] ["t"] (c "None")
  , gRule "findWhistle" "Cons" ["ent", "rest"] ["t"]
      (f "findWhistleEnt" [vr "ent", vr "rest", vr "t"])
  , gRule "findWhistleEnt" "Entry" ["eid", "eterm", "efn", "eparams", "eglob"] ["rest", "t"]
      (f "findWhistleOk"
        [f "andB" [vr "eglob", f "embed" [vr "eterm", vr "t"]],
         c "Entry" [vr "eid", vr "eterm", vr "efn", vr "eparams", vr "eglob"],
         vr "rest", vr "t"])
  , gRule "findWhistleOk" "True" [] ["ent", "rest", "t"] (c "Some" [vr "ent"])
  , gRule "findWhistleOk" "False" [] ["ent", "rest", "t"] (f "findWhistle" [vr "rest", vr "t"])

  , gRule "stepIsGlobal" "SCase" ["x", "alts"] [] (c "True")
  , gRule "stepIsGlobal" "SIfEq" ["x", "b", "th", "el"] [] (c "True")
  , gRule "stepIsGlobal" "STrans" ["t"] [] (c "False")
  , gRule "stepIsGlobal" "SStop" [] [] (c "False")
  , gRule "stepIsGlobal" "SStuck" [] [] (c "False")
  , gRule "stepIsGlobal" "SDecomp" ["cn", "as"] [] (c "False")

  , gRule "stepIsLive" "STrans" ["t"] [] (c "True")
  , gRule "stepIsLive" "SCase" ["x", "alts"] [] (c "True")
  , gRule "stepIsLive" "SIfEq" ["x", "b", "th", "el"] [] (c "True")
  , gRule "stepIsLive" "SStop" [] [] (c "False")
  , gRule "stepIsLive" "SStuck" [] [] (c "False")
  , gRule "stepIsLive" "SDecomp" ["cn", "as"] [] (c "False")

  -- sc and monadic list helpers
  , fRule "sc" ["p", "fuel", "hist", "t", "st"]
      (f "scFuel" [f "stepNat" [vr "fuel"], vr "p", vr "hist", vr "t", vr "st"])
  , gRule "scFuel" "None" [] ["p", "hist", "t", "st"] (c "RFuel")
  , gRule "scFuel" "Some" ["n"] ["p", "hist", "t", "st"]
      (f "scTm" [vr "t", vr "p", vr "n", vr "hist", vr "st"])
  , gRule "scTm" "QVar" ["x"] ["p", "n", "hist", "st"] (c "ROk" [c "QVar" [vr "x"], vr "st"])
  , gRule "scTm" "QApp" ["hd", "targs"] ["p", "n", "hist", "st"]
      (f "scHead" [vr "hd", vr "targs", vr "p", vr "n", vr "hist", vr "st"])

  , gRule "scHead" "HCon" ["cn"] ["targs", "p", "n", "hist", "st"]
      (f "scConDone" [f "scMapTm" [vr "targs", vr "p", vr "n", vr "hist", vr "st"], vr "cn"])
  , gRule "scConDone" "RFuel" [] ["cn"] (c "RFuel")
  , gRule "scConDone" "RRollback" ["id", "g", "th", "fr"] ["cn"]
      (c "RRollback" [vr "id", vr "g", vr "th", vr "fr"])
  , gRule "scConDone" "ROk" ["ras", "st1"] ["cn"]
      (c "ROk" [c "QApp" [c "HCon" [vr "cn"], vr "ras"], vr "st1"])

  , gRule "scMapTm" "Nil" [] ["p", "n", "hist", "st"] (c "ROk" [c "Nil", vr "st"])
  , gRule "scMapTm" "Cons" ["a", "as"] ["p", "n", "hist", "st"]
      (f "scMapTm1" [f "sc" [vr "p", vr "n", vr "hist", vr "a", vr "st"], vr "as", vr "p", vr "n", vr "hist"])
  , gRule "scMapTm1" "RFuel" [] ["as", "p", "n", "hist"] (c "RFuel")
  , gRule "scMapTm1" "RRollback" ["id", "g", "th", "fr"] ["as", "p", "n", "hist"]
      (c "RRollback" [vr "id", vr "g", vr "th", vr "fr"])
  , gRule "scMapTm1" "ROk" ["ra", "st1"] ["as", "p", "n", "hist"]
      (f "scMapTm2" [f "scMapTm" [vr "as", vr "p", vr "n", vr "hist", vr "st1"], vr "ra"])
  , gRule "scMapTm2" "RFuel" [] ["ra"] (c "RFuel")
  , gRule "scMapTm2" "RRollback" ["id", "g", "th", "fr"] ["ra"]
      (c "RRollback" [vr "id", vr "g", vr "th", vr "fr"])
  , gRule "scMapTm2" "ROk" ["ras", "st2"] ["ra"]
      (c "ROk" [c "Cons" [vr "ra", vr "ras"], vr "st2"])

  , gRule "scHead" "HFn" ["fn"] ["targs", "p", "n", "hist", "st"]
      (f "scActive" [vr "st", c "HFn" [vr "fn"], vr "targs", vr "p", vr "n", vr "hist"])
  , gRule "scHead" "HIf" [] ["targs", "p", "n", "hist", "st"]
      (f "scActive" [vr "st", c "HIf", vr "targs", vr "p", vr "n", vr "hist"])

  , gRule "scActive" "St" ["fr", "defs", "used"] ["hd", "targs", "p", "n", "hist"]
      (f "scActiveK" [f "incNat" [vr "fr"], vr "fr", vr "defs", vr "used", vr "hd", vr "targs", vr "p", vr "n", vr "hist"])
  , gRule "scActiveK" "B1" ["q"] ["k", "defs", "used", "hd", "targs", "p", "n", "hist"]
      (f "scActiveSz" [f "tmSize" [c "QApp" [vr "hd", vr "targs"]],
                       vr "k", c "St" [c "B1" [vr "q"], vr "defs", vr "used"],
                       vr "hd", vr "targs", vr "p", vr "n", vr "hist"])
  , gRule "scActiveK" "B2" ["q"] ["k", "defs", "used", "hd", "targs", "p", "n", "hist"]
      (f "scActiveSz" [f "tmSize" [c "QApp" [vr "hd", vr "targs"]],
                       vr "k", c "St" [c "B2" [vr "q"], vr "defs", vr "used"],
                       vr "hd", vr "targs", vr "p", vr "n", vr "hist"])
  , gRule "scActiveSz" "BZ" [] ["k", "st1", "hd", "targs", "p", "n", "hist"]
      (f "scAfterDrive" [f "drive" [vr "p", vr "k", c "BZ", c "QApp" [vr "hd", vr "targs"]],
                         vr "st1", vr "hd", vr "targs", vr "p", vr "n", vr "hist"])
  , gRule "scActiveSz" "B1" ["q"] ["k", "st1", "hd", "targs", "p", "n", "hist"]
      (f "scAfterDrive" [f "drive" [vr "p", vr "k", c "B1" [vr "q"], c "QApp" [vr "hd", vr "targs"]],
                         vr "st1", vr "hd", vr "targs", vr "p", vr "n", vr "hist"])
  , gRule "scActiveSz" "B2" ["q"] ["k", "st1", "hd", "targs", "p", "n", "hist"]
      (f "scAfterDrive" [f "drive" [vr "p", vr "k", c "B2" [vr "q"], c "QApp" [vr "hd", vr "targs"]],
                         vr "st1", vr "hd", vr "targs", vr "p", vr "n", vr "hist"])

  , fRule "scAfterDrive" ["step", "st1", "hd", "targs", "p", "n", "hist"]
      (f "scCheckLive" [f "stepIsLive" [vr "step"], vr "step", vr "st1", vr "hd", vr "targs", vr "p", vr "n", vr "hist"])
  , gRule "scCheckLive" "False" [] ["step", "st1", "hd", "targs", "p", "n", "hist"]
      (c "ROk" [c "QApp" [vr "hd", vr "targs"], vr "st1"])
  , gRule "scCheckLive" "True" [] ["step", "st1", "hd", "targs", "p", "n", "hist"]
      (f "scWithGlob" [f "stepIsGlobal" [vr "step"], vr "step", vr "st1", vr "hd", vr "targs", vr "p", vr "n", vr "hist"])
  , gRule "scWithGlob" "True" [] ["step", "st1", "hd", "targs", "p", "n", "hist"]
      (f "scTryFold" [f "findFold" [vr "hist", c "QApp" [vr "hd", vr "targs"], c "True"],
                      c "True", vr "step", vr "st1", vr "hd", vr "targs", vr "p", vr "n", vr "hist"])
  , gRule "scWithGlob" "False" [] ["step", "st1", "hd", "targs", "p", "n", "hist"]
      (f "scTryFold" [f "findFold" [vr "hist", c "QApp" [vr "hd", vr "targs"], c "False"],
                      c "False", vr "step", vr "st1", vr "hd", vr "targs", vr "p", vr "n", vr "hist"])

  -- Fold hit
  , gRule "scTryFold" "Some" ["hit"] ["glob", "step", "st1", "hd", "targs", "p", "n", "hist"]
      (f "scDoFoldPair" [vr "hit", vr "st1", vr "p", vr "n", vr "hist"])
  , gRule "scDoFoldPair" "Pair" ["ent", "theta"] ["st1", "p", "n", "hist"]
      (f "scDoFoldEnt" [vr "ent", vr "theta", vr "st1", vr "p", vr "n", vr "hist"])
  , gRule "scDoFoldEnt" "Entry" ["eid", "eterm", "efn", "eparams", "eglob"] ["theta", "st1", "p", "n", "hist"]
      (f "scDoFoldSt" [vr "st1", vr "eid", vr "efn", vr "eparams", vr "theta", vr "p", vr "n", vr "hist"])
  , gRule "scDoFoldSt" "St" ["fr", "defs", "used"] ["eid", "efn", "eparams", "theta", "p", "n", "hist"]
      (f "scDoFoldDone"
        [f "scFoldArgs" [vr "eparams", vr "theta", vr "p", vr "n", vr "hist",
                         c "St" [vr "fr", vr "defs", c "Cons" [vr "eid", vr "used"]]],
         vr "efn"])
  , gRule "scDoFoldDone" "RFuel" [] ["efn"] (c "RFuel")
  , gRule "scDoFoldDone" "RRollback" ["id", "g", "th", "fr"] ["efn"]
      (c "RRollback" [vr "id", vr "g", vr "th", vr "fr"])
  , gRule "scDoFoldDone" "ROk" ["rargs", "st2"] ["efn"]
      (c "ROk" [c "QApp" [c "HFn" [vr "efn"], vr "rargs"], vr "st2"])

  , gRule "scFoldArgs" "Nil" [] ["theta", "p", "n", "hist", "st"] (c "ROk" [c "Nil", vr "st"])
  , gRule "scFoldArgs" "Cons" ["x", "xs"] ["theta", "p", "n", "hist", "st"]
      (f "scFoldArgLookup" [f "lookupSubst" [vr "theta", vr "x"], vr "xs", vr "theta", vr "p", vr "n", vr "hist", vr "st"])
  , gRule "scFoldArgLookup" "QVar" ["y"] ["xs", "theta", "p", "n", "hist", "st"]
      (f "scFoldArgStep" [f "sc" [vr "p", vr "n", vr "hist", c "QVar" [vr "y"], vr "st"],
                          vr "xs", vr "theta", vr "p", vr "n", vr "hist"])
  , gRule "scFoldArgLookup" "QApp" ["h", "as"] ["xs", "theta", "p", "n", "hist", "st"]
      (f "scFoldArgStep" [f "sc" [vr "p", vr "n", vr "hist", c "QApp" [vr "h", vr "as"], vr "st"],
                          vr "xs", vr "theta", vr "p", vr "n", vr "hist"])
  , gRule "scFoldArgStep" "RFuel" [] ["xs", "theta", "p", "n", "hist"] (c "RFuel")
  , gRule "scFoldArgStep" "RRollback" ["id", "g", "th", "fr"] ["xs", "theta", "p", "n", "hist"]
      (c "RRollback" [vr "id", vr "g", vr "th", vr "fr"])
  , gRule "scFoldArgStep" "ROk" ["rx", "st1"] ["xs", "theta", "p", "n", "hist"]
      (f "scMapTm2" [f "scFoldArgs" [vr "xs", vr "theta", vr "p", vr "n", vr "hist", vr "st1"], vr "rx"])

  -- No fold -> check whistle if global
  , gRule "scTryFold" "None" [] ["glob", "step", "st1", "hd", "targs", "p", "n", "hist"]
      (f "scWhistleGate" [vr "glob", vr "step", vr "st1", vr "hd", vr "targs", vr "p", vr "n", vr "hist"])
  , gRule "scWhistleGate" "False" [] ["step", "st1", "hd", "targs", "p", "n", "hist"]
      (f "scTryWhistle" [c "None", c "False", vr "step", vr "st1", vr "hd", vr "targs", vr "p", vr "n", vr "hist"])
  , gRule "scWhistleGate" "True" [] ["step", "st1", "hd", "targs", "p", "n", "hist"]
      (f "scTryWhistle" [f "findWhistle" [vr "hist", c "QApp" [vr "hd", vr "targs"]],
                         c "True", vr "step", vr "st1", vr "hd", vr "targs", vr "p", vr "n", vr "hist"])

  , gRule "scTryWhistle" "Some" ["ent"] ["glob", "step", "st1", "hd", "targs", "p", "n", "hist"]
      (f "scOnWhistleEnt" [vr "ent", vr "st1", vr "hd", vr "targs", vr "p", vr "n", vr "hist"])
  , gRule "scOnWhistleEnt" "Entry" ["eid", "eterm", "efn", "eparams", "eglob"] ["st1", "hd", "targs", "p", "n", "hist"]
      (f "scOnWhistleSt" [vr "st1", vr "eid", vr "eterm", vr "hd", vr "targs", vr "p", vr "n", vr "hist"])
  , gRule "scOnWhistleSt" "St" ["fr", "defs", "used"] ["eid", "eterm", "hd", "targs", "p", "n", "hist"]
      (f "scOnMsg" [f "msg" [vr "eterm", c "QApp" [vr "hd", vr "targs"], vr "fr"],
                    vr "eid", c "St" [vr "fr", vr "defs", vr "used"], vr "hd", vr "targs", vr "p", vr "n", vr "hist"])
  , gRule "scOnMsg" "Triple" ["g", "thetaA", "fr1"] ["eid", "st1", "hd", "targs", "p", "n", "hist"]
      (f "scOnMsgG" [vr "g", vr "thetaA", vr "fr1", vr "eid", vr "st1", vr "hd", vr "targs", vr "p", vr "n", vr "hist"])
  , gRule "scOnMsgG" "QApp" ["gh", "gas"] ["thetaA", "fr1", "eid", "st1", "hd", "targs", "p", "n", "hist"]
      (c "RRollback" [vr "eid", c "QApp" [vr "gh", vr "gas"], vr "thetaA", vr "fr1"])
  , gRule "scOnMsgG" "QVar" ["gx"] ["thetaA", "fr1", "eid", "st1", "hd", "targs", "p", "n", "hist"]
      (f "scSplitSt" [vr "st1", vr "hd", vr "targs", vr "p", vr "n", vr "hist"])

  , gRule "scSplitSt" "St" ["base", "defs", "used"] ["hd", "targs", "p", "n", "hist"]
      (f "scSplitInc" [f "incNat" [vr "base"], vr "base", vr "defs", vr "used", vr "hd", vr "targs", vr "p", vr "n", vr "hist"])
  , gRule "scSplitInc" "B1" ["q"] ["base", "defs", "used", "hd", "targs", "p", "n", "hist"]
      (f "scSplitVs" [f "mkSplVars" [vr "targs", vr "base", c "BZ"],
                      c "St" [c "B1" [vr "q"], vr "defs", vr "used"], vr "hd", vr "targs", vr "p", vr "n", vr "hist"])
  , gRule "scSplitInc" "B2" ["q"] ["base", "defs", "used", "hd", "targs", "p", "n", "hist"]
      (f "scSplitVs" [f "mkSplVars" [vr "targs", vr "base", c "BZ"],
                      c "St" [c "B2" [vr "q"], vr "defs", vr "used"], vr "hd", vr "targs", vr "p", vr "n", vr "hist"])
  , gRule "scSplitVs" "Nil" [] ["stSp", "hd", "targs", "p", "n", "hist"]
      (f "scSplitHeadDone" [f "sc" [vr "p", vr "n", vr "hist", c "QApp" [vr "hd", c "Nil"], vr "stSp"],
                            c "Nil", vr "targs", vr "p", vr "n", vr "hist"])
  , gRule "scSplitVs" "Cons" ["v0", "vs1"] ["stSp", "hd", "targs", "p", "n", "hist"]
      (f "scSplitVms" [f "mapQVar" [c "Cons" [vr "v0", vr "vs1"]],
                       c "Cons" [vr "v0", vr "vs1"], vr "stSp", vr "hd", vr "targs", vr "p", vr "n", vr "hist"])
  , gRule "scSplitVms" "Nil" [] ["vs", "stSp", "hd", "targs", "p", "n", "hist"]
      (f "scSplitHeadDone" [f "sc" [vr "p", vr "n", vr "hist", c "QApp" [vr "hd", c "Nil"], vr "stSp"],
                            vr "vs", vr "targs", vr "p", vr "n", vr "hist"])
  , gRule "scSplitVms" "Cons" ["vm0", "vms1"] ["vs", "stSp", "hd", "targs", "p", "n", "hist"]
      (f "scSplitHeadDone" [f "sc" [vr "p", vr "n", vr "hist", c "QApp" [vr "hd", c "Cons" [vr "vm0", vr "vms1"]], vr "stSp"],
                            vr "vs", vr "targs", vr "p", vr "n", vr "hist"])
  , gRule "scSplitHeadDone" "RFuel" [] ["vs", "targs", "p", "n", "hist"] (c "RFuel")
  , gRule "scSplitHeadDone" "RRollback" ["id", "g", "th", "fr"] ["vs", "targs", "p", "n", "hist"]
      (c "RRollback" [vr "id", vr "g", vr "th", vr "fr"])
  , gRule "scSplitHeadDone" "ROk" ["r", "stR"] ["vs", "targs", "p", "n", "hist"]
      (f "scSplitArgsDone" [f "scMapTm" [vr "targs", vr "p", vr "n", vr "hist", vr "stR"], vr "r", vr "vs"])
  , gRule "scSplitArgsDone" "RFuel" [] ["r", "vs"] (c "RFuel")
  , gRule "scSplitArgsDone" "RRollback" ["id", "g", "th", "fr"] ["r", "vs"]
      (c "RRollback" [vr "id", vr "g", vr "th", vr "fr"])
  , gRule "scSplitArgsDone" "ROk" ["rs", "stRs"] ["r", "vs"]
      (f "scSubstZip" [f "zipLists" [vr "vs", vr "rs"], vr "r", vr "stRs"])
  , gRule "scSubstZip" "Nil" [] ["r", "stRs"]
      (f "scWrapSubstOk" [f "substTm" [vr "r", c "Nil"], vr "stRs"])
  , gRule "scSubstZip" "Cons" ["kv", "kvs"] ["r", "stRs"]
      (f "scWrapSubstOk" [f "substTm" [vr "r", c "Cons" [vr "kv", vr "kvs"]], vr "stRs"])
  , gRule "scWrapSubstOk" "QVar" ["x"] ["stRs"] (c "ROk" [c "QVar" [vr "x"], vr "stRs"])
  , gRule "scWrapSubstOk" "QApp" ["h", "as"] ["stRs"] (c "ROk" [c "QApp" [vr "h", vr "as"], vr "stRs"])

  -- Whistle silent -> allocate id, compute fv, run step under tryCatch
  , gRule "scTryWhistle" "None" [] ["glob", "step", "st1", "hd", "targs", "p", "n", "hist"]
      (f "scAllocId" [vr "st1", vr "glob", vr "step", c "QApp" [vr "hd", vr "targs"], vr "p", vr "n", vr "hist"])
  , gRule "scAllocId" "St" ["id", "defs", "used"] ["glob", "step", "t", "p", "n", "hist"]
      (f "scAllocInc" [f "incNat" [vr "id"], vr "id", vr "defs", vr "used", vr "glob", vr "step", vr "t", vr "p", vr "n", vr "hist"])
  , gRule "scAllocInc" "B1" ["q"] ["id", "defs", "used", "glob", "step", "t", "p", "n", "hist"]
      (f "scWithFv" [f "tmFv" [vr "t"], vr "id", c "St" [c "B1" [vr "q"], vr "defs", vr "used"],
                     vr "glob", vr "step", vr "t", vr "p", vr "n", vr "hist"])
  , gRule "scAllocInc" "B2" ["q"] ["id", "defs", "used", "glob", "step", "t", "p", "n", "hist"]
      (f "scWithFv" [f "tmFv" [vr "t"], vr "id", c "St" [c "B2" [vr "q"], vr "defs", vr "used"],
                     vr "glob", vr "step", vr "t", vr "p", vr "n", vr "hist"])
  , gRule "scWithFv" "Nil" [] ["id", "st2", "glob", "step", "t", "p", "n", "hist"]
      (f "scCatch" [f "scRunStep" [vr "step", vr "id", c "Nil", vr "glob", vr "t", vr "p", vr "n", vr "hist", vr "st2"],
                    vr "id", vr "p", vr "n", vr "hist", vr "st2"])
  , gRule "scWithFv" "Cons" ["x0", "xs1"] ["id", "st2", "glob", "step", "t", "p", "n", "hist"]
      (f "scCatch" [f "scRunStep" [vr "step", vr "id", c "Cons" [vr "x0", vr "xs1"], vr "glob", vr "t", vr "p", vr "n", vr "hist", vr "st2"],
                    vr "id", vr "p", vr "n", vr "hist", vr "st2"])

  -- scRunStep
  , gRule "scRunStep" "SStop" [] ["id", "xs", "glob", "t", "p", "n", "hist", "st2"] (c "ROk" [vr "t", vr "st2"])
  , gRule "scRunStep" "SStuck" [] ["id", "xs", "glob", "t", "p", "n", "hist", "st2"] (c "ROk" [vr "t", vr "st2"])
  , gRule "scRunStep" "SDecomp" ["cn", "as"] ["id", "xs", "glob", "t", "p", "n", "hist", "st2"] (c "ROk" [vr "t", vr "st2"])

  , gRule "scRunStep" "STrans" ["t1"] ["id", "xs", "glob", "t", "p", "n", "hist", "st2"]
      (f "scFinishF"
        [f "sc" [vr "p", vr "n",
                 c "Cons" [c "Entry" [vr "id", vr "t", c "FnF" [vr "id"], vr "xs", vr "glob"], vr "hist"],
                 vr "t1", vr "st2"],
         vr "id", vr "xs"])
  , gRule "scFinishF" "RFuel" [] ["id", "xs"] (c "RFuel")
  , gRule "scFinishF" "RRollback" ["rid", "g", "th", "fr"] ["id", "xs"]
      (c "RRollback" [vr "rid", vr "g", vr "th", vr "fr"])
  , gRule "scFinishF" "ROk" ["r", "st3"] ["id", "xs"]
      (f "scFinishFSt" [vr "st3", vr "r", vr "id", vr "xs"])
  , gRule "scFinishFSt" "St" ["fr", "defs", "used"] ["r", "id", "xs"]
      (f "scFinishFUsed" [f "containsNat" [vr "used", vr "id"],
                          vr "r", vr "id", vr "xs", vr "fr", vr "defs", vr "used"])
  , gRule "scFinishFUsed" "False" [] ["r", "id", "xs", "fr", "defs", "used"]
      (c "ROk" [vr "r", c "St" [vr "fr", vr "defs", vr "used"]])
  , gRule "scFinishFUsed" "True" [] ["r", "id", "xs", "fr", "defs", "used"]
      (f "scEmitFCall" [f "mapQVar" [vr "xs"], vr "r", vr "id", vr "xs", vr "fr", vr "defs", vr "used"])
  , gRule "scEmitFCall" "Nil" [] ["r", "id", "xs", "fr", "defs", "used"]
      (c "ROk" [c "QApp" [c "HFn" [c "FnF" [vr "id"]], c "Nil"],
                c "St" [vr "fr", c "Cons" [c "QRule" [c "FnF" [vr "id"], c "None", vr "xs", vr "r"], vr "defs"], vr "used"]])
  , gRule "scEmitFCall" "Cons" ["v0", "vs1"] ["r", "id", "xs", "fr", "defs", "used"]
      (c "ROk" [c "QApp" [c "HFn" [c "FnF" [vr "id"]], c "Cons" [vr "v0", vr "vs1"]],
                c "St" [vr "fr", c "Cons" [c "QRule" [c "FnF" [vr "id"], c "None", vr "xs", vr "r"], vr "defs"], vr "used"]])

  , gRule "scRunStep" "SIfEq" ["x", "b", "th", "el"] ["id", "xs", "glob", "t", "p", "n", "hist", "st2"]
      (f "scIfBranch1"
        [f "sc" [vr "p", vr "n",
                 c "Cons" [c "Entry" [vr "id", vr "t", c "FnF" [vr "id"], vr "xs", vr "glob"], vr "hist"],
                 vr "th", vr "st2"],
         vr "x", vr "b", vr "el", vr "id", vr "xs",
         c "Cons" [c "Entry" [vr "id", vr "t", c "FnF" [vr "id"], vr "xs", vr "glob"], vr "hist"],
         vr "p", vr "n"])
  , gRule "scIfBranch1" "RFuel" [] ["x", "b", "el", "id", "xs", "hist1", "p", "n"] (c "RFuel")
  , gRule "scIfBranch1" "RRollback" ["rid", "g", "th", "fr"] ["x", "b", "el", "id", "xs", "hist1", "p", "n"]
      (c "RRollback" [vr "rid", vr "g", vr "th", vr "fr"])
  , gRule "scIfBranch1" "ROk" ["r1", "stA"] ["x", "b", "el", "id", "xs", "hist1", "p", "n"]
      (f "scIfBranch2"
        [f "sc" [vr "p", vr "n", vr "hist1", vr "el", vr "stA"],
         vr "r1", vr "x", vr "b", vr "id", vr "xs"])
  , gRule "scIfBranch2" "RFuel" [] ["r1", "x", "b", "id", "xs"] (c "RFuel")
  , gRule "scIfBranch2" "RRollback" ["rid", "g", "th", "fr"] ["r1", "x", "b", "id", "xs"]
      (c "RRollback" [vr "rid", vr "g", vr "th", vr "fr"])
  , gRule "scIfBranch2" "ROk" ["r2", "stB"] ["r1", "x", "b", "id", "xs"]
      (f "scFinishFSt"
        [vr "stB",
         c "QApp" [c "HIf", c "Cons" [c "QVar" [vr "x"], c "Cons" [vr "b", c "Cons" [vr "r1", c "Cons" [vr "r2", c "Nil"]]]]],
         vr "id", vr "xs"])

  , gRule "scRunStep" "SCase" ["x", "alts"] ["id", "xs", "glob", "t", "p", "n", "hist", "st2"]
      (f "scCaseOthers" [f "filterNotName" [vr "xs", vr "x"],
                         vr "x", vr "alts", vr "id", vr "glob", vr "t", vr "p", vr "n", vr "hist", vr "st2"])
  , gRule "scCaseOthers" "Nil" [] ["x", "alts", "id", "glob", "t", "p", "n", "hist", "st2"]
      (f "scCaseDone"
        [f "scCaseAlts" [vr "alts", c "FnG" [vr "id"], c "Nil", vr "p", vr "n",
                         c "Cons" [c "Entry" [vr "id", vr "t", c "FnG" [vr "id"], c "Cons" [vr "x", c "Nil"], vr "glob"], vr "hist"],
                         vr "st2"],
         vr "id", vr "x", c "Nil"])
  , gRule "scCaseOthers" "Cons" ["o0", "os1"] ["x", "alts", "id", "glob", "t", "p", "n", "hist", "st2"]
      (f "scCaseDone"
        [f "scCaseAlts" [vr "alts", c "FnG" [vr "id"], c "Cons" [vr "o0", vr "os1"], vr "p", vr "n",
                         c "Cons" [c "Entry" [vr "id", vr "t", c "FnG" [vr "id"], c "Cons" [vr "x", c "Cons" [vr "o0", vr "os1"]], vr "glob"], vr "hist"],
                         vr "st2"],
         vr "id", vr "x", c "Cons" [vr "o0", vr "os1"]])

  , gRule "scCaseAlts" "Nil" [] ["gname", "others", "p", "n", "hist1", "st"]
      (c "ROk" [c "Unit", vr "st"])
  , gRule "scCaseAlts" "Cons" ["alt", "alts"] ["gname", "others", "p", "n", "hist1", "st"]
      (f "scCaseAltOne" [vr "alt", vr "alts", vr "gname", vr "others", vr "p", vr "n", vr "hist1", vr "st"])
  , gRule "scCaseAltOne" "Triple" ["cn", "ys", "ta"] ["alts", "gname", "others", "p", "n", "hist1", "st"]
      (f "scCaseAltRes" [f "sc" [vr "p", vr "n", vr "hist1", vr "ta", vr "st"],
                         vr "cn", vr "ys", vr "alts", vr "gname", vr "others", vr "p", vr "n", vr "hist1"])
  , gRule "scCaseAltRes" "RFuel" [] ["cn", "ys", "alts", "gname", "others", "p", "n", "hist1"] (c "RFuel")
  , gRule "scCaseAltRes" "RRollback" ["rid", "g", "th", "fr"] ["cn", "ys", "alts", "gname", "others", "p", "n", "hist1"]
      (c "RRollback" [vr "rid", vr "g", vr "th", vr "fr"])
  , gRule "scCaseAltRes" "ROk" ["r", "stA"] ["cn", "ys", "alts", "gname", "others", "p", "n", "hist1"]
      (f "scCaseAltEmit" [vr "stA", vr "r", vr "cn", vr "ys", vr "alts", vr "gname", vr "others", vr "p", vr "n", vr "hist1"])
  , gRule "scCaseAltEmit" "St" ["fr", "defs", "used"] ["r", "cn", "ys", "alts", "gname", "others", "p", "n", "hist1"]
      (f "scCaseAlts"
        [vr "alts", vr "gname", vr "others", vr "p", vr "n", vr "hist1",
         c "St" [vr "fr",
                 c "Cons" [c "QRule" [vr "gname", c "Some" [c "Pair" [vr "cn", vr "ys"]], vr "others", vr "r"], vr "defs"],
                 vr "used"]])

  , gRule "scCaseDone" "RFuel" [] ["id", "x", "others"] (c "RFuel")
  , gRule "scCaseDone" "RRollback" ["rid", "g", "th", "fr"] ["id", "x", "others"]
      (c "RRollback" [vr "rid", vr "g", vr "th", vr "fr"])
  , gRule "scCaseDone" "ROk" ["u", "stEnd"] ["id", "x", "others"]
      (f "scCaseCall" [f "mapQVar" [vr "others"], vr "id", vr "x", vr "stEnd"])
  , gRule "scCaseCall" "Nil" [] ["id", "x", "stEnd"]
      (c "ROk" [c "QApp" [c "HFn" [c "FnG" [vr "id"]], c "Cons" [c "QVar" [vr "x"], c "Nil"]], vr "stEnd"])
  , gRule "scCaseCall" "Cons" ["v0", "vs1"] ["id", "x", "stEnd"]
      (c "ROk" [c "QApp" [c "HFn" [c "FnG" [vr "id"]], c "Cons" [c "QVar" [vr "x"], c "Cons" [vr "v0", vr "vs1"]]], vr "stEnd"])

  -- tryCatch rollback handler
  , gRule "scCatch" "ROk" ["r", "stEnd"] ["id", "p", "n", "hist", "st2"] (c "ROk" [vr "r", vr "stEnd"])
  , gRule "scCatch" "RFuel" [] ["id", "p", "n", "hist", "st2"] (c "RFuel")
  , gRule "scCatch" "RRollback" ["rid", "g", "theta", "fr1"] ["id", "p", "n", "hist", "st2"]
      (f "scCatchMatch" [f "eqNat" [vr "rid", vr "id"],
                         vr "rid", vr "g", vr "theta", vr "fr1", vr "p", vr "n", vr "hist", vr "st2"])
  , gRule "scCatchMatch" "False" [] ["rid", "g", "theta", "fr1", "p", "n", "hist", "st2"]
      (c "RRollback" [vr "rid", vr "g", vr "theta", vr "fr1"])
  , gRule "scCatchMatch" "True" [] ["rid", "g", "theta", "fr1", "p", "n", "hist", "st2"]
      (f "scCatchReset" [vr "st2", vr "g", vr "theta", vr "fr1", vr "p", vr "n", vr "hist"])
  , gRule "scCatchReset" "St" ["oldFr", "defs2", "used2"] ["g", "theta", "fr1", "p", "n", "hist"]
      (f "scCatchAfterG"
        [f "sc" [vr "p", vr "n", vr "hist", vr "g", c "St" [vr "fr1", vr "defs2", vr "used2"]],
         vr "theta", vr "p", vr "n", vr "hist"])
  , gRule "scCatchAfterG" "RFuel" [] ["theta", "p", "n", "hist"] (c "RFuel")
  , gRule "scCatchAfterG" "RRollback" ["rid", "g", "th", "fr"] ["theta", "p", "n", "hist"]
      (c "RRollback" [vr "rid", vr "g", vr "th", vr "fr"])
  , gRule "scCatchAfterG" "ROk" ["r", "stG"] ["theta", "p", "n", "hist"]
      (f "scCatchAfterTheta" [f "scMapSubst" [vr "theta", vr "p", vr "n", vr "hist", vr "stG"], vr "r"])
  , gRule "scCatchAfterTheta" "RFuel" [] ["r"] (c "RFuel")
  , gRule "scCatchAfterTheta" "RRollback" ["rid", "g", "th", "fr"] ["r"]
      (c "RRollback" [vr "rid", vr "g", vr "th", vr "fr"])
  , gRule "scCatchAfterTheta" "ROk" ["theta1", "stT"] ["r"]
      (f "scWrapSubstOk" [f "substTm" [vr "r", vr "theta1"], vr "stT"])

  , gRule "scMapSubst" "Nil" [] ["p", "n", "hist", "st"] (c "ROk" [c "Nil", vr "st"])
  , gRule "scMapSubst" "Cons" ["kv", "rest"] ["p", "n", "hist", "st"]
      (f "scMapSubstPair" [vr "kv", vr "rest", vr "p", vr "n", vr "hist", vr "st"])
  , gRule "scMapSubstPair" "Pair" ["vn", "u"] ["rest", "p", "n", "hist", "st"]
      (f "scMapSubst1" [f "sc" [vr "p", vr "n", vr "hist", vr "u", vr "st"],
                        vr "vn", vr "rest", vr "p", vr "n", vr "hist"])
  , gRule "scMapSubst1" "RFuel" [] ["vn", "rest", "p", "n", "hist"] (c "RFuel")
  , gRule "scMapSubst1" "RRollback" ["rid", "g", "th", "fr"] ["vn", "rest", "p", "n", "hist"]
      (c "RRollback" [vr "rid", vr "g", vr "th", vr "fr"])
  , gRule "scMapSubst1" "ROk" ["ru", "st1"] ["vn", "rest", "p", "n", "hist"]
      (f "scMapSubst2" [f "scMapSubst" [vr "rest", vr "p", vr "n", vr "hist", vr "st1"], vr "vn", vr "ru"])
  , gRule "scMapSubst2" "RFuel" [] ["vn", "ru"] (c "RFuel")
  , gRule "scMapSubst2" "RRollback" ["rid", "g", "th", "fr"] ["vn", "ru"]
      (c "RRollback" [vr "rid", vr "g", vr "th", vr "fr"])
  , gRule "scMapSubst2" "ROk" ["rest1", "st2"] ["vn", "ru"]
      (c "ROk" [c "Cons" [c "Pair" [vr "vn", vr "ru"], vr "rest1"], vr "st2"])

  -- Top-level entry point: `scSupercompile(fuel, qp, qt)`
  , fRule "scSupercompile" ["fuel", "qp", "qt"]
      (f "scTopFinish" [f "sc" [vr "qp", vr "fuel", c "Nil", vr "qt", c "St" [c "BZ", c "Nil", c "Nil"]]])
  , gRule "scTopFinish" "RFuel" [] [] (c "None")
  , gRule "scTopFinish" "RRollback" ["rid", "g", "th", "fr"] [] (c "None")
  , gRule "scTopFinish" "ROk" ["r", "stEnd"] [] (f "scTopSt" [vr "stEnd", vr "r"])
  , gRule "scTopSt" "St" ["fr", "defs", "used"] ["r"]
      (f "scTopDefs" [f "revList" [vr "defs"], vr "r"])
  , gRule "scTopDefs" "Nil" [] ["r"] (c "Some" [c "Pair" [c "Nil", vr "r"]])
  , gRule "scTopDefs" "Cons" ["d0", "ds1"] ["r"]
      (c "Some" [c "Pair" [c "Cons" [vr "d0", vr "ds1"], vr "r"]])
  ]

/-! ## Well-formedness and hygiene of `scCore` -/

theorem Tm.eq_of_beq : ∀ {a b : Tm}, (a == b) = true → a = b := by
  intro a
  exact Tm.rec
    (motive_1 := fun a => ∀ {b : Tm}, Tm.beq a b = true → a = b)
    (motive_2 := fun as => ∀ {bs : List Tm}, Tm.beqList as bs = true → as = bs)
    (fun x {b} h => by
      cases b with
      | var y => simp [Tm.beq] at h; rw [h]
      | app _ _ => cases h)
    (fun hd as ihas {b} h => by
      cases b with
      | var _ => cases h
      | app kd bs =>
        simp [Tm.beq] at h
        rcases h with ⟨hk, hbs⟩
        cases hd <;> cases kd <;> simp [reduceBEq] at hk
        all_goals (try subst hk); rw [ihas hbs])
    (fun {bs} h => by
      cases bs with
      | nil => rfl
      | cons _ _ => cases h)
    (fun a as iha ihas {bs} h => by
      cases bs with
      | nil => cases h
      | cons b bs =>
        simp [Tm.beqList] at h
        rcases h with ⟨hab, hbs⟩
        rw [iha hab, ihas hbs])
    a

def ruleBeq (r r' : Rule) : Bool :=
  r.name == r'.name && r.pat == r'.pat && r.params == r'.params && r.body == r'.body

theorem Rule.eq_of_ruleBeq {r r' : Rule} (h : ruleBeq r r' = true) : r = r' := by
  cases r; cases r'
  simp [ruleBeq, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hn, hp⟩, hps⟩, hb⟩
  have hb' : _ = _ := Tm.eq_of_beq hb
  subst hn hp hps hb'
  rfl

def checkNodup : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && checkNodup xs

theorem checkNodup_sound : ∀ {xs : List String}, checkNodup xs = true → xs.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    simp [checkNodup] at h
    exact List.nodup_cons.mpr ⟨h.1, checkNodup_sound h.2⟩

def checkWellFormed (p : Prog) : Bool :=
  p.all (fun r =>
    let bound := r.params ++ (r.pat.map (·.2)).getD []
    checkNodup bound && r.body.fv.all bound.contains) &&
  p.all (fun r =>
    p.all fun r' =>
      if r.name == r'.name then
        r.pat.isSome == r'.pat.isSome &&
        if r.pat.map (·.1) == r'.pat.map (·.1) then ruleBeq r r'
        else true
      else true)

theorem checkWellFormed_sound {p : Prog} (h : checkWellFormed p = true) : WellFormed p := by
  simp only [checkWellFormed, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · intro r hr
    have hr1 := h1 r hr
    refine ⟨checkNodup_sound hr1.1, ?_⟩
    intro x hx
    exact List.contains_iff_mem.mp (hr1.2 x hx)
  · intro r hr r' hr' hname
    have hrr := h2 r hr r' hr'
    have hnameB : (r.name == r'.name) = true := beq_iff_eq.mpr hname
    simp only [hnameB, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hrr
    refine ⟨hrr.1, ?_⟩
    intro hpat1
    have hrb := hrr.2
    simp only [hpat1, ↓reduceIte] at hrb
    exact Rule.eq_of_ruleBeq hrb

def checkHygienic (p : Prog) (t : Tm) : Bool :=
  t.names.all (fun x => !reserved x) &&
  p.all fun r =>
    !reserved r.name &&
    r.params.all (fun x => !reserved x) &&
    r.body.names.all (fun x => !reserved x) &&
    match r.pat with
    | none => true
    | some (_, ys) => ys.all (fun y => !reserved y)

theorem checkHygienic_sound {p : Prog} {t : Tm} (h : checkHygienic p t = true) : Hygienic p t := by
  simp only [checkHygienic, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨ht, hp⟩
  refine ⟨?_, ?_⟩
  · intro x hx
    simpa using ht x hx
  · intro r hr
    have hpr := hp r hr
    rcases hpr with ⟨⟨⟨hrn, hrps⟩, hrb⟩, hrpat⟩
    refine ⟨by simpa using hrn, ?_, ?_, ?_⟩
    · intro x hx; simpa using hrps x hx
    · intro x hx; simpa using hrb x hx
    · intro c ys hpat y hy
      rw [hpat] at hrpat
      simp only [List.all_eq_true] at hrpat
      simpa using hrpat y hy

-- Rule count, well-formedness, and hygiene of `scCore`.
theorem scCore_wellFormed : WellFormed scCore := by
  apply checkWellFormed_sound
  decide +kernel

#eval (scCore.length, checkWellFormed scCore, checkHygienic scCore (.var "x"))

/-! ## Running `scCore` under `eval` and comparing against `supercompile` (Q6 acceptance test) -/

def scCoreCall (scFuel : Nat) (p : Prog) (t : Tm) : Tm :=
  call "scSupercompile" [natToTm scFuel, quoteProg p, quoteTm t]

def matchesRef (evalFuel scFuel : Nat) (p : Prog) (t : Tm) : Bool :=
  match eval evalFuel scCore (scCoreCall scFuel p t) with
  | some out => out == quoteOut (supercompile scFuel p t)
  | none => false

-- Exact bit-for-bit equality on all six `Positive.lean` benchmarks + diverging `f(x) = f(S(x))`:
def growLoop : Prog :=
  [{ name := "f", pat := none, params := ["x"], body := call "f" [.app (.con "S") [v "x"]] }]

#eval
  [ ("kmp_matchAAB", matchesRef 50000 200 naive matchAAB)
  , ("double_append", matchesRef 50000 200 lists appApp)
  , ("rev_accum", matchesRef 50000 200 lists revNil)
  , ("interp_src", matchesRef 50000 200 interp (call "int" [src, v "x"]))
  , ("walker", matchesRef 100000 200 walker walkL0)
  , ("walkerForced", matchesRef 100000 200 walkerForced walkL0)
  , ("growLoop_fuel8", matchesRef 50000 8 growLoop (call "f" [v "x"]))
  ]

end Turchin
