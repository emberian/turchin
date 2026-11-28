import Turchin.Onion

/-! # Separate supercompilation of calls controlled by elevated data

`scSepCore` is `scBtCore` with the clause-template layer (`templateRules`) removed and one online
rule added, decided while driving, per configuration:

* a call `g(QStatic(d), …)` whose leading argument is elevated (next-stage) data is a
  configuration of its own. It is supercompiled with a fresh history and a fresh name supply,
  and its residual code is then relocated into the name space of the place it is used
  (`relTm`, `relDefs`: function identifiers are binary paths, relocation grafts the path onto the
  user's own seed);
* every other configuration first has each such call in it replaced by a variable
  (`spAbsList`); the calls are supercompiled separately and substituted into the residual code
  of the remaining configuration.

Nothing here mentions a clause of the program under supercompilation, and nothing is done once
per clause. Under self-application every decision of the inner whistle is then about terms
whose only unknown parts are whole results of separate supercompilations, which are passed
along and never inspected.

The rule gives up driving through the result of such a call (`add(int(Lit(2)), …)` is not
peeled to `S(S(…))`), and its fresh history is justified only when the elevated data shrink
along every chain of such calls. Both limits are measured in `Run/SepSelf.lean`.

The inner supercompiler has no fuel here (`btFork` goes straight to `scTm`). -/

namespace Turchin.Onion
open CoreDSL

def sepRules : Prog :=
  let st0 := c "St" [c "BZ", c "Nil", c "Nil"]
  let v := vr
  let qs := c "QStatic" [v "view"]
  let ctx := ["hd","ts","p","n","hist"]
  let ctxV := ctx.map v
  let sub := ["items","th","defs","seed","used"] ++ ctx
  let subV := sub.map v
  [ gRule "btFork" "St" ["seed","defs","used"] ["p","fuel","hist","t"]
      (f "btReturn" [f "scTm" [v "t", v "p", v "fuel", v "hist",
                      c "St" [c "B1" [v "seed"], v "defs", v "used"]], c "B2" [v "seed"]])
  -- routing at a call
  , gRule "scHead" "HFn" ["fn"] ["targs","p","n","hist","st"]
      (f "spRoute" [v "targs", v "fn", v "p", v "n", v "hist", v "st"])
  , gRule "scHead" "HIf" [] ["targs","p","n","hist","st"]
      (f "spAbs" [v "st", c "HIf", v "targs", v "p", v "n", v "hist"])
  , gRule "spRoute" "Nil" [] ["fn","p","n","hist","st"]
      (f "scActive" [v "st", c "HFn" [v "fn"], c "Nil", v "p", v "n", v "hist"])
  , gRule "spRoute" "Cons" ["a","as"] ["fn","p","n","hist","st"]
      (f "spRoute1" [v "a", v "as", v "fn", v "p", v "n", v "hist", v "st"])
  , gRule "spRoute1" "QStatic" ["view"] ["as","fn","p","n","hist","st"]
      (f "spWhole" [v "st", v "fn", c "Cons" [qs, v "as"], v "p", v "n"])
  , gRule "spRoute1" "QVar" ["x"] ["as","fn","p","n","hist","st"]
      (f "spAbs" [v "st", c "HFn" [v "fn"], c "Cons" [c "QVar" [v "x"], v "as"], v "p", v "n", v "hist"])
  , gRule "spRoute1" "QApp" ["h","bs"] ["as","fn","p","n","hist","st"]
      (f "spAbs" [v "st", c "HFn" [v "fn"], c "Cons" [c "QApp" [v "h", v "bs"], v "as"], v "p", v "n", v "hist"])
  -- a whole configuration controlled by elevated data
  , gRule "spWhole" "St" ["seed","defs","used"] ["fn","targs","p","n"]
      (f "spWholeK" [f "scActive" [st0, c "HFn" [v "fn"], v "targs", v "p", v "n", f "btSlots" [v "p"]],
                     v "seed", v "defs", v "used"])
  , gRule "spWholeK" "RFuel" [] ["seed","defs","used"] (c "RFuel")
  , gRule "spWholeK" "RRollback" ["id","g","theta","fr"] ["seed","defs","used"] (c "RFuel")
  , gRule "spWholeK" "ROk" ["r","st1"] ["seed","defs","used"]
      (f "spWholeSt" [v "st1", v "r", v "seed", v "defs", v "used"])
  , gRule "spWholeSt" "St" ["fr","d1","u1"] ["r","seed","defs","used"]
      (c "ROk" [f "relTm" [v "r", c "B1" [v "seed"]],
                c "St" [c "B2" [v "seed"],
                        f "appendList" [f "relDefs" [v "d1", c "B1" [v "seed"]], v "defs"], v "used"]])
  -- abstraction of such calls inside another configuration
  , gRule "spAbs" "St" ["seed","defs","used"] ctx
      (f "spAbsDone" ([f "spAbsList" [v "ts", v "seed", c "Nil"], v "hd", v "defs", v "used", v "p", v "n", v "hist"]))
  , gRule "spAbsDone" "Triple" ["ts1","seed1","acc"] ["hd","defs","used","p","n","hist"]
      (f "spSubs" [v "acc", c "Nil", v "defs", v "seed1", v "used", v "hd", v "ts1", v "p", v "n", v "hist"])
  , gRule "spAbsList" "Nil" [] ["seed","acc"] (c "Triple" [c "Nil", v "seed", v "acc"])
  , gRule "spAbsList" "Cons" ["a","as"] ["seed","acc"] (f "spAbsArg" [v "a", v "as", v "seed", v "acc"])
  , gRule "spAbsArg" "QVar" ["x"] ["as","seed","acc"]
      (f "spAbsCons" [f "spAbsList" [v "as", v "seed", v "acc"], c "QVar" [v "x"]])
  , gRule "spAbsArg" "QStatic" ["view"] ["as","seed","acc"]
      (f "spAbsCons" [f "spAbsList" [v "as", v "seed", v "acc"], qs])
  , gRule "spAbsArg" "QApp" ["h","bs"] ["as","seed","acc"]
      (f "spAbsHead" [v "h", v "bs", v "as", v "seed", v "acc"])
  , gRule "spAbsHead" "HCon" ["cn"] ["bs","as","seed","acc"]
      (f "spAbsIn" [f "spAbsList" [v "bs", v "seed", v "acc"], c "HCon" [v "cn"], v "as"])
  , gRule "spAbsHead" "HIf" [] ["bs","as","seed","acc"]
      (f "spAbsIn" [f "spAbsList" [v "bs", v "seed", v "acc"], c "HIf", v "as"])
  , gRule "spAbsHead" "HFn" ["g"] ["bs","as","seed","acc"]
      (f "spAbsFn" [v "bs", v "g", v "as", v "seed", v "acc"])
  , gRule "spAbsFn" "Nil" [] ["g","as","seed","acc"]
      (f "spAbsCons" [f "spAbsList" [v "as", v "seed", v "acc"], c "QApp" [c "HFn" [v "g"], c "Nil"]])
  , gRule "spAbsFn" "Cons" ["b","cs"] ["g","as","seed","acc"]
      (f "spAbsFn1" [v "b", v "cs", v "g", v "as", v "seed", v "acc"])
  , gRule "spAbsFn1" "QStatic" ["view"] ["cs","g","as","seed","acc"]
      (f "spAbsCons" [f "spAbsList" [v "as", c "B2" [v "seed"],
                        c "Cons" [c "Triple" [v "seed", v "g", c "Cons" [qs, v "cs"]], v "acc"]],
                      c "QVar" [c "SplV" [v "seed", c "BZ"]]])
  , gRule "spAbsFn1" "QVar" ["x"] ["cs","g","as","seed","acc"]
      (f "spAbsIn" [f "spAbsList" [c "Cons" [c "QVar" [v "x"], v "cs"], v "seed", v "acc"], c "HFn" [v "g"], v "as"])
  , gRule "spAbsFn1" "QApp" ["h","ds"] ["cs","g","as","seed","acc"]
      (f "spAbsIn" [f "spAbsList" [c "Cons" [c "QApp" [v "h", v "ds"], v "cs"], v "seed", v "acc"], c "HFn" [v "g"], v "as"])
  , gRule "spAbsIn" "Triple" ["bs1","seed1","acc1"] ["h","as"]
      (f "spAbsCons" [f "spAbsList" [v "as", v "seed1", v "acc1"], c "QApp" [v "h", v "bs1"]])
  , gRule "spAbsCons" "Triple" ["as1","seed2","acc2"] ["a1"]
      (c "Triple" [c "Cons" [v "a1", v "as1"], v "seed2", v "acc2"])
  -- the abstracted calls, one after the other, then the remaining configuration
  , gRule "spSubs" "Nil" [] (sub.drop 1)
      (f "spFin" [f "scActive" [c "St" [v "seed", v "defs", v "used"], v "hd", v "ts", v "p", v "n", v "hist"], v "th"])
  , gRule "spSubs" "Cons" ["item","items"] (sub.drop 1) (f "spSub" (v "item" :: subV))
  , gRule "spSub" "Triple" ["sg","g","args"] sub
      (f "spSubK" ([f "scActive" [st0, c "HFn" [v "g"], v "args", v "p", v "n", f "btSlots" [v "p"]], v "sg"] ++ subV))
  , gRule "spSubK" "RFuel" [] ("sg" :: sub) (c "RFuel")
  , gRule "spSubK" "RRollback" ["id","g","theta","fr"] ("sg" :: sub) (c "RFuel")
  , gRule "spSubK" "ROk" ["r","st1"] ("sg" :: sub) (f "spSubSt" ([v "st1", v "r", v "sg"] ++ subV))
  , gRule "spSubSt" "St" ["fr","d1","u1"] (["r","sg"] ++ sub)
      (f "spSubs" ([v "items",
        c "Cons" [c "Pair" [c "SplV" [v "sg", c "BZ"], f "relTm" [v "r", c "B1" [v "sg"]]], v "th"],
        f "appendList" [f "relDefs" [v "d1", c "B1" [v "sg"]], v "defs"], v "seed", v "used"] ++ ctxV))
  , gRule "spFin" "RFuel" [] ["th"] (c "RFuel")
  , gRule "spFin" "RRollback" ["id","g","theta","fr"] ["th"] (c "RRollback" [v "id", v "g", v "theta", v "fr"])
  , gRule "spFin" "ROk" ["r","st2"] ["th"] (f "spFinTh" [v "th", v "r", v "st2"])
  , gRule "spFinTh" "Nil" [] ["r","st2"] (c "ROk" [v "r", v "st2"])
  , gRule "spFinTh" "Cons" ["kv","kvs"] ["r","st2"]
      (c "ROk" [f "spSubst" [v "r", c "Cons" [v "kv", v "kvs"]], v "st2"])
  -- substitution that never looks at what it inserts
  , gRule "spSubst" "QVar" ["x"] ["th"] (f "lookupSubst" [v "th", v "x"])
  , gRule "spSubst" "QStatic" ["view"] ["th"] qs
  , gRule "spSubst" "QApp" ["h","as"] ["th"] (c "QApp" [v "h", f "spSubstList" [v "as", v "th"]])
  , gRule "spSubstList" "Nil" [] ["th"] (c "Nil")
  , gRule "spSubstList" "Cons" ["a","as"] ["th"]
      (c "Cons" [f "spSubst" [v "a", v "th"], f "spSubstList" [v "as", v "th"]])
  -- relocation of residual code
  , gRule "relTm" "QVar" ["x"] ["s"] (c "QVar" [v "x"])
  , gRule "relTm" "QStatic" ["view"] ["s"] qs
  , gRule "relTm" "QApp" ["h","as"] ["s"] (c "QApp" [f "relHead" [v "h", v "s"], f "relList" [v "as", v "s"]])
  , gRule "relList" "Nil" [] ["s"] (c "Nil")
  , gRule "relList" "Cons" ["a","as"] ["s"] (c "Cons" [f "relTm" [v "a", v "s"], f "relList" [v "as", v "s"]])
  , gRule "relHead" "HCon" ["cn"] ["s"] (c "HCon" [v "cn"])
  , gRule "relHead" "HIf" [] ["s"] (c "HIf")
  , gRule "relHead" "HFn" ["nm"] ["s"] (c "HFn" [f "relName" [v "nm", v "s"]])
  , gRule "relName" "Sym" ["a"] ["s"] (c "Sym" [v "a"])
  , gRule "relName" "GenV" ["k"] ["s"] (c "GenV" [v "k"])
  , gRule "relName" "DrvV" ["k","i"] ["s"] (c "DrvV" [v "k", v "i"])
  , gRule "relName" "SplV" ["b","i"] ["s"] (c "SplV" [v "b", v "i"])
  , gRule "relName" "FnF" ["id"] ["s"] (c "FnF" [f "graft" [v "id", v "s"]])
  , gRule "relName" "FnG" ["id"] ["s"] (c "FnG" [f "graft" [v "id", v "s"]])
  , gRule "graft" "BZ" [] ["s"] (v "s")
  , gRule "graft" "B1" ["q"] ["s"] (c "B1" [f "graft" [v "q", v "s"]])
  , gRule "graft" "B2" ["q"] ["s"] (c "B2" [f "graft" [v "q", v "s"]])
  , gRule "relDefs" "Nil" [] ["s"] (c "Nil")
  , gRule "relDefs" "Cons" ["d","ds"] ["s"] (c "Cons" [f "relRule" [v "d", v "s"], f "relDefs" [v "ds", v "s"]])
  , gRule "relRule" "QRule" ["nm","pat","ps","body"] ["s"]
      (c "QRule" [f "relName" [v "nm", v "s"], v "pat", v "ps", f "relTm" [v "body", v "s"]]) ]

private def sameAddress (a b : Rule) : Bool :=
  a.name == b.name && a.pat.map Prod.fst == b.pat.map Prod.fst

/-- The online supercompiler with separate supercompilation of elevated calls. -/
def scSepCore : Prog :=
  let online := (scBtCore.filter fun r => !(templateRules.any (·.name == r.name))) ++
    [fRule "scSupercompile" ["fuel","p","goal"] (f "btOnline" [vr "fuel", vr "p", vr "goal"])]
  (online.filter fun r => !(sepRules.any (sameAddress r))) ++ sepRules

end Turchin.Onion
