import Turchin.SelfApp
import Turchin.Negative
import Turchin.Examples
import Turchin.Shapes

/-! A self-interpreter for the recursive core. Code, including function bodies,
    uses the Q7 metacode. A hole in an entry template carries a data layout and
    a stage-two value. Only demands on such a hole may inspect its payload. -/

namespace Turchin
open CoreDSL

namespace SelfInterp

private def qcon (tag : Tm) (fields : Tm) := c "QApp" [c "HCon" [tag], fields]
private def hole (layout x : Tm) := c "Hole" [layout, x]
private def doneWith (layout : Tm) := c "Return" [layout]

/-- Only the data-structure primitives used below are linked from the Q6 program. -/
private def library : Prog := scCore.filter fun r =>
  ["progFirst", "progClause", "eqName", "eqNat", "lookupOpt", "lookupSubst",
   "substTm", "substList", "eqLen", "zip", "appendList"].any (fun s => r.name.startsWith s) ||
  ["andB", "isNil", "consList", "wrapQApp"].contains r.name

private def machine : Prog :=
  let run := fun t => f "runTm" [t, v "p", v "k"]
  let ret := fun nm args => f "returnWH" [v "k", nm, args, v "p"]
  let guarded := fun test body => f "require" [test, body]
  let bindBody := fun env => f "bindBody" [env,v "body",v "p",v "k"]
  let zipArgs := f "zipLists" [v "params", v "args"]
  let unpack := fun r => f "selected" [r, v "fn", v "args", v "p", v "k"]
  [ fRule "selfEval" ["p","t"] (f "runTm" [v "t", v "p", doneWith (c "Code")])
  , gRule "runTm" "QApp" ["hd","args"] ["p","k"]
      (f "runHead" [v "hd",v "args",v "p",v "k"])
  , gRule "runHead" "HCon" ["name"] ["args","p","k"] (ret (v "name") (v "args"))
  , gRule "runHead" "HFn" ["fn"] ["args","p","k"]
      (unpack (f "progFirst" [v "p",v "fn"]))
  , gRule "selected" "Some" ["r"] ["fn","args","p","k"]
      (f "applyFirst" [v "r",v "fn",v "args",v "p",v "k"])
  , gRule "applyFirst" "QRule" ["rn","pat","params","body"] ["fn","args","p","k"]
      (f "applyKind" [v "pat",v "fn",v "params",v "body",v "args",v "p",v "k"])
  , gRule "applyKind" "None" [] ["fn","params","body","args","p","k"]
      (guarded (f "eqLen" [v "params",v "args"]) (bindBody zipArgs))
  , gRule "applyKind" "Some" ["pat"] ["fn","params","body","args","p","k"]
      (f "demandFirst" [v "args",v "fn",v "p",v "k"])
  , gRule "bindBody" "Nil" [] ["body","p","k"] (run (f "substTm" [v "body",nil]))
  , gRule "bindBody" "Cons" ["kv","kvs"] ["body","p","k"]
      (run (f "substTm" [v "body",cons (v "kv") (v "kvs")]))
  , gRule "require" "True" [] ["next"] (v "next")
  , gRule "demandFirst" "Cons" ["arg","rest"] ["fn","p","k"]
      (f "runTm" [v "arg",v "p",c "Select" [v "fn",v "rest",v "k"]])
  , gRule "returnWH" "Select" ["fn","args","k"] ["name","fields","p"]
      (f "foundClause" [f "progClause" [v "p",v "fn",v "name"],v "fields",v "args",v "p",v "k"])
  , gRule "foundClause" "Some" ["r"] ["fields","args","p","k"]
      (f "applyClause" [v "r",v "fields",v "args",v "p",v "k"])
  , gRule "applyClause" "QRule" ["rn","pat","params","body"] ["fields","args","p","k"]
      (f "applyPat" [v "pat",v "params",v "body",v "fields",v "args",v "p",v "k"])
  , gRule "applyPat" "Some" ["pair"] ["params","body","fields","args","p","k"]
      (f "applyPair" [v "pair",v "params",v "body",v "fields",v "args",v "p",v "k"])
  , gRule "applyPair" "Pair" ["cn","ys"] ["params","body","fields","args","p","k"]
      (guarded (f "andB" [f "eqLen" [v "ys",v "fields"], f "eqLen" [v "params",v "args"]])
        (bindBody (f "appendList" [f "zipLists" [v "ys",v "fields"],zipArgs])))
  -- The four list eliminations check the exact arity, without evaluating any operands.
  , gRule "runHead" "HIf" [] ["args","p","k"] (f "ifArgs" [v "args",v "p",v "k"])
  , gRule "ifArgs" "Cons" ["a","rest"] ["p","k"] (f "if2" [v "rest",v "a",v "p",v "k"])
  , gRule "if2" "Cons" ["b","rest"] ["a","p","k"] (f "if3" [v "rest",v "a",v "b",v "p",v "k"])
  , gRule "if3" "Cons" ["t","rest"] ["a","b","p","k"] (f "if4" [v "rest",v "a",v "b",v "t",v "p",v "k"])
  , gRule "if4" "Cons" ["e","rest"] ["a","b","t","p","k"]
      (guarded (f "isNil" [v "rest"])
        (f "runTm" [v "a",v "p",c "Left" [v "b",v "t",v "e",v "k"]]))
  , gRule "returnWH" "Left" ["b","t","e","k"] ["name","fields","p"]
      (f "leftFields" [v "fields",v "name",v "b",v "t",v "e",v "p",v "k"])
  , gRule "leftFields" "Cons" ["x","xs"] ["name","b","t","e","p","k"] (run (v "e"))
  , gRule "leftFields" "Nil" [] ["name","b","t","e","p","k"]
      (f "runTm" [v "b",v "p",c "Right" [v "name",v "t",v "e",v "k"]])
  , gRule "returnWH" "Right" ["lhs","t","e","k"] ["name","fields","p"]
      (f "rightFields" [v "fields",v "lhs",v "name",v "t",v "e",v "p",v "k"])
  , gRule "rightFields" "Cons" ["x","xs"] ["lhs","name","t","e","p","k"] (run (v "e"))
  , gRule "rightFields" "Nil" [] ["lhs","name","t","e","p","k"]
      (f "choose" [f "eqName" [v "lhs",v "name"],v "t",v "e",v "p",v "k"])
  , gRule "choose" "True" [] ["t","e","p","k"] (run (v "t"))
  , gRule "choose" "False" [] ["t","e","p","k"] (run (v "e"))
  -- For code output, Positive.eval demands every constructor field. A Select
  -- or equality frame above never demands a field merely to learn its tag.
  , gRule "returnWH" "Return" ["layout"] ["name","fields","p"]
      (f "writeValue" [v "layout",v "name",v "fields",v "p"])
  , gRule "writeValue" "Code" [] ["name","fields","p"]
      (qcon (v "name") (f "normalFields" [v "fields",v "p"]))
  , gRule "normalFields" "Nil" [] ["p"] nil
  , gRule "normalFields" "Cons" ["t","ts"] ["p"]
      (cons (f "runTm" [v "t",v "p",doneWith (c "Code")]) (f "normalFields" [v "ts",v "p"]))
  ]

/-- Native list spines and ordinary symbol atoms for the list ABI. Code input
    uses the full Q7 representation and supports every constructor and arity. -/
private def layouts : Prog :=
  let ret := fun nm args => f "returnWH" [v "k",nm,args,v "p"]
  let encode := fun layout t => f "runTm" [t,v "p",doneWith layout]
  [ gRule "runTm" "Hole" ["layout","data"] ["p","k"]
      (f "readValue" [v "layout",v "data",v "p",v "k"])
  , gRule "substListCons" "Hole" ["d","u"] ["as","sig"]
      (f "consList" [f "substList" [v "as",v "sig"],hole (v "d") (v "u")])
  , gRule "readValue" "Code" [] ["data","p","k"] (f "runTm" [v "data",v "p",v "k"])
  , gRule "readValue" "Symbol" [] ["data","p","k"] (ret (c "Sym" [v "data"]) nil)
  , gRule "readValue" "ListOf" ["d"] ["data","p","k"] (f "readList" [v "data",v "d",v "p",v "k"])
  , gRule "readList" "Nil" [] ["d","p","k"] (ret (quoteName "Nil") nil)
  , gRule "readList" "Cons" ["x","xs"] ["d","p","k"]
      (ret (quoteName "Cons") (cons (hole (v "d") (v "x")) (cons (hole (c "ListOf" [v "d"]) (v "xs")) nil)))
  , gRule "writeValue" "Symbol" [] ["name","fields","p"]
      (f "require" [f "isNil" [v "fields"],f "writeSymbol" [v "name"]])
  , gRule "writeSymbol" "Sym" ["x"] [] (v "x")
  , gRule "writeValue" "ListOf" ["d"] ["name","fields","p"]
      (f "writeList" [f "writeSymbol" [v "name"],v "fields",v "d",v "p"])
  , fRule "writeList" ["tag","fields","d","p"]
      (ifeq (v "tag") (atom "Nil") (f "require" [f "isNil" [v "fields"],nil])
        (f "require" [ifeq (v "tag") (atom "Cons") (atom "True") (atom "False"),
          f "writeCons" [v "fields",v "d",v "p"]]))
  , gRule "writeCons" "Cons" ["h","rest"] ["d","p"]
      (f "writeTail" [v "rest",v "h",v "d",v "p"])
  , gRule "writeTail" "Cons" ["t","end"] ["h","d","p"]
      (f "require" [f "isNil" [v "end"],
        cons (encode (v "d") (v "h")) (encode (c "ListOf" [v "d"]) (v "t"))])
  ]

end SelfInterp

def selfInterpSyntax : Prog := SelfInterp.machine ++ SelfInterp.layouts ++ SelfInterp.library

namespace SelfInterp

/-- Collapse a known list cell as soon as its arguments have been substituted.
    Inspect the layouts and the static argument spine only. All other signatures
    keep their uniform AST and are interpreted by the same machine. -/
private def packRules : Prog :=
  let original := qcon (v "nm") (v "args")
  let fallback := v "fallback"
  let list := c "ListOf" [c "Symbol"]
  let asHole := fun x => hole list x
  [ gRule "substTm" "QApp" ["h","as"] ["sig"]
      (f "packArgs" [f "substList" [v "as",v "sig"],v "h"])
  , gRule "substTm" "Hole" ["layout","data"] ["sig"] (hole (v "layout") (v "data"))
  , gRule "packArgs" "Nil" [] ["h"] (f "packHead" [v "h",nil])
  , gRule "packArgs" "Cons" ["a","as"] ["h"] (f "packHead" [v "h",cons (v "a") (v "as")])
  , gRule "packHead" "HFn" ["fn"] ["args"] (c "QApp" [c "HFn" [v "fn"],v "args"])
  , gRule "packHead" "HIf" [] ["args"] (c "QApp" [atom "HIf",v "args"])
  , gRule "packHead" "HCon" ["nm"] ["args"]
      (f "packName" [v "nm",v "args",original])
  , gRule "packName" "Sym" ["tag"] ["args","fallback"]
      (f "packFields" [v "args",v "tag",fallback])
  , gRule "packFields" "Nil" [] ["tag","fallback"]
      (ifeq (v "tag") (atom "Nil") (asHole nil) (hole (c "Symbol") (v "tag")))
  , gRule "packFields" "Cons" ["h","rest"] ["tag","fallback"]
      (ifeq (v "tag") (atom "Cons") (f "packRest" [v "rest",v "h",fallback]) fallback)
  , gRule "packRest" "Cons" ["t","end"] ["h","fallback"]
      (ifeq (f "isNil" [v "end"]) (c "True") (f "packCar" [v "h",v "t",fallback]) fallback)
  , gRule "packRest" "Nil" [] ["h","fallback"] fallback
  , gRule "packCar" "Hole" ["d","x"] ["t","fallback"]
      (f "packCdr" [v "t",v "d",v "x",fallback])
  , gRule "packCdr" "Hole" ["dt","xs"] ["d","x","fallback"]
      (f "packList" [v "dt",v "d",v "x",v "xs",fallback])
  , gRule "packList" "ListOf" ["elt"] ["d","x","xs","fallback"]
      (f "packSame" [f "eqLayout" [v "d",v "elt"],v "elt",v "x",v "xs",fallback])
  , gRule "packSame" "True" [] ["elt","x","xs","fallback"]
      (hole (c "ListOf" [v "elt"]) (cons (v "x") (v "xs")))
  , gRule "packSame" "False" [] ["elt","x","xs","fallback"] fallback
  ] ++
  ([("GenV",["n"]),("FnG",["n"]),("FnF",["n"]),("DrvV",["n","i"]),("SplV",["n","i"])] :
    List (String × List String)).map (fun (nm,ys) => gRule "packName" nm ys ["args","fallback"] fallback) ++
  ["packCar","packCdr"].flatMap (fun nm =>
    let ps := if nm == "packCar" then ["t","fallback"] else ["d","x","fallback"]
    [gRule nm "QVar" ["y"] ps fallback,gRule nm "QApp" ["hd","as"] ps fallback]) ++
  [gRule "packList" "Code" [] ["d","x","xs","fallback"] fallback,
   gRule "packList" "Symbol" [] ["d","x","xs","fallback"] fallback]

/-- On a typed return, a hole already has the required representation. This
    cancellation prevents the identity traversal of the final suffix of append. -/
private def copyRules : Prog :=
  let ordinary := f "readValue" [v "d",v "u",v "p",v "k"]
  let unpack := fun k => f "readValue" [v "d",v "u",v "p",k]
  [ gRule "runTm" "Hole" ["d","u"] ["p","k"] (f "useHole" [v "k",v "d",v "u",v "p"])
  , gRule "useHole" "Return" ["out"] ["d","u","p"]
      (f "copyOrRead" [f "eqLayout" [v "d",v "out"],v "d",v "u",v "p",doneWith (v "out")])
  , gRule "readValue" "Code" [] ["u","p","k"] (f "dataApp" [v "u",v "p",v "k"])
  , gRule "dataApp" "QApp" ["hd","as"] ["p","k"] (f "dataHead" [v "hd",v "as",v "p",v "k"])
  , gRule "dataHead" "HCon" ["nm"] ["as","p","k"]
      (f "returnWH" [v "k",v "nm",f "dataFields" [v "as"],v "p"])
  , gRule "dataFields" "Nil" [] [] nil
  , gRule "dataFields" "Cons" ["t","ts"] []
      (cons (hole (c "Code") (v "t")) (f "dataFields" [v "ts"]))
  , gRule "copyOrRead" "True" [] ["d","u","p","k"] (v "u")
  , gRule "copyOrRead" "False" [] ["d","u","p","k"] ordinary
  ] ++ ([("Select",["fn","args","k"]),("Left",["b","t","e","k"]),("Right",["lhs","t","e","k"])] :
    List (String × List String)).map (fun (tag,ys) =>
      gRule "useHole" tag ys ["d","u","p"] (unpack (c tag (ys.map v)))) ++
  (["Symbol","Code","ListOf"] : List String).flatMap fun l =>
    let ls := if l == "ListOf" then ["a"] else []
    let name := "eqLayout" ++ l
    [gRule "eqLayout" l ls ["rhs"] (f name (v "rhs" :: ls.map v))] ++
    ["Symbol","Code","ListOf"].map fun r =>
      let rs := if r == "ListOf" then ["b"] else []
      gRule name r rs ls (if l != r then c "False" else if l == "ListOf" then
        f "eqLayout" [v "a",v "b"] else c "True")

end SelfInterp

def selfInterp : Prog :=
  [fRule "selfEval" ["p","t"] (f "selfRun" [v "p",v "t",c "Code"]),
   fRule "selfRun" ["p","t","out"]
     (f "runTm" [f "substTm" [v "t",nil],v "p",c "Return" [v "out"]])] ++
  SelfInterp.packRules ++ SelfInterp.copyRules ++ (selfInterpSyntax.filter fun r =>
    !(r.name == "selfEval" || (r.name == "substTm" && r.pat.map Prod.fst == some "QApp") ||
      (r.name == "runTm" && r.pat.map Prod.fst == some "Hole") ||
      (r.name == "readValue" && r.pat.map Prod.fst == some "Code")))

theorem selfInterp_wellFormed : WellFormed selfInterp := by
  apply checkWellFormed_sound
  decide +kernel

namespace SelfInterp

/-- Independent quoted reference via the Q5 heap evaluator. -/
def evalMeta (n : Nat) (qp qt : Tm) : Option Tm := do
  let p ← unquoteProg qp
  let t ← unquoteTm qt
  return quoteTm (← evalNeed n p t)

theorem evalMeta_quote (n p t) :
    evalMeta n (quoteProg p) (quoteTm t) = (eval n p t).map quoteTm := by
  simp [evalMeta, unquoteProg_quoteProg, unquoteTm_quoteTm, evalNeed_eq_eval]
  cases eval n p t <;> rfl

abbrev Interface := List (String × Tm)

mutual
  def template (inputs : Interface) : Tm → Tm
    | .var x => match inputs.lookup x with
      | some d => hole d (v x)
      | none => quoteTm (.var x)
    | .app hd args => c "QApp" [quoteHead hd, templateArgs inputs args]
  def templateArgs (inputs : Interface) : List Tm → Tm
    | [] => nil
    | x :: xs => cons (template inputs x) (templateArgs inputs xs)
end

def syntaxGoal (p : Prog) (t : Tm) (inputs : Interface) (output : Tm) : Tm :=
  f "runTm" [template inputs t,quoteProg p,doneWith output]

def goal (p : Prog) (t : Tm) (inputs : Interface) (output : Tm) : Tm :=
  f "selfRun" [quoteProg p,template inputs t,output]

def symbol := atom "Symbol"
def chars := c "ListOf" [symbol]

/-- Stage one, with the program and entry in the Q7 input format. The source
    and target have identical syntax. Decoding translates each rule exactly
    once, including unreachable rules and unchecked arities. -/
def compileSelfDirect (qp qt : Tm) : Option (Prog × Tm) :=
  return (← unquoteProg qp, ← unquoteTm qt)

theorem compileSelfDirect_quote (p t) :
    compileSelfDirect (quoteProg p) (quoteTm t) = some (p,t) := by
  simp [compileSelfDirect, unquoteProg_quoteProg, unquoteTm_quoteTm]

theorem compileSelfDirect_preserves {p t q u}
    (out : compileSelfDirect (quoteProg p) (quoteTm t) = some (q,u)) (σ : Subst) (w : Tm) :
    Evaluates p (t.subst σ) w ↔ Evaluates q (u.subst σ) w := by
  rw [compileSelfDirect_quote] at out
  cases out
  rfl

/-- Object-code implementation on canonical quotes. The target text itself
    is represented by a quote, so this constructor packages both arguments. -/
def directCore : Prog :=
  [fRule "compile" ["p","t"] (c "Some" [c "Pair" [v "p", v "t"]])]

theorem growLoop_whnf (n : Nat) (x : Tm) : whnf n growLoop (call "f" [x]) = none := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change (whnf n growLoop (call "f" [c "S" [x]])).map _ = none
    rw [ih]
    rfl

theorem growLoop_diverges (x w : Tm) : ¬ Evaluates growLoop (call "f" [x]) w := by
  rintro ⟨n,h⟩
  cases n with
  | zero => contradiction
  | succ n => simp [eval,evalC,growLoop_whnf] at h

/-- A syntactic class of bottoming calls, including arbitrary growth,
    duplication, or deletion of arguments. No finiteness assumption on the
    sequence of argument trees is used. A bad arity is stuck at once. -/
theorem tailSelf_whnf {p : Prog} {f : String} {ps : List String} {bs : List Tm}
    (h : p.first f = some (fRule f ps (call f bs))) (n : Nat) (args : List Tm) :
    whnf n p (call f args) = none := by
  induction n generalizing args with
  | zero => rfl
  | succ n ih =>
    simp only [call,whnf,h,fRule]
    split
    · change (whnf n p (call f (Tm.substList _ bs))).map _ = none
      rw [ih]
      rfl
    · rfl

/-- An optional interpreter improvement. At f-rule selection, an unconditional
    direct tail call to the same function can discard its entire argument
    vector. A zero-argument loop preserves its lack of WHNF. All other forms
    take the ordinary f-rule path. The test only reads quoted program text. -/
def selfInterpTail : Prog :=
  let normal := f "require" [f "eqLen" [v "params",v "args"],
    f "bindBody" [f "zipLists" [v "params",v "args"],v "body",v "p",v "k"]]
  [ gRule "applyKind" "None" [] ["fn","params","body","args","p","k"]
      (f "tailBody" [v "body",v "fn",normal])
  , gRule "tailBody" "QVar" ["x"] ["fn","normal"] (v "normal")
  , gRule "tailBody" "QApp" ["h","as"] ["fn","normal"] (f "tailHead" [v "h",v "fn",v "normal"])
  , gRule "tailHead" "HCon" ["nm"] ["fn","normal"] (v "normal")
  , gRule "tailHead" "HIf" [] ["fn","normal"] (v "normal")
  , gRule "tailHead" "HFn" ["callee"] ["fn","normal"]
      (f "tailChoice" [f "eqName" [v "fn",v "callee"],v "normal"])
  , gRule "tailChoice" "True" [] ["normal"] (f "bottom" [])
  , gRule "tailChoice" "False" [] ["normal"] (v "normal")
  , fRule "bottom" [] (f "bottom" []) ] ++
    selfInterp.filter (fun r => !(r.name == "applyKind" && r.pat.map Prod.fst == some "None"))

/-! The standalone Q2 file redeclares `Turchin.Tm` and cannot be imported
    alongside Positive. This is its process-tree function on the shared types.
    Both drivers use the original equality semantics. -/
namespace Transient
def findWhistleT (hist : List Entry) (t : Tm) : Option Entry :=
  (hist.takeWhile fun e => !e.global).find? fun e => embed e.term t

/-- Supercompile the configuration `t` under the ancestors `hist`; returns the residual term and
    leaves the residual definitions in the state. -/
def sc (p : Prog) : Nat → List Entry → Tm → M Tm
  | 0, _, _ => throw .fuel
  | n + 1, hist, t =>
    match t with
    | .var _ => pure t
    | .app (.con c) as => do return .app (.con c) (← as.mapM (sc p n hist))
    | .app h targs => do
      let k ← freshNat
      let step := drive p k t.size t
      let global := match step with
        | .caseVar .. | .ifEq .. => true
        | _ => false
      let live := match step with
        | .transient _ | .caseVar .. | .ifEq .. => true
        | _ => false
      if !live then return t
      if let some (e, θ) := findFold hist t global then
        modify fun s => { s with used := e.id :: s.used }
        let args ← e.params.mapM fun x => sc p n hist ((θ.lookup x).getD (.var x))
        return .app (.fn e.fname) args
      let split : M Tm := do
        -- Nothing in common with the ancestor (or a transient whistle): split `t` into its
        -- head and its arguments.
        let base ← freshNat
        let vs := (List.range targs.length).map fun i => s!"_{base}.s{i}"
        let r ← sc p n hist (.app h (vs.map .var))
        let rs ← targs.mapM (sc p n hist)
        return r.subst (vs.zip rs)
      if let some e := (if global then findWhistle hist t else findWhistleT hist t) then
        if !global then return ← split
        let (g, θa, _, fresh') := msg e.term t (← get).fresh
        if isVar g then return ← split
        else throw (.rollback e.id g θa fresh')
      let id ← freshNat
      let xs := t.fv
      let run : M Tm :=
        match step with
        | .transient t' => do
          let fname := s!"_f{id}"
          let r ← sc p n ({ id, term := t, fname, params := xs, global } :: hist) t'
          if (← get).used.contains id then
            emit { name := fname, pat := none, params := xs, body := r }
            return .app (.fn fname) (xs.map .var)
          else return r
        | .ifEq x b th el => do
          let fname := s!"_f{id}"
          let hist' := { id, term := t, fname, params := xs, global } :: hist
          let r1 ← sc p n hist' th
          let r2 ← sc p n hist' el
          let r := Tm.app .ifEq [.var x, b, r1, r2]
          if (← get).used.contains id then
            emit { name := fname, pat := none, params := xs, body := r }
            return .app (.fn fname) (xs.map .var)
          else return r
        | .caseVar x alts => do
          let gname := s!"_g{id}"
          let others := xs.filter (· != x)
          let hist' := { id, term := t, fname := gname, params := x :: others, global } :: hist
          for (c, ys, ta) in alts do
            let r ← sc p n hist' ta
            emit { name := gname, pat := some (c, ys), params := others, body := r }
          return .app (.fn gname) (.var x :: others.map .var)
        | _ => pure t
      tryCatch run fun
        | .rollback id' g θ fresh' =>
          if id' == id then do
            modify fun s => { s with fresh := fresh' }
            let r ← sc p n hist g
            let θ' ← θ.mapM fun (v, u) => do return (v, ← sc p n hist u)
            return r.subst θ'
          else throw (.rollback id' g θ fresh')
        | e => throw e

/-- The residual program and the residual term for `t`, or `none` if `fuel` did not suffice. -/
def supercompile (fuel : Nat) (p : Prog) (t : Tm) : Option (Prog × Tm) :=
  match (sc p fuel [] t).run {} with
  | .ok (r, st) => some (st.defs.reverse, r)
  | .error _ => none

end Transient

inductive Driver | positive | fixed | transient | negative
  deriving Repr

def Driver.specialize : Driver → Nat → Prog → Tm → Option (Prog × Tm)
  | .positive => supercompile
  | .fixed => supercompileFixed
  | .transient => Transient.supercompile
  | .negative => Negative.supercompile

/-- The exact Stage-1 specification made executable. The Stage-0 constants are
    the interpreter, its entry convention and the choice of driver. The quoted
    program passes straight into the initial configuration without decoding.
    The compiler still compares *interpreter* configurations. -/
def compileSelfSuper (d : Driver) (fuel : Nat) (qp qt : Tm) (inputs : Interface) (output : Tm) :
    Option (Prog × Tm) := do
  let t ← unquoteTm qt
  d.specialize fuel selfInterp (f "selfRun" [qp,template inputs t,output])

theorem compileSelfSuper_exact (d fuel p t inputs output) :
    compileSelfSuper d fuel (quoteProg p) (quoteTm t) inputs output =
      d.specialize fuel selfInterp (goal p t inputs output) := by
  simp [compileSelfSuper, goal, unquoteTm_quoteTm]

/-- A proposed compiler after removing interpreter configurations from the
    online driver. Equality of its output to the exact compiler is testable. -/
def compileOnSource (d : Driver) (fuel : Nat) (qp qt : Tm) : Option (Prog × Tm) := do
  let (p,t) ← compileSelfDirect qp qt
  d.specialize fuel p t

/-- For each of the six published source benchmarks, eliminating interpreter
    configurations this way yields a certified target for every closing input. -/
theorem compileOnSource_published (h : (p,t) ∈ Examples.published) :
    ∃ q u, compileOnSource .positive 200 (quoteProg p) (quoteTm t) = some (q,u) ∧
      ∀ σ w, Closes σ t → (Evaluates p (t.subst σ) w ↔ Evaluates q (u.subst σ) w) := by
  simpa [compileOnSource,compileSelfDirect_quote,Driver.specialize] using Examples.published_preserves h

/-- A third control policy. Route D computes a finite dictionary from these
    Stage-1 inputs, then fills and links it with bounded recursion. -/
def compileSelfShapes (qp qt : Tm) : Option (Prog × Tm) := do
  let (p,t) ← compileSelfDirect qp qt
  return Shapes.compile p t

theorem compileSelfShapes_total (p t) :
    ∃ q u, compileSelfShapes (quoteProg p) (quoteTm t) = some (q,u) :=
  ⟨(Shapes.compile p t).1,(Shapes.compile p t).2,by simp [compileSelfShapes,compileSelfDirect_quote]⟩

/-- Literal closed interface. Administrative unfoldings have their own clock. -/
def interpreted (p : Prog) (t : Tm) := f "selfEval" [quoteProg p,quoteTm t]

private def agrees (p : Prog) (t : Tm) : Bool :=
  let qp := quoteProg p
  let qt := quoteTm t
  match evalMeta 200 qp qt with
  | none => false
  | some expected => eval 14000 selfInterp (interpreted p t) == some expected

private def ab := strOf ["A","B"]
private def two := c "S" [c "S" [atom "Z"]]

#guard (strings 3).all fun s => agrees naive (matchAAB.subst [("s",strOf s)])
#guard agrees lists (appApp.subst [("xs",ab),("ys",ab),("zs",ab)]) &&
  agrees lists (revNil.subst [("xs",ab)]) &&
  agrees interp (call "int" [src,two]) &&
  [walker,walkerForced].all (fun p => (strings 2).all fun s => agrees p (walkL0.subst [("i",strOf s)]))

-- Function and constructor names may themselves be generated Q7 names.
-- The ignored operand diverges, both inside a constructor and as an f-argument.
private def demandTest : Prog := growLoop ++
  [fRule "_f12" ["_8"] (atom "Y"), gRule "_g1" "_32.4" ["u"] [] (v "u")]
private def spin := call "f" [atom "Z"]
#guard agrees demandTest (call "_g1" [c "_32.4" [call "_f12" [spin]]]) &&
  agrees demandTest (ifeq (c "Box" [spin]) spin (atom "T") (atom "E")) &&
  agrees demandTest (ifeq (atom "_4") (atom "_4") (atom "T") spin)

private def fails (p : Prog) (t : Tm) : Bool :=
  (evalMeta 32 (quoteProg p) (quoteTm t)).isNone &&
  (eval 160 selfInterp (interpreted p t)).isNone

#guard fails growLoop spin &&
  fails [] (c "Box" [call "missing" []]) &&
  fails [] (.app .ifEq [atom "A"]) &&
  fails demandTest (call "_f12" []) &&
  fails demandTest (call "_g1" [c "_32.4" []]) &&
  fails demandTest (call "_g1" [c "Missing" []]) &&
  fails [] (ifeq (atom "A") (call "missing" []) (atom "T") (atom "E"))


/-- No assumptions about argument constructors in the Code layout. Each
    supplied argument is the Q7 quotation of a ground source value. -/
def codeGoal (p : Prog) (t : Tm) :=
  goal p t (t.fv.map fun x => (x,c "Code")) (c "Code")

#guard (eval 4000 selfInterp ((codeGoal lists revNil).subst [("xs",quoteTm ab)])) ==
  (eval 200 lists (revNil.subst [("xs",ab)])).map quoteTm
#guard checkHygienic selfInterp (goal naive matchAAB [("s",chars)] symbol)

/-- Remove the administrative f-rule g(xs) = h(xs) when comparing control
    flow. The exact compiler always returns the uncontracted text. -/
def contractForwarders (out : Prog × Tm) : Prog × Tm :=
  let (q,u) := out
  let fs := q.filterMap fun r => match r.pat, r.body with
    | none, .app (.fn _) args => if Tm.beqList args (r.params.map v) then some r.name else none
    | _, _ => none
  Shapes.contract fs q u

/-- A certificate relates the *native* entry and output to the source. The
    interpreter ABI and the correctness of either supercompiler are outside
    the trusted argument. A rejected conjecture produces no certificate. -/
def certifyNative (p : Prog) (t : Tm) (out : Option (Prog × Tm))
    (hints : Prog → Tm → List GoalPair) :
    Option {r : Prog × Tm // out = some r ∧ ∀ σ w, Closes σ t →
      (Evaluates p (t.subst σ) w ↔ Evaluates r.1 (r.2.subst σ) w)} :=
  match out with
  | none => none
  | some (q,u) =>
    if ok : checkGraph 100 p t q u (hints q u) then
      some ⟨(q,u),rfl,checkGraph_sound ok⟩
    else none

/-- Transfer conjectures by first-reachable function order. Only checkGraph
    can accept them. For double append its second traversal has its own
    forwarding f-rule, whose equation is supplied separately below. -/
private def sourceHints (p : Prog) (t : Tm) (q : Prog) (u : Tm) : List GoalPair := Id.run do
  let some (srcQ,srcU,hs) := compileWithGraph 200 p t false | return []
  let names := (reachableResFns srcQ srcU).zip (reachableResFns q u)
  return hs.map fun (lhs,rhs) => (lhs,renameFnsTm names rhs)

private def appendHints (q : Prog) (_ : Tm) : List GoalPair := q.filterMap fun r => do
  guard (r.pat.isNone && r.params.length == 2)
  let vs := r.params.map v
  return (call "app" vs,call r.name vs)

/-- Exact through-interpreter output, its independently checked meaning,
    and its relation to the source-driver text before and after forwarding. -/
private def checkNative (p : Prog) (t : Tm) (ds : Interface) (o : Tm)
    (fuel ruleCount : Nat) (same : Bool) (hints : Prog → Tm → List GoalPair) : Bool := Id.run do
  let out := compileSelfSuper .positive fuel (quoteProg p) (quoteTm t) ds o
  let some cert := certifyNative p t out hints | return false
  let some ref := supercompile 200 p t | return false
  return cert.val.1.length == ruleCount && (canonOut cert.val == canonOut ref) == same &&
    canonOut (contractForwarders cert.val) == canonOut (contractForwarders ref)

private def listInputs (t : Tm) : Interface := t.fv.map (fun x => (x,chars))

#guard checkNative fab (call "fab" [v "xs"]) [("xs",chars)] chars 800 3 false
  (sourceHints fab (call "fab" [v "xs"]))
#guard checkNative lists appApp (listInputs appApp) chars 800 6 false appendHints
#guard checkNative lists revNil (listInputs revNil) chars 800 2 true (sourceHints lists revNil)
#guard checkNative naive matchAAB [("s",chars)] symbol 7500 9 true (sourceHints naive matchAAB)

-- The negative driver's equality facts cross the interpreter boundary too.
#guard match compileSelfSuper .negative 7500 (quoteProg naive) (quoteTm matchAAB) [("s",chars)] symbol,
             Negative.supercompile 200 naive matchAAB with
  | some r, some s => r.1.length == 8 && canonOut r == canonOut s
  | _, _ => false

private def growEntry := call "f" [v "x"]
private def growGoal := goal growLoop growEntry [("x",symbol)] symbol
#guard (supercompileFixed 220 selfInterp growGoal).isNone &&
  (Transient.supercompile 80 selfInterp growGoal).isNone &&
  (Transient.supercompile 80 growLoop growEntry).any (fun r => r.1.length == 1)
#guard [supercompile, Transient.supercompile].all fun specialize =>
  (specialize 80 selfInterpTail growGoal).any fun (q,u) =>
    match q, u with
    | [r], .app (.fn n) [] => n == r.name && r.pat.isNone && r.params.isEmpty && r.body == u
    | _, _ => false

end SelfInterp
end Turchin
