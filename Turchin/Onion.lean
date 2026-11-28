import Std.Data.TreeMap.Basic
import Turchin.Compiler
import Turchin.Negative

/-! # Self-application with level-separated data

All the programs below run in the original first-order core. The raw constructor signature is
an argument of the encoder. The supercompiler itself has no source constructor vocabulary.
-/

namespace Turchin.Onion
open CoreDSL

private def sealedData (view : Tm) : Tm := c "QStatic" [view]

/-- Seal a delayed, one-layer constructor view of a value at the next stage. -/
def encElevated (view : String) (raw : Tm) : Tm := sealedData (f view [raw])

private def listTm (as : List Tm) := as.foldr (fun x xs => c "Cons" [x, xs]) (c "Nil")

/-- A sort names its view and gives the view of each constructor field. The bridge only
reflects constructors. It contains no interpreter equations, target rules, or compiler. -/
abbrev Signature := List (String × List (String × List String))

def bridge (signature : Signature) : Prog :=
  signature.flatMap fun (view, clauses) =>
    clauses.map fun (tag, sorts) =>
      let ys := sorts.zipIdx.map fun (_, i) => "field" ++ toString i
      let fields := (sorts.zip ys).map fun (sort,y) => encElevated sort (vr y)
      gRule view tag ys [] <| c "QApp" [quoteHead (.con tag), listTm fields]

def exprSignature : Signature :=
  [("viewExpr",[("Lit",["viewNum"]), ("X",[]), ("Add",["viewExpr","viewExpr"])]),
   ("viewNum",[("Z",[]), ("S",["viewNum"])])]

mutual
  private def rewrite (atNode : Tm → Tm) : Tm → Tm
    | .var x => atNode (.var x)
    | .app h as => atNode (.app h (rewriteList atNode as))
  private def rewriteList (atNode : Tm → Tm) : List Tm → List Tm
    | [] => []
    | a :: as => rewrite atNode a :: rewriteList atNode as
end

/-- `QStatic` is transparent to structural tests that require a constructor. Tests for
closedness, substitution and forwarding through an ANF continuation can use the seal directly. -/
private def sealedClause (r : Rule) : Option Rule := do
  let some ("QApp", [h, xs]) := r.pat | none
  let val := sealedData (vr "view")
  let original := c "QApp" [vr h, vr xs]
  let forwarded := rewrite (fun t => if t == original then val else t) r.body
  let body :=
    match r.name with
    | "fvRev" => vr "acc"
    | "substTm" => val
    | "embedVar" => c "False"
    | "scTm" => c "ROk" [f "btQuoteData" [val], vr "st"]
    | _ =>
      if !(forwarded.fv.contains h || forwarded.fv.contains xs) then forwarded
      else f r.name (vr "view" :: r.params.map vr)
  return gRule r.name "QStatic" ["view"] r.params body

private def bucketRules : Prog :=
  let entry := vr "ent"
  let push := f "btPush" [vr "global", entry, vr "entries"]
  [ gRule "btSlots" "Nil" [] [] (listTm [c "Cell" [c "HIf", c "Nil"]])
  , gRule "btSlots" "Cons" ["r", "rs"] [] (f "btSlot" [vr "r", vr "rs"])
  , gRule "btSlot" "QRule" ["name","pat","ps","b"] ["rs"]
      (c "Cons" [c "Cell" [c "HFn" [vr "name"], c "Nil"], f "btSlots" [vr "rs"]])
  , gRule "btGet" "Nil" [] ["key"] (c "Nil")
  , gRule "btGet" "Cons" ["cell","rest"] ["key"] (f "btGetCell" [vr "cell", vr "rest", vr "key"])
  , gRule "btGetCell" "Cell" ["k","entries"] ["rest","key"]
      (f "btGetEq" [f "eqHead" [vr "k", vr "key"], vr "entries", vr "rest", vr "key"])
  , gRule "btGetEq" "True" [] ["entries","rest","key"] (vr "entries")
  , gRule "btGetEq" "False" [] ["entries","rest","key"] (f "btGet" [vr "rest", vr "key"])
  , gRule "btPutKey" "QApp" ["h","as"] ["slots","global","ent"]
      (f "btPut" [vr "slots", vr "h", vr "global", entry])
  , gRule "btPut" "Nil" [] ["key","global","ent"] (c "Nil")
  , gRule "btPut" "Cons" ["cell","rest"] ["key","global","ent"]
      (f "btPutCell" [vr "cell", vr "rest", vr "key", vr "global", entry])
  , gRule "btPutCell" "Cell" ["k","entries"] ["rest","key","global","ent"]
      (f "btPutEq" [f "eqHead" [vr "k", vr "key"], vr "k", vr "entries", vr "rest", vr "key", vr "global", entry])
  , gRule "btPutEq" "True" [] ["k","entries","rest","key","global","ent"]
      (c "Cons" [c "Cell" [vr "k", push], vr "rest"])
  , gRule "btPutEq" "False" [] ["k","entries","rest","key","global","ent"]
      (c "Cons" [c "Cell" [vr "k", vr "entries"], f "btPut" [vr "rest", vr "key", vr "global", entry]])
  , gRule "btPush" "True" [] ["ent","entries"] (c "Cons" [entry, vr "entries"])
  , gRule "btPush" "False" [] ["ent","entries"] (c "Cons" [entry, f "btGlobals" [vr "entries"]])
  , gRule "btGlobals" "Nil" [] [] (c "Nil")
  , gRule "btGlobals" "Cons" ["e","rest"] [] (f "btKeepEntry" [vr "e", vr "e", vr "rest"])
  , gRule "btKeepEntry" "Entry" ["id","t","fn","ps","global"] ["e","rest"]
      (f "btKeepGlobal" [vr "global", vr "e", vr "rest"])
  , gRule "btKeepGlobal" "True" [] ["e","rest"] (c "Cons" [vr "e", f "btGlobals" [vr "rest"]])
  , gRule "btKeepGlobal" "False" [] ["e","rest"] (vr "rest") ]

private def pathRules : Prog :=
  [ fRule "sc" ["p","fuel","hist","t","st"]
      (f "btFork" [vr "st", vr "p", vr "fuel", vr "hist", vr "t"])
  , gRule "btFork" "St" ["seed","defs","used"] ["p","fuel","hist","t"]
      (f "btReturn" [f "scFuel" [f "stepNat" [vr "fuel"], vr "p", vr "hist", vr "t",
                    c "St" [c "B1" [vr "seed"], vr "defs", vr "used"]], c "B2" [vr "seed"]])
  , gRule "btReturn" "RFuel" [] ["next"] (c "RFuel")
  , gRule "btReturn" "RRollback" ["id","g","theta","fr"] ["next"]
      (c "RRollback" [vr "id", vr "g", vr "theta", vr "fr"])
  , gRule "btReturn" "ROk" ["r","st"] ["next"] (f "btRestore" [vr "st", vr "r", vr "next"])
  , gRule "btRestore" "St" ["spent","defs","used"] ["r","next"]
      (c "ROk" [vr "r", c "St" [vr "next", vr "defs", vr "used"]]) ]

/-- Rewrite the four fresh-ID sites, separately from arithmetic on list indices and fuel.
The first child of a supply belongs to this invocation, its second child to the next sibling. -/
private def patchNode (owner : String) (t : Tm) : Tm :=
  match t with
  | .app (.fn "incNat") [u] =>
    if ["scActive","scSplitSt","scAllocId","msgVarFound"].contains owner then c "B1" [u]
    else t
  | .app (.fn "scActiveSz") (_ :: k :: st :: h :: as :: p :: n :: hist :: []) =>
    f "scAfterDrive" [f "driveTm" [c "QApp" [h,as], p, k, c "Unit"], st,h,as,p,n,hist]
  | .app (.fn "drive") [p,k,_,u] => f "driveTm" [u, p, k, c "Unit"]
  | .app (.fn fn) ((.var "hist") :: as) =>
    if fn == "findFold" || fn == "findWhistle" then
      f fn (f "btGet" [vr "hist", vr "hd"] :: as)
    else f fn (vr "hist" :: as)
  | .app (.con "Cons") [ent@(.app (.con "Entry") [_,u,_,_,gl]), .var "hist"] =>
    f "btPutKey" [u, vr "hist", gl, ent]
  | .app (.fn "sc") [p,n,.app (.con "Nil") [],u,st] =>
    f "sc" [p,n,f "btSlots" [p],u,st]
  | _ => t

private def dataRules : Prog :=
  [ gRule "btQuoteData" "QStatic" ["view"] [] (f "btQuoteData" [vr "view"])
  , gRule "btQuoteData" "QApp" ["h","as"] [] (c "QApp" [vr "h", f "btQuoteFields" [vr "as"]])
  , gRule "btQuoteFields" "Nil" [] [] (c "Nil")
  , gRule "btQuoteFields" "Cons" ["a","as"] []
      (c "Cons" [f "btQuoteData" [vr "a"], f "btQuoteFields" [vr "as"]]) ]

/-! ### Splitting at recursive uses of elevated fields

For a call `f(QStatic(d), es)`, abstract each exact subcall `f(fieldᵢ, params)` in
a clause body by a separate formal. Supercompile the resulting open body with the
same online driver. Each source node instantiates the residual entry, substituting
recursively compiled fields for those formals. Clause-local definitions can be shared
by every occurrence of that clause. Calls with changed inherited arguments remain in
the body given to the online driver. -/

private def templateRules : Prog :=
  let qapp (h as_ : Tm) := c "QApp" [h,as_]
  let qvar (n : Tm) := c "QVar" [n]
  let qfn := c "HFn" [vr "fn"]
  let root := c "BZ"
  let left (n : Tm) := c "B1" [n]
  let right (n : Tm) := c "B2" [n]
  let coreCall := f "btOnline" [vr "fuel", vr "p", vr "goal"]
  let pargs := ["fuel","p","goal"]
  let extra := pargs.map vr
  let defaultOn (fn tag : String) (ys ps : List String) :=
    gRule fn tag ys (ps ++ pargs) coreCall
  [ fRule "scSupercompile" pargs (f "btGoal" (vr "goal" :: extra))
  , defaultOn "btGoal" "QVar" ["x"] []
  , defaultOn "btGoal" "QStatic" ["view"] []
  , gRule "btGoal" "QApp" ["h","as"] pargs (f "btHead" ([vr "h",vr "as"] ++ extra))
  , defaultOn "btHead" "HCon" ["cn"] ["as"]
  , defaultOn "btHead" "HIf" [] ["as"]
  , gRule "btHead" "HFn" ["fn"] ("as" :: pargs) (f "btArgs" ([vr "as",vr "fn"] ++ extra))
  , defaultOn "btArgs" "Nil" [] ["fn"]
  , gRule "btArgs" "Cons" ["arg","rest"] ("fn" :: pargs)
      (f "btArg" ([vr "arg",vr "rest",vr "fn"] ++ extra))
  , defaultOn "btArg" "QVar" ["x"] ["rest","fn"]
  , defaultOn "btArg" "QApp" ["h","as"] ["rest","fn"]
  , gRule "btArg" "QStatic" ["view"] (["rest","fn"] ++ pargs)
      (f "btCheckClauses" ([f "progClauses" [vr "p",vr "fn"], vr "view",vr "rest",vr "fn"] ++ extra))
  , defaultOn "btCheckClauses" "Nil" [] ["view","rest","fn"]
  , gRule "btCheckClauses" "Cons" ["r","rs"] (["view","rest","fn"] ++ pargs)
      (f "btFinishPlan" [f "btPlan" [c "Cons" [vr "r",vr "rs"],vr "fuel",vr "p",root,c "Nil",c "Nil"],
                         vr "view",vr "rest"])
  , gRule "btFinishPlan" "RFuel" [] ["view","rest"] (c "None")
  , gRule "btFinishPlan" "Plan" ["table","defs"] ["view","rest"]
      (c "Some" [c "Pair" [vr "defs",f "btUse" [vr "view",vr "table",f "btLowerList" [vr "rest"]]]])
  , gRule "btPlan" "Nil" [] ["fuel","p","seed","table","defs"] (c "Plan" [vr "table",vr "defs"])
  , gRule "btPlan" "Cons" ["r","rs"] ["fuel","p","seed","table","defs"]
      (f "btPlanRule" [vr "r",vr "rs",vr "fuel",vr "p",vr "seed",vr "table",vr "defs"])
  , gRule "btPlanRule" "QRule" ["fn","pat","ps","body"] ["rs","fuel","p","seed","table","defs"]
      (f "btPlanPat" [vr "pat",vr "fn",vr "ps",vr "body",vr "rs",vr "fuel",vr "p",vr "seed",vr "table",vr "defs"])
  , gRule "btPlanPat" "Some" ["pat"] ["fn","ps","body","rs","fuel","p","seed","table","defs"]
      (f "btPlanFields" [vr "pat",vr "fn",vr "ps",vr "body",vr "rs",vr "fuel",vr "p",vr "seed",vr "table",vr "defs"])
  , gRule "btPlanFields" "Pair" ["cn","ys"] ["fn","ps","body","rs","fuel","p","seed","table","defs"]
      (let body := f "btAbstract" [vr "body", f "btHoles" [vr "ys",qfn,f "mapQVar" [vr "ps"],root]]
       let result := f "sc" [vr "p",vr "fuel",f "btSlots" [vr "p"],body,c "St" [left (vr "seed"),c "Nil",c "Nil"]]
       f "btPlanBody" [result,vr "cn",vr "ys",vr "ps",vr "rs",vr "fuel",vr "p",vr "seed",vr "table",vr "defs"])
  , gRule "btPlanBody" "RFuel" [] ["cn","ys","ps","rs","fuel","p","seed","table","defs"] (c "RFuel")
  , gRule "btPlanBody" "RRollback" ["id","g","theta","fr"] ["cn","ys","ps","rs","fuel","p","seed","table","defs"] (c "RFuel")
  , gRule "btPlanBody" "ROk" ["tm","st"] ["cn","ys","ps","rs","fuel","p","seed","table","defs"]
      (f "btPlanNext" [vr "st",vr "rs",vr "fuel",vr "p",right (vr "seed"),
        c "Cons" [c "Clause" [vr "cn",vr "ys",vr "ps",vr "tm"],vr "table"],vr "defs"])
  , gRule "btPlanNext" "St" ["spent","ds","used"] ["rs","fuel","p","seed","table","defs"]
      (f "btPlan" [vr "rs",vr "fuel",vr "p",vr "seed",vr "table",f "revAcc" [vr "ds",vr "defs"]])

  , gRule "btHoles" "Nil" [] ["fh","params","i"] (c "Nil")
  , gRule "btHoles" "Cons" ["y","ys"] ["fh","params","i"]
      (c "Cons" [c "Pair" [qapp (vr "fh") (c "Cons" [qvar (vr "y"),vr "params"]),qvar (c "SplV" [root,vr "i"])],
                f "btHoles" [vr "ys",vr "fh",vr "params",f "incNat" [vr "i"]]])
  , gRule "btAbstract" "QVar" ["x"] ["holes"] (qvar (vr "x"))
  , gRule "btAbstract" "QApp" ["h","as"] ["holes"]
      (f "btReplace" [vr "holes",qapp (vr "h") (vr "as"),qapp (vr "h") (f "btAbsList" [vr "as",vr "holes"])])
  , gRule "btReplace" "Nil" [] ["t","default"] (vr "default")
  , gRule "btReplace" "Cons" ["pair","rest"] ["t","default"]
      (f "btCompare" [vr "pair",vr "rest",vr "t",vr "default"])
  , gRule "btCompare" "Pair" ["pat","hole"] ["rest","t","default"]
      (f "btCompared" [f "eqTm" [vr "pat",vr "t"],vr "hole",vr "rest",vr "t",vr "default"])
  , gRule "btCompared" "True" [] ["hole","rest","t","default"] (vr "hole")
  , gRule "btCompared" "False" [] ["hole","rest","t","default"] (f "btReplace" [vr "rest",vr "t",vr "default"])
  , gRule "btAbsList" "Nil" [] ["holes"] (c "Nil")
  , gRule "btAbsList" "Cons" ["a","as"] ["holes"]
      (c "Cons" [f "btAbstract" [vr "a",vr "holes"],f "btAbsList" [vr "as",vr "holes"]])

  , fRule "btUse" ["view","table","rest"] (f "btSelectView" [vr "view",vr "table",vr "rest"])
  , gRule "btSelectView" "QApp" ["h","fields"] ["table","rest"]
      (f "btSelectHead" [vr "h",vr "fields",vr "table",vr "rest"])
  , gRule "btSelectHead" "HCon" ["cn"] ["fields","table","rest"]
      (f "btSelect" [vr "table",vr "cn",vr "fields",vr "table",vr "rest"])
  , gRule "btSelect" "Cons" ["cl","cs"] ["key","fields","table","rest"]
      (f "btClause" [vr "cl",vr "cs",vr "key",vr "fields",vr "table",vr "rest"])
  , gRule "btClause" "Clause" ["cn","ys","ps","r"] ["cs","key","fields","table","rest"]
      (f "btSelected" [f "eqName" [vr "cn",vr "key"],vr "ys",vr "ps",vr "r",vr "cs",vr "key",vr "fields",vr "table",vr "rest"])
  , gRule "btSelected" "False" [] ["ys","ps","r","cs","key","fields","table","rest"]
      (f "btSelect" [vr "cs",vr "key",vr "fields",vr "table",vr "rest"])
  , gRule "btSelected" "True" [] ["ys","ps","r","cs","key","fields","table","rest"]
      (f "btInst" [vr "r", f "btEnv" [vr "ys",vr "fields",vr "table",vr "rest",root,f "zipLists" [vr "ps",vr "rest"]]])
  , gRule "btEnv" "Nil" [] ["fields","table","rest","i","env"] (vr "env")
  , gRule "btEnv" "Cons" ["y","ys"] ["fields","table","rest","i","env"]
      (f "btFields" [vr "fields",vr "y",vr "ys",vr "table",vr "rest",vr "i",vr "env"])
  , gRule "btFields" "Cons" ["val","vs"] ["y","ys","table","rest","i","env"]
      (f "btField" [vr "val",vr "vs",vr "y",vr "ys",vr "table",vr "rest",vr "i",vr "env"])
  , gRule "btField" "QStatic" ["view"] ["vs","y","ys","table","rest","i","env"]
      (c "Cons" [c "Pair" [vr "y",f "btQuoteData" [sealedData (vr "view")]],
        c "Cons" [c "Pair" [c "SplV" [root,vr "i"], f "btUse" [vr "view",vr "table",vr "rest"]],
          f "btEnv" [vr "ys",vr "vs",vr "table",vr "rest",f "incNat" [vr "i"],vr "env"]]])
  , gRule "btLower" "QStatic" ["view"] [] (f "btQuoteData" [sealedData (vr "view")])
  , gRule "btLower" "QVar" ["x"] [] (qvar (vr "x"))
  , gRule "btLower" "QApp" ["h","as"] [] (qapp (vr "h") (f "btLowerList" [vr "as"]))
  , gRule "btLowerList" "Nil" [] [] (c "Nil")
  , gRule "btLowerList" "Cons" ["a","as"] [] (c "Cons" [f "btLower" [vr "a"],f "btLowerList" [vr "as"]])
  , gRule "btInst" "QVar" ["x"] ["env"] (f "lookupSubst" [vr "env",vr "x"])
  , gRule "btInst" "QApp" ["h","as"] ["env"] (qapp (vr "h") (f "btInstList" [vr "as",vr "env"]))
  , gRule "btInstList" "Nil" [] ["env"] (c "Nil")
  , gRule "btInstList" "Cons" ["a","as"] ["env"]
      (c "Cons" [f "btInst" [vr "a",vr "env"],f "btInstList" [vr "as",vr "env"]]) ]

/-- Positive driving with a one-frame contraction, split supplies and a head-indexed history.
All global ancestors in the selected bucket participate in matching and embedding. The
most recent transient of the same head remains available for a renaming fold. -/
def scBtCore : Prog :=
  let replaced := ["sc","tmSize","sizeAcc","sizeAccAfterInc","sizeAccList","drive","driveDepth","scActiveSz"]
  let base := (scCore.filter fun r => !replaced.contains r.name).map fun r =>
    { r with name := if r.name == "scSupercompile" then "btOnline" else r.name,
             body := rewrite (patchNode r.name) r.body }
  templateRules ++ pathRules ++ bucketRules ++ dataRules ++ base.filterMap sealedClause ++ base

def interpGoal (fuel : Nat) (e : Tm) :=
  call "scSupercompile" [natToTm fuel, quoteProg interp,
    c "QApp" [quoteHead (.fn "int"), listTm [encElevated "viewExpr" e, quoteTm (v "x")]]]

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

def compilerInput := scBtCore ++ bridge exprSignature

def compilerGoal := interpGoal 16 (v "src")

/-- The second projection. The static inputs are the five quoted interpreter clauses,
the constructor bridge, the quoted lower variable `x`, and the template depth fuel.
The only free outer variable is the whole source expression. -/
def generatedCompiler : Option (Prog × Tm) := supercompile 3500 compilerInput compilerGoal

private def unary (n : Nat) := wrapS n (atom "Z")

/-- Checks exact equality of quoted output with the *same annotated inner call*, then
decodes and executes the emitted target at all seven inputs. A failed evaluation, quoted
`None`, or undecodable output fails the check before comparing any target values. -/
def sampleAgrees (compiler : Prog × Tm) (e : Tm) : Bool := Id.run do
  let some value := eval 5000 compiler.1 (compiler.2.subst [("src",e)]) | return false
  if eval 50000 compilerInput (interpGoal 16 e) != some value then return false
  let some (some (defs,entry)) := unquoteOut value | return false
  if !checkWellFormed defs || !noInterpSyntax entry || !defs.all (noInterpSyntax ·.body) then return false
  return (List.range 7).all fun n =>
    let x := unary n
    let spec := eval 3000 interp (call "int" [e,x])
    spec.isSome && eval 3000 defs (entry.subst [("x",x)]) == spec

def compilerCost (compiler : Prog × Tm) (e : Tm) : Option Nat :=
  (evalC 5000 compiler.1 (compiler.2.subst [("src",e)])).map Prod.snd

#guard compilerGoal.fv == ["src"]

#guard generatedCompiler.any fun out =>
  out.1.length == 7 && checkWellFormed out.1 && compilerCost out src == some 14 &&
  interpSamples.all fun (_,e) => sampleAgrees out e

#guard match Negative.supercompile 3500 compilerInput compilerGoal, generatedCompiler with
  | some neg, some pos => neg == pos
  | _, _ => false

private def onlineResult (fuel : Nat) (p : Prog) (t : Tm) :=
  (eval 200000 scBtCore (scCoreCall fuel p t)).bind unquoteOut

#guard [(naive,matchAAB), (lists,appApp), (lists,revNil), (interp,call "int" [src,v "x"]),
        (walkerForced,walkL0)].all fun (p,t) =>
  match onlineResult 200 p t, supercompile 200 p t with
  | some (some a), some b => canonOut a == canonOut b
  | _, _ => false

#guard onlineResult 8 growLoop (call "f" [v "x"]) == some none

#guard match onlineResult 200 walker walkL0, supercompile 200 walker walkL0 with
  | some (some (p,a)), some (q,b) =>
    p.length == 21 && q.length == 21 && (strings 6).all fun input =>
      let s := [("i",strOf input)]
      let ref := eval 500 walker (walkL0.subst s)
      ref.isSome && eval 500 p (a.subst s) == ref && eval 500 q (b.subst s) == ref
  | _, _ => false

end Turchin.Onion
