import Turchin.Positive

/-! A strict first-order core with passive data islands, open binary spines and
degree-indexed code. A function takes one value (tuples are ordinary spines).
Every operation on code in the object transformer goes through the same value
primitives available to its subject. -/
namespace Turchin.RouteC

inductive Data where
  | sym (s : String)
  | cell (l r : Data)
  deriving BEq, Repr, Inhabited

inductive Term where
  | data (v : Data)
  | var (degree : Nat) (name : String)
  | cell (l r : Term)
  | op (degree : Nat) (tag : String) (arg : Term)
  deriving BEq, Repr, Inhabited

open Term (data var cell op)

def quoteC : Term → Term
  | data a => data a
  | var d x => var (d+1) x
  | cell l r => cell (quoteC l) (quoteC r)
  | op d k a => op (d+1) k (quoteC a)

def unquoteC : Term → Option Term
  | data a => some (data a)
  | var (d+1) x => some (var d x)
  | op (d+1) k a => (unquoteC a).map (op d k)
  | cell l r => return cell (← unquoteC l) (← unquoteC r)
  | _ => none

@[simp] theorem unquoteC_quoteC (t : Term) : unquoteC (quoteC t) = some t := by
  induction t <;> simp_all [quoteC, unquoteC]

def Data.nodes : Data → Nat
  | .sym _ => 1
  | .cell a b => 1 + a.nodes + b.nodes

def size : Term → Nat
  | data a => a.nodes
  | var .. => 1
  | cell l r => 1 + size l + size r
  | op _ _ a => 1 + size a

@[simp] theorem size_quoteC (t : Term) : size (quoteC t) = size t := by
  induction t <;> simp_all [quoteC, size]

def atom (s : String) := data (.sym s)
def v := var 0
def act := op 0
def unit := atom "[]"
def yes := atom "yes"
def no := atom "no"

/-- Canonical passive trees stay in a single statically passive island. -/
def join : Term → Term → Term
  | data a, data b => data (.cell a b)
  | a, b => cell a b

def parts : Term → Option (Term × Term)
  | data (.cell a b) => some (data a, data b)
  | cell a b => some (a,b)
  | _ => none

def sym? : Term → Option String
  | data (.sym s) => some s
  | _ => none

/-- Literal payloads live behind an evaluation barrier. -/
def lit : Term → Term
  | data a => data a
  | t => act "K" t

def known : Term → Option Term
  | data a => some (data a)
  | op 0 "K" x => some x
  | _ => none

/-- Free active occurrences in expression position. The name and value of a
let are outside its binder. Positive-degree code is a literal at this level. -/
def fv0 : Term → List String
  | data _ | op 0 "K" _ => []
  | var 0 x => [x]
  | cell a b => fv0 a ++ fv0 b
  | op 0 "let" (cell (data (.sym x)) (cell rhs body)) =>
    fv0 rhs ++ (fv0 body).filter (· != x)
  | op 0 _ a => fv0 a
  | _ => []

@[simp] theorem fv0_data (a : Data) : fv0 (data a) = [] := rfl
@[simp] theorem fv0_quoteC (t : Term) : fv0 (quoteC t) = [] := by
  induction t <;> simp_all [quoteC, fv0]

def letE (x : String) (rhs body : Term) := act "let" (cell (atom x) (cell rhs body))
def invoke (f : String) (arg : Term) := act "call" (cell (atom f) arg)
def branch (test t e : Term) := act "if" (cell test (cell t e))
def prim (k : String) (a : Term) := act "prim" (cell (atom k) a)

def list (xs : List Term) : Term := xs.foldr join unit

/-- Runtime pairs and program metadata share the same one-layer destructor. -/
def assoc (x : Term) : Term → Option Term
  | cell (cell k val) rest =>
    if x == k then some val else assoc x rest
  | _ => none

def bind (k val env : Term) := cell (cell k val) env

def truth (b : Bool) := if b then yes else no

/-- A finite primitive signature. The probe below dynamically dispatches
exactly this table. It cannot invoke a subject function or execute a command. -/
def valuePrim (k : String) (a : Term) : Option Term := do
  match k, a with
  | "left", a => return (← parts a).1
  | "right", a => return (← parts a).2
  | "tag", data (.sym s) => return atom s
  | "tag", a => return (← parts a).1
  | "kind", data (.sym _) => return atom "atom"
  | "kind", data (.cell ..) => return atom "dataPair"
  | "kind", cell .. => return atom "cell"
  | "kind", var 0 _ => return atom "var"
  | "kind", op 0 _ _ => return atom "op"
  | "kind", _ => return atom "higher"
  | "name", var _ x | "name", op _ x _ => return atom x
  | "arg", op _ _ p => return p
  | "var", data (.sym x) => return v x
  | "op", a =>
    let (t,p) ← parts a
    return act (← sym? t) p
  | "rawPair", a =>
    let (t,p) ← parts a
    return cell t p
  | "eq", a =>
    let (l,r) ← parts a
    return truth (match sym? l, sym? r with | some x, some y => x == y | _, _ => false)
  | "nextName", data (.sym s) => return atom ("$" ++ s)
  | "up", a => return quoteC a
  | "down", a => unquoteC a
  | _, _ => none

/-- Reify success/failure of a single data primitive. Nested probes strictly
strip an argument pair. No branch enters the object evaluator. -/
partial def runPrim (k : String) (a : Term) : Option Term := do
  if k == "probe" then
    let (name, arg) ← parts a
    let key ← sym? name
    return match runPrim key arg with
      | some y => cell yes y
      | none => no
  else valuePrim k a

abbrev Prog := List (String × Term)

def table (p : Prog) := p.foldr (fun (f,b) env => bind (atom f) b env) unit

/-- Both branches share one remaining-work counter. A let evaluates its RHS
once and extends a persistent environment with the resulting value. -/
abbrev Machine := StateT Nat Option

def tick : Machine Unit := do
  match ← get with
  | 0 => failure
  | n+1 => set n

partial def evalM (p env : Term) (e : Term) : Machine Term := do
  tick
  match e with
  | data _ | var (_+1) _ | op (_+1) _ _ => return e
  | var 0 x => liftM (assoc (atom x) env)
  | cell a b => return join (← evalM p env a) (← evalM p env b)
  | op 0 "K" a => return a
  | op 0 "let" (cell (data (.sym x)) (cell rhs body)) =>
    let a ← evalM p env rhs
    evalM p (bind (atom x) a env) body
  | op 0 "if" (cell test (cell t f)) =>
    let b ← evalM p env test
    evalM p env (if b == yes then t else f)
  | op 0 "call" (cell f arg) =>
    let a ← evalM p env arg
    let body ← liftM (assoc f p)
    evalM p (bind (atom "arg") a unit) body
  | op 0 "prim" (cell (data (.sym k)) arg) =>
    let a ← evalM p env arg
    liftM (runPrim k a)
  | _ => failure

def eval (budget : Nat) (p : Prog) (t : Term) (env := unit) :=
  ((evalM (table p) env t).run budget).map Prod.fst

/-! ## One-layer driving and control

The exact positive contractions for a rigid head test are its true and false
edges. A subject can repeat an atom test, but cannot bind a variable-sized
middle segment in a primitive pattern. All recursion is expressed in rules. -/
inductive Guard where
  | symbol (s : String)
  | pair
  deriving BEq, Repr

def satisfies (g : Guard) (t : Term) : Bool :=
  match g with
  | .symbol s => sym? t == some s
  | .pair => (parts t).isSome

inductive Edge where | hit | miss deriving BEq, DecidableEq
def contractions (_ : Guard) := [Edge.hit, Edge.miss]
def accepts (g : Guard) (t : Term) (e : Edge) := e == (if satisfies g t then .hit else .miss)

theorem rigid_partition (g : Guard) (t : Term) :
    (contractions g).filter (accepts g t) = [if satisfies g t then .hit else .miss] := by
  cases h : satisfies g t <;> simp [contractions, List.filter, accepts, h] <;> rfl

/-- Only values can be propagated through a strict binding. A projection may
discard a sibling only when the sibling is a value template. -/
def ready : Term → Bool
  | data _ | var .. | op 0 "K" _ | op (_+1) _ _ => true
  | cell a b => ready a && ready b
  | _ => false

def mkCell (a b : Term) : Term :=
  match known a, known b with
  | some l, some r => lit (join l r)
  | _, _ => cell a b

/-- A failed primitive on known operands remains in the residual program. -/
def reducePrim (k : String) (a : Term) : Term := Id.run do
  if let some x := known a then
    if let some y := runPrim k x then return lit y
  if let cell l r := a then
    if k == "left" && ready r then return l
    if k == "right" && ready l then return r
  return prim k a

/-- Positive propagation for a successful symbol comparison, including aliases
whose original test operand was a lexical variable. -/
def refineSide (env lhs rhs : Term) : Term := Id.run do
  let var 0 x := lhs | return env
  let rhs' := match rhs with
    | var 0 n => (assoc (atom n) env).getD rhs
    | _ => rhs
  if let data (.sym _) := rhs' then return bind (atom x) rhs' env
  return env

def refine (env : Term) : Term → Term
  | op 0 "prim" (cell (data (.sym "eq")) (cell a b)) =>
    refineSide (refineSide env a b) b a
  | _ => env

def dynamicFocus (a : Term) : Bool :=
  match a with
  | cell first _ => (known first).isNone
  | _ => (known a).isNone

private structure Prepared where
  value : Term
  fresh : String
  bindings : List (String × Term)

/-- Name computed fields left-to-right while retaining static siblings. The
stack contains pending strict lets in reverse evaluation order. -/
private def prepare (t : Term) (fresh : String) (bindings : List (String × Term)) : Prepared :=
  if ready t then ⟨t,fresh,bindings⟩ else
    match t with
    | cell l r =>
      let a := prepare l fresh bindings
      let b := prepare r a.fresh a.bindings
      ⟨cell a.value b.value,b.fresh,b.bindings⟩
    | _ => ⟨v fresh,"$" ++ fresh,(fresh,t) :: bindings⟩

/-- Online call unfolding. A second call with unknown leading argument folds
to its generic source equation. Known leading data may drive recursion further.
Computed fields of a strict actual are named before unfolding. -/
partial def drive (p env hist : Term) (fresh : String) (t : Term) : Machine Term := do
  tick
  let go := drive p env hist fresh
  match t with
  | data _ => return t
  | var 0 x => return (assoc (atom x) env).getD t
  | var (_+1) _ | op (_+1) _ _ => return lit t
  | cell a b => return mkCell (← go a) (← go b)
  | op 0 "K" _ => return t
  | op 0 "prim" (cell (data (.sym k)) a) => return reducePrim k (← go a)
  | op 0 "if" (cell test (cell l r)) =>
    let s ← go test
    if let some b := known s then go (if b == yes then l else r)
    else return branch s (← drive p (refine env test) hist fresh l) (← go r)
  | op 0 "let" (cell key@(data (.sym _)) (cell rhs body)) =>
    let a ← go rhs
    if (known a).isSome || (match a with | var 0 _ => true | _ => false) then
      drive p (bind key a env) hist fresh body
    else
      return letE fresh a (← drive p (bind key (v fresh) env) hist ("$" ++ fresh) body)
  | op 0 "call" (cell key@(data (.sym f)) a) =>
    let arg ← go a
    let some b := assoc key p | return invoke f arg
    let q := prepare arg fresh []
    let r ← if dynamicFocus q.value && (assoc key hist).isSome then pure (invoke f q.value)
      else drive p (bind (atom "arg") q.value unit) (bind key yes hist) q.fresh b
    return q.bindings.foldl (fun body (x,rhs) => letE x rhs body) r
  | _ => return t

/-- The input interface reserves dollar-prefixed free names for residual lets.
Closed function bodies have just the lexical parameter 'arg'. -/
def scC (budget : Nat) (p : Prog) (e : Term) : Option (Prog × Term) :=
  ((drive (table p) unit unit "$" e).run budget).map fun (t,_) => (p,t)

/-! ## Object implementation

The following notation constructs ordinary RouteC syntax. Function parameters
are lexical lets projecting a single argument tuple. No Lean callback is
installed in an object function. -/
private def raw (a b : Term) := prim "rawPair" (cell a b)
private def projL := prim "left"
private def projR := prim "right"
private def kind := prim "kind"
private def eq (a b : Term) := prim "eq" (cell a b)
private def is (e : Term) (s : String) := eq e (atom s)
private def ifIs (e : Term) (s : String) := branch (is e s)
private def args (xs : List Term) := xs.foldr cell unit
private def fn (name : String) (xs : List Term) := invoke name (args xs)
private def rVar (name : Term) := prim "var" name
private def rOp (name arg : Term) := prim "op" (cell name arg)
private def build (s : String) (a : Term) := rOp (atom s) a
private def withName (name : String) (rhs body : Term) := letE name rhs body
private def atIdx (i : Nat) (t : Term) : Term :=
  match i with
  | 0 => projL t
  | n+1 => atIdx n (projR t)
private def rule (f : String) (params : List String) (body : Term) : String × Term :=
  (f, params.zipIdx.foldr (fun (x,i) b => letE x (atIdx i (v "arg")) b) body)

private def caseOf (e : Term) (bs : List (String × Term)) (other : Term) :=
  bs.foldr (fun (k,b) tail => ifIs e k b tail) other

private def install (key val env : Term) := raw (raw key val) env
private def getKey (env key dflt : Term) := fn "lookup" [env,key,dflt]
private def isReady (a : Term) := fn "ready" [a]
private def isKnown (a : Term) := fn "known" [a]
private def payload (a : Term) := fn "payload" [a]
private def literal (a : Term) := fn "literal" [a]
private def ecall (f a : Term) := build "call" (raw f a)
private def eprim (f a : Term) := build "prim" (raw f a)
private def ebranch (k l r : Term) := build "if" (raw k (raw l r))
private def elet (x a b : Term) := build "let" (raw x (raw a b))

private def baseRules : Prog := [
  rule "lookup" ["env","key","default"] (
    ifIs (kind (v "env")) "cell"
      (withName "binding" (projL (v "env"))
        (branch (eq (v "key") (projL (v "binding"))) (projR (v "binding"))
          (getKey (projR (v "env")) (v "key") (v "default"))))
      (v "default")),
  rule "known" ["a"] (
    caseOf (kind (v "a"))
      [("atom",yes),("dataPair",yes),("op",is (prim "name" (v "a")) "K")] no),
  rule "payload" ["a"] (ifIs (kind (v "a")) "op" (prim "arg" (v "a")) (v "a")),
  rule "literal" ["a"] (
    caseOf (kind (v "a")) [("atom",v "a"),("dataPair",v "a")] (build "K" (v "a"))),
  rule "ready" ["a"] (caseOf (kind (v "a"))
    [("op",is (prim "name" (v "a")) "K"),
     ("cell",branch (isReady (projL (v "a"))) (isReady (projR (v "a"))) no)] yes),
  rule "mkCell" ["l","r"] (
    branch (isKnown (v "l"))
      (branch (isKnown (v "r")) (literal (cell (payload (v "l")) (payload (v "r"))))
        (raw (v "l") (v "r")))
      (raw (v "l") (v "r"))),
  rule "side" ["env","l","r"] (
    ifIs (kind (v "l")) "var"
      (withName "rhs" (ifIs (kind (v "r")) "var"
        (getKey (v "env") (prim "name" (v "r")) (v "r")) (v "r"))
        (ifIs (kind (v "rhs")) "atom"
          (install (prim "name" (v "l")) (v "rhs") (v "env")) (v "env")))
      (v "env")),
  rule "refine" ["env","test"] (
    ifIs (kind (v "test")) "op"
      (ifIs (prim "name" (v "test")) "prim"
        (withName "a" (prim "arg" (v "test"))
          (ifIs (projL (v "a")) "eq"
            (withName "xy" (projR (v "a"))
              (ifIs (kind (v "xy")) "cell"
                (fn "side" [fn "side" [v "env",projL (v "xy"),projR (v "xy")],
                  projR (v "xy"),projL (v "xy")]) (v "env"))) (v "env"))) (v "env"))
      (v "env")),
  rule "dynamicFocus" ["a"] (
    withName "focus" (ifIs (kind (v "a")) "cell" (projL (v "a")) (v "a"))
      (branch (isKnown (v "focus")) no yes))
]

private def reduceRule := rule "reducePrim" ["k","a"] (
  let fallback := eprim (v "k") (v "a")
  branch (isKnown (v "a"))
    (withName "result" (prim "probe" (cell (v "k") (payload (v "a"))))
      (ifIs (kind (v "result")) "cell" (literal (projR (v "result"))) fallback))
    (ifIs (kind (v "a")) "cell"
      (caseOf (v "k")
        [("left", branch (isReady (projR (v "a"))) (projL (v "a")) fallback),
         ("right",branch (isReady (projL (v "a"))) (projR (v "a")) fallback)] fallback)
      fallback))

private def walk (t env h n : Term) := fn "drive" [t,env,h,n,v "p"]
private def descend (t : Term) := walk t (v "env") (v "hist") (v "fresh")
private def leftArg := projL (v "fields")
private def rightArg := projR (v "fields")
private def thenArg := projL rightArg
private def elseArg := projR rightArg

private def driveLet :=
  withName "rhs" (descend thenArg) (
    let inlineIt := walk elseArg (install leftArg (v "rhs") (v "env")) (v "hist") (v "fresh")
    branch (isKnown (v "rhs")) inlineIt
      (ifIs (kind (v "rhs")) "var" inlineIt
        (elet (v "fresh") (v "rhs")
          (walk elseArg (install leftArg (rVar (v "fresh")) (v "env")) (v "hist")
            (prim "nextName" (v "fresh"))))))


private def driveCall :=
  withName "actual" (descend rightArg) (
    let generic := ecall leftArg (v "actual")
    -- A missing equation is represented by a private higher-degree sentinel.
    let missing := lit (var 1 "missing")
    withName "body" (getKey (v "p") leftArg missing)
      (ifIs (kind (v "body")) "higher"
        -- Positive-degree literal bodies are legal, so use a separate presence query.
        (withName "present" (fn "has" [v "p",leftArg])
          (branch (v "present") (fn "unfold" [v "actual",leftArg,v "body",v "hist",v "fresh",v "p"])
            generic))
        (fn "unfold" [v "actual",leftArg,v "body",v "hist",v "fresh",v "p"])))

private def driveIf :=
  withName "test" (descend leftArg)
    (branch (isKnown (v "test"))
      (ifIs (payload (v "test")) "yes" (descend thenArg) (descend elseArg))
      (ebranch (v "test")
        (walk thenArg (fn "refine" [v "env",leftArg]) (v "hist") (v "fresh"))
        (descend elseArg)))

private def driverRules : Prog := [
  reduceRule,
  rule "has" ["env","key"] (
    ifIs (kind (v "env")) "cell"
      (branch (eq (v "key") (projL (projL (v "env")))) yes
        (fn "has" [projR (v "env"),v "key"])) no),
  rule "prepare" ["a","fresh","frames"] (
    branch (isReady (v "a")) (cell (v "a") (cell (v "fresh") (v "frames")))
      (ifIs (kind (v "a")) "cell"
        (withName "l" (fn "prepare" [projL (v "a"),v "fresh",v "frames"])
          (withName "r" (fn "prepare" [projR (v "a"),projL (projR (v "l")),projR (projR (v "l"))])
            (cell (raw (projL (v "l")) (projL (v "r"))) (projR (v "r")))))
        (cell (rVar (v "fresh")) (cell (prim "nextName" (v "fresh"))
          (install (v "fresh") (v "a") (v "frames")))))),
  rule "wrap" ["frames","body"] (
    ifIs (kind (v "frames")) "cell"
      (withName "frame" (projL (v "frames"))
        (fn "wrap" [projR (v "frames"),elet (projL (v "frame")) (projR (v "frame")) (v "body")]))
      (v "body")),
  rule "unfold" ["actual","key","body","hist","fresh","p"] (
    withName "packed" (fn "prepare" [v "actual",v "fresh",unit])
      (withName "a" (projL (v "packed"))
        (let deeper := walk (v "body") (install (atom "arg") (v "a") unit)
              (install (v "key") yes (v "hist")) (projL (projR (v "packed")))
         fn "wrap" [projR (projR (v "packed")),
           branch (fn "dynamicFocus" [v "a"])
             (branch (getKey (v "hist") (v "key") no) (ecall (v "key") (v "a")) deeper) deeper]))),
  rule "drive" ["t","env","hist","fresh","p"] (
    caseOf (kind (v "t"))
      [("cell", fn "mkCell" [descend (projL (v "t")),descend (projR (v "t"))]),
       ("var", getKey (v "env") (prim "name" (v "t")) (v "t")),
       ("higher", literal (v "t")),
       ("op", withName "fields" (prim "arg" (v "t"))
         (caseOf (prim "name" (v "t"))
           [("let",driveLet),("if",driveIf),("call",driveCall),
            ("prim",fn "reducePrim" [leftArg,descend rightArg])] (v "t")))]
      (v "t")),
  rule "sc" ["module","goal"] (
    withName "p" (prim "down" (v "module"))
      (withName "e" (prim "down" (v "goal"))
        (raw (v "module") (prim "up" (walk (v "e") unit unit (atom "$"))))))
]

def scCCore : Prog := baseRules ++ driverRules
def runCore (budget : Nat) (p : Prog) (e : Term) :=
  eval budget scCCore (fn "sc" [lit (quoteC (table p)),lit (quoteC e)])


/-! ## Translation of the repository benchmarks

Each constructor is its nullary symbol or a pair of tag and field tuple.
The translation is strict. All benchmark arguments range over finite data. -/
mutual
  def fromSGJ : Turchin.Tm → Term
    | .var x => v x
    | .app (.con c) [] => atom c
    | .app (.con c) (a :: as) => cell (atom c) (cell (fromSGJ a) (fromArgs as))
    | .app (.fn f) as => invoke f (fromArgs as)
    | .app .ifEq [a,b,l,r] => branch (eq (fromSGJ a) (fromSGJ b)) (fromSGJ l) (fromSGJ r)
    | .app .ifEq _ => act "malformed" unit
  def fromArgs : List Turchin.Tm → Term
    | [] => unit
    | x :: xs => cell (fromSGJ x) (fromArgs xs)
end

private def bindParams (names : List String) (tuple body : Term) :=
  names.zipIdx.foldr (fun (x,i) b => letE x (atIdx i tuple) b) body

private def clauses : List Turchin.Rule → Term
  | [] => act "noClause" unit
  | r :: rest =>
    match r.pat with
    | none => bindParams r.params (v "arg") (fromSGJ r.body)
    | some (tag, fields) =>
      let arg1 := projL (v "arg")
      let rhs := bindParams fields (projR arg1)
        (bindParams r.params (projR (v "arg")) (fromSGJ r.body))
      ifIs (prim "tag" arg1) tag rhs (clauses rest)

def port (p : Turchin.Prog) : Prog :=
  (p.map (·.name)).eraseDups.map fun f => (f, clauses (p.filter (·.name == f)))

def interpC := port Turchin.interp

def casesC : List (Prog × Term) := [
  (port Turchin.naive, fromSGJ Turchin.matchAAB),
  (port Turchin.lists, fromSGJ Turchin.appApp),
  (port Turchin.lists, fromSGJ Turchin.revNil),
  (interpC, fromSGJ (Turchin.call "int" [Turchin.src, Turchin.v "x"])),
  (port Turchin.walkerForced, fromSGJ Turchin.walkL0)]

def matchesCore (p : Prog) (t : Term) : Bool := Id.run do
  let some (_,r) := scC 200000 p t | return false
  return runCore 4000000 p t == some (cell (quoteC (table p)) (quoteC r))

#guard casesC.all fun (p,t) => matchesCore p t

/-- Reachability for the residual's original, stable-name module. Never enter
quoted data when discovering calls. -/
def calls : Term → List String
  | cell a b => calls a ++ calls b
  | op 0 "call" (cell (data (.sym f)) a) => f :: calls a
  | op 0 "K" _ => []
  | op 0 _ a => calls a
  | _ => []

def link (p : Prog) (r : Term) : Prog := Id.run do
  let mut seen := (calls r).eraseDups
  for _ in [:p.length] do
    let more := (p.filter fun (f,_) => seen.contains f).flatMap fun (_,b) => calls b
    let grown := (seen ++ more).eraseDups
    if grown == seen then break
    seen := grown
  return p.filter fun (f,_) => seen.contains f

/-- An unbounded outer source hole is a passive object tree. The already-quoted
runtime input is ground at compiler-generation time. Build the quoted call
spine without traversing 'src'. -/
def compilerGoal :=
  let goal := prim "up" (build "call"
    (raw (atom "int") (raw (v "src") (raw (lit (v "x")) unit))))
  letE "quotedGoal" goal (fn "sc" [lit (quoteC (table interpC)),v "quotedGoal"])

def second := scC 200000 scCCore compilerGoal

#eval second.map fun (p,t) => (size t,(link p t).map Prod.fst)

/-- Interpret a closed SGJ constructor tree using the passive data ABI. -/
private def passive (t : Turchin.Tm) := eval 10000 [] (fromSGJ t)

private def compareRun (source : Turchin.Prog) (goal : Turchin.Tm)
    (samples : List Turchin.Subst) : Bool := Id.run do
  let p := port source
  let e := fromSGJ goal
  let some (_,r) := scC 200000 p e | return false
  let linked := link p r
  return samples.all fun σ => Id.run do
    let some env := σ.foldrM (m := Option) (init := unit) (fun (x,t) rest => do
      return bind (atom x) (← passive t) rest) | return false
    let some result := (Turchin.eval 10000 source (goal.subst σ)).bind passive | return false
    return eval 100000 p e env == some result && eval 100000 linked r env == some result

private def words (n : Nat) := (Turchin.strings n).map Turchin.strOf
private def one (x : String) (xs : List Turchin.Tm) : List Turchin.Subst := xs.map fun t => [(x,t)]
private def numeral : Nat → Turchin.Tm
  | 0 => Turchin.atom "Z"
  | n+1 => .app (.con "S") [numeral n]

#guard compareRun Turchin.naive Turchin.matchAAB (one "s" (words 6))
#guard compareRun Turchin.lists Turchin.appApp ((words 2).flatMap fun x =>
  (words 2).flatMap fun y => (words 2).map fun z => [("xs",x),("ys",y),("zs",z)])
#guard compareRun Turchin.lists Turchin.revNil (one "xs" (words 5))
#guard compareRun Turchin.interp (Turchin.call "int" [Turchin.src,Turchin.v "x"])
  (one "x" ((List.range 8).map numeral))
#guard compareRun Turchin.walkerForced Turchin.walkL0 (one "i" (words 6))

private def compileAndRun (residual : Prog × Term) (source : Turchin.Tm) : Bool := Id.run do
  let some ast := passive source | return false
  let (core,r) := residual
  let some (cell modCode output) := eval 4000000 (link core r) r (bind (atom "src") ast unit)
    | return false
  let some (_,direct) := scC 200000 interpC (fromSGJ (Turchin.call "int" [source,Turchin.v "x"]))
    | return false
  if modCode != quoteC (table interpC) || output != quoteC direct then return false
  let some emitted := unquoteC output | return false
  return (List.range 5).all fun n => Id.run do
    let x := numeral n
    let some arg := passive x | return false
    let some expected := (Turchin.eval 10000 Turchin.interp (Turchin.call "int" [source,x])).bind passive
      | return false
    return eval 100000 (link interpC emitted) emitted (bind (atom "x") arg unit) == some expected

private def projectionsWork : Bool := Id.run do
  let some result := second | return false
  return [Turchin.atom "X", .app (.con "Lit") [numeral 3], Turchin.src,
    .app (.con "Add") [Turchin.src,Turchin.src]].all (compileAndRun result)

#guard projectionsWork

-- Positive information is observable in the emitted syntax.
#guard (scC 100 [] (branch (eq (v "x") (atom "A")) (v "x") (v "z"))).map Prod.snd ==
  some (branch (eq (v "x") (atom "A")) (atom "A") (v "z"))
-- Sharing is observable for a dynamic RHS used twice.
#guard (scC 100 [] (letE "y" (prim "left" (v "x")) (cell (v "y") (v "y")))).map Prod.snd ==
  some (letE "$" (prim "left" (v "x")) (cell (v "$") (v "$")))

end Turchin.RouteC
