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

/-- Online call unfolding, the algorithm that `scCCore` below implements in the
object language. It is a partial evaluator that inlines, not a supercompiler: a
second call with unknown leading argument is emitted as a call to the
unspecialised source function, so it creates no residual function, has no
memoisation, no whistle and no generalisation. Known leading data may unfold
recursion further. Computed fields of a strict actual are named before unfolding. -/
partial def unfoldM (p env hist : Term) (fresh : String) (t : Term) : Machine Term := do
  tick
  let go := unfoldM p env hist fresh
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
    else return branch s (← unfoldM p (refine env test) hist fresh l) (← go r)
  | op 0 "let" (cell key@(data (.sym _)) (cell rhs body)) =>
    let a ← go rhs
    if (known a).isSome || (match a with | var 0 _ => true | _ => false) then
      unfoldM p (bind key a env) hist fresh body
    else
      return letE fresh a (← unfoldM p (bind key (v fresh) env) hist ("$" ++ fresh) body)
  | op 0 "call" (cell key@(data (.sym f)) a) =>
    let arg ← go a
    let some b := assoc key p | return invoke f arg
    let q := prepare arg fresh []
    let r ← if dynamicFocus q.value && (assoc key hist).isSome then pure (invoke f q.value)
      else unfoldM p (bind (atom "arg") q.value unit) (bind key yes hist) q.fresh b
    return q.bindings.foldl (fun body (x,rhs) => letE x rhs body) r
  | _ => return t

/-- The unfolder returns the ORIGINAL program: its residual term calls source
functions. The input interface reserves dollar-prefixed free names. -/
def unfoldC (budget : Nat) (p : Prog) (e : Term) : Option (Prog × Term) :=
  ((unfoldM (table p) unit unit "$" e).run budget).map fun (t,_) => (p,t)


/-! ## Supercompilation: a symbolic machine and a graph of call configurations

`advance` runs the evaluator of this language as an abstract machine (control,
environment, stack of frames) on values that may contain residual variables,
up to the first step that must leave code behind. `runCall` builds the
process graph over CALL CONFIGURATIONS: a function name, its argument template
(static parts kept, dynamic parts variables), the stack of frames waiting for
its result, and the table of calls whose evaluation was postponed. A
configuration whose unfolding emits code is a node. A node that is an instance
of an ancestor becomes a call to that ancestor's residual function; a node in
which an ancestor is homeomorphically embedded is generalised (most specific
generalisation of the values) or, when the two differ in their frames, split at
the ancestor's stack depth.

What it does not preserve: a call that is not in tail position is postponed
until a primitive, a test or the final result needs its value, and a postponed
call whose value is never needed is not made. The residual program therefore
agrees with the source wherever the source returns a value, and may return a
value where the source fails or loops. Names starting with a dollar sign and
the name `arg` are reserved in the goal. Nothing here proves termination: the
whole run is bounded by the tick budget. -/

/-- Static material inside a configuration: code, frame tags, function names.
Substitution, matching and generalisation never look inside. -/
def stat (t : Term) := act "#" t

/-- Association through passive islands as well as open spines. -/
partial def lookup (k t : Term) : Option Term :=
  match parts t with
  | some (entry, rest) =>
    match parts entry with
    | some (k', val) => if k' == k then some val else lookup k rest
    | none => none
  | none => none

def norm : Term → Term
  | cell a b => mkCell (norm a) (norm b)
  | t => t

/-- Substitution for a residual variable in machine data. -/
def subst (x : String) (u : Term) : Term → Term
  | var 0 y => if x == y then u else var 0 y
  | cell a b => mkCell (subst x u a) (subst x u b)
  | t => t

def hasStat : Term → Bool
  | cell a b => hasStat a || hasStat b
  | op 0 "#" _ => true
  | _ => false

/-- Residual variables, each once, in order of first occurrence. -/
def varsAcc : Term → List String → List String
  | var 0 x, acc => if acc.contains x then acc else acc ++ [x]
  | cell a b, acc => varsAcc b (varsAcc a acc)
  | _, acc => acc

def kList : Term → List Term
  | cell f rest => f :: kList rest
  | _ => []

def tuple (xs : List Term) := xs.foldr cell unit

def frame (tag : String) (code slots : Term) := cell (stat (cell (atom tag) code)) slots

def trim (xs : List String) (env : Term) : Term :=
  xs.eraseDups.foldr (fun x acc => match lookup (atom x) env with
    | some val => bind (atom x) val acc
    | none => acc) unit

/-- `env = some _`: evaluate the expression `ctl`. `env = none`: return the
value `ctl` to the top frame of `k`. `defs` are the postponed calls
`(variable, function, argument)`, `memo` the primitive applications already
named in the residual code on this path. -/
structure State where
  ctl : Term
  env : Option Term
  k : Term := unit
  defs : List (String × String × Term) := []
  memo : List (Term × Term) := []
  fresh : String := "$"
  deriving Inhabited

def State.subst (x : String) (u : Term) (s : State) : State :=
  { s with
    ctl := if s.env.isSome then s.ctl else RouteC.subst x u s.ctl
    env := s.env.map (RouteC.subst x u)
    k := RouteC.subst x u s.k
    defs := s.defs.map fun (d,g,vb) => (d,g,RouteC.subst x u vb)
    memo := s.memo.map fun (a,b) => (RouteC.subst x u a, RouteC.subst x u b) }

inductive Outcome where
  | done (s : State)
  | call (f : String) (arg : Term) (s : State)
  /-- `spare`: the sibling projection of one already emitted. It can be dropped
  when unused without changing where the residual program fails. -/
  | bind (x : String) (rhs : Term) (spare : Bool) (s : State)
  | branch (test : Term) (hit miss : State)
  /-- An expression that fails whenever it is evaluated: nothing follows it. -/
  | stuck (e : Term)
  deriving Inhabited

def deferred (s : State) (t : Term) : Option String :=
  (varsAcc t []).find? fun x => s.defs.any (·.1 == x)

def emit (s : State) (rhs : Term) : Outcome :=
  .bind s.fresh rhs false { s with ctl := v s.fresh, env := none, fresh := "$" ++ s.fresh }

/-- Enter the postponed call `d`. Its result replaces `d` in everything that
waits, and the value that needed it is returned again. -/
def force (s : State) (d : String) : Option Outcome :=
  (s.defs.find? (·.1 == d)).map fun (_,g,vb) =>
    .call g vb { s with
      k := cell (frame "wait" unit (v d)) (cell (frame "hold" unit s.ctl) s.k)
      defs := s.defs.filter (·.1 != d) }

def eqFact (s : State) (val : Term) : Option (Term × Term) := do
  let (key, _) ← s.memo.find? fun (key, y) =>
    y == val && (parts key).map (·.1) == some (atom "eq")
  parts (← parts key).2

/-- Positive information: in the true branch the test is `yes`, and a variable
compared with a symbol is that symbol, everywhere in the configuration. -/
def refineHit (val : Term) (s : State) : State :=
  let fact := eqFact s val
  let s := match val with
    | var 0 m => s.subst m yes
    | _ => s
  match fact with
  | some (var 0 x, data (.sym a)) => s.subst x (atom a)
  | some (data (.sym a), var 0 x) => s.subst x (atom a)
  | _ => s

def refineMiss (val : Term) (s : State) : State :=
  match val, eqFact s val with
  | var 0 m, some _ => s.subst m no
  | _, _ => s

/-- Run to the first event. A projection of a variable `x` names both halves
(the tag when a successful test already fixed it) and replaces `x` by the pair
in the whole configuration: this is the structural positive information. -/
partial def advance (p : Term) (s : State) : Machine Outcome := do
  tick
  match s.env with
  | some env =>
    let ret (val : Term) := advance p { s with ctl := val, env := none }
    let push (e fr : Term) := advance p { s with ctl := e, k := cell fr s.k }
    match s.ctl with
    | data a => ret (data a)
    | var 0 x => ret ((lookup (atom x) env).getD (v x))
    | var (d+1) x => ret (lit (var (d+1) x))
    | op (d+1) g a => ret (lit (op (d+1) g a))
    | op 0 "K" a => ret (lit a)
    | cell a b => push a (frame "cellL" b env)
    | op 0 "prim" (cell (data (.sym g)) a) => push a (frame "prim" (atom g) unit)
    | op 0 "if" (cell t (cell l r)) => push t (frame "if" (cell l r) env)
    | op 0 "let" (cell (data (.sym x)) (cell rhs body)) =>
      push rhs (frame "let" (cell (atom x) body) env)
    | op 0 "call" (cell (data (.sym f)) a) => push a (frame "call" (atom f) unit)
    | e => return .stuck e
  | none =>
    let val := s.ctl
    match s.k with
    | cell (cell (op 0 "#" (cell (data (.sym tag)) code)) slots) rest =>
      let s' := { s with k := rest }
      match tag, code with
      | "cellL", _ =>
        advance p { s' with ctl := code, env := some slots, k := cell (frame "cellR" unit val) rest }
      | "cellR", _ => advance p { s' with ctl := mkCell slots val }
      | "hold", _ => advance p { s' with ctl := slots }
      | "wait", _ =>
        match slots with
        | var 0 d => advance p { (s'.subst d val) with ctl := val }
        | _ => failure
      | "let", cell (data (.sym x)) body =>
        advance p { s' with ctl := body, env := some (bind (atom x) val slots) }
      | "if", cell l r =>
        let go (e : Term) := advance p { s' with ctl := e, env := some slots }
        match known val, val with
        | some b, _ => go (if b == yes then l else r)
        | none, cell .. => go r
        | none, _ =>
          match deferred s val with
          | some d => liftM (force s d)
          | none =>
            return .branch val (refineHit val { s' with ctl := l, env := some slots })
              (refineMiss val { s' with ctl := r, env := some slots })
      | "call", data (.sym f) =>
        match assoc (atom f) p with
        | none =>
          match deferred s val with
          | some d => liftM (force s d)
          | none => return emit s' (invoke f val)
        | some _ =>
          if rest == unit then return .call f val s'
          else advance p { s' with
            ctl := v s.fresh, fresh := "$" ++ s.fresh, defs := (s.fresh, f, val) :: s.defs }
      | "prim", data (.sym g) =>
        let ret (y : Term) := advance p { s' with ctl := y }
        match known val with
        | some x =>
          match runPrim g x with
          | some y => ret (lit y)
          | none => return .stuck (prim g val)
        | none =>
          match g, val with
          | "left", cell l _ => ret l
          | "right", cell _ r => ret r
          | "tag", cell l _ => ret l
          | _, _ =>
            match deferred s val with
            | some d => liftM (force s d)
            | none =>
              let key (h : String) := norm (cell (atom h) val)
              let memo (h : String) := s.memo.lookup (key h)
              let learn (h : String) (spare : Bool) : Outcome :=
                .bind s.fresh (prim h val) spare
                  { s with memo := (key h, v s.fresh) :: s.memo, fresh := "$" ++ s.fresh }
              let name : Machine Outcome :=
                match memo g with
                | some y => ret y
                | none => return .bind s.fresh (prim g val) false { s' with
                    ctl := v s.fresh, memo := (key g, v s.fresh) :: s.memo, fresh := "$" ++ s.fresh }
              match val with
              | var 0 x =>
                if g == "left" || g == "right" then
                  let tagged := match memo "tag" with
                    | some (data (.sym t)) => some (atom t)
                    | _ => none
                  match tagged <|> memo "left", memo "right" with
                  | some l, some r =>
                    advance p { (s'.subst x (mkCell l r)) with ctl := if g == "left" then l else r }
                  | none, some _ => return learn "left" (g == "right")
                  | some _, none => return learn "right" (g == "left" && tagged.isNone)
                  | none, none => return learn g false
                else name
              | _ => name
      | _, _ => failure
    | _ => return .done s

/-! ### Configurations: instance, embedding, generalisation -/

/-- Postponed calls reachable from the given variables. -/
def reach (defs : List (String × String × Term)) (roots : List String) : List String := Id.run do
  let isDef (x : String) := defs.any (·.1 == x)
  let mut seen := roots.filter isDef
  for _ in [:defs.length] do
    let more := (defs.filter fun (d,_,_) => seen.contains d).flatMap fun (_,_,vb) =>
      (varsAcc vb []).filter isDef
    let grown := (seen ++ more).eraseDups
    if grown.length == seen.length then break
    seen := grown
  return seen

/-- A frame keeps the whole environment of its code. In a configuration only
the variables that code mentions count. -/
def trimFrame : Term → Term
  | cell (op 0 "#" (cell (data (.sym tag)) code)) env =>
    let keep := match tag, code with
      | "cellL", b => some (fv0 b)
      | "if", cell l r => some (fv0 l ++ fv0 r)
      | "let", cell (data (.sym x)) body => some ((fv0 body).filter (· != x))
      | _, _ => none
    match keep with
    | some xs => frame tag code (trim xs env)
    | none => frame tag code env
  | fr => fr

def waits (k : Term) : List String := (kList k).filterMap fun
  | cell (op 0 "#" (cell (data (.sym "wait")) _)) (var 0 d) => some d
  | _ => none

/-- The configuration as one term, and its bound variables (postponed calls
and the variables that `wait` frames will replace). -/
def mkKey (f : String) (arg : Term) (s : State) : Term × List String :=
  let k := tuple ((kList s.k).map trimFrame)
  let live := reach s.defs (varsAcc (cell arg k) [])
  let ds := s.defs.filter fun (d,_,_) => live.contains d
  let table := ds.foldr (fun (d,g,vb) acc => cell (cell (v d) (cell (stat (atom g)) vb)) acc) unit
  (norm (cell (stat (atom f)) (cell arg (cell k table))), ds.map (·.1) ++ waits s.k)

partial def unTable (t : Term) : List (String × String × Term) :=
  match parts t with
  | some (cell (var 0 d) (cell (op 0 "#" (data (.sym g))) vb), rest) => (d,g,vb) :: unTable rest
  | _ => []

def unKey (g : Term) : Option (Term × Term × List (String × String × Term)) := do
  let (_, rest) ← parts g
  let (arg, rest) ← parts rest
  let (k, table) ← parts rest
  return (arg, k, unTable table)

/-- `matchT pat t σ`: extend `σ` so that `pat` under `σ` is `t`. -/
partial def matchT (pat t : Term) (σ : List (String × Term)) : Option (List (String × Term)) :=
  match pat with
  | var 0 x =>
    match σ.lookup x with
    | some u => if u == t then some σ else none
    | none => some ((x,t) :: σ)
  | data _ => if pat == t then some σ else none
  | _ =>
    match parts pat, parts t with
    | some (a,b), some (c,d) => (matchT a c σ).bind (matchT b d)
    | none, none => if pat == t then some σ else none
    | _, _ => none

/-- The whistle: homeomorphic embedding over the binary structure. Variables
embed in variables; symbols, static leaves and literals embed in themselves. -/
partial def embeds (a b : Term) : Bool :=
  let couple := match a, b with
    | var 0 _, var 0 _ => true
    | _, _ =>
      match parts a, parts b with
      | some (a1,a2), some (b1,b2) => embeds a1 b1 && embeds a2 b2
      | none, none => a == b
      | _, _ => false
  couple || match parts b with
    | some (l,r) => embeds a l || embeds a r
    | none => false

/-- The number of leading fields of its argument that a function body projects:
its arity under the tuple convention, `0` when it never takes `arg` apart. -/
def argDepth : Term → Nat
  | op 0 "prim" (cell (data (.sym g)) a) =>
    let rec spine : Term → Option Nat
      | var 0 "arg" => some 0
      | op 0 "prim" (cell (data (.sym "right")) b) => (spine b).map (· + 1)
      | _ => none
    match g, spine a with
    | "left", some i => i + 1
    | "right", some i => i + 1
    | _, _ => argDepth a
  | cell a b => max (argDepth a) (argDepth b)
  | op 0 "K" _ => 0
  | op 0 _ a => argDepth a
  | _ => 0

/-- The whistle on configurations of one function: the first `n` fields of the
argument are compared field by field, the rest of the argument, the stack and
the postponed calls as whole terms. For a fixed function this is a product of
finitely many embeddings. -/
def whistle (n : Nat) (a b : Term) : Bool :=
  let rec fields : Nat → Term → Term → Bool
    | 0, a, b => embeds a b
    | n+1, a, b =>
      match parts a, parts b with
      | some (a1,a2), some (b1,b2) => embeds a1 b1 && fields n a2 b2
      | _, _ => embeds a b
  match parts a, parts b with
  | some (f, a'), some (g, b') =>
    f == g && match parts a', parts b' with
      | some (x, k), some (y, l) => fields n x y && embeds k l
      | _, _ => false
  | _, _ => false

structure MsgSt where
  fresh : String
  /-- `(a, b, x)`: the variable `x` stands for `a` on the left and `b` on the right. -/
  pairs : List (Term × Term × String)

partial def msgT (a b : Term) (s : MsgSt) : Term × MsgSt :=
  if a == b then (a, s) else
  match parts a, parts b with
  | some (a1,a2), some (b1,b2) =>
    let (l, s) := msgT a1 b1 s
    let (r, s) := msgT a2 b2 s
    (mkCell l r, s)
  | _, _ =>
    match s.pairs.find? fun (a', b', _) => a' == a && b' == b with
    | some (_, _, x) => (v x, s)
    | none => (v s.fresh, { fresh := "$" ++ s.fresh, pairs := (a, b, s.fresh) :: s.pairs })

structure Node where
  name : String
  key : Term
  params : List String
  bound : List String
  /-- Number of frames. -/
  stack : Nat

/-- The arguments with which a configuration is a call of the node's residual
function. A parameter stands for a value in which nothing is pending. -/
def foldTo (n : Node) (key : Term) (bound : List String) : Option (List Term) := do
  let θ ← matchT n.key key []
  let ok := θ.all fun (x,u) =>
    if n.bound.contains x then (match u with | var 0 y => bound.contains y | _ => false)
    else !hasStat u && (varsAcc u []).all (!bound.contains ·)
  if ok then some (n.params.map fun x => (θ.lookup x).getD (v x)) else none

/-- A residual function receives its parameters as one spine without a
terminator: a single parameter is the argument itself. -/
def pack : List Term → Term
  | [] => unit
  | [x] => x
  | x :: xs => cell x (pack xs)

def unpack (params : List String) (body : Term) : Term :=
  let rec go : List String → Term → Term
    | [], _ => body
    | [x], rest => letE x rest (go [] rest)
    | x :: xs, rest => letE x (prim "left" rest) (go xs (prim "right" rest))
  go params (v "arg")

def occurs (x : String) : Term → Nat
  | var 0 y => if x == y then 1 else 0
  | cell a b => occurs x a + occurs x b
  | op 0 "K" _ => 0
  | op 0 _ a => occurs x a
  | _ => 0

/-- Substitution in residual code, where a cell is an expression. -/
def substE (x : String) (u : Term) : Term → Term
  | var 0 y => if x == y then u else var 0 y
  | cell a b => cell (substE x u a) (substE x u b)
  | op 0 "K" a => op 0 "K" a
  | op 0 k a => op 0 k (substE x u a)
  | t => t

/-- `nodes`: every recorded configuration whose residual body is complete,
with that body. Only those in `used` reach the residual program. -/
structure Gen where
  nodes : List (Node × Term) := []
  used : List String := []
  next : String := "$"

abbrev G := StateT Gen Machine

def isVar0 : Term → Bool
  | var 0 _ => true
  | _ => false

def wrap (bs : List (String × Term)) (body : Term) : Term :=
  bs.foldr (fun (x,r) acc => letE x r acc) body

mutual
partial def runState (p : Term) (hist : List Node) (s : State) : G Term := do
  finish p hist (← advance p s)

partial def finish (p : Term) (hist : List Node) : Outcome → G Term
  | .done s => settle p hist s
  | .stuck e => return e
  | .call f arg s => runCall p hist f arg s
  | .branch t hit miss => return branch t (← runState p hist hit) (← runState p hist miss)
  | .bind x rhs spare s => do
    let next ← advance p s
    match next, rhs with
    | .branch (var 0 y) hit miss, op 0 "prim" (cell (data (.sym "eq")) _) =>
      -- Both branches replace the result of a symbol comparison by its value.
      if x == y then return branch rhs (← runState p hist hit) (← runState p hist miss)
      else return letE x rhs (← finish p hist next)
    | _, _ =>
      let r ← finish p hist next
      -- A primitive named for one use goes back to its place of use.
      return match occurs x r, rhs with
        | 0, _ => if spare then r else letE x rhs r
        | 1, op 0 "prim" _ => substE x rhs r
        | _, _ => letE x rhs r

/-- A final value names every postponed call it still mentions. -/
partial def settle (p : Term) (hist : List Node) (s : State) : G Term := do
  match deferred s s.ctl with
  | none => return s.ctl
  | some d =>
    let (bs, s') ← forceVar p hist d s
    return wrap bs (← settle p hist s')

/-- Residualise the postponed call `d` on an empty stack. The postponed calls
it mentions go with it, except those something else also mentions: these are
residualised first, so that no call is made twice. -/
partial def forceVar (p : Term) (hist : List Node) (d : String) (s : State) :
    G (List (String × Term) × State) := do
  let some (_, g, vb) := s.defs.find? (·.1 == d) | return ([], s)
  let others := s.defs.filter (·.1 != d)
  let inner := reach others (varsAcc vb [])
  let outside := varsAcc (cell s.ctl s.k) [] ++
    (others.filter fun (n,_,_) => !inner.contains n).flatMap fun (_,_,t) => varsAcc t []
  match inner.find? (outside.contains ·) with
  | some n =>
    let (bs, s1) ← forceVar p hist n s
    let (cs, s2) ← forceVar p hist d s1
    return (bs ++ cs, s2)
  | none =>
    let r ← runCall p hist g vb { s with
      k := unit, defs := others.filter fun (n,_,_) => inner.contains n }
    let s' := { s with defs := others.filter fun (n,_,_) => !inner.contains n }
    -- A result that is already a value needs no name.
    return if ready r then ([], s'.subst d (norm r)) else ([(d, r)], s')

/-- A call configuration. Unfold it and look ahead: if the machine reaches
another call or a value without emitting code, this one is transient and is
not recorded. Otherwise fold, generalise, split or record it, in that order. -/
partial def runCall (p : Term) (hist : List Node) (f : String) (arg : Term) (s : State) :
    G Term := do
  let some body := assoc (atom f) p | failure
  let enter : State := { s with ctl := body, env := some (bind (atom "arg") arg unit) }
  match ← advance p enter with
  | .call f' arg' s' => runCall p hist f' arg' s'
  | .done s' => settle p hist s'
  | .stuck e => return e
  | _ =>
    let (key, bound) := mkKey f arg s
    if let some (n, args) := hist.findSome? fun n => (foldTo n key bound).map (n, ·) then
      modify fun g => { g with used := n.name :: g.used }
      return invoke n.name (pack args)
    -- A completed configuration elsewhere in the graph: the same one up to renaming.
    let twin := (← get).nodes.findSome? fun (n, _) =>
      match foldTo n key bound with
      | some args => if args.all isVar0 && args.eraseDups.length == args.length then some (n, args) else none
      | none => none
    if let some (n, args) := twin then
      modify fun g => { g with used := n.name :: g.used }
      return invoke n.name (pack args)
    -- The body of a residual function may rely on its configuration only, so
    -- what was learnt about primitives outside it is dropped here.
    let record : G Term := do
      let name := (← get).next
      modify fun g => { g with next := "$" ++ name }
      let params := (varsAcc key []).filter (!bound.contains ·)
      let node : Node := ⟨name, key, params, bound, (kList s.k).length⟩
      let r ← runState p (node :: hist) { enter with memo := [] }
      modify fun g => { g with nodes := (node, unpack params r) :: g.nodes }
      if (← get).used.contains name then return invoke name (pack (params.map v))
      else return r
    let some anc := hist.find? fun n => whistle (argDepth body) n.key key | record
    let (g, ms) := msgT anc.key key { fresh := s.fresh, pairs := [] }
    let isBound (t : Term) := match t with
      | var 0 y => bound.contains y
      | _ => false
    -- A variable of this configuration that the ancestor also has as one variable keeps its name.
    let renamed (b : Term) := isVar0 b && (ms.pairs.filter fun (_, b', _) => b' == b).length == 1
    let same := ms.pairs.filter fun (_, b, _) => renamed b
    let real := ms.pairs.filter fun (_, b, _) => !renamed b
    let valid := same.all (fun (a, b, _) => !isBound b || isVar0 a) &&
      real.all fun (a, b, _) => !hasStat a && !hasStat b && (varsAcc b []).all (!bound.contains ·)
    if valid then
      if real.isEmpty then record else
      let g := same.foldl (fun g (_, b, x) => subst x b g) g
      let some (arg', k', defs') := unKey g | failure
      let r ← runCall p hist f arg' { s with k := k', defs := defs', fresh := ms.fresh }
      return real.foldl (fun r (_, b, x) => letE x b r) r
    else
      -- The frames differ: cut the stack.
      let ks := kList s.k
      let sv := { s with ctl := arg, env := none }
      if ks.isEmpty then
        match deferred s arg, arg with
        | some d, _ =>
          let (bs, s') ← forceVar p hist d sv
          return wrap bs (← runCall p hist f s'.ctl s')
        | none, var 0 _ => record
        | none, _ =>
          return letE s.fresh arg
            (← runCall p hist f (v s.fresh) { s with defs := [], fresh := "$" ++ s.fresh })
      else
        -- A `wait` above the cut must not bind a variable used below it.
        let c := Id.run do
          let mut c := if ks.length > anc.stack then anc.stack else 0
          for _ in [:ks.length] do
            let below := varsAcc (tuple (ks.drop c)) []
            match (ks.take c).zipIdx.find? fun (fr, _) => (waits (cell fr unit)).any below.contains with
            | some (_, i) => c := i
            | none => break
          return c
        let top := tuple (ks.take c)
        let bot := tuple (ks.drop c)
        let live := reach s.defs (varsAcc (cell arg top) [])
        let outside := varsAcc bot [] ++
          (s.defs.filter fun (n,_,_) => !live.contains n).flatMap fun (_,_,t) => varsAcc t []
        match live.find? (outside.contains ·) with
        | some d =>
          let (bs, s') ← forceVar p hist d sv
          return wrap bs (← runCall p hist f s'.ctl s')
        | none =>
          let r ← runCall p hist f arg { s with
            k := top, defs := s.defs.filter fun (n,_,_) => live.contains n }
          let x := s.fresh
          let others := s.defs.filter fun (n,_,_) => !live.contains n
          let rest ← runState p hist
            { ctl := v x, env := none, k := bot, defs := others, fresh := "$" ++ x }
          return letE x r rest
end

/-- The residual program consists of the new functions only: one per
configuration that some descendant folded to. A function missing from `p`
stays a residual call. -/
def scC (budget : Nat) (p : Prog) (e : Term) : Option (Prog × Term) :=
  let env := (fv0 e).eraseDups.foldr (fun x acc => bind (atom x) (v x) acc) unit
  (((runState (table p) [] { ctl := e, env := some env }).run {}).run budget).map
    fun ((t, g), _) => ((g.nodes.reverse.filter fun (n, _) => g.used.contains n.name).map
      fun (n, body) => (n.name, body), t)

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
  let some (_,r) := unfoldC 200000 p t | return false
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

/-- Interpret a closed SGJ constructor tree using the passive data ABI. -/
private def passive (t : Turchin.Tm) := eval 10000 [] (fromSGJ t)

private def envOf (σ : Turchin.Subst) : Option Term :=
  σ.foldrM (m := Option) (init := unit) fun (x,t) rest => do
    return bind (atom x) (← passive t) rest

/-- The residual program agrees with the source program, under both evaluators,
on each sample. -/
private def compareRun (source : Turchin.Prog) (goal : Turchin.Tm)
    (samples : List Turchin.Subst) : Bool := Id.run do
  let p := port source
  let e := fromSGJ goal
  let some (q,r) := scC 200000 p e | return false
  return samples.all fun σ => Id.run do
    let some env := envOf σ | return false
    let some result := (Turchin.eval 10000 source (goal.subst σ)).bind passive | return false
    return eval 100000 p e env == some result && eval 100000 q r env == some result

/-- Evaluator steps used. -/
def ticks (p : Prog) (t env : Term) (budget := 10000000) : Option Nat :=
  ((evalM (table p) env t).run budget).map fun (_,left) => budget - left

private def words (n : Nat) := (Turchin.strings n).map Turchin.strOf
private def one (x : String) (xs : List Turchin.Tm) : List Turchin.Subst := xs.map fun t => [(x,t)]
private def numeral : Nat → Turchin.Tm
  | 0 => Turchin.atom "Z"
  | n+1 => .app (.con "S") [numeral n]

private def residualOf (source : Turchin.Prog) (goal : Turchin.Tm) :=
  scC 200000 (port source) (fromSGJ goal)

/-- Evaluator steps of the source and of the residual program on one input. -/
private def runOf (source : Turchin.Prog) (goal : Turchin.Tm) (σ : Turchin.Subst) : Option (Nat × Nat) := do
  let p := port source
  let e := fromSGJ goal
  let (q,r) ← residualOf source goal
  let env ← envOf σ
  return (← ticks p e env, ← ticks q r env)

/-- Steps per element: the measurements at sizes 10, 20 and 40 lie on one line
for both programs, and these are the two slopes over ten elements. -/
private def slopes (f : Nat → Option (Nat × Nat)) : Option (Nat × Nat) := do
  let (a,a') ← f 10
  let (b,b') ← f 20
  let (c,c') ← f 40
  if c - b == 2 * (b - a) && c' - b' == 2 * (b' - a') then some (b - a, b' - a') else none

private def run (c : String) (n : Nat) (last : List String) := Turchin.strOf (List.replicate n c ++ last)

/-- Symbols of a residual expression, quoted material excluded. -/
def syms : Term → List String
  | data (.sym s) => [s]
  | data (.cell a b) => syms (data a) ++ syms (data b)
  | cell a b => syms a ++ syms b
  | op 0 "K" _ => []
  | op 0 _ a => syms a
  | _ => []

/-- The arguments of the calls in a residual expression. -/
def callArgs : Term → List Term
  | cell a b => callArgs a ++ callArgs b
  | op 0 "call" (cell _ a) => a :: callArgs a
  | op 0 "K" _ => []
  | op 0 _ a => callArgs a
  | _ => []

/-- Variables that name the result of a call. -/
def callResults : Term → List String
  | cell a b => callResults a ++ callResults b
  | op 0 "let" (cell (data (.sym x)) (cell rhs body)) =>
    (match rhs with | op 0 "call" _ => [x] | _ => []) ++ callResults rhs ++ callResults body
  | op 0 "K" _ => []
  | op 0 _ a => callResults a
  | _ => []

private def bodies (r : Prog × Term) : List Term := r.2 :: r.1.map (·.2)

/-- Every call in the residual program is a call of a residual function. -/
private def closed (r : Prog × Term) : Bool :=
  (bodies r).all fun b => (calls b).all fun f => r.1.any (·.1 == f)

/-! ### The matcher for `AAB`

Two residual functions: `$` has read nothing, `$$` has read one `A`. The pattern
is not a run-time value any more: no call passes a pattern character, so no
residual function holds the pair (pattern, string) on which the source matcher
restarts. On `A^n B` both programs are linear; the residual one takes 74 steps
per character against 377. On a mismatch after `AA` the residual program calls
`$$` on a rebuilt cell and compares that character with `A` once more: positive
information only, as in `Positive.lean`. -/
#guard (residualOf Turchin.naive Turchin.matchAAB).any fun r =>
  r.1.length == 2 && closed r &&
  (bodies r).all fun b => (callArgs b).all fun a => !(syms a).contains "A" && !(syms a).contains "B"
#guard slopes (fun n => runOf Turchin.naive Turchin.matchAAB [("s", run "A" n ["B"])]) == some (3770, 740)
#guard compareRun Turchin.naive Turchin.matchAAB (one "s" (words 6))

/-! ### Double append

The source walks `xs` twice (82 steps per element of `xs`, twice the 41 per
element of `ys`). The residual function `$` walks `xs` once, 44 steps per
element against 37 per element of `ys`, and no result of a residual call is an
argument of another call: there is no intermediate list. -/
#guard (residualOf Turchin.lists Turchin.appApp).any fun r =>
  r.1.length == 2 && closed r &&
  (bodies r).all fun b => (callArgs b).all fun a => (fv0 a).all (!(callResults b).contains ·)
#guard slopes (fun n => runOf Turchin.lists Turchin.appApp
  [("xs", run "A" n []), ("ys", run "B" 3 []), ("zs", run "A" 3 [])]) == some (820, 440)
#guard slopes (fun n => runOf Turchin.lists Turchin.appApp
  [("xs", run "A" 3 []), ("ys", run "B" n []), ("zs", run "A" 3 [])]) == some (410, 370)
#guard compareRun Turchin.lists Turchin.appApp ((words 2).flatMap fun x =>
  (words 2).flatMap fun y => (words 2).map fun z => [("xs",x),("ys",y),("zs",z)])

/-! ### Reverse with an accumulator

`rev(xs', Cons(x, Nil))` has `rev(xs, Nil)` embedded field by field, the
whistle blows and the later configuration is generalised to `rev(a, b)`: the
one residual function has two parameters where the goal has one variable. -/
#guard (residualOf Turchin.lists Turchin.revNil).any fun r =>
  closed r && r.1.map (fun (_,b) => (callArgs b).map fun a => (fv0 a).eraseDups.length) == [[2]]
#guard slopes (fun n => runOf Turchin.lists Turchin.revNil [("xs", run "A" n [])]) == some (410, 350)
#guard compareRun Turchin.lists Turchin.revNil (one "xs" (words 5))

/-! ### The interpreter on `x + (x + 1)`

No residual function is `int` (all calls are to residual functions), and the
constructors of the interpreted program are gone. -/
#guard (residualOf Turchin.interp (Turchin.call "int" [Turchin.src, Turchin.v "x"])).any fun r =>
  closed r && (bodies r).all fun b => ["Add","Lit","X"].all (!(syms b).contains ·)
#guard compareRun Turchin.interp (Turchin.call "int" [Turchin.src,Turchin.v "x"])
  (one "x" ((List.range 8).map numeral))

/-! ### The forced walker

The residual program is the automaton written out as one finite decision
tree: no function and no call, so no search of a list of visited states. -/
#guard (residualOf Turchin.walkerForced Turchin.walkL0).any fun r =>
  r.1.isEmpty && (calls r.2).isEmpty
#guard compareRun Turchin.walkerForced Turchin.walkL0 (one "i" (words 6))

def second := unfoldC 200000 scCCore compilerGoal

private def compileAndRun (residual : Prog × Term) (source : Turchin.Tm) : Bool := Id.run do
  let some ast := passive source | return false
  let (core,r) := residual
  let some (cell modCode output) := eval 4000000 (link core r) r (bind (atom "src") ast unit)
    | return false
  let some (_,direct) := unfoldC 200000 interpC (fromSGJ (Turchin.call "int" [source,Turchin.v "x"]))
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
