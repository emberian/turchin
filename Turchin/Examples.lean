import Turchin.Check
import Turchin.Audit

namespace Turchin.Examples

/-- Concrete acceptance uses the very same residual clauses and entry term that
    the compiler emits. The input substitution and observation are still open. -/
def accepted (p : Prog) (s : Tm) (fixed := false) : Bool :=
  match compileWithGraph 200 p s fixed with
  | none => false
  | some (q,t,g) => checkGraph 100 p s q t g

theorem accepted_preserves (ok : accepted p s fixed) (out : compileWithGraph 200 p s fixed = some (q,t,g))
    (σ v) (cl : Closes σ s) : Evaluates p (s.subst σ) v ↔ Evaluates q (t.subst σ) v := by
  simp only [accepted,out] at ok
  exact checkGraph_sound ok σ v cl

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem reverse_accepted : accepted lists revNil := by decide +kernel
theorem append_accepted : accepted lists appApp := by decide +kernel
theorem interpreter_accepted : accepted interp (call "int" [src,v "x"]) := by decide +kernel
theorem matcher_accepted : accepted naive matchAAB := by decide +kernel
theorem walker_accepted : accepted walker walkL0 := by decide +kernel
theorem forced_accepted : accepted walkerForced walkL0 := by decide +kernel

/-- A successful concrete validation exhibits the actual (unwrapped) compiler output. -/
theorem residual_of_accepted (ok : accepted p s false) :
    ∃ q t, supercompile 200 p s = some (q,t) ∧
      ∀ σ v, Closes σ s → (Evaluates p (s.subst σ) v ↔ Evaluates q (t.subst σ) v) := by
  cases out : compileWithGraph 200 p s false with
  | none => simp [accepted,out] at ok
  | some a =>
    rcases a with ⟨q,t,g⟩
    refine ⟨q,t,?_,accepted_preserves ok out⟩
    rw [← compileWithGraph_original,out]
    rfl

def published : List (Prog × Tm) :=
  [(lists,revNil),(lists,appApp),(interp,call "int" [src,v "x"]),(naive,matchAAB),
    (walker,walkL0),(walkerForced,walkL0)]

/-- No checker hypothesis, no assumption that compilation succeeded, and no
    length or constructor restrictions on the closing data. -/
theorem published_preserves (mem : (p,s) ∈ published) :
    ∃ q t, supercompile 200 p s = some (q,t) ∧
      ∀ σ v, Closes σ s → (Evaluates p (s.subst σ) v ↔ Evaluates q (t.subst σ) v) := by
  apply residual_of_accepted
  simp only [published,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact reverse_accepted
  · exact append_accepted
  · exact interpreter_accepted
  · exact matcher_accepted
  · exact walker_accepted
  · exact forced_accepted

#guard [accepted lists revNil true, accepted lists appApp true, accepted interp (call "int" [src,v "x"]) true,
        accepted naive matchAAB true, accepted walker walkL0 true, accepted walkerForced walkL0 true].all id

-- The global h-node embeds its g-ancestor by diving into its second argument.
-- Their heads disagree, so MSG returns a variable and sc splits. The residual
-- g-call substituted for the second formal of h is duplicated in one clause.
def splitting : Prog := [
  ⟨"g",some ("A",[]),[],atom "A"⟩,
  ⟨"g",some ("C",["u"]),[],call "h" [v "u",call "g" [v "u"]]⟩,
  ⟨"h",some ("A",[]),["z"],.app (.con "Pair") [v "z",v "z"]⟩,
  ⟨"h",some ("C",["u"]),["z"],atom "A"⟩]

theorem split_accepted : accepted splitting (call "g" [v "x"]) := by decide +kernel

#guard !accepted Audit.p Audit.test
theorem repaired_witness_accepted : accepted Audit.p Audit.test true := by decide +kernel
#guard accepted [] (.app .ifEq [v "x",.app (.con "K") [call "missing" []],atom "T",atom "E"])
#guard accepted [] (.app .ifEq [atom "A",v "x",v "x",atom "E"])
#guard accepted [] (.app .ifEq [.app (.con "K") [call "missing" []],call "missing" [],atom "T",atom "E"])
#guard accepted Audit.p (.app (.con "Pair") [call "f" [],call "missing" [call "f" []]])
#guard accepted Audit.p (.app .ifEq [v "x",atom "A",call "missing" [call "f" []],call "f" []])

-- A g-function necessarily has a clause, but arity filtering can leave no alternatives.
def wrongArity : Prog := [⟨"g",some ("A",[]),["u"],atom "T"⟩]
example : supercompile 1 wrongArity (call "g" [v "x"]) = some ([],call "_g1" [v "x"]) := rfl
#guard accepted wrongArity (call "g" [v "x"])

-- An unsupported circular equality must consume a contraction on the diverging side
-- and cannot introduce a terminating answer on the other side.
def loopP : Prog := [⟨"f",none,[],call "f" []⟩]
theorem loop_accepted : accepted loopP (call "f" []) := by decide +kernel
#guard !checkGraph 12 loopP (call "f" []) [] (atom "A") []
#guard !checkGraph 12 [] (atom "A") loopP (call "f" []) []

-- Repeated uses of the same actual force its pointer once. The reported count is
-- the call-by-name count reconstructed by the machine, including cached demands.
def duplicate : Prog := [⟨"d",none,["x"],.app .ifEq [v "x",v "x",atom "A",atom "B"]⟩]
def nested : Nat → Tm
  | 0 => atom "A"
  | n+1 => call "d" [nested n]
#guard (Need.memo duplicate 202 (.normal,nested 100) (Need.emptyHeap _)).out.map
    (fun (r,_) => (r.value.1 == atom "A",r.value.2,r.depth)) == some (true,2^101-2,202)

-- Construct an exponentially large suspended tree as a DAG, then discard it.
def discard : Prog := [
  ⟨"f",some ("Z",[]),["t"],atom "A"⟩,
  ⟨"f",some ("S",["n"]),["t"],call "f" [v "n",.app (.con "Pair") [v "t",v "t"]]⟩]
def unary (n : Nat) : Tm := Nat.rec (atom "Z") (fun _ a => .app (.con "S") [a]) n
#guard evalNeed 250 discard (call "f" [unary 200,atom "A"]) == some (atom "A")

end Turchin.Examples
