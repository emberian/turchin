import Turchin.Positive

namespace Turchin.Audit

def p : Prog := [⟨"f", none, [], atom "A"⟩]
def test : Tm := .app .ifEq [v "x", call "f" [], atom "T", atom "E"]
def residual : Tm := .app .ifEq [v "x", call "f" [], atom "E", atom "E"]
def closing : Subst := [("x", atom "A")]

theorem compiled : supercompile 2 p test = some ([], residual) := rfl
example : supercompile 1 p test = none := rfl
theorem source : eval 4 p (test.subst closing) = some (atom "T") := rfl

theorem residual_stuck (fuel : Nat) : eval fuel [] (residual.subst closing) = none := by
  cases fuel with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ m => cases m <;> rfl

theorem not_preserves : ¬ Preserves := by
  intro h
  have wf : WellFormed p := by
    simp [WellFormed, p, atom, Tm.fv, Tm.fvAcc, Tm.fvAccList]
  have hy : Hygienic p test := by
    simp [Hygienic, p, test, v, call, atom, Tm.names, Tm.namesList, reserved] <;> decide
  have cl : Closes closing test := by
    intro x hx
    have : x = "x" := by
      simpa [test, v, call, atom, Tm.fv, Tm.fvAcc, Tm.fvAccList] using hx
    subst x
    exact ⟨_, rfl, rfl⟩
  obtain ⟨n, hn⟩ := (h 2 p test [] residual wf hy compiled closing (atom "T") cl).mp ⟨4, source⟩
  rw [residual_stuck] at hn
  contradiction

-- Restoring the missing definition alone still selects the wrong branch.
example : eval 4 p (residual.subst closing) = some (atom "E") := rfl

-- The two defects are independent. This form loses the true branch with no
-- source functions at all. Both programs terminate with different answers.
def inner : Tm := .app .ifEq [atom "A",atom "A",atom "A",atom "E"]
def emptyTest : Tm := .app .ifEq [v "x",inner,atom "T",atom "E"]
def emptyResidual : Tm := .app .ifEq [v "x",inner,atom "E",atom "E"]

example : supercompile 2 [] emptyTest = some ([],emptyResidual) := rfl
example : eval 4 [] (emptyTest.subst closing) = some (atom "T") := rfl
example : eval 4 [] (emptyResidual.subst closing) = some (atom "E") := rfl

def fixedResidual : Tm := .app .ifEq [v "x",atom "A",atom "T",atom "E"]
example : supercompileFixed 3 p test = some ([],fixedResidual) := rfl
example : eval 4 [] (fixedResidual.subst closing) = some (atom "T") := rfl

#eval ((eval 4 p (test.subst closing)).map Tm.pp, (eval 4 [] (residual.subst closing)).map Tm.pp,
       (eval 4 [] (fixedResidual.subst closing)).map Tm.pp)

end Turchin.Audit
