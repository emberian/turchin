import Turchin.Separate
import Turchin.Trace

/-! The second projection on `interp` without `templateRules`.

  SepSelf <outer: plain|cut|cutmemo> <visit budget> [log width] [log entries]

`plain`: the outer supercompiler makes the decisions of `Positive.supercompileFixed`.
`cut`: in addition it cuts the stack at an embedded ancestor (`Trace.cutStack`).
`cutmemo`: and folds to finished configurations that are not ancestors. -/

open Turchin Turchin.Onion Turchin.CoreDSL

def prog : Prog := scSepCore ++ bridge exprSignature
def goal (e : Tm) : Tm := interpGoal 0 e

/-- First level: the inner supercompiler run directly on a known source expression. -/
def direct (e : Tm) : Option (Prog × Tm) :=
  match (eval 2000000 prog (goal e)).bind unquoteOut with
  | some (some out) => some out
  | _ => none

def targetAgrees (out : Prog × Tm) (e : Tm) : Bool :=
  let (defs, entry) := out
  checkWellFormed defs && noInterpSyntax entry && defs.all (noInterpSyntax ·.body) &&
  (List.range 7).all fun n =>
    let x := unary n
    let spec := eval 3000 interp (call "int" [e, x])
    spec.isSome && eval 3000 defs (entry.subst [("x", x)]) == spec

def main (args : List String) : IO UInt32 := do
  let outer := args.getD 0 "cut"
  let budget := (args.getD 1 "20000").toNat!
  let width := (args.getD 2 "160").toNat!
  let logMax := (args.getD 3 "30").toNat!
  IO.println s!"inner program: {prog.length} rules ({scSepCore.length} + bridge), well-formed: {checkWellFormed prog}"
  let mut bad := 0
  for (name, e) in interpSamples do
    match direct e with
    | none => IO.println s!"first level FAIL {name}"; bad := bad + 1
    | some out =>
      let ok := targetAgrees out e
      if !ok then bad := bad + 1
      IO.println s!"first level {if ok then "ok  " else "FAIL"} {name}: {out.1.length} rules, {out.2.pp}"
  (← IO.getStdout).flush
  let (res, k) := Trace.run budget prog (goal (v "src")) width logMax (outer != "plain") (outer == "cutmemo")
  for l in k.log do IO.println l
  IO.println s!"outer ({outer}): {k.summary}"
  match res with
  | none => IO.println "no result within the visit budget"; return 1
  | some (p, t) =>
    IO.println s!"generated compiler: {p.length} rules, entry size {t.size}, well-formed {checkWellFormed p}"
    IO.println s!"{Trace.clip 3000 t.pp}\nwhere\n{Trace.clip 30000 p.pp}"
    for (name, e) in interpSamples do
      let value := eval 2000000 p (t.subst [("src", e)])
      let same := value.isSome && value == eval 2000000 prog (goal e)
      let cost := (evalC 2000000 p (t.subst [("src", e)])).map Prod.snd
      let costInner := (evalC 2000000 prog (goal e)).map Prod.snd
      if !same then bad := bad + 1
      IO.println s!"second level {if same then "ok  " else "FAIL"} {name}: compiler {cost} unfoldings, inner supercompiler {costInner}"
    return bad
