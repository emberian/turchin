import Turchin.Onion
import Turchin.Trace

/-! Self-application without `templateRules`: the outer supercompiler (`Trace.sc`, the same
decisions as `Positive.supercompileFixed`) applied to the purely online inner supercompiler.

  OnlineSelf <variant> <visit budget> [log width] [log entries] [outer: plain|cut]
  variants: fuel16  (inner fuel 16, as in wave 2's `btOnline` measurement)
            nofuel  (the inner supercompiler has no fuel: it stops only by its own whistle) -/

open Turchin Turchin.Onion Turchin.CoreDSL

/-- `scBtCore` without the clause-template layer: `scSupercompile` is the online driver. -/
def scOnline : Prog :=
  (scBtCore.filter fun r => !(templateRules.any (·.name == r.name))) ++
  [fRule "scSupercompile" ["fuel","p","goal"] (f "btOnline" [vr "fuel", vr "p", vr "goal"])]

/-- The same with the fuel test removed from the recursive entry `sc`. -/
def scOnlineNoFuel : Prog :=
  scOnline.map fun r =>
    if r.name == "btFork" then
      gRule "btFork" "St" ["seed","defs","used"] ["p","fuel","hist","t"]
        (f "btReturn" [f "scTm" [vr "t", vr "p", vr "fuel", vr "hist",
                        c "St" [c "B1" [vr "seed"], vr "defs", vr "used"]], c "B2" [vr "seed"]])
    else r

def main (args : List String) : IO UInt32 := do
  let variant := args.getD 0 "nofuel"
  let budget := (args.getD 1 "20000").toNat!
  let width := (args.getD 2 "200").toNat!
  let logMax := (args.getD 3 "40").toNat!
  let prog := (if variant == "fuel16" then scOnline else scOnlineNoFuel) ++ bridge exprSignature
  IO.println s!"inner program: {prog.length} rules, well-formed: {checkWellFormed prog}"
  let (out, k) := Trace.run budget prog compilerGoal width logMax (args.getD 4 "plain" == "cut")
  for l in k.log do IO.println l
  IO.println k.summary
  match out with
  | none => IO.println "no result within the visit budget"; return 1
  | some (p, t) =>
    IO.println s!"residual: {p.length} rules, entry size {t.size}"
    if p.length ≤ 80 then IO.println s!"{clipS t.pp}\nwhere\n{p.pp}"
    return 0
where clipS (s : String) : String := Trace.clip 2000 s
