import Turchin.Onion

/-! Native run-time checks for `Turchin/Onion.lean` (`make check-onion`). Each line printed is
`ok <name>` or `FAIL <name>`; the exit code is the number of failures. -/

open Turchin Turchin.Onion

def checks : List (String × (Unit → Bool)) :=
  [ ("generatedCompiler: 7 rules, well-formed, cost 14 on src, agrees on interpSamples", fun _ =>
      generatedCompiler.any fun out =>
        out.1.length == 7 && checkWellFormed out.1 && compilerCost out src == some 14 &&
        interpSamples.all fun (_,e) => sampleAgrees out e)
  , ("Negative.supercompile gives the same generated compiler", fun _ =>
      match Negative.supercompile 3500 compilerInput compilerGoal, generatedCompiler with
      | some neg, some pos => neg == pos
      | _, _ => false)
  , ("scBtCore agrees with Positive.supercompile on five first-level benchmarks (canonOut)", fun _ =>
      [(naive,matchAAB), (lists,appApp), (lists,revNil), (interp,call "int" [src,v "x"]),
       (walkerForced,walkL0)].all fun (p,t) =>
        match onlineResult 200 p t, supercompile 200 p t with
        | some (some a), some b => canonOut a == canonOut b
        | _, _ => false)
  , ("scBtCore returns None on growLoop at fuel 8", fun _ =>
      onlineResult 8 growLoop (call "f" [v "x"]) == some none)
  , ("scBtCore on walker: 21 rules, agrees on strings up to 6", fun _ =>
      match onlineResult 200 walker walkL0, supercompile 200 walker walkL0 with
      | some (some (p,a)), some (q,b) =>
        p.length == 21 && q.length == 21 && (strings 6).all fun input =>
          let s := [("i",strOf input)]
          let ref := eval 500 walker (walkL0.subst s)
          ref.isSome && eval 500 p (a.subst s) == ref && eval 500 q (b.subst s) == ref
      | _, _ => false) ]

def main : IO UInt32 := do
  let mut bad := 0
  for (name, chk) in checks do
    let t0 ← IO.monoMsNow
    let ok := chk ()
    let t1 ← IO.monoMsNow
    IO.println s!"{if ok then "ok  " else "FAIL"} {name} ({t1 - t0} ms)"
    (← IO.getStdout).flush
    if !ok then bad := bad + 1
  return bad
