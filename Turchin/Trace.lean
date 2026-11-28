import Turchin.Positive

/-! An instrumented copy of `Positive.sc` (same decisions, same output) that counts node
visits, folds, splits and rollbacks, stops after a visit budget, and records each whistle. -/

namespace Turchin.Trace
open Turchin

structure Stats where
  visits : Nat := 0
  folds : Nat := 0
  splits : Nat := 0
  rollbacks : Nat := 0
  maxSize : Nat := 0
  budget : Nat
  log : Array String := #[]
  logMax : Nat := 40

abbrev TM := StateT St (ExceptT Exn (StateM Stats))

def stat (f : Stats → Stats) : TM Unit := liftM (m := StateM Stats) (modify f)
def stats : TM Stats := liftM (m := StateM Stats) get

def clip (n : Nat) (s : String) : String := if s.length ≤ n then s else (s.take n).toString ++ "…"

def freshNat : TM Nat := modifyGet fun s => (s.fresh, { s with fresh := s.fresh + 1 })
def emit (r : Rule) : TM Unit := modify fun s => { s with defs := r :: s.defs }
def note (msg : Unit → String) : TM Unit := stat fun k =>
  if k.log.size < k.logMax then { k with log := k.log.push (msg ()) } else k

partial def sc (p : Prog) (width : Nat) : List Entry → Tm → TM Tm
  | hist, t =>
    match t with
    | .var _ => pure t
    | .app (.con c) as => do return .app (.con c) (← as.mapM (sc p width hist))
    | .app h targs => do
      let k0 ← stats
      if k0.visits ≥ k0.budget then throw .fuel
      let sz := t.size
      stat fun k => { k with visits := k.visits + 1, maxSize := max k.maxSize sz }
      let k ← freshNat
      let step := driveWith true p k sz t
      let global := match step with
        | .caseVar .. | .ifEq .. => true
        | _ => false
      let live := match step with
        | .transient _ | .caseVar .. | .ifEq .. => true
        | _ => false
      if !live then return t
      if let some (e, θ) := findFold hist t global then
        modify fun s => { s with used := e.id :: s.used }
        stat fun k => { k with folds := k.folds + 1 }
        let args ← e.params.mapM fun x => sc p width hist ((θ.lookup x).getD (.var x))
        return .app (.fn e.fname) args
      if let some e := (if global then findWhistle hist t else none) then
        let (g, θa, θb, fresh') := msg e.term t (← get).fresh
        let visits := (← stats).visits
        if isVar g then
          stat fun k => { k with splits := k.splits + 1 }
          note fun _ => s!"SPLIT at visit {visits}: size {sz}, ancestor size {e.term.size}\n  t = {clip width t.pp}"
          let base ← freshNat
          let vs := (List.range targs.length).map fun i => s!"_{base}.s{i}"
          let r ← sc p width hist (.app h (vs.map .var))
          let rs ← targs.mapM (sc p width hist)
          return r.subst (vs.zip rs)
        else
          stat fun k => { k with rollbacks := k.rollbacks + 1 }
          note fun _ =>
            let diffs := (θa.zip θb).map fun ((v, a), (_, b)) =>
              s!"    {v}: {clip width a.pp}\n      vs {clip width b.pp}"
            s!"ROLLBACK at visit {visits} to node {e.id}: sizes anc {e.term.size} cur {sz} msg {g.size}\n" ++
              "\n".intercalate diffs
          throw (.rollback e.id g θa fresh')
      let id ← freshNat
      let xs := t.fv
      let run : TM Tm :=
        match step with
        | .transient t' => do
          let fname := s!"_f{id}"
          let entry : Entry := ⟨id, t, fname, xs, global⟩
          let r ← sc p width (entry :: hist) t'
          if (← get).used.contains id then
            emit { name := fname, pat := none, params := xs, body := r }
            return .app (.fn fname) (xs.map .var)
          else return r
        | .ifEq x b th el => do
          let fname := s!"_f{id}"
          let entry : Entry := ⟨id, t, fname, xs, global⟩
          let hist' := entry :: hist
          let r1 ← sc p width hist' th
          let r2 ← sc p width hist' el
          let guard ← if isCall b then sc p width hist b else pure b
          let r := Tm.app .ifEq [.var x, guard, r1, r2]
          if (← get).used.contains id then
            emit { name := fname, pat := none, params := xs, body := r }
            return .app (.fn fname) (xs.map .var)
          else return r
        | .caseVar x alts => do
          let gname := s!"_g{id}"
          let others := xs.filter (· != x)
          let entry : Entry := ⟨id, t, gname, x :: others, global⟩
          let hist' := entry :: hist
          for (c, ys, ta) in alts do
            let r ← sc p width hist' ta
            emit { name := gname, pat := some (c, ys), params := others, body := r }
          return .app (.fn gname) (.var x :: others.map .var)
        | _ => pure t
      tryCatch run fun
        | .rollback id' g θ fresh' =>
          if id' == id then do
            modify fun s => { s with fresh := fresh' }
            let r ← sc p width hist g
            let θ' ← θ.mapM fun (v, u) => do return (v, ← sc p width hist u)
            return r.subst θ'
          else throw (.rollback id' g θ fresh')
        | e => throw e

/-- The result, if the visit budget sufficed, and the statistics either way. -/
def run (budget : Nat) (p : Prog) (t : Tm) (width := 200) (logMax := 40) :
    Option (Prog × Tm) × Stats :=
  match ((sc p width [] t).run { dynamicTests := true }).run.run { budget, logMax } with
  | (.ok (r, st), k) => (some (st.defs.reverse, r), k)
  | (.error _, k) => (none, k)

def Stats.summary (k : Stats) : String :=
  s!"visits {k.visits} folds {k.folds} splits {k.splits} rollbacks {k.rollbacks} maxSize {k.maxSize}"

end Turchin.Trace
