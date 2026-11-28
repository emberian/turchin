import Turchin.Wqo
import Turchin.Drive
import Turchin.Shapes
import Turchin.PostPass
import Turchin.Open

/-! # The ranked signature of a run, and a total positive driver (Q2)

`scTotal : Prog → Tm → Prog × Tm` is a second driver, not `Positive.sc` with a proof attached.
It is defined by well-founded recursion on `(global history, transient history, termRank)`,
and Lean accepting that definition is the termination result: it holds for every program and
term, well formed or not. The order is well founded because `Positive.embed`, the Boolean the
whistle calls, has no infinite bad sequence over the finite ranked signature of a run
(`Wqo.embed_wqo_on_ranked_sig`, used in `extension_wf`).

Where `scTotal` differs from `Positive.sc`:

* the whistle is also consulted on transient nodes, against the transient ancestors since the
  last global one; a transient hit splits the node;
* a rollback is thrown only after checking `g.subst θa = ancestor` and `g.subst θb = node`
  (`strict_generalization` then gives the rank decrease); otherwise the node is split;
* a recursive request at an unchanged history is made only if `termRank` strictly decreases.
  If it does not, the piece is left as a source term (`retry`), and `finish` keeps the source
  clauses reachable from the residual term. On `f(a,b) = f(a,S(b))` at `f(z,z)` the output is
  the source program and the term `f(z,S(z))`.

What is proved about it: totality (the definition) and `scTotal_eventually` (the fuelled
reading of the same node computation agrees with it from some fuel on). What is not proved:
any relation between its output and the meaning of its input (`ScTotalPreserves` below is
that statement, open), and any relation to `Positive.sc` beyond the `#guard` at the end of
this file, which compares the two outputs on the six benchmarks. -/
namespace Turchin.Termination
open Wqo

abbrev Signature := List (Head × Nat)

mutual
  def tmSig : Tm → Signature
    | .var _ => []
    | .app h as => (h,as.length) :: argsSig as
  def argsSig : List Tm → Signature
    | [] => []
    | a :: as => tmSig a ++ argsSig as
end

def ruleSig (r : Rule) : Signature :=
  tmSig r.body ++ (r.pat.toList.map (fun (c,ys) => (Head.con c,ys.length)))

def progSig (p : Prog) : Signature := p.flatMap ruleSig

private abbrev Terms (L : Signature) (as : List Tm) := ∀ a ∈ as, InRankedSig L a
private abbrev Bindings (L : Signature) (s : Subst) := ∀ x ∈ s, InRankedSig L x.2

private theorem over_app : InRankedSig L (.app h as) ↔ (h,as.length) ∈ L ∧ Terms L as :=
  ⟨fun | .app root args => ⟨root,args⟩, fun ⟨root,args⟩ => .app root args⟩

mutual
  theorem over_of_sig (t : Tm) (h : ∀ k ∈ tmSig t, k ∈ L) : InRankedSig L t := by
    cases t with
    | var => exact .var
    | app hd as => exact .app (h _ (.head _)) (args_over_of_sig as (fun _ hk => h _ (.tail _ hk)))
  theorem args_over_of_sig (as : List Tm) (h : ∀ k ∈ argsSig as, k ∈ L) : Terms L as := by
    cases as with
    | nil => simp [Terms]
    | cons a as =>
      intro b hb
      rcases List.mem_cons.mp hb with eqn | hb
      · rw [eqn]
        exact over_of_sig a fun _ hk => h _ (List.mem_append_left _ hk)
      · exact args_over_of_sig _ (fun _ hk => h _ (List.mem_append_right _ hk)) _ hb
end

def ProgramOver (L : Signature) (p : Prog) :=
  ∀ r ∈ p, InRankedSig L r.body ∧ ∀ c ys, r.pat = some (c,ys) → (.con c,ys.length) ∈ L

theorem input_over (p : Prog) (t : Tm) :
    ProgramOver (progSig p ++ tmSig t) p ∧ InRankedSig (progSig p ++ tmSig t) t := by
  refine ⟨?_,over_of_sig t fun _ hk => List.mem_append_right _ hk⟩
  intro r hr
  have incl : ∀ k ∈ ruleSig r, k ∈ progSig p ++ tmSig t := fun k hk =>
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨r,hr,hk⟩)
  exact ⟨over_of_sig _ fun k hk => incl _ (List.mem_append_left _ hk),
    fun c ys eqn => incl _ (by simp [ruleSig,eqn])⟩

private theorem lookup_over (hs : Bindings L s) (x : String) :
    InRankedSig L ((s.lookup x).getD (.var x)) := by
  induction s with
  | nil => exact .var
  | cons a s ih =>
    rcases a with ⟨v,t⟩
    simp only [List.lookup]
    split
    · exact hs _ (.head _)
    · exact ih (fun _ h => hs _ (.tail _ h))

mutual
  theorem subst_over (ht : InRankedSig L t) (hs : Bindings L s) : InRankedSig L (t.subst s) := by
    cases ht with
    | var => exact lookup_over hs _
    | app root args => exact .app (by simpa using root) (substList_over args hs)
  theorem substList_over (ha : Terms L as) (hs : Bindings L s) : Terms L (Tm.substList s as) := by
    cases as with
    | nil => exact ha
    | cons a as =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact subst_over (ha a (.head _)) hs
      · exact substList_over (fun t h => ha t (.tail _ h)) hs _ hb
end

private theorem single (h : InRankedSig L a) : Bindings L [(x,a)] := by
  rintro _ hmem; simpa using (List.mem_singleton.mp hmem ▸ h : InRankedSig L _)

private theorem vars_over (xs : List String) : Terms L (xs.map .var) := by
  rintro _ ht; obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht; exact .var

private theorem zip_over (ks : List String) (h : Terms L as) : Bindings L (ks.zip as) := by
  rintro ⟨x,t⟩ ht; exact h _ (List.of_mem_zip ht).2

private theorem append_bind (h : Bindings L a) (k : Bindings L b) : Bindings L (a ++ b) :=
  fun t ht => (List.mem_append.mp ht).elim (h t) (k t)

/-- Includes the guards and the constructor patterns that plugging can propagate into a context. -/
def StepOver (L : Signature) : Step → Prop
  | .transient t => InRankedSig L t
  | .decompose c as => InRankedSig L (.app (.con c) as)
  | .ifEq _ b t e => InRankedSig L b ∧ InRankedSig L t ∧ InRankedSig L e
  | .caseVar _ alts => ∀ a ∈ alts, (.con a.1,a.2.1.length) ∈ L ∧ InRankedSig L a.2.2
  | _ => True

private theorem context_over {pre post : List Tm} (key : (h,pre.length+1+post.length) ∈ L)
    (hp : Terms L pre) (ht : InRankedSig L t) (hq : Terms L post) :
    InRankedSig L (.app h (pre ++ t :: post)) := by
  apply Over.app
  · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using key
  · intro a ha
    rcases List.mem_append.mp ha with x | x
    · exact hp _ x
    · rcases List.mem_cons.mp x with rfl | x
      · exact ht
      · exact hq _ x

private theorem plug_over {pre post : List Tm} (key : (h,pre.length+1+post.length) ∈ L)
    (hp : Terms L pre) (hq : Terms L post) (step : StepOver L s) :
    StepOver L (s.plug h pre post) := by
  cases s with
  | transient => exact context_over key hp step hq
  | ifEq x b t e =>
    exact ⟨step.1,context_over (by simpa using key) (substList_over hp (single step.1))
      step.2.1 (substList_over hq (single step.1)), context_over key hp step.2.2 hq⟩
  | caseVar x alts =>
    intro a ha
    obtain ⟨⟨c,ys,t⟩,mem,rfl⟩ := List.mem_map.mp ha
    obtain ⟨k,ht⟩ := step _ mem
    have hc : InRankedSig L (.app (.con c) (ys.map .var)) := .app (by simpa using k) (vars_over _)
    exact ⟨k,context_over (by simpa using key) (substList_over hp (single hc)) ht
      (substList_over hq (single hc))⟩
  | _ => trivial

theorem drive_over (pOk : ProgramOver L p) (tOk : InRankedSig L t) :
    StepOver L (driveWith mode p seed depth t) := by
  induction depth generalizing t with
  | zero => trivial
  | succ d ih =>
    cases t with
    | var => trivial
    | app hd as =>
      obtain ⟨key,args⟩ := over_app.mp tOk
      cases hd with
      | con => exact tOk
      | fn f =>
        simp only [driveWith]
        split
        · trivial
        next r hr =>
          have body := (pOk r (List.mem_of_find?_eq_some hr)).1
          split
          · split
            · exact subst_over body (zip_over _ args)
            · trivial
          · split
            · trivial
            next c cs rest =>
              split
              next name ys ps b eqn =>
                split
                · have rule := pOk _ (List.mem_of_find?_eq_some eqn)
                  have hc := (over_app.mp (args _ (.head _))).2
                  exact subst_over rule.1 (append_bind (zip_over _ hc)
                    (zip_over _ (fun t ht => args t (.tail _ ht))))
                · trivial
              · trivial
            next x rest =>
              intro a ha
              obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp ha
              have rule := pOk r (List.mem_filter.mp hr).1
              split at he
              next c ys eqn =>
                split at he
                · cases he
                  have kc := rule.2 _ _ eqn
                  refine ⟨by simpa using kc, subst_over (subst_over rule.1
                    (append_bind (zip_over _ (vars_over _))
                      (zip_over _ (fun t ht => args t (.tail _ ht))))) (single (.app ?_ (vars_over _)))⟩
                  simpa using kc
                · contradiction
              · contradiction
            next a rest _ _ =>
              exact plug_over (pre := []) (by simpa [Nat.add_comm] using key) (by simp [Terms])
                (fun t ht => args t (.tail _ ht)) (ih (args _ (.head _)))
      | ifEq =>
        match as with
        | [a,b,t,e] =>
          have ha := args a (by simp)
          have hb := args b (by simp)
          have ht := args t (by simp)
          have he := args e (by simp)
          have left := plug_over (s := driveWith mode p seed d a) (pre := []) (post := [b,t,e])
            (by simpa [Nat.add_comm] using key) (by simp [Terms]) (by simpa [Terms] using And.intro hb (And.intro ht he)) (ih ha)
          have right := plug_over (s := driveWith mode p seed d b) (pre := [a]) (post := [t,e])
            (by simpa using key) (by simpa [Terms] using ha) (by simpa [Terms] using And.intro ht he) (ih hb)
          simp only [driveWith]
          repeat' first | assumption | split | constructor | apply subst_over | apply single
        | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => trivial


private def PairsOver (L : Signature) (s : MsgSt) :=
  ∀ a ∈ s.pairs, InRankedSig L a.1 ∧ InRankedSig L a.2.1

private theorem msgVar_over (ha : InRankedSig L a) (hb : InRankedSig L b) (hs : PairsOver L s) :
    InRankedSig L (msgVar a b s).1 ∧ PairsOver L (msgVar a b s).2 := by
  unfold msgVar
  split
  · exact ⟨.var,hs⟩
  · refine ⟨.var,fun z hz => ?_⟩
    exact (List.mem_cons.mp hz).elim (fun e => e ▸ And.intro ha hb) (hs z)

private theorem msg_length (as bs : List Tm) (s : MsgSt) (h : as.length = bs.length) :
    (msgList as bs s).1.length = as.length := by
  induction as generalizing bs s with
  | nil => cases bs <;> simp [msgList] at *
  | cons a as ih => cases bs <;> simp_all [msgList]

mutual
  private theorem msgTm_over (ha : InRankedSig L a) (hb : InRankedSig L b) (hs : PairsOver L s) :
      InRankedSig L (msgTm a b s).1 ∧ PairsOver L (msgTm a b s).2 := by
    cases a <;> cases b <;> simp only [msgTm]
    · split
      · exact ⟨.var,hs⟩
      · exact msgVar_over ha hb hs
    · exact msgVar_over ha hb hs
    · exact msgVar_over ha hb hs
    · split
      next eqn =>
        have len := beq_iff_eq.mp (Bool.and_eq_true_iff.mp eqn).2
        have args := msgList_over (over_app.mp ha).2 (over_app.mp hb).2 hs
        exact ⟨.app (by rw [msg_length _ _ _ len]; exact (over_app.mp ha).1) args.1,args.2⟩
      · exact msgVar_over ha hb hs
  private theorem msgList_over (ha : Terms L as) (hb : Terms L bs) (hs : PairsOver L s) :
      Terms L (msgList as bs s).1 ∧ PairsOver L (msgList as bs s).2 := by
    cases as <;> cases bs <;> simp only [msgList] <;> try exact ⟨by simp [Terms],hs⟩
    rename_i a as b bs
    have h := msgTm_over (ha a (.head _)) (hb b (.head _)) hs
    have k := msgList_over (fun t ht => ha t (.tail _ ht)) (fun t ht => hb t (.tail _ ht)) h.2
    exact ⟨fun t ht => (List.mem_cons.mp ht).elim (fun eqn => eqn ▸ h.1) (k.1 t),k.2⟩
end

theorem msg_over (ha : InRankedSig L a) (hb : InRankedSig L b) :
    InRankedSig L (msg a b n).1 ∧ Bindings L (msg a b n).2.1 ∧ Bindings L (msg a b n).2.2.1 := by
  have ok := msgTm_over ha hb (s := ⟨n,[]⟩) (by simp [PairsOver])
  refine ⟨ok.1,?_,?_⟩ <;> intro z hz <;> obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
  · exact (ok.2 _ hq).1
  · exact (ok.2 _ hq).2

mutual
  private theorem match_over (ht : InRankedSig L t) (hi : Bindings L s)
      (hm : matchTm pat t s = some out) : Bindings L out := by
    cases pat with
    | var x =>
      rw [matchTm] at hm
      split at hm
      · split at hm <;> cases hm
        exact hi
      · cases hm
        exact fun z hz => (List.mem_cons.mp hz).elim (fun e => e ▸ ht) (hi z)
    | app head as =>
      cases t with
      | var => contradiction
      | app h bs =>
        rw [matchTm] at hm
        split at hm
        · exact matchList_over (over_app.mp ht).2 hi hm
        · contradiction
  private theorem matchList_over (ht : Terms L ts) (hi : Bindings L s)
      (hm : matchList pats ts s = some out) : Bindings L out := by
    cases pats <;> cases ts <;> rw [matchList] at hm <;> try contradiction
    · cases hm; exact hi
    · obtain ⟨s',h1,h2⟩ := Option.bind_eq_some_iff.mp hm
      exact matchList_over (fun t h => ht t (.tail _ h)) (match_over (ht _ (.head _)) hi h1) h2
end

theorem fold_over (ht : InRankedSig L t) (h : findFold hist t global = some (e,σ)) : Bindings L σ := by
  obtain ⟨a,_,ha⟩ := List.exists_of_findSome?_eq_some h
  split at ha
  next s hs =>
    split at ha <;> cases ha
    exact match_over ht (by simp [Bindings]) hs
  · contradiction

theorem split_over (ht : InRankedSig L (.app h as)) (xs : List String) (len : xs.length = as.length) :
    InRankedSig L (.app h (xs.map .var)) ∧ Terms L as :=
  ⟨.app (by simpa [len] using (over_app.mp ht).1) (vars_over _),(over_app.mp ht).2⟩

/-- Fresh names are an additional hypothesis of the usual MSG argument. In the
literal interface the returned pattern can be exactly the ancestor after a failed match. -/
theorem msg_collision (n : Nat) :
    let x := v s!"_{n}"
    let a := call "f" [x,x]
    let b := call "f" [x,.app (.con "S") [x]]
    embed a b = true ∧ matchTm a b [] = none ∧ (msg a b n).1 = a := by
  dsimp only
  generalize e : s!"_{n}" = z
  constructor
  · rfl
  constructor
  · simp [call,v,matchTm,matchList,List.lookup,reduceBEq]
  · simp [msg,call,v,msgTm,msgList,msgVar,reduceBEq]
    exact e

#print axioms drive_over
#print axioms msg_over
#print axioms fold_over
#print axioms msg_collision


/-- The closure of the source configurations under every recursive argument of
the two drivers. The MSG operands may come from any two visits, so catching a
rollback further up the stack is covered as well. -/
inductive Generated (p : Prog) (root : Tm) : Tm → Prop where
  | input : Generated p root root
  | child : Generated p root (.app h as) → t ∈ as → Generated p root t
  | transient : Generated p root a → driveWith mode p seed d a = .transient t → Generated p root t
  | branch : Generated p root a → driveWith mode p seed d a = .ifEq x b t e →
      u ∈ [b,t,e] → Generated p root u
  | alt : Generated p root a → driveWith mode p seed d a = .caseVar x alts →
      (c,ys,u) ∈ alts → Generated p root u
  | skeleton {xs : List String} : Generated p root (.app h ts) → xs.length = ts.length →
      Generated p root (.app h (xs.map .var))
  | foldArg : Generated p root a → findFold hist a global = some (e,s) →
      Generated p root ((s.lookup x).getD (.var x))
  | generalize : Generated p root a → Generated p root b → Generated p root (msg a b k).1
  | actual : Generated p root a → Generated p root b → z ∈ (msg a b k).2.1 → Generated p root z.2

theorem generated_over (h : Generated p root t) : InRankedSig (progSig p ++ tmSig root) t := by
  obtain ⟨hp,ht⟩ := input_over p root
  induction h with
  | input => exact ht
  | child _ mem ih => exact (over_app.mp ih).2 _ mem
  | transient _ eqn ih => have ok := eqn ▸ drive_over hp ih; exact ok
  | branch _ eqn mem ih =>
    have ok := eqn ▸ drive_over hp ih
    simp at mem
    rcases mem with rfl | rfl | rfl
    · exact ok.1
    · exact ok.2.1
    · exact ok.2.2
  | alt _ eqn mem ih => exact ((eqn ▸ drive_over hp ih : StepOver _ _) _ mem).2
  | skeleton _ len ih => exact (split_over ih _ len).1
  | foldArg _ eqn ih => exact lookup_over (fold_over ih eqn) _
  | generalize _ _ ha hb => exact (msg_over ha hb).1
  | actual _ _ mem ha hb => exact (msg_over ha hb).2.1 _ mem

theorem generated_heads (h : Generated p root t) :
    InSig ((progSig p ++ tmSig root).map Prod.fst) t := by
  have ok := generated_over h
  clear h
  induction ok with
  | var => exact .var
  | app mem _ ih => exact .app (List.mem_map.mpr ⟨_,mem,rfl⟩) ih

/-- The Boolean used by the existing drivers finds a good pair along every infinite
sequence of configurations generated from a single input, for arbitrary arities in that input. -/
theorem generated_good (f : Nat → Tm) (h : ∀ i, Generated p root (f i)) :
    ∃ i j, i < j ∧ embed (f i) (f j) = true :=
  embed_wqo_on_ranked_sig (progSig p ++ tmSig root) (fun i => ⟨f i,generated_over (h i)⟩)

/-! A branch can extend its history only while it has avoided a good pair.
Global pushes reset the transient prefix. At a fixed history, recursive cuts
and rollback retries must strictly lower the term rank. -/

private def Avoids (ts : List Tm) (t : Tm) := ∀ a ∈ ts, embed a t ≠ true
private def Extension (L : Signature) (ys xs : List Tm) :=
  ∃ t, ys = t :: xs ∧ InRankedSig L t ∧ Avoids xs t

private theorem extension_wf (L : Signature) : WellFounded (Extension L) := by
  classical
  constructor
  intro xs
  apply Classical.byContradiction
  intro notAcc
  let Unacc := {ys // ¬ Acc (Extension L) ys}
  have step (s : Unacc) : ∃ t : {t // InRankedSig L t}, Avoids s.val t.val ∧
      ¬ Acc (Extension L) (t.val :: s.val) := by
    apply Classical.byContradiction
    intro no
    apply s.property
    constructor
    rintro _ ⟨t,rfl,ok,avoids⟩
    exact Classical.byContradiction fun h => no ⟨⟨t,ok⟩,avoids,h⟩
  let next (s : Unacc) : Unacc := ⟨(step s).choose.val :: s.val,(step s).choose_spec.2⟩
  let states : Nat → Unacc := Nat.rec ⟨xs,notAcc⟩ (fun _ s => next s)
  let f i := (step (states i)).choose
  have mem (i j : Nat) (lt : i < j) : (f i).val ∈ (states j).val := by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h | rfl
      · exact .tail _ (ih h)
      · exact .head _
  obtain ⟨i,j,lt,rel⟩ := embed_wqo_on_ranked_sig L f
  exact (step (states j)).choose_spec.1 _ (mem i j lt) rel

def nonVars : Tm → Nat
  | .var _ => 0
  | .app _ as => 1 + (as.map nonVars).sum

/-- Count application nodes first, then repeated variable occurrences. -/
def termRank (t : Tm) : Nat × Nat := (nonVars t,t.vars.length - t.vars.eraseDups.length)

abbrev RankLt := Prod.Lex (fun a b : Nat => a < b) (fun a b : Nat => a < b)

private def Consistent (s σ : Subst) := ∀ x u, s.lookup x = some u → u = (v x).subst σ

mutual
  private theorem match_instance (t : Tm) (h : Consistent s σ) :
      ∃ out, matchTm t (t.subst σ) s = some out ∧ Consistent out σ := by
    cases t with
    | var x =>
      cases eqn : s.lookup x with
      | none =>
        refine ⟨(x,(v x).subst σ) :: s,by simp [matchTm,eqn,v],?_⟩
        intro y u hu
        by_cases he : y = x
        · subst y; simpa [List.lookup] using hu.symm
        · exact h _ _ (by simpa [List.lookup,beq_eq_false_iff_ne.mpr he] using hu)
      | some u =>
        exact ⟨s,by simp [matchTm,eqn,h _ _ eqn,v],h⟩
    | app hd as => simpa [Tm.subst,matchTm,PostPass.head_beq_refl] using match_args_instance as h
  private theorem match_args_instance (as : List Tm) (h : Consistent s σ) :
      ∃ out, matchList as (Tm.substList σ as) s = some out ∧ Consistent out σ := by
    cases as with
    | nil => exact ⟨s,rfl,h⟩
    | cons a as =>
      obtain ⟨s',eqn,h'⟩ := match_instance a h
      simpa [Tm.substList,matchList,eqn] using match_args_instance as h'
end

/-- If the right witness reconstructs the descendant, a failed match rules out
*every* substitution back from the ancestor to the generalisation, including renamings. -/
theorem not_renaming_of_matchTm_none (fail : matchTm a b [] = none) (right : g.subst θ = b) :
    ∀ ρ, a.subst ρ ≠ g := by
  rintro ρ rfl
  rw [PostPass.subst_subst] at right
  obtain ⟨s,eqn,_⟩ := match_instance a (σ := _) (s := []) (by simp [Consistent,List.lookup])
  rw [right,fail] at eqn
  contradiction

private def extra (σ : Subst) (x : String) := nonVars ((v x).subst σ)

mutual
  private theorem nonVars_subst (σ : Subst) (t : Tm) :
      nonVars (t.subst σ) = nonVars t + (t.vars.map (extra σ)).sum := by
    cases t with
    | var x => simp [Tm.vars,nonVars,extra,v]
    | app h as => simp [Tm.subst,nonVars,Tm.vars,nonVars_args σ as,Nat.add_assoc]
  private theorem nonVars_args (σ : Subst) (as : List Tm) :
      ((Tm.substList σ as).map nonVars).sum =
        (as.map nonVars).sum + ((Tm.varsArgs as).map (extra σ)).sum := by
    cases as with
    | nil => rfl
    | cons a as =>
      simp [Tm.substList,Tm.varsArgs,List.sum_append,nonVars_subst σ a,nonVars_args σ as]
      omega
end

private def varName : Tm → String
  | .var x => x
  | .app .. => ""

private theorem flat_of_zero (t : Tm) (h : nonVars t = 0) : t = v (varName t) := by
  cases t
  · rfl
  · simp [nonVars] at h

mutual
  private theorem vars_subst_flat (t : Tm) (flat : ∀ x ∈ t.vars, (v x).subst σ = v (f x)) :
      (t.subst σ).vars = t.vars.map f := by
    cases t with
    | var x => exact congrArg Tm.vars (flat x (by simp [Tm.vars]))
    | app h as => exact args_subst_flat as flat
  private theorem args_subst_flat (as : List Tm) (flat : ∀ x ∈ Tm.varsArgs as, (v x).subst σ = v (f x)) :
      Tm.varsArgs (Tm.substList σ as) = (Tm.varsArgs as).map f := by
    cases as with
    | nil => rfl
    | cons a as =>
      simp only [Tm.varsArgs,Tm.substList,List.map_append]
      rw [vars_subst_flat a (fun x hx => flat _ (List.mem_append_left _ hx)),
          args_subst_flat as (fun x hx => flat _ (List.mem_append_right _ hx))]
end

mutual
  private theorem restore (t : Tm) (inv : ∀ x ∈ t.vars, ((v x).subst σ).subst ρ = v x) :
      (t.subst σ).subst ρ = t := by
    cases t with
    | var x => exact inv x (by simp [Tm.vars])
    | app h as => exact congrArg (Tm.app h) (restoreArgs as inv)
  private theorem restoreArgs (as : List Tm) (inv : ∀ x ∈ Tm.varsArgs as, ((v x).subst σ).subst ρ = v x) :
      Tm.substList ρ (Tm.substList σ as) = as := by
    cases as with
    | nil => rfl
    | cons a as =>
      simp only [Tm.substList]
      rw [restore a (fun _ hx => inv _ (List.mem_append_left _ hx)),
          restoreArgs as (fun _ hx => inv _ (List.mem_append_right _ hx))]
end

private theorem inverse_lookup (f : String → String) (ks : List String) (hx : x ∈ ks)
    (inj : ∀ z ∈ ks, f x = f z → z = x) :
    (ks.map (fun y => (f y,v y))).lookup (f x) = some (v x) := by
  induction ks with
  | nil => contradiction
  | cons a as ih =>
    by_cases eqn : f x = f a
    · rw [inj a (.head _) eqn]; simp
    · have ne : x ≠ a := fun h => eqn (congrArg f h)
      simp [List.lookup,beq_eq_false_iff_ne.mpr eqn,ih ((List.mem_cons.mp hx).resolve_left ne) (fun _ h => inj _ (.tail _ h))]

/-- If two different source variables have the same image, removing one of them
still covers every image, so the number of distinct names strictly decreases. -/
private theorem injective_of_count (xs : List String) (f : String → String)
    (count : xs.eraseDups.length ≤ (xs.map f).eraseDups.length)
    (hx : x ∈ xs) (hy : y ∈ xs) (eqn : f x = f y) : y = x := by
  apply Classical.byContradiction
  intro ne
  let ks := xs.eraseDups
  have sub : (xs.map f).eraseDups ⊆ (ks.erase x).map f := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hz)
    by_cases e : a = x
    · subst a
      exact List.mem_map.mpr ⟨y,(List.mem_erase_of_ne ne).mpr (List.mem_eraseDups.mpr hy),eqn.symm⟩
    · exact List.mem_map.mpr ⟨a,(List.mem_erase_of_ne e).mpr (List.mem_eraseDups.mpr ha),rfl⟩
  have bound := (PostPass.eraseDups_nodup _).length_le_of_subset sub
  have pos := List.length_pos_of_mem (List.mem_eraseDups.mpr hx)
  simp only [ks,List.length_map,List.length_erase,List.mem_eraseDups.mpr hx,ite_true] at bound
  omega

/-- Strict generalisation with executable reconstruction witnesses. No assumption on
the embedding or the way the generalisation was obtained is needed. -/
theorem strict_generalization (left : g.subst σ = a) (right : g.subst θ = b)
    (fail : matchTm a b [] = none) : RankLt (termRank g) (termRank a) := by
  subst a
  have nodes := nonVars_subst σ g
  by_cases lt : nonVars g < nonVars (g.subst σ)
  · exact .left _ _ lt
  have eqn : nonVars (g.subst σ) = nonVars g := by omega
  let f x := varName ((v x).subst σ)
  have flat (x) (hx : x ∈ g.vars) : (v x).subst σ = v (f x) :=
    flat_of_zero _ ((List.sum_eq_zero_iff_forall_eq_nat.mp (by omega : (g.vars.map (extra σ)).sum = 0))
      _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
  have names := vars_subst_flat g flat
  rw [RankLt,Prod.lex_def]
  refine Or.inr ⟨eqn.symm,?_⟩
  change g.vars.length - g.vars.eraseDups.length < (g.subst σ).vars.length - (g.subst σ).vars.eraseDups.length
  rw [names,List.length_map]
  apply Classical.byContradiction
  intro le
  have bound := (PostPass.eraseDups_nodup g.vars).length_le_of_subset
    (show g.vars.eraseDups ⊆ g.vars from fun _ h => List.mem_eraseDups.mp h)
  have count : g.vars.eraseDups.length ≤ (g.vars.map f).eraseDups.length := by omega
  let ρ := g.vars.map (fun x => (f x,v x))
  apply not_renaming_of_matchTm_none fail right ρ
  apply restore
  intro x hx
  rw [flat x hx]
  change ((g.vars.map (fun x => (f x,v x))).lookup (f x)).getD _ = _
  rw [inverse_lookup f g.vars hx (fun _ hy eqn => injective_of_count _ _ count hx hy eqn)]
  rfl

private def globals (hist : List Entry) := hist.filter (·.global)
private def transients (hist : List Entry) := hist.takeWhile (!·.global)
private def globalTerms (hist : List Entry) := (globals hist).map (·.term)
private def transientTerms (hist : List Entry) := (transients hist).map (·.term)

private abbrev HistOver (L : Signature) (hist : List Entry) :=
  ∀ e ∈ hist, InRankedSig L e.term

private structure Job (L : Signature) where
  hist : List Entry
  t : Tm
  st : St
  histOk : HistOver L hist
  termOk : InRankedSig L t

private def jobRank (q : Job L) := (globalTerms q.hist,transientTerms q.hist,termRank q.t)
private abbrev Less (L : Signature) := InvImage
  (Prod.Lex (Extension L) (Prod.Lex (Extension L) RankLt)) (@jobRank L)

private theorem less_wf (L : Signature) : WellFounded (Less L) :=
  let w : WellFoundedRelation (List Tm) := ⟨_,extension_wf L⟩
  InvImage.wf _ (Prod.lex w (Prod.lex w (Prod.lex Nat.lt_wfRel Nat.lt_wfRel))).wf

private theorem push_less {q q' : Job L} {e : Entry} (hist : q'.hist = e :: q.hist)
    (term : e.term = q.t) (no : Avoids
      ((if e.global then globals q.hist else transients q.hist).map (·.term)) q.t) :
    Less L q' q := by
  cases b : e.global
  · have eqG : globalTerms q'.hist = globalTerms q.hist := by simp [globalTerms,globals,hist,b]
    change Prod.Lex _ _ (globalTerms q'.hist,transientTerms q'.hist,termRank q'.t) _
    rw [eqG]
    apply Prod.Lex.right
    apply Prod.Lex.left
    exact ⟨q.t,by simp [transientTerms,transients,hist,b,term],q.termOk,by simpa [b,transientTerms,globalTerms] using no⟩
  · exact Prod.Lex.left _ _ ⟨q.t,by simp [globalTerms,globals,hist,b,term],q.termOk,by simpa [b,transientTerms,globalTerms] using no⟩

private theorem retry_less {q q' : Job L} (h : q'.hist = q.hist) (lt : RankLt (termRank q'.t) (termRank q.t)) :
    Less L q' q := by
  change Prod.Lex _ _ (globalTerms q'.hist,transientTerms q'.hist,termRank q'.t) _
  rw [h]
  exact .right _ (.right _ lt)


/-- A node's finite local computation may request the result of a smaller node.
The same computation is interpreted with and without a depth budget. -/
private inductive Calls (κ : Type) (A : κ → Type) (α : Type) where
  | done (result : α)
  | ask (k : κ) (continueWith : A k → Calls κ A α)

private def Calls.bind (x : Calls κ A α) (k : α → Calls κ A β) : Calls κ A β :=
  match x with
  | .done a => k a
  | .ask y f => .ask y (fun v => (f v).bind k)

private instance : Monad (Calls κ A) where
  pure := .done
  bind := Calls.bind

private def Calls.eval (x : Calls κ A α) (answer : ∀ k, A k) : α :=
  match x with
  | .done a => a
  | .ask k f => (f (answer k)).eval answer

private def Calls.eval? (x : Calls κ A α) (answer : ∀ k, Option (A k)) : Option α :=
  match x with
  | .done a => some a
  | .ask k f => (answer k).bind (fun v => (f v).eval? answer)

private theorem Calls.adequate (x : Calls κ A α) (ans : ∀ k, A k) (clock : Nat → ∀ k, Option (A k))
    (ih : ∀ k, ∃ n, ∀ m ≥ n, clock m k = some (ans k)) :
    ∃ n, ∀ m ≥ n, x.eval? (clock m) = some (x.eval ans) := by
  induction x with
  | done => exact ⟨0,fun _ _ => rfl⟩
  | ask k f cont =>
    obtain ⟨n,hn⟩ := ih k
    obtain ⟨d,hd⟩ := cont (ans k)
    exact ⟨max n d,fun m h => by
      simpa only [Calls.eval?,Calls.eval,hn m (by omega),Option.bind_some] using hd m (by omega)⟩

private structure Rollback (L : Signature) (hist : List Entry) where
  target : Nat
  source : Tm
  present : (target,source) ∈ hist.map (fun e => (e.id,e.term))
  g : Tm
  progress : RankLt (termRank g) (termRank source)
  actuals : Subst
  fresh : Nat
  gOk : InRankedSig L g
  actualsOk : Bindings L actuals

private abbrev Result (q : Job L) := Except (Rollback L q.hist) (Tm × St)
private abbrev Requests (q : Job L) :=
  Calls {y : Job L // Less L y q} (fun y => Result y.val)
private abbrev Work (q : Job L) (hist : List Entry) := StateT St (ExceptT (Rollback L hist) (Requests q))

private def request (q : Job L) (hist : List Entry) (t : Tm) (hh : HistOver L hist)
    (ht : InRankedSig L t) (dec : ∀ st, Less L ⟨hist,t,st,hh,ht⟩ q) : Work q hist Tm :=
  fun st => ExceptT.mk (.ask ⟨⟨hist,t,st,hh,ht⟩,dec st⟩ .done)

/-- A non-decreasing cut is left as a source term. The residual program includes
the source clauses reachable from such leaves. -/
private def retry (q : Job L) (t : Tm) (ok : InRankedSig L t) : Work q q.hist Tm :=
  if lt : RankLt (termRank t) (termRank q.t) then
    request q q.hist t q.histOk ok (fun _ => retry_less rfl lt)
  else pure t

private def fresh : Work q hist Nat := modifyGet (fun s => (s.fresh,{s with fresh := s.fresh+1}))

private def splitNode (q : Job L) (root : q.t = .app h ts) : Work q q.hist Tm := do
  let base ← fresh
  let xs := (List.range ts.length).map (fun i => s!"_{base}.s{i}")
  have ok := split_over (root ▸ q.termOk) xs (by simp [xs])
  let r ← retry q _ ok.1
  let args ← ts.attach.mapM (fun t => retry q t.val (ok.2 _ t.property))
  return r.subst (xs.zip args)

private def push (q : Job L) (e : Entry) (src : e.term = q.t)
    (no : Avoids ((if e.global then globals q.hist else transients q.hist).map (·.term)) q.t)
    (t : Tm) (ok : InRankedSig L t) : Work q (e :: q.hist) Tm :=
  request q _ t (fun a ha => (List.mem_cons.mp ha).elim (fun h => h ▸ src ▸ q.termOk) (q.histOk a))
    ok (fun _ => push_less rfl src no)

/-- A guard is compiled in the parent history. A rollback it requests is still
addressed to an ancestor when observed inside the branch's handler. -/
private def inBranch (e : Entry) (action : Work q q.hist α) : Work q (e :: q.hist) α :=
  fun st => ExceptT.mk do
    match ← (action st).run with
    | .ok r => return .ok r
    | .error back => return .error {back with present := .tail _ back.present}

private def catchAt (q : Job L) (e : Entry) (source : e.term = q.t) (run : Work q (e :: q.hist) Tm) : Work q q.hist Tm :=
  fun st => ExceptT.mk do
    match ← (run st).run with
    | .ok r => return .ok r
    | .error back =>
      if hit : back.target == e.id && back.source == e.term then
        let restart : Work q q.hist Tm := do
          have same := (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).2).trans source
          let r ← request q q.hist back.g q.histOk back.gOk
            (fun _ => retry_less rfl (same ▸ back.progress))
          let actuals ← back.actuals.attach.mapM fun a => do
            return (a.val.1, ← retry q _ (back.actualsOk _ a.property))
          return r.subst actuals
        (restart {st with fresh := back.fresh}).run
      else
        have miss : (back.target,back.source) ≠ (e.id,e.term) := by
          rintro eqn
          have h1 := congrArg Prod.fst eqn
          have h2 := congrArg Prod.snd eqn
          exact hit (by simp [show back.target = e.id from h1,show back.source = e.term from h2])
        return .error {back with present := (List.mem_cons.mp back.present).resolve_left miss}

private def emitRule (r : Rule) : Work q hist Unit := modify fun s => {s with defs := r :: s.defs}

private def emitFn (e : Entry) (r : Tm) : Work q hist Tm := do
  if (← get).used.contains e.id then
    emitRule ⟨e.fname,none,e.params,r⟩
    return call e.fname (e.params.map .var)
  return r

private def liveStep : Step → Bool
  | .transient .. | .caseVar .. | .ifEq .. => true
  | _ => false

private def globalStep : Step → Bool
  | .caseVar .. | .ifEq .. => true
  | _ => false

private theorem global_match_failed (miss : findFold hist t true = none)
    (he : e ∈ globals hist) : matchTm e.term t [] = none := by
  obtain ⟨mem,hg⟩ := List.mem_filter.mp he
  have unavailable := List.findSome?_eq_none_iff.mp miss e mem
  cases hm : matchTm e.term t [] with
  | none => rfl
  | some σ => simp [hm,hg] at unavailable

private def node (p : Prog) (hp : ProgramOver L p) (q : Job L) : Work q q.hist Tm := do
  match root : q.t with
  | .var _ => return q.t
  | .app (.con c) ts =>
    let args := (over_app.mp (root ▸ q.termOk)).2
    return .app (.con c) (← ts.attach.mapM (fun t => retry q _ (args _ t.property)))
  | .app h ts =>
    let k ← fresh
    let s := driveWith true p k q.t.size q.t
    have ok : StepOver L s := drive_over hp q.termOk
    let global := globalStep s
    if !liveStep s then return q.t
    if eqn : (findFold q.hist q.t global).isSome then
      let (e,θ) := (findFold q.hist q.t global).get eqn
      have bindings := fold_over q.termOk (Option.some_get eqn).symm
      modify fun st => {st with used := e.id :: st.used}
      let args ← e.params.mapM (fun x => retry q _ (lookup_over bindings x))
      return call e.fname args
    else
      let candidates := if global then globals q.hist else transients q.hist
      let whistle := candidates.find? (fun e => embed e.term q.t)
      if found : whistle.isSome then
        let a := whistle.get found
        if hg : global then
          have amem : a ∈ globals q.hist := by
            have hm : a ∈ candidates := List.get_find?_mem found
            simpa [candidates,hg] using hm
          have mem := (List.mem_filter.mp amem).1
          let n := (← get).fresh
          let gen := msg a.term q.t n
          let g := gen.1
          let θa := gen.2.1
          let θb := gen.2.2.1
          if valid : !isVar g && (g.subst θa == a.term) && (g.subst θb == q.t) then
            have missing : findFold q.hist q.t true = none := by
              rw [← hg]; exact Option.not_isSome_iff_eq_none.mp eqn
            have tests := Bool.and_eq_true_iff.mp valid
            have progress := strict_generalization (beq_iff_eq.mp (Bool.and_eq_true_iff.mp tests.1).2)
              (beq_iff_eq.mp tests.2) (global_match_failed missing amem)
            have gs := msg_over (n := n) (q.histOk _ mem) q.termOk
            throw ⟨a.id,a.term,List.mem_map.mpr ⟨a,mem,rfl⟩,g,progress,θa,gen.2.2.2,gs.1,gs.2.1⟩
        return ← splitNode q root
      else
        have avoids : Avoids (candidates.map (·.term)) q.t := by
          intro t mem ht
          obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
          have hn : whistle = none := Option.not_isSome_iff_eq_none.mp found
          exact List.find?_eq_none.mp hn e he ht
        let id ← fresh
        let xs := q.t.fv
        match hs : s with
        | .transient t =>
          let e : Entry := ⟨id,q.t,s!"_f{id}",xs,false⟩
          have no := (show Avoids ((transients q.hist).map (·.term)) q.t by simpa [candidates,global,hs,globalStep] using avoids)
          have stepOk := Eq.mp (congrArg (StepOver L) hs) ok
          catchAt q e rfl do emitFn e (← push q e rfl no t stepOk)
        | .ifEq x b th el =>
          let e : Entry := ⟨id,q.t,s!"_f{id}",xs,true⟩
          have no := (show Avoids ((globals q.hist).map (·.term)) q.t by simpa [candidates,global,hs,globalStep] using avoids)
          have stepOk := Eq.mp (congrArg (StepOver L) hs) ok
          catchAt q e rfl do
            let t ← push q e rfl no th stepOk.2.1
            let f ← push q e rfl no el stepOk.2.2
            let guard ← if isCall b then inBranch e (retry q b stepOk.1) else pure b
            emitFn e (.app .ifEq [.var x,guard,t,f])
        | .caseVar x alts =>
          let others := xs.filter (· != x)
          let e : Entry := ⟨id,q.t,s!"_g{id}",x :: others,true⟩
          have no := (show Avoids ((globals q.hist).map (·.term)) q.t by simpa [candidates,global,hs,globalStep] using avoids)
          have stepOk := Eq.mp (congrArg (StepOver L) hs) ok
          catchAt q e rfl do
            for a in alts.attach do
              let body ← push q e rfl no a.val.2.2 (stepOk _ a.property).2
              emitRule ⟨e.fname,some (a.val.1,a.val.2.1),others,body⟩
            return call e.fname (e.params.map .var)
        | _ => return q.t


private instance : WellFoundedRelation (Job L) := ⟨Less L,less_wf L⟩

private def runNode (p : Prog) (hp : ProgramOver L p) (q : Job L) : Result q :=
  ((node p hp q q.st).run).eval (fun y => runNode p hp y.val)
termination_by q
decreasing_by exact y.property

private def runFuel (p : Prog) (hp : ProgramOver L p) : Nat → (q : Job L) → Option (Result q)
  | 0, _ => none
  | n+1, q => ((node p hp q q.st).run).eval? (fun y => runFuel p hp n y.val)

private theorem runFuel_adequate (p : Prog) (hp : ProgramOver L p) (q : Job L) :
    ∃ n, ∀ m ≥ n, runFuel p hp m q = some (runNode p hp q) := by
  induction q using (less_wf L).induction with
  | h q ih =>
    obtain ⟨n,hn⟩ := ((node p hp q q.st).run).adequate
      (fun y => runNode p hp y.val) (fun m y => runFuel p hp m y.val) (fun y => ih y.val y.property)
    refine ⟨n+1,fun m hm => ?_⟩
    cases m with
    | zero => omega
    | succ m => rw [runNode]; exact hn m (by omega)

/-- Seed generated identifiers beyond the length of any reserved input identifier.
On the usual hygienic inputs allocation starts at zero. -/
private def initialSeed (p : Prog) (t : Tm) : Nat :=
  let names := t.names ++ p.flatMap fun r => r.name :: r.params ++
    (r.pat.map Prod.snd).getD [] ++ r.body.names
  match ((names.filter reserved).map String.length).max? with
  | none => 0
  | some n => 10 ^ n

private def initial (p : Prog) (t : Tm) : Job (progSig p ++ tmSig t) :=
  ⟨[],t,{fresh := initialSeed p t,dynamicTests := true},by simp [HistOver],(input_over p t).2⟩

private def finish (p : Prog) (t : Tm) : Result (initial p t) → Prog × Tm
  | .ok (r,st) => (Shapes.reachable (st.defs.reverse ++ p) r,r)
  | .error back => False.elim (List.not_mem_nil back.present)

/-- Positive supercompilation without fuel, total on every program and term. Both histories
and the retry rank participate in the well-founded recursion. An escaped rollback at the
empty history is impossible. The residual program is the emitted rules followed by the source
rules, cut down to what the residual term reaches. -/
def scTotal (p : Prog) (t : Tm) : Prog × Tm :=
  finish p t (runNode p (input_over p t).1 (initial p t))

/-- Depth-clock interpretation of exactly the same recursive requests: `none` when a chain
of nested requests is longer than `fuel`. -/
def scTotalFuel (fuel : Nat) (p : Prog) (t : Tm) : Option (Prog × Tm) :=
  (runFuel p (input_over p t).1 fuel (initial p t)).map (finish p t)

/-- The fuelled reading agrees with the total one from some fuel on. This is adequacy of
`scTotalFuel`; termination itself is the definition of `scTotal`. -/
theorem scTotal_eventually (p : Prog) (t : Tm) :
    ∃ n, ∀ m ≥ n, scTotalFuel m p t = some (scTotal p t) := by
  obtain ⟨n,h⟩ := runFuel_adequate p (input_over p t).1 (initial p t)
  exact ⟨n,fun m hm => by simp [scTotalFuel,scTotal,h m hm]⟩

/-- Open: semantic preservation for the total driver, in the form `Positive.Preserves` asks
for `supercompile`. Nothing in this repository proves or refutes it. `Check.checkGraph` cannot
be applied to an `scTotal` run as it stands, since the run does not record its node equations. -/
def ScTotalPreserves : Prop :=
  ∀ (p : Prog) (t : Tm), WellFormed p → Hygienic p t →
    ∀ (σ : Subst) (v : Tm), Closes σ t →
      (Evaluates p (t.subst σ) v ↔ Evaluates (scTotal p t).1 ((scTotal p t).2.subst σ) v)

/-! The reference driver has an infinite purely transient run even on closed input. -/
namespace Original

def growing : Prog :=
  [⟨"f",none,["x"],call "f" [.app (.con "S") [v "x"]]⟩]
private def unary : Nat → Tm
  | 0 => atom "Z"
  | n+1 => .app (.con "S") [unary n]

private theorem miss_unary (m n : Nat) (lt : m < n) (σ : Subst) :
    matchTm (unary m) (unary n) σ = none := by
  induction m generalizing n with
  | zero => cases n <;> first | omega | rfl
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n => simp [unary,matchTm,matchList,reduceBEq,ih n (by omega)]

private def config (n : Nat) := call "f" [unary n]

private theorem failure (fuel depth : Nat) (hist : List Entry) (st : St)
    (older : ∀ e ∈ hist, ∃ m < depth, e.term = config m) :
    (sc growing fuel hist (config depth)).run st = .error .fuel := by
  induction fuel generalizing depth hist st with
  | zero => rfl
  | succ n ih =>
    have miss : findFold hist (config depth) false = none := by
      apply List.findSome?_eq_none_iff.mpr
      intro e he
      obtain ⟨m,lt,eqn⟩ := older e he
      simp [eqn,config,call,matchTm,matchList,reduceBEq,miss_unary m depth lt]
    have hd : driveWith st.dynamicTests growing st.fresh (config depth).size (config depth) =
        .transient (config (depth+1)) := by
      change driveWith _ _ _ (1 + _) _ = _
      rw [Nat.add_comm]
      rfl
    let id := st.fresh+1
    let e : Entry := ⟨id,config depth,s!"_f{id}",(config depth).fv,false⟩
    have next := ih (depth+1) (e :: hist) {st with fresh := st.fresh+2} (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨depth,by omega,rfl⟩
      · obtain ⟨m,hm,et⟩ := older a ha
        exact ⟨m,by omega,et⟩)
    unfold config call at hd miss ⊢
    rw [sc]
    simp only [StateT.run,bind,StateT.bind,pure,freshNat,modifyGet,MonadStateOf.modifyGet,
      StateT.modifyGet,get,getThe,MonadStateOf.get,StateT.get,Except.bind,Except.pure,hd,miss]
    change (Except.tryCatch (Except.bind ((sc growing n (e :: hist) (config (depth+1))).run
      {st with fresh := st.fresh+2}) _) _) = _
    rw [next]
    rfl
    simp

theorem wellFormed : WellFormed growing := by
  simp [WellFormed,growing,v,call,Tm.fv,Tm.fvAcc,Tm.fvAccList]

theorem positive_every_fuel_fails (fuel : Nat) :
    supercompile fuel growing (call "f" [atom "Z"]) = none := by
  have h := failure fuel 0 [] {} (by simp)
  change supercompile fuel growing (config 0) = none
  simp [supercompile,h]

#print axioms positive_every_fuel_fails
end Original

#print axioms not_renaming_of_matchTm_none
#print axioms strict_generalization
#print axioms generated_good
#print axioms generated_over
#print axioms scTotal
#print axioms scTotal_eventually

/-! ## Comparison with the fuelled drivers on the six benchmarks

Rule for rule and in the same order, `scTotal` returns what `Positive.supercompile 200` and
`Positive.supercompileFixed 200` return. This is a check by evaluation on six inputs. -/

private def sameRule (a b : Rule) : Bool :=
  a.name == b.name && a.pat == b.pat && a.params == b.params && a.body == b.body

private def sameOutput (a b : Prog × Tm) : Bool := a.1.isEqv b.1 sameRule && a.2 == b.2

private def benchmarks : List (Prog × Tm) :=
  [(naive,matchAAB),(lists,appApp),(lists,revNil),(interp,call "int" [src,v "x"]),
   (walker,walkL0),(walkerForced,walkL0)]

#guard benchmarks.all fun (p,t) =>
  let r := scTotal p t
  (supercompile 200 p t).any (sameOutput r) && (supercompileFixed 200 p t).any (sameOutput r) &&
    (scTotalFuel 200 p t).any (sameOutput r)

-- The two inputs on which the fuelled drivers fail at every fuel.
#guard sameOutput (scTotal Original.growing (call "f" [atom "Z"]))
  ([⟨"_f5",none,["_3.s0"],call "_f5" [.app (.con "S") [v "_3.s0"]]⟩],call "_f5" [.app (.con "S") [atom "Z"]])

private def repeated : Prog := [⟨"f",none,["a","b"],call "f" [v "a",.app (.con "S") [v "b"]]⟩]
#guard sameOutput (scTotal repeated (call "f" [v "z",v "z"]))
  (repeated,call "f" [v "z",.app (.con "S") [v "z"]])

end Turchin.Termination
