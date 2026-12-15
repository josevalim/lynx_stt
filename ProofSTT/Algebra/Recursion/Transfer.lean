import ProofSTT.Algebra.Recursion.Equations

/-!
A non-structural recursive call with a growing accumulator.
Transfer moves the first list, one element at a time, onto its second
argument. The recursive argument is not a subvalue of the input.
An explicit list induction proves termination for every accumulator.
-/
namespace ProofSTT.Algebra.Recursion.Transfer
open T

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def update := Program.pair (.thenDo .first .second)
  (.pair (.thenDo .first .first) .second)
def more := Test.pair (.pair .any .any) .any
def transfer := Plan.branch more (.jump update) (.pure .second)
def L := listOf top
def inputs := T.prod L top

theorem needsProof : transfer.structural = false := by decide

def ok (xs a : T) := inc (.prod xs a) transfer.domain
def motive := every top (ok (.var 1) (.var 0))
theorem motive_scope : motive.scopedAt 1 :=
  scoped_every rfl (scoped_inc rfl (Arithmetic.weaken transfer.domain_closed 2))

theorem subst_ok (xs a : T) (s : Nat → T) :
    (ok xs a).bind s = ok (xs.bind s) (a.bind s) := by
  simp only [ok,bind_inc,T.bind,closed_bind transfer.domain_closed]

theorem inst_motive (x : T) : motive.inst x = every top (ok x.up (.var 0)) := by
  rw [motive,inst,bind_every,subst_ok]
  rfl

theorem ren_ok (xs a : T) (r : Nat → Nat) :
    (ok xs a).rename r = ok (xs.rename r) (a.rename r) := by
  have cl : transfer.domain.rename r = transfer.domain :=
    rename_fixed transfer.domain_closed (by simp)
  simp only [ok,inc,rename,cl]

theorem jump_inst (p : Program) (r : T) :
    (Plan.jump p).pre.inst r = collect (inc (fiber p.compile (.var 0)) r.up) := by
  simp only [Plan.pre,inst,collect,someVal,top,ex,bounded,single,inc,T.bind,bind_fiber,
    closed_bind p.compile_closed]
  rfl

def base : D [] top (motive.inst .nil) := by
  rw [inst_motive]
  refine D.allR (D.introH (b := bounded top) rfl (D.reflect ?_))
  refine D.fold transfer.pre transfer.positive (D.both (D.inl ?_) (D.inr (D.greatest _)))
  exact D.close .apart rfl

def step : D (D.listCtx [] top motive) top (motive.inst (.prod (.var 0) (.var 1))) := by
  let Γ := D.listCtx [] top motive
  let Δ := (top,bounded top)::liftCtx Γ
  let a := Pattern.var 0
  let h := Pattern.var 1
  let t := Pattern.var 2
  let current := Pattern.pair (.pair h t) a
  let pushed := Pattern.pair h a
  rw [inst_motive]
  refine D.allR (D.introH (b := bounded top) rfl (D.reflect ?_))
  have sa : D Δ top a.type.single := D.projectL (D.hyp (a := top) (b := bounded top) 0)
  have sh : D Δ top h.type.single := D.projectL (D.hyp (a := top) (b := (bounded top).up) 2)
  have st : D Δ top t.type.single := D.projectL
    (D.hyp (a := top) (b := (bounded (.meet L motive.collect)).up.up) 3)
  have ih : D Δ top (motive.inst (.var 1)).up := D.hyp 1
  rw [inst_motive,up,rename_every,ren_ok] at ih
  change D Δ top (every top (ok (.var 3) (.var 0))) at ih
  have smaller := ih.atValue (D.single_pair sh sa) (D.greatest _)
  rw [inst,subst_ok] at smaller
  have compute := D.compute 12 (.run update current) (.pair t pushed) (D.inputs3 sa sh st)
  let guard := inc (fiber update.compile (.var 0)) transfer.domain.up
  have entered : D Δ top (guard.inst current.type) := by
    rw [show guard = inc (fiber update.compile (.var 0)) transfer.domain.up from rfl,
      closed_up transfer.domain_closed,inst,bind_inc,bind_fiber,closed_bind update.compile_closed,
      closed_bind transfer.domain_closed]
    exact (compute.forward.trans smaller.read).reflect
  refine D.fold transfer.pre transfer.positive (D.both (D.inr ?_) (D.inr (D.greatest _)))
  change D Δ current.type ((Plan.jump update).pre.inst transfer.domain)
  rw [jump_inst]
  exact D.intoCollect (p := guard) rfl (D.single_pair (D.single_pair sh st) sa) entered

def induction : D [] top (every L motive) :=
  D.listInduction top motive rfl motive_scope rfl base step

def proof : D [] inputs transfer.domain := by
  refine D.cut induction (D.bindFst (D.bindSnd ?_))
  let Δ := (top,bounded top)::(top,(bounded L).up)::liftCtx (liftCtx [(top,every L motive)])
  have sa : D Δ top (bounded top) := D.hyp 0
  have sx : D Δ top (bounded L).up := D.hyp 1
  have h : D Δ top (every L motive).up.up := D.hyp 2
  simp only [closed_up (scoped_every (a := L) rfl motive_scope)] at h
  have law := h.atValue sx.projectL sx.projectR.read
  rw [inst_motive] at law
  have u := law.atValue sa.projectL sa.projectR.read
  rw [inst,subst_ok] at u
  simp only [closed_up transfer.domain_closed]
  exact u.read

def certificate := proof.certificate

theorem verified : transfer.verify inputs certificate = true := by
  simp only [Plan.verify,Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨proof.checked rfl transfer.domain_closed,rfl⟩,rfl⟩

open Program in
theorem total (xs : List Val) (a : Val) : transfer.Terminates (.cons (encodeList xs) a) :=
  Plan.verify_sound verified (fun _ => Ty.empty)
    ⟨(list_top ..).mpr ⟨xs,rfl⟩,fun h => h⟩

open Program in
theorem run (xs ys : List Val) :
    transfer.run (xs.length+1) (.cons (encodeList xs) (encodeList ys)) =
      some (encodeList (xs.reverse ++ ys)) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact ih (x::ys)

open Program in
theorem reverse (ρ : Model) (xs : List Val) (v : Val) :
    transfer.graph.den ρ (.cons (.cons (encodeList xs) .nil) v) ↔
      v = encodeList xs.reverse := by
  rw [Plan.computes]
  have h := run xs []
  rw [List.append_nil] at h
  exact ⟨fun e => Plan.deterministic e ⟨_,h⟩,by rintro rfl; exact ⟨_,h⟩⟩

end ProofSTT.Algebra.Recursion.Transfer
