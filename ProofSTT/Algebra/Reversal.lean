import ProofSTT.Algebra.PatternLaws

/-!
A portable proof of reversal. First prove that appending a final element
preserves the list type and moves that element to the front under reversal.
Then use that result in a second induction proving the main theorem.
-/
namespace ProofSTT.Algebra.Reversal
open T

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def L := listOf top
def rev (xs : Pattern) := Pattern.run Program.rev xs
def snoc (xs x : Pattern) := Pattern.run Program.append (.pair xs (.pair x .nil))
def R (xs : T) := Program.rev.compile.fiber xs
def S (xs x : T) := Program.append.compile.fiber (.prod xs (.prod x .nil))
def bothWays (xs : T) := T.meet (inc (R xs) L) (eqv (R (R xs)) xs)
def endLaw (xs x : T) :=
  T.meet (inc (S xs x) L) (eqv (R (S xs x)) (.prod x (R xs)))

theorem rev_closed : Program.rev.compile.scopedAt 0 := by decide +kernel
theorem append_closed : Program.append.compile.scopedAt 0 := by decide +kernel

theorem bind_R (xs : T) (s : Nat → T) : (R xs).bind s = R (xs.bind s) := by
  rw [R,bind_fiber,closed_bind rev_closed]
  rfl
theorem bind_S (xs x : T) (s : Nat → T) : (S xs x).bind s = S (xs.bind s) (x.bind s) := by
  rw [S,bind_fiber,closed_bind append_closed]
  rfl
theorem bind_endLaw (xs x : T) (s : Nat → T) :
    (endLaw xs x).bind s = endLaw (xs.bind s) (x.bind s) := by
  simp only [endLaw,inc,eqv,T.bind,bind_R,bind_S]
  rfl
theorem ren_endLaw (xs x : T) (r : Nat → Nat) :
    (endLaw xs x).rename r = endLaw (xs.rename r) (x.rename r) := by
  have a : Program.rev.compile.rename r = Program.rev.compile := rename_fixed rev_closed (by simp)
  have b : Program.append.compile.rename r = Program.append.compile := rename_fixed append_closed (by simp)
  simp only [endLaw,inc,eqv,R,S,rename,rename_fiber,a,b]
  rfl

def aux : T := every top (endLaw (.var 1) (.var 0))
def inv : T := bothWays (.var 0)
def theoremType := every L inv

theorem inst_aux (x : T) : aux.inst x = every top (endLaw x.up (.var 0)) := by
  rw [aux,inst,bind_every,bind_endLaw]
  rfl

theorem inst_inv (x : T) : inv.inst x = bothWays x := by
  simp only [inst,inv,bothWays,inc,eqv,T.bind,bind_R]
  rfl

variable {Γ : Context} {xs x : T}

def empty : D Γ .nil L :=
  D.fold (listBody top) rfl (D.inl (D.refl _))

def cons (x : T) (u : D Γ xs L) : D Γ (.prod x xs) L :=
  D.fold (listBody top) rfl (D.inr (D.pair (D.greatest x) u))

def auxBase : D [] top (aux.inst .nil) := by
  rw [inst_aux]
  refine D.allR (D.introH (b := bounded top) rfl ?_)
  let Δ : Context := [(top,bounded top)]
  let sx := D.projectL (D.hyp (a := top) (b := bounded top) (Γ := Δ) 0)
  let x := Pattern.var 0
  have e := D.compute 12 (snoc .nil x) (.pair x .nil) (D.inputs1 sx)
  exact (e.forward.trans (cons _ empty)).reflect.both
    (D.compute 24 (rev (snoc .nil x)) (.pair x (rev .nil)) (D.inputs1 sx))

def auxStep : D (D.listCtx [] top aux) top (aux.inst (.prod (.var 0) (.var 1))) := by
  let Γ := D.listCtx [] top aux
  let Δ := (top,bounded top)::liftCtx Γ
  let x := Pattern.var 0
  let h := Pattern.var 1
  let t := Pattern.var 2
  let ht := Pattern.pair h t
  rw [inst_aux]
  refine D.allR (D.introH (b := bounded top) rfl ?_)
  have sx : D Δ top x.type.single := D.projectL (D.hyp (a := top) (b := bounded top) 0)
  have sh : D Δ top h.type.single := D.projectL (D.hyp (a := top) (b := (bounded top).up) 2)
  have st : D Δ top t.type.single := D.projectL
    (D.hyp (a := top) (b := (bounded (.meet L aux.collect)).up.up) 3)
  have htLaw : D Δ top (aux.inst (.var 1)).up := D.hyp 1
  rw [inst_aux,up,rename_every,ren_endLaw] at htLaw
  have ih : D Δ top (endLaw t.type x.type) := by
    have d := htLaw.atValue sx (D.greatest _)
    rw [inst,bind_endLaw] at d
    exact d
  have e := D.compute 12 (snoc ht x) (.pair h (snoc t x)) (D.inputs3 sx sh st)
  have list := (e.forward.trans (cons _ ih.projectL.read)).reflect
  have u := D.compute 24 (rev (snoc ht x)) (snoc (rev (snoc t x)) h) (D.inputs3 sx sh st)
  have v : D Δ top (eqv (snoc (rev (snoc t x)) h).type
      (snoc (.pair x (rev t)) h).type) :=
    by
      have d := D.congruence (S (.var 0) (.var 2)) ih.projectR
      rw [inst,inst,bind_S,bind_S] at d
      exact d
  have w := D.compute 24 (snoc (.pair x (rev t)) h) (.pair x (rev ht)) (D.inputs3 sx sh st)
  exact list.both ((u.chain v).chain w)

theorem auxScoped : aux.scopedAt 1 := by decide +kernel
def auxProof : D [] top (every L aux) :=
  D.listInduction top aux rfl auxScoped rfl auxBase auxStep

abbrev facts : Context := [(top,every L aux)]

def invBase : D facts top (inv.inst .nil) := by
  rw [inst_inv]
  let e := D.compute (Γ := facts) 12 (rev .nil) .nil (by intro i h; simp [rev,Pattern.indices] at h)
  exact (e.forward.trans empty).reflect.both
    (D.compute 24 (rev (rev .nil)) .nil (by intro i h; simp [rev,Pattern.indices] at h))

def invStep : D (D.listCtx facts top inv) top (inv.inst (.prod (.var 0) (.var 1))) := by
  let Δ := D.listCtx facts top inv
  let h := Pattern.var 0
  let t := Pattern.var 1
  let ht := Pattern.pair h t
  rw [inst_inv]
  have sh : D Δ top h.type.single := D.projectL (D.hyp (a := top) (b := bounded top) 1)
  have st : D Δ top t.type.single := D.projectL
    (D.hyp (a := top) (b := (bounded (.meet L inv.collect)).up) 2)
  have ih : D Δ top (inv.inst (.var 1)) := D.hyp 0
  rw [inst_inv] at ih
  have law : D Δ top (every L aux).up.up := D.hyp 3
  simp only [closed_up (scoped_every (a := L) rfl auxScoped)] at law
  have sr := D.exactValue (rev t) (D.inputs2 sh st)
  have r := law.atValue sr ih.projectL.read
  rw [inst_aux] at r
  have u := r.atValue sh (D.greatest _)
  rw [inst,bind_endLaw] at u
  change D Δ top (endLaw ((rev t).type.up.inst h.type) h.type) at u
  rw [inst_up] at u
  have e := D.compute 24 (rev ht) (snoc (rev t) h) (D.inputs2 sh st)
  have list := (e.forward.trans u.projectL.read).reflect
  have f : D Δ top (eqv (rev (rev ht)).type (rev (snoc (rev t) h)).type) := by
    have d := D.congruence (R (.var 0)) e
    rw [inst,inst,bind_R,bind_R] at d
    exact d
  have g : D Δ top (eqv (.prod h.type (rev (rev t)).type) ht.type) :=
    D.congruence (.prod (.var 1) (.var 0)) ih.projectR
  exact list.both ((f.chain u.projectR).chain g)

theorem invScoped : inv.scopedAt 1 := by decide +kernel

def invProof : D [] top theoremType :=
  D.cut auxProof (D.listInduction top inv rfl invScoped rfl invBase invStep)

theorem composedClosed : (Program.thenDo Program.rev Program.rev).compile.scopedAt 0 :=
  by decide +kernel

/-- The conclusion is literally the same type as in the direct semantic
proof of Program.reversal. -/
def proof : D [] top Program.involutive := by
  unfold Program.involutive Program.equation
  rw [closed_up composedClosed,closed_up (a := Program.input.compile) rfl]
  refine D.cut invProof (D.allR (D.introH (b := bounded L) rfl ?_))
  let Δ : Context := [(top,bounded L),(top,theoremType.up)]
  have t : D Δ top (bounded L) := D.hyp 0
  have law : D Δ top theoremType.up := D.hyp 1
  rw [theoremType,closed_up (scoped_every (a := L) rfl invScoped)] at law
  have ih := law.atValue t.projectL t.projectR.read
  rw [inst_inv] at ih
  let x := Pattern.var 0
  have e := D.compute 6 (.run (.thenDo Program.rev Program.rev) x) (rev (rev x)) (D.inputs1 t.projectL)
  have r := D.compute 1 x (.run .input x) (D.inputs1 t.projectL)
  exact (e.chain ih.projectR).chain r

def certificate := proof.certificate

theorem accepted : certificate.check = true := proof.checked rfl (by decide +kernel)

open Ty in
theorem checked (ρ : Model) : top.den ρ ⊑ Program.involutive.den ρ :=
  Certificate.sound accepted ρ

end ProofSTT.Algebra.Reversal
