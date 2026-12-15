import ProofSTT.Foundation.Hierarchy.Recursor.Cases

/-!
The critical step of inversion. Equal successor inputs have the same
predecessor. If its fiber is a singleton, the previous result used
to generate this row must be that very fiber.
-/
namespace ProofSTT.Foundation.Hierarchy.Recursor
open Term Higher Higher.Peano Derivation

variable {Γ : Scope} {Δ : Context} {j : Nat} {s z x y g a b c : Term}

theorem apply_outer (s x y : Term) : (s.inst y.up).inst x = applyStep s x y := by
  rw [apply_eq,inst,inst,bind_comp]
  congr 1
  funext n
  cases n
  · exact inst_up y x
  · rfl

theorem at_vars (s : Term) : applyStep (liftTwo (liftTwo s)) (.var 1) (.var 0) = s := by
  rw [apply_eq,liftTwo,liftTwo,bind_rename,bind_rename]
  have e : (push (.var 0) (push (.var 1) Term.var) ∘ T.liftRen (T.liftRen Nat.succ))
      ∘ T.liftRen (T.liftRen Nat.succ) = Term.var := by
    funext n; rcases n with _|_|n <;> rfl
  rw [e,bind_id]

def congrStep (h : s.valid (j::0::Γ) j) (e : Proof Γ Δ (eqv 0 a x))
    (d : Proof Γ Δ (eqv j c y)) : Proof Γ Δ (eqv j (applyStep s a c) (applyStep s x y)) := by
  let l := eqlCongr (valid_inst h (valid_up d.readEq.src _)) e
  let r := eqlCongr (valid_specialize h e.readEq.dst) d
  exact (l.convert rfl (by rw [apply_outer,apply_outer]; rfl)).link r

def congrOut (k : g.valid Γ (rank j)) (e : Proof Γ Δ (eqv 0 a x)) :
    Proof Γ Δ (eqv j (out j g a) (out j g x)) := by
  let d := eqlCongr (valid_out (valid_up k 0) (valid_here ..)) e
  have h (t) : (out j g.up (.var 0)).inst t = out j g t := by
    rw [inst,bind_out]
    change out j (g.up.inst t) t = _
    rw [inst_up]
  exact d.convert rfl (by rw [h,h])

def matchSucc (k : g.valid Γ (rank j)) (h : s.valid (j::0::Γ) j)
    (u : Proof Γ Δ (single 0 x)) (m : Proof Γ Δ (single 0 a))
    (t : Proof Γ Δ (single j (out j g x))) (r : Proof Γ Δ (typed j y (out j g a))) :
    Proof Γ Δ (imp (eqv 0 (successor a) (successor x))
      (inc j (applyStep s a y) (applyStep s x (out j g x)))) := by
  have v := valid_eqv (valid_prod (a := truth) rfl (valid_of_single m.dst))
    (valid_prod (a := truth) rfl (valid_of_single u.dst))
  let w := u.ctx.cons (a := truth) rfl v
  let ext := fun {i a b} (d : Derivation Γ Δ i a b) => d.insert (d := truth) rfl v
  let e := Peano.injective (ext m) (ext u) (hyp w 0)
  exact Derivation.introH (e.usingFact fun fixed =>
    let d := ((ext r.projectR.read).alongside fixed).trans (congrOut k fixed).readEq
    let same := d.usingFact fun fact => reflectEq fact (unique
      (((ext t).alongside fixed).alongside fact) (((ext r.projectL).alongside fixed).alongside fact) fact)
    (congrStep h fixed same).projectL)

def nextCondition (k : g.valid Γ (rank j)) (h : s.valid (j::0::Γ) j)
    (u : Proof Γ Δ (single 0 x)) (t : Proof Γ Δ (single j (out j g x))) :
    Proof (j::0::Γ) (branchCtx Δ j g)
      (imp (eqv 0 (successor (.var 1)) (successor x).up.up)
        (inc j s (applyStep s x (out j g x)).up.up)) := by
  let p := numbersValid Γ
  let q := valid_out (valid_up k 0) (valid_here ..)
  let m := fresh (u.ctx.extend p)
  have f := later (later t p) q
  rw [up_out,up_out] at f
  have a := variable0 ((u.ctx.extend p).extend q)
  rw [up_out] at a
  let d := matchSucc (valid_up (valid_up k _) _) (valid_liftTwo (valid_liftTwo h _) _)
    (later (later u p) q) (later m q) f a
  rw [up_apply,up_apply,up_out,up_out]
  exact d.convert rfl (by rw [show (Term.var 0).up = .var 1 from rfl,at_vars]; rfl)

def zeroCondition (w : Scoped Γ Δ) (s : x.valid Γ 0) (l : a.valid Γ j) (r : b.valid Γ j) :
    Proof Γ Δ (imp (eqv 0 truth (successor x)) (inc j a b)) :=
  let v := valid_eqv (a := truth) rfl (valid_prod (a := truth) rfl s)
  let m := w.cons (a := truth) rfl v
  let no := (Peano.zeroNe m s).mp (hyp m 0)
  Derivation.introH (no.trans (bot m (valid_inc l r)))

def noStepZero (w : Scoped Γ Δ) (s : x.valid Γ 0) (l : a.valid Γ j) (r : b.valid Γ j) :
    Proof Γ Δ (imp (eqv 0 (successor x) truth) (inc j a b)) :=
  let v := valid_eqv (b := truth) (valid_prod (a := truth) rfl s) rfl
  let m := w.cons (a := truth) rfl v
  Derivation.introH ((zeroCondition m s l r).mp (symm (hyp m 0)))

end ProofSTT.Foundation.Hierarchy.Recursor
