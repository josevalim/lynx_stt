import ProofSTT.Foundation.Hierarchy.Recursor.Functions

/-!
Any other family of singleton results with the two computation
equations agrees at every input and yields the same boxed function.
No typing derivation for the step itself is needed in this direction.
-/
namespace ProofSTT.Foundation.Hierarchy.Recursor
open Term Higher Higher.Peano Derivation

variable {Γ : Scope} {Δ : Context} {j : Nat} {s z x b t : Term}

theorem after_eqv (j x y) : after (eqv j x y) = eqv j (after x) (after y) := rfl
theorem inst_eqv (j x y a) : (eqv j x y).inst a = eqv j (x.inst a) (y.inst a) := rfl

def stepUnique (v : z.valid Γ j) (h : s.valid (j::0::Γ) j)
    (a : Proof (0::Γ) (extend Δ 0 numbers) (single j t))
    (d : Proof (0::Γ) (extend Δ 0 numbers) (eqv j (after t) (s.inst t))) :
    Proof Γ Δ (Peano.step (eqv j t (body j z s))) := by
  let w := a.ctx
  let p := valid_eqv (valid_of_single a.dst) (valid_body v h)
  let m := w.cons (a := truth) rfl p
  let e : Proof _ _ (eqv j t (body j z s)) := hyp m 0
  let n := (variable0 w).alongside e
  have b := eqlCast (x := truth) (valid_single (valid_here (0::Γ) j)) e
  have u := b ((a.alongside e).convert rfl (by rw [inst,bind_single]; rfl))
  rw [inst,bind_single] at u
  let r := stepEq (valid_up v 0) (valid_liftTwo h 0) n u
  rw [here_step] at r
  let f := (d.alongside e).link (eqlCongr h e)
  have k := f.link r.flipped
  apply universal
  apply Derivation.introH
  change Proof _ _ (after (eqv j t (body j z s)))
  rw [after_eqv,after_body]
  exact k

def unique (v : z.valid Γ j) (h : s.valid (j::0::Γ) j)
    (a : Proof (0::Γ) (extend Δ 0 numbers) (single j t))
    (e : Proof Γ Δ (eqv j (t.inst truth) z))
    (d : Proof (0::Γ) (extend Δ 0 numbers) (eqv j (after t) (s.inst t))) :
    Proof Γ Δ (every 0 numbers (eqv j t (body j z s))) := by
  let f := e.link (zeroEq e.ctx v h).flipped
  let p := valid_eqv (valid_of_single a.dst) (valid_body v h)
  exact Peano.induction p (f.convert rfl (by rw [inst_eqv,body,inst_compute])) (stepUnique v h a d)

def uniqueMap (v : z.valid Γ j) (h : s.valid (j::0::Γ) j)
    (a : Proof (0::Γ) (extend Δ 0 numbers) (single j t))
    (e : Proof Γ Δ (eqv j (t.inst truth) z))
    (d : Proof (0::Γ) (extend Δ 0 numbers) (eqv j (after t) (s.inst t))) :
    Proof Γ Δ (eqv (rank j+1) (tabulate j t) (function j z s)) :=
  (unique v h a e d).usingFact fun fact => lamEq (left j) (right j) (openNumbers fact)

end ProofSTT.Foundation.Hierarchy.Recursor
