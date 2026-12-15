import ProofSTT.Foundation.Map.Import

/-! Transporting the relation invariant through two vector equations. -/
namespace ProofSTT.Foundation.Hierarchy.Map
open Term Derivation Higher Higher.Peano Vectors

variable {Γ : Scope} {Δ : Context} {x y a b n : Term} {m : Nat}

theorem invValid (l : (list m).valid Γ 0) (r : (rel m).valid Γ 0)
    (u : x.valid Γ 0) (v : y.valid Γ 0) : (inv m x y).valid Γ 0 :=
  valid_meet (valid_inc u l)
    (valid_inc r (b := .neg (.prod x (.neg y))) (valid_prod u (b := .neg y) v))

theorem invInst (m : Nat) (x y v : Term) :
    (inv (m+1) x y).inst v = inv m (x.inst v) (y.inst v) := rfl

def move (l : (list m).valid Γ 0) (r : (rel m).valid Γ 0)
    (p : Proof Γ Δ (eqv 0 x a)) (q : Proof Γ Δ (eqv 0 y b)) (d : Proof Γ Δ (inv m x y)) :
    Proof Γ Δ (inv m a b) := by
  have lu : (list (m+1)).valid (0::Γ) 0 := valid_up l _
  have ru : (rel (m+1)).valid (0::Γ) 0 := valid_up r _
  let one := invValid lu ru (valid_here ..) (valid_up q.readEq.src 0)
  let two := invValid lu ru (valid_up p.readEq.dst 0) (valid_here ..)
  have f (t : Term) : (inv (m+1) (.var 0) y.up).inst t = inv m t y := by
    rw [invInst,inst_up]; rfl
  have g (t : Term) : (inv (m+1) a.up (.var 0)).inst t = inv m a t := by
    rw [invInst,inst_up]; rfl
  let k := (eqlCast one p (d.convert rfl (f x).symm)).convert rfl (f a)
  exact (eqlCast two q (k.convert rfl (g y).symm)).convert rfl (g b)

theorem bind_vec (σ : Nat → Term) (i : Nat) (a x : Term) :
    (vec i a x).bind σ = vec i (a.bind σ) (x.bind σ) := by
  have e := valid_box (valid_nil [] i)
  have k : (Vectors.base i).bind σ = Vectors.base i := bind_closed e σ
  simp only [vec,codes,Recursor.call,bind_decode,Mixed.bind_app,Recursor.bind_function,k,
    Vectors.next,Term.bind,bind_up]
  rfl

theorem inst_vec (a n x : Term) :
    (vec 0 a n).inst x = vec 0 (a.inst x) (n.inst x) := bind_vec ..

theorem rename_vec (r : Nat → Nat) (i : Nat) (a x : Term) :
    (vec i a x).rename r = vec i (a.rename r) (x.rename r) := by
  simpa only [← bind_rename,bind_id] using bind_vec (Term.var ∘ r) i a x

def onLength := inv 1 (vec 0 (.var 3) (.var 0)) (vec 0 (.var 2) (.var 0))
def output := target 1 (vec 0 (.var 3) (.var 0)) (vec 0 (.var 2) (.var 0))

theorem atZero : onLength.inst truth = quant 0 truth := by
  rw [onLength,invInst,inst_vec,inst_vec]; rfl

theorem atSucc : onLength.under.inst (successor (.var 0)) = quant 1 (successor (.var 0)) := by
  change (inv 2 (Vectors.vec 0 (.var 3) (.var 0)).under
    (Vectors.vec 0 (.var 2) (.var 0)).under).inst _ = _
  rw [invInst,under,rename_vec,rename_vec,inst_vec,inst_vec]
  rfl

theorem lengthValid : onLength.valid (0::types) 0 := by
  apply invValid rfl rfl <;> exact valid_vec rfl rfl

def startVectors : Proof types ctx (onLength.inst truth) := by
  rw [atZero]
  let p := (Vectors.zeroEq sorted (i := 0) (a := .var 2) rfl).flipped
  let q := (Vectors.zeroEq sorted (i := 0) (a := .var 1) rfl).flipped
  exact move (m := 0) rfl rfl p q (start.insert (d := truth) (e := matchesR 0) rfl rfl)

def nextVectors : Proof types ctx (Peano.step onLength) := by
  apply universal
  apply Derivation.introH
  rw [atSucc]
  let u := inNat.cons (a := truth) rfl lengthValid
  let n : Proof _ _ (typed 0 (.var 0) numbers) := (variable0 inNat).insert (d := truth) rfl lengthValid
  let p := (succEq (i := 0) (a := .var 3) rfl n).flipped
  let q := (succEq (i := 0) (a := .var 2) rfl n).flipped
  let k := advance (valid_vec (a := .var 3) rfl n.point) (valid_vec (a := .var 2) rfl n.point)
  let t := (k.insert (d := truth) rfl lengthValid).mp (hyp u 0)
  exact move (m := 1) rfl rfl p q t

end ProofSTT.Foundation.Hierarchy.Map
