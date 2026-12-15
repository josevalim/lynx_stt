import ProofSTT.Foundation.Static
import ProofSTT.Algebra.Static.Recursion

/-!
Comparison of fixed points along a change of carrier. The map need
neither preserve ranks nor be injective. The new layer is monotone.
For the earlier guarded interpretation we use contractivity only on
the finite graph side.
-/
namespace ProofSTT.Foundation.Static
open Ty Algebra.Static

def pull (f : Val → Value) (B : SetD) : VTy := fun x => B (f x)

def MatchesLayer (f : Val → Value) (ρ : Model) (σ : Assignment) (b : Form) :=
  ∀ (X : SetD) x, (convert b).den (Foundation.push (pull f X) ρ) x ↔ step σ b X (f x)

namespace MatchesLayer
variable {f : Val → Value} {ρ : Model} {σ : Assignment} {b : Form}

theorem lower (h : MatchesLayer f ρ σ b) {X : SetD} (k : step σ b X ⊑ X) :
    (convert b).mu.den ρ ⊑ pull f X := by
  intro x u
  exact (T.den_mu ..).mp u _ (fun y v => k _ ((h X y).mp v))

theorem least (h : MatchesLayer f ρ σ b) (p : (convert b).positive) (x : Val) :
    (convert b).mu.den ρ x ↔ b.least.den σ (f x) := by
  constructor
  · intro u X k
    exact h.lower k x u
  · intro v
    let A := (convert b).mu.den ρ
    let X : SetD := fun y => ∀ z, f z = y → A z
    have le : pull f X ⊑ A := fun _ hz => hz _ rfl
    apply v X _ x rfl
    rintro y hy z rfl
    apply T.fold ρ p
    rw [T.den_inst]
    exact T.mono p ρ le z ((h X z).mpr hy)

theorem guarded (h : MatchesLayer f ρ σ b) (p : (convert b).positive)
    (g : b.guards 0) (x : Val) :
    (convert b).mu.den ρ x ↔ b.guarded.den σ (f x) := by
  constructor
  · exact h.lower (fun y => (congrFun (guarded_fixed σ g) y).mpr) x
  · intro v
    let P := b.guarded.den σ
    have aux (n : Nat) (z : Val) (r : rank (f z) < n) :
        P (f z) → (convert b).mu.den ρ z := by
      induction n generalizing z with
      | zero => omega
      | succ n ih =>
        intro u
        let X : SetD := fun y => P y ∧ rank y < rank (f z)
        have le : pull f X ⊑ (convert b).mu.den ρ := by
          intro w hw
          exact ih w (Nat.lt_of_lt_of_le hw.2 (Nat.le_of_lt_succ r)) hw.1
        have k : step σ b P (f z) := (congrFun (guarded_fixed σ g) _).mp u
        have q : step σ b X (f z) := (contractive σ g (f z) (A := P) (B := X)
          (fun _ m => ⟨fun a => ⟨a,m⟩,fun a => a.1⟩)).mp k
        apply T.fold ρ p
        rw [T.den_inst]
        exact T.mono p ρ le z ((h X z).mpr q)
    exact aux _ x (Nat.lt_succ_self _) v

end MatchesLayer
end ProofSTT.Foundation.Static
