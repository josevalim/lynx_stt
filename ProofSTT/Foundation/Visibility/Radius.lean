import ProofSTT.Foundation.Visibility.Express

/-! The depth needed to detect arbitrary nonemptiness is exactly the
depth at which every value is visible. There is no uniform bound
covering all values from which the identity is individually visible. -/
namespace ProofSTT.Foundation.Boundary.Visibility
open Ty Execution T
open Point (idFn atId)

variable {a b : T} {A B S : VTy} {ρ σ : Model} {v x y z f : Val} {n k : Nat}

theorem radius_rename (a : T) (r) : radius (a.rename r) = radius a := by
  induction a generalizing r <;> simp_all [radius,rename]

theorem radius_nextTo (a) : radius (nextTo a) = radius a + 1 := by
  simp [nextTo,parts,input,output,radius,top,funs,onSuccess,up,radius_rename]
  <;> omega

theorem radius_reach (n) (a : T) : radius (reach a n) = radius a + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [reach,radius,radius_nextTo,ih]
    omega

theorem bounded (S : VTy) (n) :
    (∃ t, Probe S t ∧ radius t ≤ n) ↔ ∀ v, S v → ∀ x, ball n v x := by
  constructor
  · rintro ⟨_,p,h⟩ v m x
    exact ball_mono h _ (p.necessary m x)
  · intro h
    refine ⟨reach (.var 0) n,⟨scoped_reach n rfl,plain_reach n rfl,?_⟩,?_⟩
    · intro ρ v m
      rw [reach_iff]
      exact ⟨by rintro ⟨x,_,u⟩; exact ⟨x,u⟩,
        by rintro ⟨x,u⟩; exact ⟨x,h v m x,u⟩⟩
    · simp [radius_reach,radius]

theorem no_from_nil (e : Edge .nil x) : False := by
  cases e with
  | arg => contradiction
  | result _ r => exact ordinary.success_callable r

theorem nil_ball (n) (x : Val) : ball n .nil x ↔ x = .nil := by
  cases n with
  | zero => rfl
  | succ _ =>
    exact ⟨by rintro (e|⟨_,k,_⟩); exact e; exact (no_from_nil k).elim,Or.inl⟩

def nest : Nat → Val
  | 0 => idFn
  | n+1 => .cons .nil (nest n)

theorem at_depth (n k) : ball k (nest n) idFn ↔ n ≤ k := by
  induction n generalizing k with
  | zero => exact iff_of_true (center _ _) (Nat.zero_le _)
  | succ n ih =>
    cases k with
    | zero => exact iff_of_false (by intro h; contradiction) (by omega)
    | succ k =>
      constructor
      · rintro (e|⟨x,e,t⟩)
        · contradiction
        rw [nest] at e
        cases e with
        | left => cases (nil_ball ..).mp t
        | right => exact Nat.succ_le_succ ((ih _).mp t)
        | arg => contradiction
        | result _ r => exact False.elim (ordinary.success_callable r)
      · intro h
        exact step (.right _ _) _ ((ih _).mpr (Nat.le_of_succ_le_succ h))

def nested : VTy := fun x => ∃ n, x = nest n

theorem individually (m : nested x) : Expressive (one x) := by
  obtain ⟨n,rfl⟩ := m
  exact translates (n := n) (by rintro _ rfl; exact (at_depth n n).mpr (Nat.le_refl _))

theorem unbounded : ¬Expressive nested := by
  intro h
  obtain ⟨n,k⟩ := (exact nested).mp h
  exact Nat.not_succ_le_self n ((at_depth ..).mp (k _ ⟨n+1,rfl⟩))

end ProofSTT.Foundation.Boundary.Visibility
