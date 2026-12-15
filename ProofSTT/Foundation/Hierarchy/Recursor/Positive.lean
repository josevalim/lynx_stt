import ProofSTT.Foundation.Hierarchy.Recursor.Binding

/-! No polarity restriction on the step term. Its two arguments are
bound points. The graph variable occurs only in a positive test. -/
namespace ProofSTT.Foundation.Hierarchy.Recursor
open Term Higher Higher.Peano Derivation

theorem skip (a : Term) {n : Nat} {r : Nat → Nat} (e : ∀ i, r i ≠ n) :
    (a.rename r).independent n := by
  have lift {r : Nat → Nat} {n} (e : ∀ i, r i ≠ n) : ∀ i, T.liftRen r i ≠ n+1 := by
    rintro (_|i)
    · exact Nat.zero_ne_add_one _
    · exact (Nat.succ_ne_succ_iff.mpr (e i))
  induction a generalizing r n <;> simp only [rename,independent,Bool.and_eq_true]
  case var i => exact bne_iff_ne.mpr (e i)
  case iUnion _ _ _ l m => exact ⟨l e,m (lift e)⟩
  case all _ _ l => exact l (lift e)
  all_goals first | rfl | (rename_i l m; exact ⟨l e,m e⟩) | (rename_i l; exact l e)

theorem const_send {i k} (u : Promotion i k) {a n} (e : independent n a) :
    independent n (u.send a) := by
  induction u with
  | id => exact e
  | step _ ih => exact Bool.and_eq_true_iff.mpr ⟨ih,rfl⟩

theorem const_row (j : Nat) {a b n} (e : independent n a) (f : independent n b) :
    independent n (row j a b) :=
  Bool.and_eq_true_iff.mpr ⟨const_send _ e,const_send _ f⟩

theorem pos_out (j : Nat) : variance 1 true (out j (.var 1) (.var 0)) := by
  have h := independent_ok (const_row j (a := .var 1) (b := .var 0) (n := 2) rfl rfl) false
  change (true && (true && (true && ((variance 2 false (row j (.var 1) (.var 0)) && true) && true)) && true)) = true
  simp [h]

theorem positive (j : Nat) (z s : Term) : (layer j z s).positive := by
  have l := independent_ok (skip z (n := 0) (r := Nat.succ) (fun _ => Nat.succ_ne_zero _)) true
  have u := independent_ok (const_row j (a := truth) (b := .var 0) (n := 1) rfl rfl) true
  have n := independent_ok (show independent 0 numbers from by decide) true
  have h := pos_out j
  have t : variance 2 true (liftTwo s) := by
    apply independent_ok
    apply skip
    intro k; rcases k with _|_|k
    · exact (by decide : 0 ≠ 2)
    · exact (by decide : 1 ≠ 2)
    · exact (Nat.succ_ne_succ_iff.mpr (Nat.succ_ne_succ_iff.mpr (Nat.succ_ne_zero _)))
  have o := independent_ok (const_row j (a := successor (.var 2)) (b := .var 0) (n := 3) rfl rfl) true
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨l,u⟩,
    Bool.and_eq_true_iff.mpr ⟨n,Bool.and_eq_true_iff.mpr ⟨h,Bool.and_eq_true_iff.mpr ⟨t,o⟩⟩⟩⟩

variable {Γ : Scope} {Δ : Context} {j : Nat} {z s : Term}

def foldGraph (w : Scoped Γ Δ) (u : z.valid Γ j) (h : s.valid (j::0::Γ) j) :
    Derivation Γ Δ (rank j) (stage j (graph j z s) z s) (graph j z s) :=
  (fold w (valid_layer u h) (positive ..)).convert (inst_layer ..) rfl

def unrollGraph (w : Scoped Γ Δ) (u : z.valid Γ j) (h : s.valid (j::0::Γ) j) :
    Derivation Γ Δ (rank j) (graph j z s) (stage j (graph j z s) z s) :=
  (unroll w (valid_layer u h) (positive ..)).convert rfl (inst_layer ..)

end ProofSTT.Foundation.Hierarchy.Recursor
