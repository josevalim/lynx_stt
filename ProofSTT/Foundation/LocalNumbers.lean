import ProofSTT.Foundation.Boundary
import ProofSTT.Foundation.Hierarchy.Truth.Code

/-!
A numerical boundary for the ordinary-arrow grammar without indexed
union. Quantification over arbitrary sets does not let a finite formula
inspect an unbounded suffix of a unary numeral.
-/
namespace ProofSTT.Foundation.LocalNumbers
open Ty T Boundary
open Hierarchy.Truth (index index_encode)

def depth : T → Nat
  | .lit v => index v
  | .prod _ b => depth b + 1
  | .join a b | .meet a b => max (depth a) (depth b)
  | .neg t | .all t => depth t
  | _ => 0

/-- Agreement on [] and the suffixes visible to at most k projections. -/
structure Match (n m k : Nat) (ρ σ : Model) : Prop where
  left : ∀ i, ρ i .nil ↔ σ i .nil
  tail : ∀ i j, j ≤ k → (ρ i (encode (n-j)) ↔ σ i (encode (m-j)))

namespace Match
variable {n m k : Nat} {ρ σ : Model} (h : Match n m k ρ σ)
include h

theorem symm : Match m n k σ ρ :=
  ⟨fun i => (h.left i).symm,fun i j l => (h.tail i j l).symm⟩

theorem smaller {l} (a : l ≤ k) : Match n m l ρ σ :=
  ⟨h.left,fun i j u => h.tail i j (Nat.le_trans u a)⟩

theorem step {l} (a : l+1 = k) : Match (n-1) (m-1) l ρ σ := by
  refine ⟨h.left,fun i j e => ?_⟩
  simpa only [Nat.sub_sub] using h.tail i (1+j) (by omega)

theorem extend (a : k < m) (A : VTy) :
    ∃ B, Match n m k (push A ρ) (push B σ) := by
  let B : VTy := fun z => if index z = 0 then A .nil else A (encode (n-(m-index z)))
  refine ⟨B,?_,?_⟩
  · rintro (_|i)
    · exact Iff.rfl
    · exact h.left i
  · rintro (_|i) j l
    · change A _ ↔ B _
      simp only [B,index_encode,ite_eq_right (show m-j ≠ 0 by omega),
        show m - (m-j) = j by omega]
    · exact h.tail i j l

end Match

theorem compare {t n m ρ σ} (p : plain t) (h : Match n m (depth t) ρ σ)
    (a : depth t < n) (b : depth t < m) :
    t.den ρ (encode n) ↔ t.den σ (encode m) := by
  induction t generalizing n m ρ σ <;>
    simp only [plain,fragment,Bool.and_eq_true] at p <;> simp only [depth] at h a b
  case bot => rfl
  case var i => exact h.tail i 0 (Nat.le_refl _)
  case lit v =>
    have diff {i} (u : index v < i) : encode i ≠ v := by
      intro e
      exact Nat.ne_of_gt u ((index_encode i).symm.trans (congrArg index e))
    exact iff_of_false (diff a) (diff b)
  case neg ih => exact not_congr (ih p h a b)
  case join x y l r | meet x y l r =>
    have L := l p.1 (h.smaller (Nat.le_max_left ..)) (by omega) (by omega)
    have R := r p.2 (h.smaller (Nat.le_max_right ..)) (by omega) (by omega)
    first | exact or_congr L R | exact and_congr L R
  case prod x y l r =>
    cases n <;> cases m <;> try omega
    exact and_congr (nil_local p.1 h.left) (r p.2 (h.step rfl) (by omega) (by omega))
  case arr =>
    cases n <;> cases m <;> exact iff_of_false (fun k => k.1) (fun k => k.1)
  case all body ih =>
    constructor
    · intro u B
      obtain ⟨A,k⟩ := h.symm.extend a B
      exact (ih p k.symm a b).mp (u A)
    · intro u A
      obtain ⟨B,k⟩ := h.extend b A
      exact (ih p k a b).mpr (u B)
  case iUnion => cases p.1.1

def EventuallyConstant (P : Ty Nat) := ∃ k, ∀ n, k ≤ n → (P n ↔ P k)

def emptyModel : Model := fun _ => Ty.empty

theorem finite_or_cofinite {t} (p : plain t) :
    EventuallyConstant (fun i => t.den emptyModel (encode i)) :=
  ⟨depth t + 1,fun _ a => compare p ⟨fun _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩ a
    (Nat.lt_succ_self _)⟩

/-- A finite initial table and a constant default suffice. -/
noncomputable def table (P : Ty Nat) : Nat → T :=
  open Classical in
  fun k => match k with
  | 0 => if P 0 then top else .bot
  | n+1 => .join (if P 0 then nil else .bot) (.prod nil (table (fun i => P (i+1)) n))

theorem table_valid (P k) : plain (table P k) ∧ (table P k).scopedAt 0 := by
  induction k generalizing P with
  | zero => rw [table]; split <;> exact ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨p,s⟩ := ih (fun i => P (i+1))
    rw [table]; split <;> simp [plain,fragment,scopedAt,nil,show fragment false _ from p,s]

theorem table_correct (P : Ty Nat) (k) (c : ∀ n, k ≤ n → (P n ↔ P k)) (ρ n) :
    (table P k).den ρ (encode n) ↔ P n := by
  induction k generalizing P n with
  | zero =>
    rw [table,c n (Nat.zero_le _)]
    split
    · exact iff_of_true (fun u => u) (by assumption)
    · exact iff_of_false id (by assumption)
  | succ k ih =>
    rw [table]
    cases n with
    | zero =>
      split
      · exact iff_of_true (.inl rfl) (by assumption)
      · exact iff_of_false (fun p => p.elim id id) (by assumption)
    | succ n =>
      have q := ih (fun i => P (i+1)) (fun l h => c _ (Nat.succ_le_succ h)) n
      split <;> exact ⟨fun p => q.mp ((p.resolve_left (by intro h; contradiction)).2),
        fun u => .inr ⟨rfl,q.mpr u⟩⟩

theorem exact_base (P : Ty Nat) :
    (∃ t : T, t.scopedAt 0 ∧ plain t ∧ ∀ n, t.den emptyModel (encode n) ↔ P n) ↔
      EventuallyConstant P := by
  constructor
  · rintro ⟨t,_,p,h⟩
    obtain ⟨k,c⟩ := finite_or_cofinite p
    exact ⟨k,fun n a => (h n).symm.trans ((c n a).trans (h k))⟩
  · rintro ⟨k,c⟩
    exact ⟨table P k,(table_valid P k).2,(table_valid P k).1,table_correct P k c _⟩

theorem parity : ¬EventuallyConstant (fun i => i % 2 = 0) := by
  rintro ⟨k,h⟩
  have a : (k+1)%2 = 0 ↔ k%2 = 0 := h _ (Nat.le_succ k)
  omega

end ProofSTT.Foundation.LocalNumbers
