import ProofSTT.Algebra.Math.Language

/-! Euclid's remainder algorithm as the intersection of closed relations.
The independent specification uses only divisibility. -/
namespace ProofSTT.Algebra.Math.Euclid
open Arithmetic Upper Ty

def closed : F :=
  let a := nv 4
  let b := nv 3
  let q := nv 2
  let r := nv 1
  let d := nv 0
  conj (.allNum (op2 0 d .zero d))
    (.allNum (.allNum (.allNum (.allNum (.allNum
      (.imp (lt r b) (.imp (.eq a (.add (.mul b q) r))
        (.imp (op2 0 b r d) (op2 0 a b d)))))))))

def computes (a b d : N) : F := .allSet (.imp closed (op2 0 a b d))
def spec (a b d : N) : F :=
  conj (divides d a) (conj (divides d b)
    (.allNum (.imp (divides (nv 0) (up a)) (.imp (divides (nv 0) (up b))
      (divides (nv 0) (up d))))))

def R (S : Ty Nat) (a b d : Nat) := S (pack a (pack b d))

def Closed (S : Ty Nat) : Prop :=
  (∀ a, R S a 0 a) ∧
  (∀ a b q r d, r < b → a = b*q+r → R S b r d → R S a b d)

theorem closed_iff (ν : Numbers) (σ : Sets) : closed.holds ν σ ↔ Closed (σ 0) := by
  simp only [closed,Closed,R,conj_iff,Formula.holds,op2_iff,lt_iff,Num.value,nv,push]

def actual : Ty Nat := fun n => ∃ a b, n = pack a (pack b (Nat.gcd a b))

theorem actual_iff (a b d : Nat) : R actual a b d ↔ d = Nat.gcd a b := by
  simp [actual,R]

theorem reduce (a b : Nat) : Nat.gcd a b = Nat.gcd b (a%b) := by
  rw [Nat.gcd_comm a b,Nat.gcd_rec b a,Nat.gcd_comm (a%b) b]

theorem actual_closed : Closed actual := by
  simp only [Closed,actual_iff,Nat.gcd_zero_right]
  refine ⟨fun _ => trivial,?_⟩
  rintro _ b q r _ h rfl rfl
  rw [reduce (b*q+r),Nat.mul_add_mod,Nat.mod_eq_of_lt h]

theorem total {S : Ty Nat} (h : Closed S) (a b : Nat) : R S a b (Nat.gcd a b) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    cases b with
    | zero => rw [Nat.gcd_zero_right]; exact h.1 a
    | succ b =>
      have k := Nat.mod_lt a (Nat.succ_pos b)
      rw [reduce a]
      exact h.2 _ _ _ _ _ k (Nat.div_add_mod _ _).symm (ih _ k _)

theorem computes_iff (a b d : N) (ν : Numbers) (σ : Sets) :
    (computes a b d).holds ν σ ↔ d.value ν = Nat.gcd (a.value ν) (b.value ν) := by
  simp only [computes,Formula.holds,closed_iff,op2_iff,push]
  constructor
  · intro h
    exact (actual_iff ..).mp (h _ actual_closed)
  · intro e S h
    rw [e]
    exact total h _ _

theorem spec_iff (a b d : N) (ν : Numbers) (σ : Sets) :
    (spec a b d).holds ν σ ↔ d.value ν = Nat.gcd (a.value ν) (b.value ν) := by
  simp only [spec,conj_iff,Formula.holds,divides_iff,nv,Num.value,push,up_val]
  constructor
  · rintro ⟨x,y,k⟩
    exact Nat.dvd_antisymm (Nat.dvd_gcd x y) (k _ (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..))
  · intro e
    rw [e]
    exact ⟨Nat.gcd_dvd_left ..,Nat.gcd_dvd_right ..,fun _ => Nat.dvd_gcd⟩

def statement : F := .allNum (.allNum (conj
  (existsN (computes (nv 2) (nv 1) (nv 0)))
  (.allNum (equiv (computes (nv 2) (nv 1) (nv 0)) (spec (nv 2) (nv 1) (nv 0))))))

theorem correctness : Theorem statement := by
  rw [theorem_iff,TrueInNat]
  simp [statement,Formula.holds,conj_iff,existsN_iff,equiv_iff,
    computes_iff,spec_iff,nv,Num.value,push]

end ProofSTT.Algebra.Math.Euclid
