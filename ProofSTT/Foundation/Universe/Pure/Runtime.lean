import ProofSTT.Foundation.Universe.Pure.Formula

/-! Arithmetized ordinary arrows and pairs, with two free set parameters.
The proof of membership_iff includes all successful and erroneous runs. -/
namespace ProofSTT.Foundation.Universe.Pure
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Strata
open Omega.Pure (Small data ClosedAt)
universe u v

variable {ρ : Env.{u}} {a b d p j : Term}

variable {A B D U V : Subset.{u}} {x y : Obj.{u}}
variable (c : Hereditary U)
open Omega.Pure (args testAt check binary values calls pairs)
open Algebra.Arithmetic (Sets Formula)
open Algebra.Upper (conj_iff value isVal_iff pull existsN_iff)
open Hierarchy.Rank.Numeric (test isMember)
open Hierarchy.Truth.Numbers (isNumeral valNum numeral_iff)

def img {α : Type v} (f : α → Obj.{u}) (A : Ty α) : Subset.{u} :=
  fun z => ∃ a, A a ∧ z = f a

noncomputable def serial (v : Val) := num.{u} (value v)
def sets (ρ : Env.{u}) : Sets :=
  Algebra.push (fun n => ρ 0 (num n)) (Algebra.push (fun n => ρ 1 (num n)) (fun _ => empty))

include c

theorem at_number (p : Formula) (ρ : Env.{u}) (n) :
    satisfies U (bindNum n ρ) (testAt p) ↔
      p.holds (Algebra.push n (fun _ => 0)) (sets ρ) := by
  apply correct c
  · rintro (_|i)
    · exact numeral_var c _ _
    · rfl
  · intro j m
    match j with
    | 0 | 1 => exact and_iff_right (at_num c _)
    | _+2 => rfl

theorem check_iff (ρ : Env.{u}) (p a b v) :
    within (domain U) ρ (check p a b) v ↔ ∃ n, v = num n ∧
      p.holds (Algebra.push n (fun _ => 0)) (sets (fun i => within (domain U) ρ (args a b i))) := by
  rw [check,Relative.subst c,Relative.local_refine c]
  have k (σ : Env.{u}) : within (domain U) σ Omega.Reduction.numerals = numerals := local_numbers c
  rw [k]
  constructor
  · rintro ⟨⟨n,rfl⟩,h⟩; exact ⟨_,rfl,(at_number c ..).mp h⟩
  · rintro ⟨n,rfl,h⟩; exact ⟨⟨_,rfl⟩,(at_number c ..).mpr h⟩

theorem eval_binary (ρ : Env.{u}) (t a b) :
    within (domain U) ρ (binary t a b) =
    img serial (t.den (pull (sets (fun i => within (domain U) ρ (args a b i))))) := by
  funext v; apply propext
  rw [binary,check_iff c]
  constructor
  · rintro ⟨n,rfl,p⟩
    obtain ⟨u,h⟩ := (conj_iff ..).mp p
    obtain ⟨x,e⟩ := (isVal_iff ..).mp u
    change n = value x at e
    subst n
    exact ⟨x,(Upper.membership_iff _ _ _ _ x rfl).mp h,rfl⟩
  · rintro ⟨x,h,rfl⟩
    exact ⟨value x,rfl,(conj_iff ..).mpr ⟨(isVal_iff ..).mpr ⟨x,rfl⟩,
      (Upper.membership_iff _ _ _ _ x rfl).mpr h⟩⟩

theorem eval_values (ρ : Env.{u}) : within (domain U) ρ values = img serial any := by
  rw [values,eval_binary c,T.den,T.eval_top]

theorem read_iff (ρ : Env.{u}) (t n) :
    within (domain U) ρ (Omega.Pure.read t) (num n) ↔
    within (domain U) ρ t (serial (T.encode n)) := by
  rw [Omega.Pure.read,check_iff c,Hierarchy.Higher.same_numeral]
  simp only [num_eq,exists_eq_left']
  rw [Hierarchy.Rank.Numeric.isMember,existsN_iff]
  let ν := Algebra.push n (fun _ => 0)
  let σ := sets (fun i => within (domain U) ρ (args t .bot i))
  have e (m : Nat) : isNumeral.holds (Algebra.push m ν) σ ↔ m = valNum n :=
    numeral_iff _ _
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨p,q⟩ := (conj_iff ..).mp h
    cases (e m).mp p
    exact q
  · exact fun h => ⟨valNum n,(conj_iff ..).mpr ⟨(e _).mpr rfl,h⟩⟩

end ProofSTT.Foundation.Universe.Pure
