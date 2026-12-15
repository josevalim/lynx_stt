import ProofSTT.Foundation.Omega.Pure.Names
import ProofSTT.Foundation.Omega.Pure.Scope
import ProofSTT.Foundation.Hierarchy.Rank.Numeric.Numbers

/-!
Access to runtime products and closure arrows through two set parameters.
The arithmetic descriptions used here are the same ones used at finite
ranks. Syntax in this file never contains the original values or arrows.
-/
namespace ProofSTT.Foundation.Omega.Pure
open Term Ty Reduction
open Algebra.Arithmetic (Sets Formula)
open Algebra.Upper (conj_iff value isVal_iff pull existsN_iff)
open Hierarchy.Rank.Numeric (test isMember)
open Hierarchy.Truth.Numbers (isNumeral valNum numeral_iff)

def args (a b : Term) : Inputs := push a (push b (fun _ => .bot))
def sets (ρ : Env) : Sets :=
  Algebra.push (fun n => ρ 0 (num n)) (Algebra.push (fun n => ρ 1 (num n)) (fun _ => empty))

def testAt (p : Formula) :=
  compile (push (.var 0) (fun _ => truth)) (args (.var 1) (.var 2)) p

theorem testAt_valid (p : Formula) : ClosedAt 3 (testAt p) := by
  apply ClosedAt.formula
  · rintro (_|i) <;> exact ⟨rfl,rfl⟩
  · intro j; match j with | 0 | 1 | _+2 => exact ⟨rfl,rfl⟩

theorem at_num (p : Formula) (ρ : Env) (n) :
    holds (bindNum n ρ) (testAt p) ↔ p.holds (Algebra.push n (fun _ => 0)) (sets ρ) := by
  apply correct
  · rintro (_|i) <;> rfl
  · intro j m; match j with | 0 | 1 | _+2 => rfl

def check (p : Formula) (a b : Term) :=
  (refineBy numerals (testAt p)).bind (args a b)

theorem check_valid (p) {n a b} (l : ClosedAt n a) (r : ClosedAt n b) :
    ClosedAt n (check p a b) := by
  apply ClosedAt.subst (ClosedAt.nums.refine (testAt_valid p))
  intro j
  match j with
  | 0 => exact l
  | 1 => exact r
  | _+2 => exact ClosedAt.empty

theorem check_iff (ρ : Env) (p a b v) :
    eval ρ (check p a b) v ↔ ∃ n, v = num n ∧
      p.holds (Algebra.push n (fun _ => 0)) (sets (fun i => eval ρ (args a b i))) := by
  rw [check,eval_bind,eval_refine,eval_numerals]
  constructor
  · rintro ⟨⟨n,rfl⟩,h⟩; exact ⟨_,rfl,(at_num ..).mp h⟩
  · rintro ⟨n,rfl,h⟩; exact ⟨⟨_,rfl⟩,(at_num ..).mpr h⟩

def binary (t : T) := check (test t)

theorem eval_binary (ρ : Env) (t a b) :
    eval ρ (binary t a b) =
    image serial (t.den (pull (sets (fun i => eval ρ (args a b i))))) := by
  funext v; apply propext
  rw [binary,check_iff]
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

def view (A : Subset) : VTy := fun x => A (serial x)
theorem view_image (A : Subset) : view (image code A) = slice 0 A := by
  funext x
  change image code A (serial x) = A (runtime x)
  rw [← code_runtime,code_frame.at_image]

theorem spread_image (A : VTy) : image serial A = image code (spread (i := 0) A) := by
  funext x; apply propext
  constructor
  · rintro ⟨v,h,rfl⟩; exact ⟨_,⟨v,h,rfl⟩,(code_runtime v).symm⟩
  · rintro ⟨_,⟨v,h,rfl⟩,rfl⟩; exact ⟨v,h,code_runtime v⟩

def calls := binary (.arr (.var 0) (.var 1))
def pairs := binary (.prod (.var 0) (.var 1))
def values := binary T.top .bot .bot

theorem eval_values (ρ) : eval ρ values = image serial any := by
  rw [values,eval_binary,T.den,T.eval_top]

theorem eval_calls {ρ a b A B} (h : eval ρ a = image code A) (k : eval ρ b = image code B) :
    eval ρ (calls a b) = image code (arrow A B) := by
  rw [calls,eval_binary]
  change image serial (ordinary (view (eval ρ a)) (view (eval ρ b))) = _
  rw [h,k,view_image,view_image,spread_image]; rfl

theorem eval_pairs {ρ a b A B} (h : eval ρ a = image code A) (k : eval ρ b = image code B) :
    eval ρ (pairs a b) = image code (spread (slice 0 (product A B))) := by
  rw [pairs,eval_binary]
  change image serial (Foundation.pair (view (eval ρ a)) (view (eval ρ b))) = _
  rw [h,k,view_image,view_image,spread_image,slice_product,Hierarchy.base_product]

def read (t : Term) := check isMember t .bot

theorem read_iff (ρ t n) : eval ρ (read t) (num n) ↔
    eval ρ t (serial (Algebra.T.encode n)) := by
  rw [read,check_iff]
  simp only [num_eq,exists_eq_left']
  rw [Hierarchy.Rank.Numeric.isMember,existsN_iff]
  let ν := Algebra.push n (fun _ => 0)
  let σ := sets (fun i => eval ρ (args t .bot i))
  have e (m : Nat) : isNumeral.holds (Algebra.push m ν) σ ↔ m = valNum n :=
    numeral_iff _ _
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨p,q⟩ := (conj_iff ..).mp h
    cases (e m).mp p
    exact q
  · exact fun h => ⟨valNum n,(conj_iff ..).mpr ⟨(e _).mpr rfl,h⟩⟩

end ProofSTT.Foundation.Omega.Pure
