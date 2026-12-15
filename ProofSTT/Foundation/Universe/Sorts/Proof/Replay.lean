import ProofSTT.Foundation.Universe.Sorts.Proof.Scope

/-! Typed assembly of portable universe proofs. Every sequent stores a
stream and a Lean proof that the original verifier accepts that stream. -/
namespace ProofSTT.Foundation.Universe
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Check (levels declarations)
open Omega.Term (valid_up valid_inst)

variable {n m k i j : Nat} {Γ Δ Θ Λ : Omega.Check.Context} {a b c d x y t f g p q r : Term}

theorem replay_prefix {rs : List Rule} {gs : List Omega.Check.Goal} (h : replay rs gs)
    (tail : List Rule) (rest : List Omega.Check.Goal) :
    replay (rs ++ tail) (gs ++ rest) = replay tail rest := by
  induction rs generalizing gs with
  | nil => simp [replay] at h; simp [h]
  | cons r rs ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      simp only [replay,Bool.and_eq_true] at h
      obtain ⟨ok,h⟩ := h
      split at h <;> try contradiction
      rename_i ps p
      simp only [List.cons_append,replay,p,ok,Bool.true_and]
      exact (List.append_assoc ps gs rest) ▸ ih h

structure Sequent (n : Nat) (Γ : Omega.Check.Context) (a b : Term) where
  code : List Rule
  checked : replay code [⟨n,Γ,a,b⟩]

abbrev Fact (n : Nat) (Γ : Omega.Check.Context) (p : Term) := Sequent n Γ truth p

namespace Sequent

def certificate (u : Sequent 0 (declarations (levels n)) a b) : Certificate :=
  ⟨levels n,a,b,u.code⟩

theorem accepted (u : Sequent 0 (declarations (levels n)) a b) : u.certificate.check :=
  Bool.and_eq_true_iff.mpr ⟨Check.levels_ok n,u.checked⟩

theorem sound (u : Sequent n Γ a b) : Check.Valid.{u} ⟨n,Γ,a,b⟩ :=
  (replay_sound u.checked _ (List.mem_singleton_self _)).2

theorem sorted (u : Sequent n Γ a b) : (a.valid n ∧ b.valid n) ∧ Scoped n Γ := by
  have h := (replay_sound.{0} u.checked _ (List.mem_singleton_self _)).1
  simpa only [Omega.Check.Goal.valid,Scoped,Bool.and_eq_true] using h

theorem src (u : Sequent n Γ a b) : a.valid n := u.sorted.1.1
theorem dst (u : Sequent n Γ a b) : b.valid n := u.sorted.1.2
theorem ctx (u : Sequent n Γ a b) : Scoped n Γ := u.sorted.2

theorem continueWith (u : Sequent n Γ a b) (tail : List Rule) (gs : List Omega.Check.Goal) :
    replay (u.code ++ tail) (⟨n,Γ,a,b⟩::gs) = replay tail gs :=
  replay_prefix u.checked tail gs

def close (r : Rule) (s : Omega.Check.Goal.valid ⟨n,Γ,a,b⟩)
    (e : r.step ⟨n,Γ,a,b⟩ = some []) : Sequent n Γ a b :=
  ⟨[r],by simp [replay,s,e]⟩

def one (r : Rule) (u : Sequent m Δ c d) (s : Omega.Check.Goal.valid ⟨n,Γ,a,b⟩)
    (e : r.step ⟨n,Γ,a,b⟩ = some [⟨m,Δ,c,d⟩]) : Sequent n Γ a b :=
  ⟨r::u.code,by simp [replay,s,e,u.checked]⟩

def two (r : Rule) (u : Sequent m Δ c d) (v : Sequent k Θ x y)
    (s : Omega.Check.Goal.valid ⟨n,Γ,a,b⟩)
    (e : r.step ⟨n,Γ,a,b⟩ = some [⟨m,Δ,c,d⟩,⟨k,Θ,x,y⟩]) : Sequent n Γ a b :=
  ⟨r::(u.code ++ v.code),by
    simp only [replay,s,e,Bool.true_and,List.append_nil]; rw [u.continueWith]; exact v.checked⟩

def three (r : Rule) (u : Sequent m Δ c d) (v : Sequent k Θ x y)
    (w : Sequent i Λ p q) (s : Omega.Check.Goal.valid ⟨n,Γ,a,b⟩)
    (e : r.step ⟨n,Γ,a,b⟩ = some [⟨m,Δ,c,d⟩,⟨k,Θ,x,y⟩,⟨i,Λ,p,q⟩]) : Sequent n Γ a b :=
  ⟨r::(u.code ++ v.code ++ w.code),by
    simp only [replay,s,e,Bool.true_and,List.append_nil,List.append_assoc]
    rw [u.continueWith,v.continueWith]; exact w.checked⟩

end Sequent
end ProofSTT.Foundation.Universe
