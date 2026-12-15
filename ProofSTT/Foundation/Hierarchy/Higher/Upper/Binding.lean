import ProofSTT.Foundation.Hierarchy.Higher.Language

/-!
Infrastructure for the reverse translation. Index renaming is typed
in the source of the lower bound. All combinators here expand to Form.
-/
namespace ProofSTT.Foundation.Hierarchy.Higher
open Ty

abbrev Ren (Γ Δ : List Kind) := ∀ {s}, Index Γ s → Index Δ s

def Ren.lift {Γ Δ} (r : Ren Γ Δ) (s : Kind) : Ren (s::Γ) (s::Δ)
  | _, .here => .here
  | _, .next i => .next (r i)

namespace Form
def rename {Γ Δ a} (r : Ren Γ Δ) : Form Γ a → Form Δ a
  | .var i => .var (r i)
  | .num n => .num n
  | .succ x => .succ (rename r x)
  | .plus x y => .plus (rename r x) (rename r y)
  | .times x y => .times (rename r x) (rename r y)
  | .absurd => .absurd
  | .implies p q => .implies (rename r p) (rename r q)
  | .equal x y => .equal (rename r x) (rename r y)
  | .every b p => .every b (rename (r.lift b) p)
  | .lam b p => .lam b (rename (r.lift b) p)
  | .app f x => .app (rename r f) (rename r x)

variable {Γ Δ : List Kind} {a b : Kind} (ν : Values Γ)
def up (t : Form Γ a) : Form (b::Γ) a := t.rename (fun i => .next i)

theorem value_rename (t : Form Γ a) (σ : Values Δ) (r : Ren Γ Δ)
    (h : ∀ {s} (i : Index Γ s), σ (r i) = ν i) :
    (t.rename r).value σ = t.value ν := by
  have ext {Γ Δ} {ν : Values Γ} {σ : Values Δ} {r : Ren Γ Δ}
      (h : ∀ {s} (i : Index Γ s), σ (r i) = ν i) {b} (x : Kind.meaning b) :
      ∀ {s} (i : Index (b::Γ) s), extendEnv σ x (r.lift b i) = extendEnv ν x i := by
    intro _ i; cases i with
    | here => rfl
    | next i => exact h i
  induction t generalizing Δ with
  | var i => exact h i
  | absurd | num => rfl
  | succ x k => rw [rename,value,value,k _ _ _ h]
  | plus _ _ l u | times _ _ l u | implies _ _ l u | equal _ _ l u | app _ _ l u =>
    rw [rename,value,value,l _ _ _ h,u _ _ _ h]
  | every _ _ ih =>
    rw [rename,value,value]
    exact propext (forall_congr' fun x => iff_of_eq (ih _ _ _ (ext h x)))
  | lam _ _ ih =>
    rw [rename,value,value]
    exact funext fun x => ih _ _ _ (ext h x)

@[simp] theorem value_up (x : b.meaning) (t : Form Γ a) :
    t.up.value (extendEnv ν x) = t.value ν :=
  value_rename ν t _ _ (fun _ => rfl)

def neg (p : Form Γ .prop) := p.implies .absurd
def disj (p q : Form Γ .prop) := p.neg.implies q
def conj (p q : Form Γ .prop) := (p.implies q.neg).neg
def existsAt (a : Kind) (p : Form (a::Γ) .prop) := (every a p.neg).neg

variable (p q : Form Γ .prop)

@[simp] theorem neg_iff : p.neg.value ν ↔ ¬p.value ν := Iff.rfl
@[simp] theorem disj_iff : (p.disj q).value ν ↔ p.value ν ∨ q.value ν := by
  change (¬p.value ν → q.value ν) ↔ _
  exact Classical.or_iff_not_imp_left.symm
@[simp] theorem conj_iff : (p.conj q).value ν ↔ p.value ν ∧ q.value ν := by
  change ¬(p.value ν → ¬q.value ν) ↔ _
  simp
@[simp] theorem exists_iff (p : Form (a::Γ) .prop) :
    (existsAt a p).value ν ↔ ∃ x : a.meaning, p.value (extendEnv ν x) := by
  change ¬(∀ x : a.meaning, ¬p.value (extendEnv ν x)) ↔ _
  simp

end Form
end ProofSTT.Foundation.Hierarchy.Higher
