import ProofSTT.Foundation.Hierarchy.Kernel

/-!
Verified construction of ranked proof streams. A derivation carries
only ordinary checker instructions and a proof that they replay on
its exact goal. Its scoping facts are consequences of replay.
-/
namespace ProofSTT.Foundation.Hierarchy
open Term

def Scoped (Γ : Scope) (Δ : Context) := Δ.all (Claim.sorted Γ) = true

namespace Scoped
variable {Γ : Scope} {Δ : Context} {i j : Nat} {a b : Term} {c : Claim}

theorem nil (Γ : Scope) : Scoped Γ [] := rfl
theorem cons (s : Scoped Γ Δ) (l : a.valid Γ i) (r : b.valid Γ i) :
    Scoped Γ (⟨i,a,b⟩ :: Δ) :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨l,r⟩,s⟩
theorem tail (s : Scoped Γ (c::Δ)) : Scoped Γ Δ := (Bool.and_eq_true_iff.mp s).2
theorem head (s : Scoped Γ (c::Δ)) : c.lhs.valid Γ c.level ∧ c.rhs.valid Γ c.level :=
  Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp s).1

theorem lift (s : Scoped Γ Δ) (i : Nat) : Scoped (i::Γ) (liftCtx Δ) := by
  induction Δ with
  | nil => rfl
  | cons c _ h => exact (h s.tail).cons (valid_up s.head.1 _) (valid_up s.head.2 _)

theorem _root_.ProofSTT.Foundation.Hierarchy.Term.of_valid_rename {Γ Γ' : Scope} {j} {r : Nat → Nat} {t : Term}
    (q : ∀ l k, Γ'[r l]? = some k → Γ[l]? = some k)
    (v : (t.rename r).valid Γ' j) : t.valid Γ j := by
  have ext {Γ Γ' : Scope} {r : Nat → Nat}
      (m : ∀ l k, Γ'[r l]? = some k → Γ[l]? = some k) (p : Nat) :
      ∀ l k, (p::Γ')[T.liftRen r l]? = some k → (p::Γ)[l]? = some k := by
    rintro (_|l) _ e
    · exact e
    · exact m l _ e
  induction t generalizing Γ Γ' r j <;> simp only [Term.rename,valid,Bool.and_eq_true] at v ⊢
  case var l => exact beq_iff_eq.mpr (q _ _ (beq_iff_eq.mp v))
  case iUnion _ _ _ l h => exact ⟨l q v.1,h (ext q _) v.2⟩
  case all _ _ h => exact h (ext q _) v
  case box _ h => cases j <;> first | contradiction | exact h q v
  case arr _ _ l h => exact ⟨⟨v.1.1,l q v.1.2⟩,h q v.2⟩
  all_goals first | assumption | (rename_i l h; exact ⟨l q v.1,h q v.2⟩) |
    (rename_i h; exact h q v)

theorem _root_.ProofSTT.Foundation.Hierarchy.Term.of_valid_up
    (h : a.up.valid (i::Γ) j) : a.valid Γ j :=
  of_valid_rename (r := Nat.succ) (Γ' := i::Γ) (fun _ _ => id) h

theorem drop (s : Scoped (i::Γ) (liftCtx Δ)) : Scoped Γ Δ := by
  induction Δ with
  | nil => rfl
  | cons c _ h =>
    change Scoped _ (c.up :: _) at s
    exact (h s.tail).cons (of_valid_up s.head.1) (of_valid_up s.head.2)

theorem extend (s : Scoped Γ Δ) (p : a.valid Γ i) :
    Scoped (i::Γ) (Hierarchy.extend Δ i a) :=
  ((s.lift i).cons (valid_here ..) (valid_up p _)).cons rfl (valid_single (valid_here ..))

theorem goal (s : Scoped Γ Δ) (l : a.valid Γ i) (r : b.valid Γ i) :
    Goal.sorted ⟨Γ,Δ,i,a,b⟩ := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨l,r⟩,s⟩

end Scoped

theorem replay_prefix {rs : List Rule} {gs : List Goal} (h : replay rs gs)
    (tail : List Rule) (rest : List Goal) :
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

structure Derivation (Γ : Scope) (Δ : Context) (i : Nat) (a b : Term) where
  code : List Rule
  checked : replay code [⟨Γ,Δ,i,a,b⟩]

abbrev Proof (Γ : Scope) (Δ : Context) (p : Term) := Derivation Γ Δ 0 truth p

namespace Derivation

variable {Γ Γ₁ Ω Λ : Scope} {Δ Ξ Θ Ψ : Context} {i j k l : Nat} {a b c d x y t u : Term}

def certificate (p : Derivation [] [] i a b) : Certificate := ⟨i,a,b,p.code⟩
theorem accepted (p : Derivation [] [] i a b) : p.certificate.check := p.checked
theorem sound (p : Derivation Γ Δ i a b) : Goal.Valid ⟨Γ,Δ,i,a,b⟩ :=
  (replay_sound p.checked _ (List.mem_singleton_self _)).2

theorem sorted (p : Derivation Γ Δ i a b) : (a.valid Γ i ∧ b.valid Γ i) ∧ Scoped Γ Δ := by
  have h := (replay_sound p.checked _ (List.mem_singleton_self _)).1
  simpa only [Goal.sorted,Scoped,Bool.and_eq_true] using h

theorem src (p : Derivation Γ Δ i a b) : a.valid Γ i := p.sorted.1.1
theorem dst (p : Derivation Γ Δ i a b) : b.valid Γ i := p.sorted.1.2
theorem ctx (p : Derivation Γ Δ i a b) : Scoped Γ Δ := p.sorted.2

theorem continueWith (p : Derivation Γ Δ i a b) (tail : List Rule) (gs : List Goal) :
    replay (p.code ++ tail) (⟨Γ,Δ,i,a,b⟩::gs) = replay tail gs :=
  replay_prefix p.checked tail gs

def close (r : Rule) (s : Goal.sorted ⟨Γ,Δ,i,a,b⟩)
    (e : r.step ⟨Γ,Δ,i,a,b⟩ = some []) : Derivation Γ Δ i a b :=
  ⟨[r],by simp [replay,s,e]⟩

def one (r : Rule) (p : Derivation Γ₁ Ξ j c d) (s : Goal.sorted ⟨Γ,Δ,i,a,b⟩)
    (e : r.step ⟨Γ,Δ,i,a,b⟩ = some [⟨Γ₁,Ξ,j,c,d⟩]) : Derivation Γ Δ i a b :=
  ⟨r::p.code,by simp [replay,s,e,p.checked]⟩

def two (r : Rule) (p : Derivation Γ₁ Ξ j c d) (q : Derivation Ω Θ k x y)
    (s : Goal.sorted ⟨Γ,Δ,i,a,b⟩)
    (e : r.step ⟨Γ,Δ,i,a,b⟩ = some [⟨Γ₁,Ξ,j,c,d⟩,⟨Ω,Θ,k,x,y⟩]) :
    Derivation Γ Δ i a b :=
  ⟨r::(p.code ++ q.code),by
    simp only [replay,s,e,Bool.true_and,List.append_nil]; rw [p.continueWith]; exact q.checked⟩

def three (r : Rule) (p : Derivation Γ₁ Ξ j c d) (q : Derivation Ω Θ k x y)
    (w : Derivation Λ Ψ l t u) (s : Goal.sorted ⟨Γ,Δ,i,a,b⟩)
    (e : r.step ⟨Γ,Δ,i,a,b⟩ = some [⟨Γ₁,Ξ,j,c,d⟩,⟨Ω,Θ,k,x,y⟩,⟨Λ,Ψ,l,t,u⟩]) :
    Derivation Γ Δ i a b :=
  ⟨r::(p.code ++ q.code ++ w.code),by
    simp only [replay,s,e,Bool.true_and,List.append_nil,List.append_assoc]
    rw [p.continueWith,q.continueWith]; exact w.checked⟩

end Derivation
end ProofSTT.Foundation.Hierarchy
