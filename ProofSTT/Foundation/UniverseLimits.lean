import ProofSTT.Foundation.Hierarchy.FunctionRanks.Exact
import ProofSTT.Foundation.Omega.Size
import ProofSTT.Algebra.Upper.Coding

/-!
A bound on *any* candidate inner universe. Types may have unrelated
codes and representations. Only injection of the indicated maps
is required, with no syntactic or effectiveness restriction.
-/
namespace ProofSTT.Foundation.UniverseLimits
open Hierarchy FunctionRanks

universe u

variable {I : Type u} (El : I → Type)

def HasNumbers := ∃ a, Injects Nat (El a)
def Binary := ∀ a, ∃ b, Injects (El a → Bool) (El b)
def Sequences := ∀ a : Nat → I, ∃ b, Injects ((n : Nat) → El (a n)) (El b)
def FullPi := ∀ a (b : El a → I), ∃ c, Injects ((x : El a) → El (b x)) (El c)
def Fits (D : Type) := ∀ a, Injects (El a) D

private theorem comp {α β γ : Type} (h : Injects α β) (k : Injects β γ) : Injects α γ := by
  obtain ⟨f,u⟩ := h
  obtain ⟨g,v⟩ := k
  exact ⟨g ∘ f,fun p => u (v p)⟩

private theorem extend {α β : Type} (h : Injects α β) : Injects (Ty α) (β → Bool) := by
  classical
  obtain ⟨f,u⟩ := h
  let code := fun A : Ty α => fun b => decide (∃ x, f x = b ∧ A x)
  have e (A : Ty α) (x : α) : code A (f x) ↔ A x := by
    simp only [code,decide_eq_true_eq]
    exact ⟨by rintro ⟨y,k,t⟩; exact u k ▸ t,fun p => ⟨x,rfl,p⟩⟩
  refine ⟨code,?_⟩
  intro A B p
  funext x
  apply propext
  rw [← e A x,p,e]

theorem arbitrarily_large (n : HasNumbers El) (p : Binary El) (k : Nat) :
    ∃ a, Injects (Domain k) (El a) := by
  induction k with
  | zero =>
    obtain ⟨a,h⟩ := n
    exact ⟨a,comp ⟨Algebra.Upper.value,fun e => (Algebra.Upper.value_eq ..).mp e⟩ h⟩
  | succ k ih =>
    obtain ⟨a,h⟩ := ih
    obtain ⟨b,v⟩ := p a
    exact ⟨b,comp ⟨tree k,fun e => tree_inj k e⟩ (comp (extend h) v)⟩

/-- A fixed finite rank does not even suffice for a *sub*universe
containing naturals and closed under full two-valued functions. -/
theorem finite (k : Nat) (n : HasNumbers El) (p : Binary El) : ¬Fits El (Domain k) := by
  intro h
  obtain ⟨a,j⟩ := arbitrarily_large El n p (k+1)
  have := (injection_order ..).mp (comp j (h a))
  omega

/-- Countably indexed products already exceed the first limit. -/
theorem limit (n : HasNumbers El) (p : Binary El) (q : Sequences El) : ¬ Fits El Omega.Obj := by
  intro h
  have large (k) : ∃ a, Injects (SetAt k) (El a) := by
    obtain ⟨a,j⟩ := arbitrarily_large El n p k
    obtain ⟨b,v⟩ := p a
    exact ⟨b,comp (extend j) v⟩
  let names := fun k => Classical.choose (large k)
  have v (k) : Injects (SetAt k) (El (names k)) := Classical.choose_spec (large k)
  let code : Slot → ((n : Nat) → El (names n)) := fun f k => Classical.choose (v k) (f k)
  have iv : Injects Slot ((n : Nat) → El (names n)) := by
    refine ⟨code,?_⟩
    intro f g e; funext k
    exact Classical.choose_spec (v k) (congrFun e k)
  obtain ⟨a,t⟩ := q names
  obtain ⟨f,u⟩ := comp iv (comp t (h a))
  exact Omega.Size.no_injection f (fun _ _ p => u p)

theorem binary_of_pi (n : HasNumbers El) (q : FullPi El) : Binary El := by
  obtain ⟨m,f,h⟩ := n
  intro a
  obtain ⟨b,k⟩ := q a (fun _ => m)
  refine ⟨b,comp ?_ k⟩
  refine ⟨fun g x => f (g x).toNat,?_⟩
  intro g j e; funext x
  have p := h (congrFun e x)
  cases v : g x <;> cases u : j x <;> simp [v,u] at p ⊢

theorem sequences_of_pi (n : HasNumbers El) (q : FullPi El) : Sequences El := by
  obtain ⟨m,f,h⟩ := n
  classical
  let g := fun x => if t : ∃ i, f i = x then Classical.choose t else 0
  have left (i) : g (f i) = i := by
    have e : ∃ j, f j = f i := ⟨i,rfl⟩
    rw [show g (f i) = Classical.choose e by exact dite_eq_left e]
    exact h (Classical.choose_spec e)
  intro a
  obtain ⟨b,k⟩ := q m (fun x => a (g x))
  refine ⟨b,comp ?_ k⟩
  refine ⟨fun u x => u (g x),?_⟩
  intro u v e; funext i
  have d : u (g (f i)) = v (g (f i)) := congrFun e (f i)
  rwa [left] at d

theorem no_finite_pi (k : Nat) (n : HasNumbers El) (p : FullPi El) : ¬Fits El (Domain k) :=
  finite El k n (binary_of_pi El n p)

theorem no_limit_pi (n : HasNumbers El) (p : FullPi El) : ¬Fits El Omega.Obj :=
  limit El n (binary_of_pi El n p) (sequences_of_pi El n p)

end ProofSTT.Foundation.UniverseLimits
