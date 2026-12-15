import ProofSTT.Foundation.Static.Fragment

/-!
Preserve all data connectives, least fixed points and guarded data
recursion between the two carriers. If type quantification is used we
additionally require the map on values to be injective.
-/
namespace ProofSTT.Foundation.Static
open Ty Algebra.Static

def opaqueLeaf : Value → Prop
  | .graph _ | .observer => True
  | _ => False

abbrev Callable := {v : Val // callable v}
abbrev Leaf := {v : Value // opaqueLeaf v}

def embed (g : Callable → Leaf) : Val → Value
  | .nil => .nil
  | .atom a => .atom a
  | .cons x y => .pair (embed g x) (embed g y)
  | .closure a σ => (g ⟨.closure a σ,trivial⟩).val
  | .recList x a σ => (g ⟨.recList x a σ,trivial⟩).val

theorem leaf_not_nil (x : Leaf) : x.val ≠ .nil := by
  obtain ⟨v,h⟩ := x
  cases v <;> first | contradiction | exact fun k => nomatch k

theorem leaf_not_atom (x : Leaf) (a : String) : x.val ≠ .atom a := by
  obtain ⟨v,h⟩ := x
  cases v <;> first | contradiction | exact fun k => nomatch k

theorem leaf_not_pair (x : Leaf) (A B : SetD) : ¬product A B x.val := by
  obtain ⟨v,h⟩ := x
  cases v <;> first | contradiction | exact fun k => k

variable {g : Callable → Leaf} {n : Nat} {ρ : Model} {σ : Assignment} {q : Bool}

def Linked (f : Val → Value) (n : Nat) (ρ : Model) (σ : Assignment) :=
  ∀ i, i < n → ∀ x, ρ i x ↔ σ i (f x)

theorem Linked.extend {f : Val → Value} {A : VTy} {B : SetD} (e : Linked f n ρ σ)
    (k : ∀ x, A x ↔ B (f x)) :
    Linked f (n+1) (Foundation.push A ρ) (Algebra.push B σ) := by
  rintro (_|i) l x
  · exact k x
  · exact e i (Nat.lt_of_succ_lt_succ l) x

def AgreesAt (f : Val → Value) (t : Form) :=
  ∀ (ρ : Model) (σ : Assignment) x, (convert t).den ρ x ↔ t.den σ (f x)

def Tested (f : Val → Value) (t : Form) :=
  ∀ a b, Form.arr a b ∈ observations t → AgreesAt f (.arr a b)

theorem preserves {t : Form} (h : allowed q n t) (e : Linked (embed g) n ρ σ)
    (inj : q = true → Function.Injective (embed g)) (s : Tested (embed g) t) (x : Val) :
    (convert t).den ρ x ↔ t.den σ (embed g x) := by
  induction t generalizing n ρ σ x with
  | bot => rfl
  | observer => contradiction
  | atom a | nil =>
    cases x <;>
      simp [convert,T.nil,T.atom,T.den,Form.den,Form.eval,embed,one,leaf_not_nil,leaf_not_atom]
  | var i => exact e i (of_decide_eq_true h) x
  | neg a ih => exact not_congr (ih h e s x)
  | arr a b _ _ => exact s a b (.head _) ρ σ x
  | join a b l r | meet a b l r | prod a b l r =>
    simp only [allowed,Bool.and_eq_true] at h
    have i := l h.1 e (fun u v k => s u v (List.mem_append.mpr (.inl k)))
    have j := r h.2 e (fun u v k => s u v (List.mem_append.mpr (.inr k)))
    first
    | exact or_congr (i x) (j x)
    | exact and_congr (i x) (j x)
    | cases x with
      | cons a b => exact and_congr (i a) (j b)
      | closure | recList => exact ⟨fun z => z.elim,fun z => leaf_not_pair _ _ _ z⟩
      | _ => rfl
  | all b ih =>
    simp only [allowed,Bool.and_eq_true] at h
    constructor
    · intro u B
      exact (ih h.2 (e.extend (A := pull _ B) (B := B) (fun _ => Iff.rfl)) s x).mp
        (u _)
    · intro u A
      let B : SetD := fun y => ∃ z, embed g z = y ∧ A z
      have k (z : Val) : A z ↔ B (embed g z) := by
        refine ⟨fun v => ⟨z,rfl,v⟩,?_⟩
        rintro ⟨w,m,v⟩
        exact (inj h.1 m) ▸ v
      exact (ih h.2 (e.extend k) s x).mpr (u B)
  | least b ih =>
    simp only [allowed,Bool.and_eq_true] at h
    have k : MatchesLayer (embed g) ρ σ b := fun X =>
      ih h.1 (e.extend (A := pull _ X) (B := X) (fun _ => Iff.rfl)) s
    exact k.least h.2 x
  | guarded b ih =>
    simp only [allowed,Bool.and_eq_true] at h
    have k : MatchesLayer (embed g) ρ σ b := fun X =>
      ih h.1.1 (e.extend (A := pull _ X) (B := X) (fun _ => Iff.rfl)) s
    exact k.guarded h.1.2 h.2 x

end ProofSTT.Foundation.Static
