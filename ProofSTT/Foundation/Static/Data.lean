import ProofSTT.Foundation.Static.Preserve
import ProofSTT.Algebra.Static.Carrier

/-!
For arrow-free data we can even transfer full type quantification,
with equality of the interpretations up to a change of carrier.
Match the opaque leaves by a bijection. Fix *every* atom and nil,
and extend the bijection recursively through ordered pairs.
-/
namespace ProofSTT.Foundation.Static
open Ty Algebra.Static

namespace Data
private def calls (x : Callable) : Carrier.LeafV := ⟨x.val,by
  obtain ⟨v,h⟩ := x
  cases v <;> first | contradiction | trivial⟩
private def leaf (x : Leaf) : Carrier.LeafD := ⟨x.val,by
  obtain ⟨v,h⟩ := x
  cases v <;> first | contradiction | trivial⟩

private def send (x : Callable) : Leaf := ⟨(Carrier.toGraph (calls x)).val,trivial⟩
private def codeClosure (x : Leaf) : Callable := ⟨(Carrier.toClosure (leaf x)).val,trivial⟩

private theorem send_inj : Function.Injective send := by
  intro x y h
  have e : Carrier.toGraph (calls x) = Carrier.toGraph (calls y) :=
    Subtype.ext (congrArg (fun z : Leaf => z.val) h)
  exact Subtype.ext (congrArg (fun z : Carrier.LeafV => z.val) (Carrier.graph_inj e))

private theorem codeClosure_inj : Function.Injective codeClosure := by
  intro x y h
  have e : Carrier.toClosure (leaf x) = Carrier.toClosure (leaf y) :=
    Subtype.ext (congrArg (fun z : Callable => z.val) h)
  exact Subtype.ext (congrArg (fun z : Carrier.LeafD => z.val) (Carrier.closure_inj e))

noncomputable def leaves := Carrier.bijection send codeClosure send_inj codeClosure_inj

noncomputable def back : Value → Val
  | .nil => .nil
  | .atom a => .atom a
  | .pair a b => .cons (back a) (back b)
  | .observer => (leaves.back ⟨.observer,trivial⟩).val
  | .graph g => (leaves.back ⟨.graph g,trivial⟩).val

theorem leaf_back (x : Leaf) : back x.val = (leaves.back x).val := by
  obtain ⟨v,h⟩ := x
  cases v <;> first | contradiction | rfl

theorem callable_embed (x : Callable) : embed leaves.to x.val = (leaves.to x).val := by
  obtain ⟨v,h⟩ := x
  cases v <;> first | contradiction | rfl

theorem back_embed (v : Val) : back (embed leaves.to v) = v := by
  cases v with
  | nil | atom => rfl
  | cons a b => rw [embed,back,back_embed a,back_embed b]
  | _ => rw [embed,leaf_back,leaves.left]

theorem embed_back (v : Value) : embed leaves.to (back v) = v := by
  cases v with
  | nil | atom => rfl
  | pair a b => rw [back,embed,embed_back a,embed_back b]
  | _ => rw [back,callable_embed,leaves.right]

theorem injective : Function.Injective (embed leaves.to) := by
  intro x y h
  rw [← back_embed x, h, back_embed]

theorem agreement {t n} (h : pureData n t) {ρ σ}
    (m : Linked (embed leaves.to) n ρ σ) (x : Val) :
    (convert t).den ρ x ↔ t.den σ (embed leaves.to x) :=
  preserves (Bool.and_eq_true_iff.mp h).1 m (fun _ => injective) (by
    intro a b k
    have e : observations t = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp h).2
    rw [e] at k
    contradiction) x

theorem inclusion {a b n} (ha : pureData n a) (hb : pureData n b) {ρ σ}
    (m : Linked (embed leaves.to) n ρ σ) :
    ((convert a).den ρ ⊑ (convert b).den ρ) ↔ (a.den σ ⊑ b.den σ) := by
  constructor
  · intro h y
    rw [← embed_back y,← agreement ha m,← agreement hb m]
    exact h _
  · exact fun h x p => (agreement hb m x).mpr (h _ ((agreement ha m x).mp p))

end Data

theorem data_iff (ρ : Model) (σ : Assignment) {a b} (ha : data a) (hb : data b) :
    ((convert a).den ρ ⊑ (convert b).den ρ) ↔ (a.den σ ⊑ b.den σ) :=
  Data.inclusion ha hb (by intro i h; omega)

end ProofSTT.Foundation.Static
