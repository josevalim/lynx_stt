module

public import Erlang.program
public import RecOptLits

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Optimized operations of fields whose literals hold elements of a class, with map fields of boundedly many
literals: their results' tuple and list literals hold elements of a second class `R` (where the element operations
land), their map literals hold elements of a class of results, and their map fields have boundedly many literals. The
values come from the operations over the semantic class `Ty`, the classes from the same operations run over `R` (the
results are the same terms). -/

/-- A field of a basic kind is a field over any classes. -/
theorem fieldC_basic {Fn TF LF MF TF' LF' MF' : Term → Prop} {name : String} {x : Term} (h : FieldC Fn TF LF MF name x)
    (nl : name ≠ "list") (nt : name ≠ "tuple") (nm : name ≠ "map") : FieldC Fn TF' LF' MF' name x := by
  rcases h with h | h | h | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact absurd rfl nl
  · exact absurd rfl nt
  · exact absurd rfl nm

theorem fieldC_mfl {Fn TF LF MF : Term → Prop} {n : Nat} {name : String} {x : Term} (h : FieldC Fn TF LF MF name x)
    (lits : name = "map" → LitsLe n x) : FieldC Fn TF LF (fun z => MF z ∧ LitsLe n z) name x := by
  rcases h with h | h | h | h | h | ⟨rfl, m⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, m, lits rfl⟩))))


end Elixir.STTDescrProofsTest.Nest
