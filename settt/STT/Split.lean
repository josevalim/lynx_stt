import STT.Rules

/-!
# Function types are sets

Closures capture program values only, so they have rank 0, like data. Every function type is
then a set: comprehension applies to it. This is what lets set quantification (`⋂ a : sets`)
range over function types, for example to state the polymorphic type of `map`.
-/

namespace STT

/-- Function types contain only rank-0 values. -/
theorem Sub.arr_rank {Γ : Ctx} (A B : Ty) : Sub Γ (.arr A B) (Ty.rank 0) :=
  fun ρ _ v ⟨⟨σ, b, e⟩, _⟩ => by rw [den_rank, e]; trivial

/-- **Every function type is a set.** -/
theorem arr_set (A B : Ty) (ρ : Env) :
    ∃ s, IsSet s ∧ Rk s 1 ∧ ∀ v, Mem v s ↔ den (.arr A B) ρ η₀ v :=
  comprehension (den_closed _ ρ η₀ η₀_closed) 0 fun v ⟨⟨σ, b, e⟩, _⟩ => by rw [e]; trivial

end STT
