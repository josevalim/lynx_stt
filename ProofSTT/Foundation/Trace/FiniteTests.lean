import ProofSTT.Foundation.Trace.Expressions

/-! The tests needed to expose failure of routing have very small
output types. They use just finite unions of numeral singletons and
the complement of one numeral. -/
namespace ProofSTT.Foundation.Trace.Canonical
open Ty Algebra.Static
open ProofSTT.Foundation.Static (data convert embed preserves embed_injective matching_edges canonical_embed)
open ProofSTT.Foundation.Static.Relation (Canonical covers send send_inj bijection canonical_graph)

variable {ds : List Form} {ρ : Model} {σ : Assignment} {x : Val} {v : Value}
open Static (pureData observations)
open T (encode)

def number : Nat → Form
  | 0 => .nil
  | n+1 => .prod .nil (number n)

theorem number_data (n) : data (number n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa [data,pureData,number,Static.allowed,observations] using ih

theorem number_val (ρ : Model) (n) : (convert (number n)).den ρ = one (encode n) := by
  have eq : convert (number n) = T.numeral n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [number,convert,ih]; rfl
  rw [eq,T.numeral_den]

open Classical in
noncomputable def subset (A : VTy) : List (Option Val × Nat) → Form
  | [] => .bot
  | (i,n)::l => if Graph.accepts A i then .join (number n) (subset A l) else subset A l

theorem subset_data (A l) : data (subset A l) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨i,n⟩ := p
    rw [subset]
    split
    · have h := number_data n
      simp only [data,pureData,Static.allowed,observations,List.isEmpty_iff,List.append_eq_nil_iff,
        Bool.and_eq_true] at *
      exact ⟨⟨h.1,ih.1⟩,h.2,ih.2⟩
    exact ih

theorem subset_val (ρ : Model) (A : VTy) (l : List (Option Val × Nat)) (x : Val) :
    (convert (subset A l)).den ρ x ↔ ∃ n i, (i,n) ∈ l ∧ Graph.accepts A i ∧ x = encode n := by
  induction l with
  | nil => simp [subset,convert,T.den,Ty.empty]
  | cons p l ih =>
    obtain ⟨i,n⟩ := p
    rw [subset]
    split
    · change (convert (number n)).den ρ x ∨ (convert (subset A l)).den ρ x ↔ _
      rw [ih,number_val]
      simp only [List.mem_cons,Prod.mk.injEq,Ty.one]
      grind
    rw [ih]
    simp only [List.mem_cons,Prod.mk.injEq]
    grind

theorem labels_typed (ρ : Model) (A : VTy) (xs : Inputs) :
    (convert (subset A xs.zipIdx)).den ρ = allowed xs A := by
  funext x; apply propext
  simp only [subset_val,List.mem_zipIdx_iff_getElem?,allowed]

theorem nameable (ρ : Model) (ds : List Form) (xs : Inputs) (t : VTy × VTy)
    (k : t ∈ checks (domains ds ρ) xs) : ∃ q : Test ds, key ρ q = t := by
  obtain ⟨A,a,m⟩ := List.mem_flatMap.mp k
  obtain ⟨u,i,rfl⟩ := List.mem_map.mp a
  rcases List.mem_cons.mp m with rfl | m
  · exact ⟨⟨u,_,i,subset_data _ _⟩,Prod.ext rfl (labels_typed ..)⟩
  obtain ⟨⟨_,n⟩,_,rfl⟩ := List.mem_map.mp m
  refine ⟨⟨u,.neg (number n),i,number_data n⟩,Prod.ext rfl ?_⟩
  exact congrArg Ty.neg (number_val ρ n)

theorem lift_keys {ts : Tests} (h : ∀ t ∈ ts, ∃ q : Test ds, key ρ q = t) :
    ∃ qs : List (Test ds), qs.map (key ρ) = ts := by
  induction ts with
  | nil => exact ⟨[],rfl⟩
  | cons t ts ih =>
    obtain ⟨q,rfl⟩ := h t (.head _)
    obtain ⟨qs,rfl⟩ := ih (fun _ m => h _ (.tail _ m))
    exact ⟨q::qs,rfl⟩

end ProofSTT.Foundation.Trace.Canonical
