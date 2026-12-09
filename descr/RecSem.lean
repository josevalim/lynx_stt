module

public import Erlang.program
public import RecValue

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The semantics of the element types of a recursive group: values are the well-formed values `GW`, and types hold
them by `gdw`, with nodes holding what their expansions hold. -/

/-- Basic types: maps of bitmap and atom fields, over any fields. -/
theorem valid_descrC {Fn TF LF MF : Term → Prop} {X : List (Term × Term)} (v : Valid X) : DescrC Fn TF LF MF X := by
  have b := (Valid.basic v).1
  refine ⟨fun q hq => ?_, fun name w hw => ?_⟩
  · rcases v.keys q hq with rfl | rfl <;> exact ⟨_, by simp [names], rfl⟩
  · rcases v.keys _ (by rw [hw]; rfl) with e | e <;> simp only [Term.atom.injEq] at e <;> subst e
    · exact Or.inl ⟨rfl, v.bitmap w hw⟩
    · obtain ⟨fa, q, hq⟩ := b.atom w hw
      exact Or.inr (Or.inl ⟨rfl, fa, q, by simpa [amem, hw] using hq⟩)

/-- Semantic element types of a group: the top type, its nodes, and maps over the fields of the semantic layer whose
literals hold basic types and nodes, under the deep invariant. -/
def ELd (Nd L : List Term) (N : Nat) (x : Term) : Prop :=
  HashD N (· ∈ L) x ∧ (x = .atom "term" ∨ x ∈ Nd ∨
    ∃ M, x = .map M ∧ DescrC (FunA (E0 Nd L N)) (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) M)

section
variable {Nd L : List Term} {N : Nat}

theorem e0_eld {e : Term} (h : E0 Nd L N e) : ELd Nd L N e := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with (rfl | ⟨X, rfl, v⟩) | mn
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨X, rfl, valid_descrC v⟩)
  · exact Or.inr (Or.inl mn)

/-- Semantic element types are element types of the termination layer. -/
theorem eld_el {x : Term} (h : ELd Nd L N x) : EL Nd L N x := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with rfl | mn | ⟨M, rfl, sM⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl mn)
  · exact Or.inr (Or.inr ⟨M, rfl, descr_nestFields sM⟩)

end

/-- What the semantics of a group needs of its nodes: they have the shape of nodes, nodes equal by comparison are
equal, and nodes expand to semantic types that are not nodes. -/
structure NodesOk (Nd L : List Term) (N : Nat) (exp : Term → Term) : Prop where
  shape : ∀ n ∈ Nd, IsNode n
  distinct : ∀ n ∈ Nd, ∀ n' ∈ Nd, Term.compare (Term.fuel n n') n n' = .eq → n = n'
  exp : ∀ n ∈ Nd, ELd Nd L N (exp n) ∧ exp n ∉ Nd

section
variable {Nd L : List Term} {N : Nat} {exp : Term → Term} (no : NodesOk Nd L N exp)
include no

theorem term_notin : Term.atom "term" ∉ Nd := fun m => by
  obtain ⟨k, x, S, e⟩ := no.shape _ m; cases e

theorem map_notin (X : List (Term × Term)) : Term.map X ∉ Nd := fun m => by
  obtain ⟨k, x, S, e⟩ := no.shape _ m; cases e

/-- Types equal by comparison hold the same well-formed values. -/
theorem gdw_resp {e e' : Term} (he : ELd Nd L N e) (he' : ELd Nd L N e')
    (c : Term.compare (Term.fuel e e') e e' = .eq) (w : GW) (d : gdw (E0 Nd L N) Nd exp e' w) :
    gdw (E0 Nd L N) Nd exp e w := by
  rcases he.2 with rfl | mn | ⟨A, rfl, sA⟩
  · exact gden_term (term_notin no) w.1
  · obtain ⟨k, x, S, rfl⟩ := no.shape e mn
    obtain ⟨b₀, b₁, b₂, rfl, -, -, -⟩ := tuple3_cmp c
    have mn' : Term.tuple #[b₀, b₁, b₂] ∈ Nd := by
      rcases he'.2 with h | h | ⟨B, h, -⟩
      · cases h
      · exact h
      · cases h
    rw [no.distinct _ mn _ mn' c]; exact d
  · rcases he'.2 with rfl | mn' | ⟨B, rfl, sB⟩
    · rw [Term.compare_step] at c; simp [Compare.compareStep] at c
    · obtain ⟨k, x, S, rfl⟩ := no.shape _ mn'
      rw [Term.compare_step] at c; simp [Compare.compareStep] at c
    · rw [gdw_denD _ _ _ (map_notin no A), denD_map]
      rw [gdw_denD _ _ _ (map_notin no B), denD_map] at d
      rw [descr_congr (FV := FVal (E0 Nd L N) (gdw (E0 Nd L N) Nd exp)) (kindsCongr _ _ tlw) (fun f => FunA.funF f) sA sB c
        _ _ (gptW _ _ _ w).2.2]
      exact d

end


section
variable {Nd L : List Term} {N : Nat} {exp : Term → Term} (no : NodesOk Nd L N exp)
include no

/-- The literal elements of the group satisfy what the semantics of literals need. -/
theorem e0Base : ElemBase (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) where
  term := ⟨.atom _, Or.inl (Or.inl rfl)⟩
  den_term := fun w => gden_term (term_notin no) w.1
  resp := fun _ _ w he he' c d => gdw_resp no (e0_eld he) (e0_eld he') c w d
  shape := fun {a} ha => by
    rcases ha.2 with (rfl | ⟨X, rfl, -⟩) | mn
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨X, rfl⟩)
    · exact Or.inr (Or.inr (no.shape a mn))

end

end Elixir.STTDescrProofsTest.Nest
