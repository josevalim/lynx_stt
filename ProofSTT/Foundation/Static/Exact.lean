import ProofSTT.Foundation.Static.Examples
import ProofSTT.Foundation.StaticGap

/-!
The pure data fragment also has an exact comparison with *canonical*
graphs. The three separation examples work in this carrier too.
-/
namespace ProofSTT.Foundation.Static.Relation
open Ty Algebra.Static

abbrev LeafPoint := {x : Leaf // Canonical x.val}

private theorem supply_tags : Abundant [] := common_output [] .nil (fun _ => Ty.empty)
  (fun _ m => False.elim (List.not_mem_nil m))

private noncomputable def encode (x : Callable) : LeafPoint :=
  let m := supply_tags.marks
  let f := fun _ : Val => Value.nil
  ⟨m.mark f x,m.valid_mark f (fun _ => .nil) x⟩

private theorem encode_inj : Function.Injective encode := fun _ _ h =>
  supply_tags.marks.injective _ (congrArg (fun e : LeafPoint => e.val) h)

private noncomputable def decode (x : LeafPoint) := Data.leaves.back x.val

private theorem decode_inj : Function.Injective decode := by
  intro x y h
  have k := congrArg Data.leaves.to h
  simp only [decode,Data.leaves.right] at k
  exact Subtype.ext k

noncomputable def bijection := Carrier.bijection encode decode encode_inj decode_inj

noncomputable def send (x : Callable) := (bijection.to x).val

theorem send_inj : Function.Injective send := by
  intro x y h
  have k : bijection.to x = bijection.to y := Subtype.ext h
  rw [← bijection.left x,k,bijection.left]

theorem covers {x : Value} (c : Canonical x) : ∃ v, embed send v = x := by
  induction c with
  | nil => exact ⟨.nil,rfl⟩
  | atom a => exact ⟨.atom a,rfl⟩
  | pair _ _ l r =>
    obtain ⟨u,rfl⟩ := l
    obtain ⟨v,rfl⟩ := r
    exact ⟨.cons u v,rfl⟩
  | @graph g h k _ =>
    let leaf : LeafPoint := ⟨⟨.graph (.of g),trivial⟩,.graph h k⟩
    have e (x : Callable) : embed send x.val = (send x).val := by
      obtain ⟨z,w⟩ := x
      cases z <;> first | contradiction | rfl
    refine ⟨(bijection.back leaf).val,?_⟩
    rw [e,send,bijection.right]

theorem data_iff (ρ : Model) (σ : Assignment) {a b} (ha : data a) (hb : data b) :
    ((convert a).den ρ ⊑ (convert b).den ρ) ↔ Sub σ a b := by
  have ok (t) (h : data t) (v) : (convert t).den ρ v ↔ t.den σ (embed send v) := by
    refine preserves (Bool.and_eq_true_iff.mp h).1 (by intro i u; omega)
      (fun _ => @embed_injective send send_inj) ?_ v
    intro x y m
    rw [List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp h).2] at m
    contradiction
  constructor
  · intro l v c
    obtain ⟨x,rfl⟩ := covers c
    exact fun m => (ok _ hb x).mp (l _ ((ok _ ha _).mpr m))
  · intro l x m
    exact (ok _ hb x).mpr
      (l _ (canonical_embed (fun z => (bijection.to z).property) x) ((ok _ ha _).mp m))

theorem reverse_gap (ρ : Model) (σ : Assignment) :
    ((convert left).den ρ ⊑ (convert right).den ρ) ∧ ¬Sub σ left right := by
  let g : Graph Value := [(some .nil,some .nil),(some .nil,some (.atom "other"))]
  have c : Canonical (graph g) := by
    apply canonical_graph
    intro e m v p
    simp [g] at m
    rcases m with rfl|rfl <;> simp at p
    · exact p.symm ▸ Canonical.nil
    · rcases p with rfl|rfl
      · exact .nil
      · exact .atom _
  have agrees (A B) : arrow A B (graph g) ↔ Graph.arrow A B g := by
    simp only [arrow,graph,Edges.get_of,arrow_iff]
  refine ⟨deterministic ρ,?_⟩
  intro sub
  have l : Graph.arrow (one .nil) (one .nil ⋓ one (.atom "other")) g := by
    intro i o m _
    simp [g] at m
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl rfl
    · exact .inr rfl
  rcases sub _ c ((agrees ..).mpr l) with q|q
  · exact Value.noConfusion ((agrees ..).mp q _ _ (.tail _ (.head _)) rfl)
  · exact Value.noConfusion ((agrees ..).mp q _ _ (.head _) rfl)

theorem quantified_gap (ρ : Model) (σ : Assignment) :
    Sub σ infinite .bot ∧ ¬ ((convert infinite).den ρ ⊑ (convert .bot).den ρ) :=
  ⟨fun v _ => finite_empty σ v,(quantifier_gap ρ σ).2⟩

theorem recursive_gap (ρ : Model) (σ : Assignment) :
    Sub σ Descent.full Descent.shape.guarded ∧
    ¬ ((convert Descent.full).den ρ ⊑ (convert Descent.shape.guarded).den ρ) :=
  ⟨fun v _ => (Descent.gap σ ρ).1 v,(Descent.gap σ ρ).2.2⟩

end ProofSTT.Foundation.Static.Relation
