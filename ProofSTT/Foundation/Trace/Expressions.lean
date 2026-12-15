import ProofSTT.Foundation.Trace.Canonical

/-! Plug Boolean formulas back into the static syntax. The comparison
is on entire carriers. A literal top includes every kind of data. -/
namespace ProofSTT.Foundation.Trace.Canonical
open Ty Algebra.Static
open ProofSTT.Foundation.Static (data convert embed preserves embed_injective matching_edges canonical_embed)
open ProofSTT.Foundation.Static.Relation (Canonical covers send send_inj bijection canonical_graph)

variable {ds : List Form} {ρ : Model} {σ : Assignment} {x : Val} {v : Value}

def form : BExpr (Test ds) → Form
  | .top => .neg .bot
  | .atom t => t.form
  | .and a b => .meet (form a) (form b)
  | .or a b => .join (form a) (form b)
  | .not a => .neg (form a)

theorem form_static (σ : Assignment) (a : BExpr (Test ds)) (v : Value) :
    (form a).den σ v ↔ a.denote (static σ) v := by
  induction a with
  | top => exact iff_of_true id trivial
  | atom => rfl
  | and a b ih jh => exact and_congr ih jh
  | or a b ih jh => exact or_congr ih jh
  | not a ih => exact not_congr ih

theorem form_runtime (ρ : Model) (a : BExpr (Test ds)) (x : Val) :
    (convert (form a)).den ρ x ↔ a.denote (closures ρ) x := by
  induction a with
  | top => exact iff_of_true id trivial
  | atom => rfl
  | and a b ih jh => exact and_congr ih jh
  | or a b ih jh => exact or_congr ih jh
  | not a ih => exact not_congr ih

theorem static_iff (w : usable ds) (ρ σ) (a b : BExpr (Test ds)) :
    Static.Relation.Sub σ (form a) (form b) ↔ SubIn any (raw ρ) a b := by
  rw [← bridge w ρ σ]
  exact ⟨fun h v m => (form_static σ b v).mp
    (h v m.1 ((form_static σ a v).mpr m.2)),
    fun h v c p => (form_static σ b v).mpr (h v ⟨c,(form_static σ a v).mp p⟩)⟩

theorem runtime_iff (ρ : Model) (a b : BExpr (Test ds)) :
    (convert (form a)).den ρ ⊑ (convert (form b)).den ρ ↔ SubIn any (closures ρ) a b :=
  ⟨fun h v m => (form_runtime ρ b v).mp (h v ((form_runtime ρ a v).mpr m.2)),
   fun h v p => (form_runtime ρ b v).mpr (h v ⟨trivial,(form_runtime ρ a v).mp p⟩)⟩

theorem preserves (w : usable ds) (ρ σ) (a b : BExpr (Test ds))
    (h : Static.Relation.Sub σ (form a) (form b)) :
    (convert (form a)).den ρ ⊑ (convert (form b)).den ρ := by
  apply (runtime_iff ρ a b).mpr
  refine (profile any any (raw ρ) (closures ρ)).mpr ?_ _ _
    ((static_iff w ρ σ a b).mp h)
  intro ts x _
  by_cases k : callable x
  · obtain ⟨G,_,_,m⟩ := finite k (ts.map (key ρ))
    exact ⟨G,trivial,fun t z => (m _ _ (List.mem_map_of_mem z)).symm⟩
  exact ⟨rejects,trivial,fun t _ => iff_of_false (rejected ρ t) (fun u => k u.1)⟩

def Equivalent (ds : List Form) (ρ : Model) (σ : Assignment) :=
  ∀ a b : BExpr (Test ds), Static.Relation.Sub σ (form a) (form b) ↔
    (convert (form a)).den ρ ⊑ (convert (form b)).den ρ

theorem equivalent_iff (w : usable ds) (ρ σ) :
    Equivalent ds ρ σ ↔ ∀ ts : List (Test ds), ∀ G, ∃ f, ∀ t ∈ ts, closures ρ t f ↔ raw ρ t G := by
  have p := profile (any : VTy) any (closures (ds := ds) ρ) (raw ρ)
  constructor
  · intro h ts G
    have z := p.mp (fun a b k =>
      (static_iff w ρ σ a b).mp ((h a b).mpr ((runtime_iff ..).mpr k)))
    obtain ⟨f,_,k⟩ := z ts G trivial
    exact ⟨f,k⟩
  · intro h a b
    refine ⟨preserves w ρ σ a b,fun k => (static_iff w ρ σ a b).mpr ?_⟩
    exact p.mpr (fun ts G _ => by
      obtain ⟨f,u⟩ := h ts G
      exact ⟨f,trivial,u⟩) _ _ ((runtime_iff ..).mp k)

theorem of_reverse (w : usable ds) (h : Reverse (domains ds ρ)) (σ : Assignment) :
    Equivalent ds ρ σ := by
  rw [equivalent_iff w]
  intro ts G
  have over : Over (domains ds ρ) (ts.map (key ρ)) := by
    intro A B m
    obtain ⟨t,_,e⟩ := List.mem_map.mp m
    cases e
    exact List.mem_map_of_mem t.mem
  obtain ⟨f,_,k⟩ := h _ over G
  exact ⟨f,fun t z => k _ _ (List.mem_map_of_mem z)⟩

end ProofSTT.Foundation.Trace.Canonical
