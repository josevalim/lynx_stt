import ProofSTT.Foundation.Static.Exact
import ProofSTT.Foundation.Trace.Boolean

/-! Move the endpoints of every finite relation to the runtime carrier.
Data tests are allowed to contain full type quantifiers and positive
recursive data. An endpoint may itself be an arbitrary nested graph. -/
namespace ProofSTT.Foundation.Trace.Canonical
open Ty Algebra.Static
open ProofSTT.Foundation.Static (data convert embed preserves embed_injective matching_edges canonical_embed)
open ProofSTT.Foundation.Static.Relation (Canonical covers send send_inj bijection canonical_graph)

variable {ds : List Form} {ρ : Model} {σ : Assignment} {x : Val} {v : Value}

def domains (ds : List Form) (ρ : Model) : Family := ds.map fun a => (convert a).den ρ

structure Test (ds : List Form) where
  input : Form
  output : Form
  mem : input ∈ ds
  dataOut : data output

def Test.form (t : Test ds) : Form := .arr t.input t.output

def key (ρ : Model) (t : Test ds) := ((convert t.input).den ρ,(convert t.output).den ρ)

def usable (ds : List Form) := ∀ a ∈ ds, data a

theorem ok {t : Form} (h : data t) (ρ σ x) :
    (convert t).den ρ x ↔ t.den σ (embed send x) := by
  refine preserves (Bool.and_eq_true_iff.mp h).1 (by intro i u; omega)
    (fun _ => @embed_injective send send_inj) ?_ x
  intro a b m
  rw [List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp h).2] at m
  contradiction

def static (σ : Assignment) (t : Test ds) := t.form.den σ
def raw (ρ : Model) (t : Test ds) := graph (key ρ t)
def closures (ρ : Model) (t : Test ds) := runtime (key ρ t)


/-- This profile, including failure of the arrow from bottom to
bottom, also accounts for all non-function values. -/
def rejects : Graph Val := [(none,none)]

theorem rejected (ρ : Model) (t : Test ds) : ¬raw ρ t rejects :=
  fun k => k _ _ (.head _) trivial

noncomputable def copied (G : Graph Val) : Graph Value :=
  G.map fun (i,o) => (i.map (embed send),o.map (embed send))

theorem copied_valid (G : Graph Val) : ∀ e ∈ copied G, Static.Relation.Valid e := by
  intro e m v p
  obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp m
  rcases p with h|h <;> obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp h <;>
    exact canonical_embed (fun x => (bijection.to x).property) _

theorem test_copy (w : usable ds) (ρ σ) (G : Graph Val) (t : Test ds) :
    raw ρ t G ↔ static σ t (.graph (.of (copied G))) :=
  matching_edges (ok (w t.input t.mem) ρ σ) (ok t.dataOut ρ σ) G

theorem represented (w : usable ds) (ρ σ) (G : Graph Val) :
    ∃ v, Canonical v ∧ ∀ t : Test ds, static σ t v ↔ raw ρ t G := by
  refine ⟨_,canonical_graph (copied_valid G),fun t => ?_⟩
  rw [test_copy w ρ σ]
  simp only [static,Test.form,Form.den,Form.eval,arrow,Static.Relation.graph,
    Edges.get_of,Static.Relation.arrow_iff]

theorem copy_surjects (g : Graph Value) (h : ∀ e ∈ g, Static.Relation.Valid e) :
    ∃ G, copied G = g := by
  induction g with
  | nil => exact ⟨[],rfl⟩
  | cons e g ih =>
    obtain ⟨G,rfl⟩ := ih (fun x m => h x (.tail _ m))
    have inv (i : Option Value) (v : ∀ y, i = some y → Canonical y) :
        ∃ x : Option Val, x.map (embed send) = i := by
      cases i with
      | none => exact ⟨none,rfl⟩
      | some y =>
        obtain ⟨x,rfl⟩ := covers (v y rfl)
        exact ⟨some x,rfl⟩
    obtain ⟨i,o⟩ := e
    obtain ⟨r,k⟩ := inv i (fun _ z => h _ (.head _) _ (.inl z))
    obtain ⟨s,m⟩ := inv o (fun _ z => h _ (.head _) _ (.inr z))
    exact ⟨(r,s)::G,by simp [copied,k,m]⟩

theorem represented_back (w : usable ds) (ρ σ) (c : Canonical v) :
    ∃ G, ∀ t : Test ds, raw ρ t G ↔ static σ t v := by
  cases c with
  | @graph g _ h =>
    obtain ⟨G,rfl⟩ := copy_surjects g h
    exact ⟨G,test_copy w ρ σ G⟩
  | _ => exact ⟨rejects,fun t => iff_of_false (rejected ρ t) id⟩

theorem bridge (w : usable ds) (ρ σ) (a b : BExpr (Test ds)) :
    SubIn Canonical (static σ) a b ↔ SubIn any (raw ρ) a b :=
  ⟨(profile Canonical any (static σ) (raw ρ)).mpr
      (fun _ G _ => by
        obtain ⟨v,k,m⟩ := represented w ρ σ G
        exact ⟨v,k,fun t _ => m t⟩) a b,
   (profile any Canonical (raw ρ) (static σ)).mpr
      (fun _ _ c => by
        obtain ⟨G,m⟩ := represented_back w ρ σ c
        exact ⟨G,trivial,fun t _ => m t⟩) a b⟩

end ProofSTT.Foundation.Trace.Canonical
