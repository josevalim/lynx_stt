import ProofSTT.Foundation.Static.Preserve
import ProofSTT.Foundation.Static.Canonical
import ProofSTT.Foundation.RecursiveGap

/-!
Sample simultaneous arrow observations, descending on arrow nesting
alone. A finite data spine may have any length. At no point do we
approximate a closure by a single graph for every possible test.
-/
namespace ProofSTT.Foundation.Static
open Ty Algebra.Static

open ProofSTT.Foundation.Static.Relation (Canonical)

theorem canonical_embed {g : Callable → Leaf} (h : ∀ a, Canonical (g a).val)
    (x : Val) : Canonical (embed g x) := by
  cases x with
  | nil => exact .nil
  | atom a => exact .atom _
  | cons a b => exact .pair (canonical_embed h a) (canonical_embed h b)
  | closure a b => exact h ⟨.closure a b,trivial⟩
  | recList a b c => exact h ⟨.recList a b c,trivial⟩

private def copy (f : Val → Value) (g : Graph Val) : Graph Value :=
  g.map fun (i,o) => (i.map f,o.map f)

private theorem canonical_copy {f} (h : ∀ x, Canonical (f x)) (g : Graph Val) :
    Canonical (Relation.graph (copy f g)) := by
  apply Relation.canonical_graph
  intro e m v p
  obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp m
  rcases p with k|k <;> obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp k <;> exact h x

private def approximate (gs : Val → Graph Val) (f : Val → Value) (x : Callable) : Leaf :=
  ⟨Relation.graph (copy f (gs x.val)),trivial⟩

private theorem agrees_copy (f : Val → Value) (g : Graph Val) (A B : SetD) :
    arrow A B (edges f g) ↔ arrow A B (Relation.graph (copy f g)) := by
  simp only [edges,Relation.graph,arrow,Edges.get_of,Relation.arrow_iff,copy]


private theorem fixed {t} (h : regular t) (ρ : Model) :
    (convert t).den ρ = (convert t).den (fun _ => empty) :=
  T.closed_eval (sorted h) (by intro i h; omega) _

/-- Each observation compares the arrow at arbitrary environments. -/
private theorem sampled (ts : List Form) (f : Val → Value)
    (full : ∀ x, Canonical (f x)) (allowedTests : ∀ t ∈ ts, regular t)
    (small : ∀ u ∈ ts.flatMap observations, ∀ t ∈ smallerTests u, AgreesAt f t) :
    ∃ g : Callable → Leaf, (∀ x, Canonical (embed g x)) ∧ ∀ t ∈ ts, AgreesAt (embed g) t := by
  obtain ⟨gs,s⟩ := choose_samples (ts.flatMap observations) (fun _ => empty)
  let g := approximate gs f
  refine ⟨g,canonical_embed (fun x => canonical_copy full (gs x.val)),fun t m ρ σ x => preserves (allowedTests t m)
    (by intro i h; omega) (by intro h; contradiction) ?_ x⟩
  intro a b p ρ σ x
  have q : Form.arr a b ∈ ts.flatMap observations :=
    List.mem_flatMap.mpr ⟨t,m,p⟩
  have h := observed_arrow (allowedTests t m) p
  have matched (k : callable x) :=
    (s x k a b q).trans
      (matching_edges (small _ q a (.head _) (fun _ => empty) σ)
        (small _ q b (.tail _ (.head _)) (fun _ => empty) σ) (gs x))
  change ordinary ((convert a).den ρ) ((convert b).den ρ) x ↔
    arrow (a.den σ) (b.den σ) (embed g x)
  rw [fixed h.1 ρ,fixed h.2.1 ρ]
  cases x with
  | closure | recList => exact (matched trivial).trans (agrees_copy ..)
  | _ => exact ⟨fun z => z.1,fun z => False.elim z⟩

theorem simulate_canonical (ts : List Form) (n : Nat)
    (h : ∀ t ∈ ts, regular t ∧ depth t < n) :
    ∃ f : Val → Value, (∀ x, Canonical (f x)) ∧ ∀ t ∈ ts, AgreesAt f t := by
  induction n generalizing ts with
  | zero =>
    exact ⟨fun _ => .nil,fun _ => .nil,fun t m => False.elim (Nat.not_lt_zero _ (h t m).2)⟩
  | succ n ih =>
    obtain ⟨f,full,w⟩ := ih ((ts.flatMap observations).flatMap smallerTests) (by
      intro c m
      obtain ⟨u,v,z⟩ := List.mem_flatMap.mp m
      obtain ⟨t,k,l⟩ := List.mem_flatMap.mp v
      cases u <;> try contradiction
      have q := observed_arrow (h t k).1 l
      have b := (h t k).2
      simp only [smallerTests,List.mem_cons,List.not_mem_nil,or_false] at z
      rcases z with rfl|rfl
      · exact ⟨q.1,by omega⟩
      · exact ⟨q.2.1,by omega⟩)
    obtain ⟨g,v⟩ := sampled ts f full (fun t m => (h t m).1)
      (fun u m t k => w t (List.mem_flatMap.mpr ⟨u,m,k⟩))
    exact ⟨embed g,v⟩

theorem simulate_regular (ts : List Form) (n : Nat)
    (h : ∀ t ∈ ts, regular t ∧ depth t < n) :
    ∃ f : Val → Value, ∀ t ∈ ts, AgreesAt f t := by
  obtain ⟨f,_,k⟩ := simulate_canonical ts n h
  exact ⟨f,k⟩

theorem Relation.transfer (ρ : Model) (σ : Assignment) {a b : Form}
    (ha : regular a) (hb : regular b) (h : Relation.Sub σ a b) :
    (convert a).den ρ ⊑ (convert b).den ρ := by
  obtain ⟨f,c,u⟩ := simulate_canonical [a,b] (max (depth a) (depth b)+1) (by
    intro t m
    simp at m
    rcases m with rfl|rfl
    · exact ⟨ha,by omega⟩
    · exact ⟨hb,by omega⟩)
  exact fun v m => (u b (.tail _ (.head _)) ρ σ v).mpr
    (h _ (c v) ((u a (.head _) ρ σ v).mp m))

theorem recursive_transfer (ρ : Model) (σ : Assignment) {a b : Form}
    (ha : regular a) (hb : regular b) (h : a.den σ ⊑ b.den σ) :
    (convert a).den ρ ⊑ (convert b).den ρ :=
  Relation.transfer ρ σ ha hb (fun v _ => h v)

theorem translation_sound (ρ : Model) (σ : Assignment) {a b : Form} {x y : T}
    (hx : translateRecursive a = some x) (hy : translateRecursive b = some y)
    (h : a.den σ ⊑ b.den σ) : x.den ρ ⊑ y.den ρ := by
  unfold translateRecursive at hx hy
  split at hx <;> try contradiction
  split at hy <;> try contradiction
  cases hx; cases hy
  exact recursive_transfer ρ σ (by assumption) (by assumption) h

/-- Relaxing just the condition on variables under arrow would admit
a false inclusion, even with no quantified types and a positive layer. -/
theorem recursion_boundary (σ : Assignment) (ρ : Model) :
    regular Descent.shape.guarded = false ∧
    (convert Descent.shape).positive ∧ Descent.shape.guards 0 ∧
    (Descent.full.den σ ⊑ Descent.shape.guarded.den σ) ∧
    ¬ ((convert Descent.full).den ρ ⊑ (convert Descent.shape.guarded).den ρ) :=
  ⟨rfl,rfl,rfl,(Descent.gap σ ρ).1,(Descent.gap σ ρ).2.2⟩

end ProofSTT.Foundation.Static
