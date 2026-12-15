import ProofSTT.Foundation.Static.Distinct

/-!
For extensional finite relations, all inclusions in the fragment
transfer exactly when the tests permit infinitely many distinct edges.
-/
namespace ProofSTT.Foundation.Static.Relation
open Ty Algebra.Static
open Tests (together within allows)

/-- Construct a finite cover by successively considering inclusion
or exclusion of the edge with largest available index. -/
theorem finite_graphs (n : Nat) :
    ∃ gs : List (Graph Value), ∀ g, Ordered g → (∀ e ∈ g, index e < n) → g ∈ gs := by
  induction n with
  | zero =>
    refine ⟨[[]],?_⟩
    intro g _ k
    cases g
    · exact .head _
    · exact False.elim (Nat.not_lt_zero _ (k _ (.head _)))
  | succ n ih =>
    obtain ⟨gs,h⟩ := ih
    by_cases has : ∃ e, index e = n
    · obtain ⟨a,m⟩ := has
      refine ⟨gs ++ gs.map (List.cons a),?_⟩
      intro g u k
      cases g with
      | nil => exact List.mem_append_left _ (h [] u (by simp))
      | cons x xs =>
        obtain ⟨l,r⟩ := List.pairwise_cons.mp u
        have b := k _ (.head _)
        have below (e) (p : e ∈ xs) := Nat.lt_of_lt_of_le (l e p) (Nat.le_of_lt_succ b)
        by_cases hit : index x = n
        · have eq := index_inj (hit.trans m.symm)
          subst x
          exact List.mem_append_right _ (List.mem_map_of_mem (h xs r below))
        · apply List.mem_append_left
          apply h _ u
          intro e p
          rcases List.mem_cons.mp p with rfl|v
          · omega
          · exact below e v
    · refine ⟨gs,fun g u k => h _ u ?_⟩
      intro e m
      have l := k e m
      have w : index e ≠ n := fun p => has ⟨e,p⟩
      omega

theorem bounded {ts : List Test} (h : ¬Abundant ts) :
    ∃ n, ∀ e, Valid e → allows ts e → index e < n := by
  apply Classical.byContradiction
  intro k
  apply h
  intro n
  apply Classical.byContradiction
  intro no
  apply k
  refine ⟨n+1,?_⟩
  intro e v u
  exact Nat.lt_succ_of_le (Nat.le_of_not_gt (fun b => no ⟨e,b,v,u⟩))

private theorem edge_ok {ts : List Test} {σ : Assignment} {g : Graph Value}
    (h : (together ts).den σ (.graph (Edges.of g))) (e) (m : e ∈ g) : allows ts e := by
  intro t u τ
  have k := (congrFun (t.fixed σ τ) _).mp ((Tests.all_iff ..).mp h t u)
  change Graph.arrow _ _ (Edges.of g).get at k
  rw [Edges.get_of] at k
  exact k _ _ m

def numeral : Nat → Value
  | 0 => .nil
  | n+1 => .pair (numeral n) .nil

theorem numeral_canonical (n) : Canonical (numeral n) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .pair ih .nil

theorem numeral_bound (n) : n ≤ code (numeral n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [numeral,code,Algebra.Upper.pack]
    omega

/-- If only boundedly many edges pass the tests, then only finitely
many canonical values pass all tests. The non-graph cases are handled
even for the empty family by the contradiction with boundedness. -/
theorem finite_values {ts : List Test} (σ : Assignment) (h : ¬Abundant ts) :
    ∃ xs : List Value, ∀ v, Canonical v → (together ts).den σ v → v ∈ xs := by
  obtain ⟨n,lim⟩ := bounded h
  obtain ⟨gs,w⟩ := finite_graphs n
  have nonempty : ∃ t, t ∈ ts := by
    apply Classical.byContradiction
    intro k
    apply h
    intro i
    let v := numeral i
    let e : Edge := (some v,none)
    have l : i < endpoint e.1 := Nat.lt_succ_of_le (numeral_bound i)
    exact ⟨e,Nat.lt_of_lt_of_le l (Nat.le_add_left _ _),
      by
        intro z u
        rcases u with p|p
        · exact Option.some.inj p ▸ numeral_canonical i
        · contradiction,
      fun t m => False.elim (k ⟨t,m⟩)⟩
  obtain ⟨t,m⟩ := nonempty
  refine ⟨gs.map (fun g => .graph (.of g)),?_⟩
  intro v c p
  have u := (Tests.all_iff ..).mp p t m
  cases c with
  | graph l k =>
    exact List.mem_map_of_mem (w _ l (fun e d => lim e (k e d) (edge_ok p e d)))
  | _ => contradiction

theorem necessary {ts : List Test} {ρ σ} (h : Preserves ts ρ σ) : Abundant ts := by
  apply Classical.byContradiction
  intro no
  obtain ⟨xs,k⟩ := finite_values σ no
  let n := xs.length + 1
  have q : within ts .bot := ⟨rfl,fun _ m => False.elim (List.not_mem_nil m)⟩
  obtain ⟨x,u⟩ := runtime_many ts n ρ
  refine h _ _ (many_within ts n) q ?_ x u
  intro v c m
  obtain ⟨vs,_,l,d,w⟩ := unpack c m
  have le := d.length_le_of_subset (l₂ := xs) (fun {y} p => k y (w y p).1 (w y p).2)
  exact Nat.not_succ_le_self _ (l ▸ le)

theorem criterion (ts : List Test) (ρ : Model) (σ : Assignment) :
    Preserves ts ρ σ ↔ Abundant ts :=
  ⟨necessary,sufficient ts ρ σ⟩

end ProofSTT.Foundation.Static.Relation
