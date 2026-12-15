import ProofSTT.Foundation.Cycles

/-!
The operational meaning of divergence. A diverging command demands
a diverging child after finitely many successful prefixes. A child
may depend on the command, and the budget used to verify a prefix
can increase along the path. Cycles are just one finite proof form.
-/
namespace ProofSTT.Foundation.Execution

private def Progress (a : Nat → Attempt) (edge : Nat → Option Cmd) : Prop :=
  (∃ n r, ∀ k ≥ n, a k = some r) ∨
    ∃ n d, Diverges d ∧ ∀ k ≥ n, edge k = some d

private theorem terminal (r : Result) (g : Nat → Option Cmd) :
    Progress (fun _ => some r) g := .inl ⟨0,r,fun _ _ => rfl⟩

private theorem child (c : Cmd) : Progress (fun n => run n c) (fun _ => some c) := by
  rcases trichotomy c with ⟨v,h⟩|⟨n,h⟩|d
  · obtain ⟨n,k⟩ := (success ..).mpr h
    exact .inl ⟨n,_,fun _ l => mono l _ _ k⟩
  · exact .inl ⟨n,_,fun _ l => mono l _ _ h⟩
  · exact .inr ⟨0,c,d,fun _ _ => rfl⟩

private theorem sequence (c : Cmd) (f : Nat → Val → Attempt) (g : Nat → Val → Option Cmd)
    (ih : ∀ x, Progress (fun n => f n x) (fun n => g n x)) :
    Progress (fun n => next (run n c) (f n)) (fun n => follow n c (g n)) := by
  rcases trichotomy c with ⟨v,h⟩|⟨n,h⟩|d
  · obtain ⟨n,u⟩ := (success ..).mpr h
    rcases ih v with ⟨m,r,k⟩|⟨m,q,d,k⟩
    · left; refine ⟨max n m,r,fun j l => ?_⟩
      dsimp only
      rw [mono (by omega : n ≤ j) _ _ u]
      exact k j (by omega)
    · right; refine ⟨max n m,q,d,fun j l => ?_⟩
      dsimp only
      rw [follow,mono (by omega : n ≤ j) _ _ u]
      exact k j (by omega)
  · left; refine ⟨n,.error,fun j l => ?_⟩
    dsimp only
    rw [mono l _ _ h]; rfl
  · right; refine ⟨0,c,d,fun j _ => ?_⟩
    dsimp only
    rw [follow,d]

private theorem finish (c : Cmd) (f : Val → Result) :
    Progress (fun n => next (run n c) (fun x => some (f x))) (fun _ => some c) := by
  have eq (n : Nat) : follow n c (fun _ => some c) = some c := by
    unfold follow; split <;> rfl
  have u := sequence c (fun _ x => some (f x)) (fun _ _ => some c)
    (fun x => terminal (f x) (fun _ => some c))
  simp only [eq] at u
  exact u

private theorem progress (c : Cmd) :
    Progress (fun n => run (n+1) c) (fun n => needed n c) := by
  cases c with
  | eval σ e =>
    cases e <;> simp only [run,layer,needed]
    case var i => cases h : σ[i]? <;> exact terminal _ _
    case cons =>
      apply sequence
      intro
      exact finish _ _
    case app =>
      apply sequence
      intro
      apply sequence
      exact fun _ => child _
    case ifNil =>
      apply sequence
      exact fun _ => child _
    case recList => exact finish _ _
    all_goals exact terminal _ _
  | call g x =>
    cases g <;> cases x <;> simp only [run,layer,needed] <;>
      first | exact terminal _ _ | exact child _ | (apply sequence; exact fun _ => child _)

def Demands (c d : Cmd) := ∃ k, needed k c = some d

theorem divergent_child {c : Cmd} (h : Diverges c) :
    ∃ n d, Diverges d ∧ ∀ k ≥ n, needed k c = some d := by
  rcases progress c with ⟨n,r,k⟩ | u
  · have t := k n (Nat.le_refl n)
    dsimp only at t
    rw [h] at t; contradiction
  · exact u

theorem coinduction {P : Cmd → Prop} (step : ∀ c, P c → ∃ d, Demands c d ∧ P d) :
    ∀ c, P c → Diverges c := by
  intro c h n
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    obtain ⟨d,⟨k,u⟩,p⟩ := step c h
    exact needed_sound u (ih d p)

theorem infinite_path (c : Cmd) :
    Diverges c ↔ ∃ path : Nat → Cmd, path 0 = c ∧ ∀ i, Demands (path i) (path (i+1)) := by
  constructor
  · intro h
    have step (x : {d // Diverges d}) : ∃ y : {d // Diverges d}, Demands x.1 y.1 := by
      obtain ⟨n,d,p,k⟩ := divergent_child x.2
      exact ⟨⟨d,p⟩,n,k n (Nat.le_refl n)⟩
    let path := Nat.rec (motive := fun _ => {d // Diverges d}) ⟨c,h⟩
      (fun _ x => Classical.choose (step x))
    exact ⟨fun i => (path i).1,rfl,fun i => Classical.choose_spec (step (path i))⟩
  · rintro ⟨path,rfl,s⟩
    apply coinduction (P := fun d => ∃ i, path i = d) _ _ ⟨0,rfl⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨_,s i,i+1,rfl⟩

end ProofSTT.Foundation.Execution
