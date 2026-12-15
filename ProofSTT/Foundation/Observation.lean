import ProofSTT.Foundation.Contextual

/-!
For the closure machine, subtyping can force agreement at additional
inputs. The least enlargement preserving the arrow to bottom is itself
definable in the algebra. It gives an exact arrow criterion for any
source codomain closed under those observations.
-/
namespace ProofSTT.Foundation
open Ty Execution

/-- Inputs on which every program diverging throughout A also diverges. -/
def observed (A : VTy) : VTy := fun x => ordinary A empty ⊑ ordinary (one x) empty

def T.observed (a : T) := collect (inc (.arr a.up .bot) (.arr (.var 0) .bot))

theorem T.den_observed (ρ : Model) (a : T) :
    a.observed.den ρ = Foundation.observed (a.den ρ) := by
  funext x; apply propext
  rw [den,observed,collect_iff _ _ _ (inc_prop _ _),holds_inc]
  simp only [eval,eval_up]
  rfl

namespace Observation

variable {A B C D : VTy} {f g x y : Val}

def seq (f g : Val) := Val.closure (.app (.var 2) (.app (.var 1) (.var 0))) [f,g]

theorem seq_run (f g x : Val) (n : Nat) :
    run (n+4) (.call (seq f g) x) =
      next (run (n+1) (.call f x)) (fun y => run (n+2) (.call g y)) := rfl

private theorem padded {c : Cmd} (p : ∀ n, run (n+4) c = none) : Diverges c := by
  intro n
  cases h : run n c with
  | none => rfl
  | some r =>
    have k := mono (Nat.le_add_right n 4) c r h
    rw [p] at k; contradiction

theorem seq_failure (g : Val) (h : Fails (.call f x)) : Fails (.call (seq f g) x) := by
  obtain ⟨n,k⟩ := h
  exact ⟨n+4,by rw [seq_run,mono (Nat.le_succ n) _ _ k]; rfl⟩

theorem seq_after (h : (Cmd.call f x).Runs y) {r : Result} (k : Ends (.call g y) r) :
    Ends (.call (seq f g) x) r := by
  obtain ⟨n,u⟩ := (Execution.success ..).mpr h
  obtain ⟨m,v⟩ := k
  refine ⟨n+m+4,?_⟩
  rw [seq_run,mono (show n ≤ n+m+1 by omega) _ _ u]
  exact mono (by omega) _ _ v

theorem seq_diverges (g : Val) (h : Diverges (.call f x)) :
    Diverges (.call (seq f g) x) := by
  apply padded
  intro n; rw [seq_run,h]; rfl

theorem seq_then (h : (Cmd.call f x).Runs y) (k : Diverges (.call g y)) :
    Diverges (.call (seq f g) x) := by
  apply padded
  intro n; rw [seq_run]
  cases v : run (n+1) (.call f x) with
  | none => rfl
  | some r =>
    cases unique ((Execution.success ..).mpr h) ⟨_,v⟩
    exact k _

theorem bottom (A : VTy) (f : Val) :
    ordinary A empty f ↔ callable f ∧ ∀ x, A x → Diverges (.call f x) := by
  constructor
  · intro h
    exact ⟨h.1,fun v m => ((ordinary.diverges ..).mp
      ((ordinary.one_iff ..).mpr ⟨h.1,h.2 v m⟩)).2⟩
  · rintro ⟨k,h⟩
    exact ⟨k,fun v m => ((ordinary.one_iff ..).mp
      ((ordinary.diverges ..).mpr ⟨k,h v m⟩)).2⟩

theorem extensive (A : VTy) : A ⊑ observed A :=
  fun _ m => ordinary.mono ((T.one_sub ..).mpr m) (Ty.refl _)

theorem monotone (h : A ⊑ B) : observed A ⊑ observed B :=
  fun _ k => Ty.trans (ordinary.mono h (Ty.refl _)) k

theorem bottom_iff :
    ordinary A empty ⊑ ordinary C empty ↔ C ⊑ observed A := by
  constructor
  · intro h x m; exact Ty.trans h (extensive _ x m)
  · intro h f m
    exact (bottom ..).mpr ⟨m.1,fun x k => ((ordinary.diverges ..).mp (h x k f m)).2⟩

theorem idempotent (A : VTy) : observed (observed A) = observed A := by
  apply Ty.ext _ (extensive _)
  exact fun _ k => Ty.trans (bottom_iff.mpr (Ty.refl _)) k

theorem closed_empty : observed empty = empty := by
  apply Ty.ext _ (extensive _)
  intro x h
  have k := h bad ⟨trivial,fun _ e => e.elim⟩
  exact (k.2 x rfl).1 (bad_error _)

theorem closed_top : observed any = any :=
  Ty.ext (fun _ _ => trivial) (extensive _)

/-- Error or success outside the tested domain could be converted
into failure by a context that calls the program and then fails. -/
theorem necessary (h : ordinary A B ⊑ ordinary C D) : C ⊑ observed A := by
  intro x k f m
  have t := (bottom ..).mp m
  have ordinaryF := h f (ordinary.mono (Ty.refl A) (fun _ e => False.elim e) _ m)
  apply (ordinary.diverges ..).mpr
  refine ⟨m.1,(diverges_iff ..).mpr ⟨(ordinaryF.2 x k).1,?_⟩⟩
  rintro ⟨y,r⟩
  have u := (bottom A (seq f bad)).mpr ⟨trivial,fun v q => seq_diverges _ (t.2 v q)⟩
  have v := h _ (ordinary.mono (Ty.refl A) (fun _ e => False.elim e) _ u)
  exact (v.2 x k).1 (seq_after r (bad_error _))

theorem necessary_result (h : ordinary A B ⊑ ordinary C D) (k : ∃ x, C x) : B ⊑ D := by
  obtain ⟨x,m⟩ := k
  intro y u
  let f := Val.closure (.var 1) [y]
  have r (v : Val) : (Cmd.call f v).Runs y := ⟨2,rfl⟩
  have t : ordinary A B f := ⟨trivial,fun v _ => ⟨success_no_error (r v),
    fun _ e => Cmd.deterministic (r v) e ▸ u⟩⟩
  exact ((h _ t).2 x m).2 _ (r x)

/-- Every ordinary arrow respects the enlargement if both endpoints
are enlarged simultaneously. -/
theorem continuous (A B : VTy) : ordinary A B ⊑ ordinary (observed A) (observed B) := by
  intro f m
  have comp (g : Val) (k : ordinary B empty g) : ordinary A empty (seq f g) := by
    refine (bottom ..).mpr ⟨trivial,fun x u => ?_⟩
    rcases trichotomy (.call f x) with ⟨y,r⟩|r|r
    · exact seq_then r (((bottom ..).mp k).2 y ((m.2 x u).2 _ r))
    · exact ((m.2 x u).1 r).elim
    · exact seq_diverges _ r
  refine ⟨m.1,fun x h => ⟨?_,?_⟩⟩
  · intro k
    have u := (bottom B forever).mpr ⟨trivial,fun v _ => forever_diverges v⟩
    exact ((h _ (comp _ u)).2 x rfl).1 (seq_failure _ k)
  · intro y r g k
    apply (ordinary.diverges ..).mpr
    have u := ((ordinary.diverges ..).mp (h _ (comp _ k))).2
    refine ⟨k.1,?_⟩
    intro n
    cases t : run n (.call g y) with
    | none => rfl
    | some v =>
      obtain ⟨i,e⟩ := seq_after r (show Ends _ v from ⟨_,t⟩)
      rw [u] at e; contradiction

theorem exact_closed (closed : observed B ⊑ B) :
    ordinary A B ⊑ ordinary C D ↔ C ⊑ observed A ∧ ((∃ x, C x) → B ⊑ D) := by
  refine ⟨fun h => ⟨necessary h,necessary_result h⟩,?_⟩
  rintro ⟨d,r⟩ f m
  have u := continuous _ _ f m
  exact ⟨m.1,fun x k => ⟨(u.2 x (d x k)).1,
    fun y v => r ⟨x,k⟩ _ (closed _ ((u.2 x (d x k)).2 y v))⟩⟩

end Observation
end ProofSTT.Foundation
