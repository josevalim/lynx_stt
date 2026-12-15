import ProofSTT.Foundation.Visibility.Uniform
import ProofSTT.Foundation.Boundary

/-! If the candidate domains exclude callable values, the exact
criterion simplifies to two elementary conditions involving only the
empty domain and the singleton containing the empty list. -/
namespace ProofSTT.Foundation.Boundary.Visibility
open Ty Execution T
open Point (idFn atId)

variable {a b : T} {A B S : VTy} {ρ σ : Model} {v x y z f : Val} {n k : Nat}
variable {F : VTy → Prop}

def Compatible (F : VTy → Prop) :=
  (F empty → ∀ A, F A → A = empty) ∧
  (F (one .nil) → ∀ A, F A → A .nil → A = one .nil)

theorem Compatible.move (h : Compatible F) (a : F A) (b : F B)
    (m : ∀ x, ball 2 f x → (A x ↔ B x)) (d : Done A f) : Done B f := by
  by_cases r : awake f
  · exact ⟨d.1,fun x k => d.2 x ((m x (sees_all r _)).mpr k)⟩
  have t : ¬Wide A := by
    rintro ⟨x,u,v⟩
    obtain ⟨_,e⟩ := d.2 x u
    exact r (productive e v)
  rcases narrow t with rfl|rfl
  · rw [h.1 a _ b]; exact d
  obtain ⟨y,e⟩ := d.2 .nil rfl
  have z : ball 2 f .nil := step (.arg d.1
    (fun p => Behavior.never p ((Execution.success ..).mpr e))) _ (center _ _)
  rw [h.2 a B b ((m .nil z).mp rfl)]
  exact d

theorem Compatible.uniform (h : Compatible F) : Uniform F :=
  (uniform_iff F).mpr ⟨2,fun _ _ a b _ m =>
    ⟨h.move a b m,h.move b a (fun x k => (m x k).symm)⟩⟩

theorem contained (k : Closed S) (m : S v) (n) : ball n v ⊑ S := by
  induction n generalizing v with
  | zero => exact (one_sub ..).mpr m
  | succ n ih =>
    rintro _ (rfl|⟨x,e,t⟩)
    · exact m
    apply ih _ _ t
    cases e with
    | left => exact (k.components _ _ m).1
    | right => exact (k.components _ _ m).2
    | arg c p => exact k.call _ m c _ p
    | result _ p => exact k.result _ m _ _ p

theorem forever_closed : Closed (one forever) where
  components := by intro x y h; cases h
  call := by rintro _ rfl _ x k; exact (k (forever_diverges x)).elim
  result := by
    rintro _ rfl x y k
    exact (Behavior.never (forever_diverges x) ((Execution.success ..).mpr k)).elim

theorem Uniform.compatible (h : Uniform F)
    (clean : ∀ A, F A → ¬A forever ∧ ¬A Selective.fn) : Compatible F := by
  obtain ⟨n,k⟩ := h.stable
  constructor
  · intro l A m
    have d : Done A forever := by
      refine (k _ _ l m forever ?_).mp ⟨trivial,fun _ t => t.elim⟩
      intro x s
      cases contained forever_closed rfl n x s
      exact iff_of_false id (clean _ m).1
    apply Ty.ext _ (fun _ e => e.elim)
    intro x u
    obtain ⟨_,p⟩ := d.2 x u
    exact Behavior.never (forever_diverges x) ((Execution.success ..).mpr p)
  · intro l A m a
    have first : Done (one .nil) Selective.fn :=
      ⟨trivial,by rw [Selective.successful]; exact Ty.refl _⟩
    have d : Done A Selective.fn := by
      refine (k _ _ l m Selective.fn ?_).mp first
      intro x s
      rcases contained visible_closed (.inr rfl) n x s with e|e
      · cases e; exact iff_of_true rfl a
      cases e
      exact iff_of_false (by intro eq; cases eq) (clean _ m).2
    exact Ty.ext (by rw [← Selective.successful]; exact d.2) ((one_sub ..).mpr a)

theorem data_iff (clean : ∀ A, F A → ∀ v, A v → ¬callable v) :
    Uniform F ↔ Compatible F :=
  ⟨fun h => h.compatible (fun A k => ⟨fun t => clean A k _ t trivial,
    fun t => clean A k _ t trivial⟩),Compatible.uniform⟩

theorem nondata : Uniform (fun A => A = empty ∨ A = any) := by
  apply (uniform_iff _).mpr
  refine ⟨0,?_⟩
  rintro _ _ (rfl|rfl) (rfl|rfl) f e <;> first | rfl | skip
  · exact ((e f rfl).mpr trivial).elim
  · exact ((e f rfl).mp trivial).elim

end ProofSTT.Foundation.Boundary.Visibility
