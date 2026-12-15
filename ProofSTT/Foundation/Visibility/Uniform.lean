import ProofSTT.Foundation.Visibility.Fixed

/-! Characterize the families on which a single plain expression
defines totality. The family is a restriction on the theorem, and is
never passed to an object-language predicate. The two Boolean flags
record which of the two narrow domains are permitted. -/
namespace ProofSTT.Foundation.Boundary.Visibility
open Ty Execution T
open Point (idFn atId)

variable {a b : T} {A B S : VTy} {ρ σ : Model} {v x y z f : Val} {n k : Nat}
variable {F : VTy → Prop}

def Done (A : VTy) (f : Val) := callable f ∧ A ⊑ successfulDomain f

def Uniform (F : VTy → Prop) :=
  ∃ t, plain t ∧ t.scopedAt 1 ∧ ∀ ρ, F (ρ 0) → t.den ρ = (totality (.var 0)).den ρ

def Stable (F : VTy → Prop) (n : Nat) :=
  ∀ A B, F A → F B → ∀ f, (∀ x, ball n f x → (A x ↔ B x)) → (Done A f ↔ Done B f)

theorem Uniform.stable (h : Uniform F) : ∃ n, Stable F n := by
  obtain ⟨t,p,_,k⟩ := h
  refine ⟨radius t,fun A B a b f e => ?_⟩
  have q := locality p (ρ := fun _ => A) (σ := fun _ => B) (v := f)
    (Nat.le_refl _) (fun _ => e)
  rw [k _ a,k _ b,totality_iff,totality_iff] at q
  exact q

def agreesAt (n : Nat) (a b : T) : T := .neg (reach (.join (diff a b) (diff b a)) n)

theorem agreesAt_iff (ρ : Model) (n) (a b : T) (f) :
    (agreesAt n a b).den ρ f ↔ ∀ x, ball n f x → (a.den ρ x ↔ b.den ρ x) := by
  change ¬(reach _ n).den ρ f ↔ _
  rw [reach_iff]
  constructor
  · intro k x m
    exact ⟨fun u => Classical.byContradiction fun v => k ⟨x,m,.inl ⟨u,v⟩⟩,
      fun u => Classical.byContradiction fun v => k ⟨x,m,.inr ⟨u,v⟩⟩⟩
  · rintro k ⟨x,m,⟨u,v⟩|⟨u,v⟩⟩
    · exact v ((k x m).mp u)
    exact v ((k x m).mpr u)

def casesOnDomain (n : Nat) (hasEmpty hasNil : Bool) : T :=
  let v := T.var 0
  let central := restrict (totality v)
  let zero := if hasEmpty then T.meet funs (agreesAt n .bot v) else .bot
  let one := if hasNil then T.meet (atNil top) (agreesAt n .nil v) else .bot
  .join central (.join zero one)

theorem cases_ok (n : Nat) (e s : Bool) :
    plain (casesOnDomain n e s) ∧ (casesOnDomain n e s).scopedAt 1 := by
  have l := plain_restrict (totality (.var 0))
  have r := scoped_restrict (a := totality (.var 0)) (n := 1) rfl
  cases e <;> cases s <;>
    simp [casesOnDomain,agreesAt,atNil,diff,nil,top,totality,funs,plain,fragment,scopedAt]
  all_goals repeat' first | assumption | constructor | apply plain_reach | apply scoped_reach | rfl

theorem cases_correct (h : Stable F n) {e s : Bool}
    (l : e = true ↔ F empty) (r : s = true ↔ F (one .nil)) (w : F (ρ 0)) :
    (casesOnDomain n e s).den ρ = (totality (.var 0)).den ρ := by
  funext f; apply propext
  let v := T.var 0
  have aux (b t : T) (flag : Bool) (k : flag = true ↔ F (b.den ρ))
      (d : t.den ρ = (totality b).den ρ) :
      (if flag then T.meet t (agreesAt n b v) else T.bot).den ρ f ↔
      F (b.den ρ) ∧ Done (b.den ρ) f ∧ ∀ x, ball n f x → (b.den ρ x ↔ ρ 0 x) := by
    rw [← k]
    cases flag
    · exact iff_of_false id (by simp)
    change t.den ρ f ∧ (agreesAt n b v).den ρ f ↔ _
    rw [d,totality_iff,agreesAt_iff,and_iff_right (rfl : true = true)]
    rfl
  have k := aux .bot funs e l (on_empty rfl)
  have m := aux .nil (atNil top) s r (on_nil rfl)
  have join (a b : T) : (T.join a b).den ρ f ↔ a.den ρ f ∨ b.den ρ f := Iff.rfl
  change (T.join (restrict (totality v)) (T.join
    (if e then T.meet funs (agreesAt n .bot v) else T.bot)
    (if s then T.meet (atNil top) (agreesAt n .nil v) else T.bot))).den ρ f ↔ _
  rw [join,join,k,m,restrict_eq,totality_iff]
  constructor
  · rintro (p|⟨a,b,c⟩|⟨a,b,c⟩)
    · exact (totality_iff ..).mp p.2
    · exact (h _ _ a w f c).mp b
    exact (h _ _ a w f c).mp b
  · intro p
    have d : Done (ρ 0) f := p
    by_cases q : Wide (ρ 0)
    · exact .inl ⟨required (a := v) (b := top) q ((totality_iff ..).mpr p),(totality_iff ..).mpr p⟩
    right
    change (F empty ∧ Done empty f ∧ ∀ x, ball n f x → (empty x ↔ ρ 0 x)) ∨
      (F (one .nil) ∧ Done (one .nil) f ∧ ∀ x, ball n f x → (one .nil x ↔ ρ 0 x))
    rcases narrow q with t|t
    · rw [t] at w d ⊢; exact .inl ⟨w,d,fun _ _ => Iff.rfl⟩
    · rw [t] at w d ⊢; exact .inr ⟨w,d,fun _ _ => Iff.rfl⟩

theorem uniform_iff (F) : Uniform F ↔ ∃ n, Stable F n := by
  classical
  refine ⟨Uniform.stable,?_⟩
  rintro ⟨n,h⟩
  exact ⟨_,(cases_ok n (decide (F empty)) (decide (F (one .nil)))).1,
    (cases_ok _ _ _).2,fun _ => cases_correct h (by simp) (by simp)⟩

end ProofSTT.Foundation.Boundary.Visibility
