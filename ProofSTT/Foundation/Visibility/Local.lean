import ProofSTT.Foundation.PointSyntax
import ProofSTT.Foundation.Strictness

/-! A finite inspection bound for the language without indexed union.
Edges model every point that an ordinary arrow or product can inspect.
Type quantification does not increase the radius. -/
namespace ProofSTT.Foundation.Boundary.Visibility
open Ty Execution T
open Point (idFn atId)

variable {a b : T} {A B S : VTy} {ρ σ : Model} {v x y z f : Val} {n k : Nat}

inductive Edge : Val → Val → Prop
  | left (x y : Val) : Edge (.cons x y) x
  | right (x y : Val) : Edge (.cons x y) y
  | arg {f x : Val} (p : callable f) (h : ¬ Diverges (.call f x)) : Edge f x
  | result {f y : Val} (x : Val) (h : (Cmd.call f x).Runs y) : Edge f y

def ball : Nat → Val → VTy
  | 0, v => one v
  | n+1, v => one v ⋓ fun z => ∃ y, Edge v y ∧ ball n y z

theorem center (n v) : ball n v v := by
  cases n
  · rfl
  · exact .inl rfl

theorem step (e : Edge v x) : ball n x ⊑ ball (n+1) v :=
  fun _ m => .inr ⟨x,e,m⟩

theorem ball_mono (h : n ≤ k) : ball n v ⊑ ball k v := by
  induction n generalizing k v with
  | zero =>
    intro x m; cases m; exact center _ _
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rintro x (rfl|⟨y,e,w⟩)
      · exact center _ _
      · exact step e _ (ih (Nat.le_of_succ_le_succ h) _ w)

def radius : T → Nat
  | .arr a b | .prod a b => max (radius a) (radius b) + 1
  | .join a b | .meet a b => max (radius a) (radius b)
  | .neg a | .all a => radius a
  | _ => 0

def Local (t : T) : Prop :=
  ∀ {ρ σ n v}, radius t ≤ n → Agrees (ball n v) ρ σ → (t.den ρ v ↔ t.den σ v)

theorem descend (e : Edge v x) (h : Agrees (ball (n+1) v) ρ σ) :
    Agrees (ball n x) ρ σ := fun i z m => h i z (step e _ m)

theorem local_arr (l : Local a) (r : Local b)
    (u : radius a ≤ n) (w : radius b ≤ n) (h : Agrees (ball (n+1) f) ρ σ)
    (m : (T.arr a b).den ρ f) : (T.arr a b).den σ f := by
  refine ⟨m.1,fun x k => ?_⟩
  by_cases d : Diverges (.call f x)
  · obtain ⟨p,q⟩ := (Execution.diverges_iff ..).mp d
    exact ⟨p,fun y e => (q ⟨y,e⟩).elim⟩
  obtain ⟨p,q⟩ := m.2 x ((l u (descend (.arg m.1 d) h)).mpr k)
  exact ⟨p,fun y e => (r w (descend (.result x e) h)).mp (q y e)⟩

theorem locality (p : plain a) : Local a := by
  induction a <;> simp only [plain,fragment,Bool.and_eq_true] at p
  case iUnion => cases p.1.1
  case bot | lit => exact fun _ _ => Iff.rfl
  case var i => exact fun _ h => h i _ (center _ _)
  case neg _ ih => exact fun u h => not_congr (ih p u h)
  case meet _ _ ih jh =>
    intro _ _ n v u h
    obtain ⟨l,r⟩ := Nat.max_le.mp u
    exact and_congr (ih p.1 l h) (jh p.2 r h)
  case join _ _ ih jh =>
    intro _ _ n v u h
    obtain ⟨l,r⟩ := Nat.max_le.mp u
    exact or_congr (ih p.1 l h) (jh p.2 r h)
  case all _ ih =>
    intro ρ σ n v u h
    exact forall_congr' fun X => ih p (ρ := push X ρ) (σ := push X σ) u
      (by rintro (_|i) x m; exact Iff.rfl; exact h i x m)
  case prod _ _ ih jh =>
    intro ρ σ n v u h
    cases n with
    | zero => simp [radius] at u
    | succ n =>
      cases v <;> try rfl
      obtain ⟨l,r⟩ := Nat.max_le.mp (Nat.le_of_succ_le_succ u)
      exact and_congr (ih p.1 l (descend (.left _ _) h)) (jh p.2 r (descend (.right _ _) h))
  case arr _ _ ih jh =>
    intro ρ σ n v u h
    cases n with
    | zero => simp [radius] at u
    | succ n =>
      obtain ⟨l,r⟩ := Nat.max_le.mp (Nat.le_of_succ_le_succ u)
      exact ⟨local_arr (ih p.1) (jh p.2) l r h,
        local_arr (ih p.1) (jh p.2) l r (fun i z m => (h i z m).symm)⟩

end ProofSTT.Foundation.Boundary.Visibility
