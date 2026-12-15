import ProofSTT.Foundation.Universe.Sorts.Hierarchy

/-! Classical propositions as small types. A semantic proof point is
always the empty list. A checker still needs evidence of membership. -/
namespace ProofSTT.Foundation.Universe.Sorts
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u

variable {ρ : Env.{u}} {x y a b p q t r s f g : Term}
  {A B U : Subset.{u}} {v w : Obj.{u}} {i j k n : Nat}

theorem alternatives (h : A ⊑ one (runtime .nil)) : A = Ty.empty ∨ A = one (runtime .nil) := by
  by_cases k : A (runtime .nil)
  · exact Or.inr (Ty.ext h (by rintro _ rfl; exact k))
  · left
    exact Ty.ext (fun x u => k ((h x u : x = _) ▸ u)) (fun _ u => u.elim)

theorem prop_codes (ρ : Env.{u}) :
    eval ρ (sort 0) = eval ρ (.join (.box .bot) (.box truth)) := by
  rw [sort,eval_power,eval_truth,eval_join,eval_box,eval_box,eval_bot,eval_truth]
  apply Ty.ext
  · rintro x ⟨A,h,k⟩
    rcases alternatives h with rfl|rfl
    · exact Or.inl k
    · exact Or.inr k
  · rintro x (k|k)
    · exact ⟨_,fun _ u => u.elim,k⟩
    · exact ⟨_,Ty.refl _,k⟩

theorem distinct (ρ : Env.{u}) :
    ¬holds ρ (eqv (.box .bot) (.box truth)) := by
  rw [holds_eqv,eval_box,eval_box,eval_bot,eval_truth]
  intro h
  have e : Ty.empty = one (runtime.{u} .nil) := (box_equal IsSmall.bot).mp (by rw [h]; exact Ty.refl _)
  have no : Ty.empty (runtime.{u} .nil) := (congrFun e _).mpr rfl
  contradiction

theorem true_iff (h : holds ρ (hasSort p 0)) :
    holds ρ p ↔ eval ρ p = eval ρ truth :=
  ⟨fun m => Ty.ext ((at_zero ..).mp h) (Check.prove m),fun e => (congrFun e _).mpr rfl⟩

theorem as_proof (ρ : Env.{u}) (p : Term) :
    holds ρ (typed truth p) ↔ holds ρ p := by
  rw [typed,holds_both,holds_single,holds_inc,eval_truth,one_le]
  exact and_iff_right ⟨_,rfl⟩

theorem erase (h : holds ρ (hasSort p 0)) (d : holds ρ (typed t p)) :
    eval ρ t = eval ρ truth := by
  obtain ⟨v,e,k⟩ := holds_typed.mp d
  have eq : v = runtime .nil := (at_zero ..).mp h v k
  exact e.trans (congrArg one eq)

theorem proof_iff_true (h : holds ρ (hasSort p 0)) :
    holds ρ (typed t p) ↔ eval ρ t = eval ρ truth ∧ holds ρ p := by
  have k := as_proof ρ p
  rw [holds_typed] at k
  constructor
  · intro d
    have e := erase h d
    exact ⟨e,k.mp (by rw [← e]; exact holds_typed.mp d)⟩
  · rintro ⟨e,m⟩
    rw [holds_typed,e]; exact k.mpr m

theorem irrelevant (h : holds ρ (hasSort p 0)) (d : holds ρ (typed t p))
    (e : holds ρ (typed s p)) : holds ρ (eqv t s) :=
  (holds_eqv ..).mpr ((erase h d).trans (erase h e).symm)

theorem eliminate (h : holds ρ (hasSort p 0)) (d : holds ρ (typed t p))
    (e : holds ρ (typed s p)) (b : Term) :
    eval ρ (b.inst t) = eval ρ (b.inst s) := by
  rw [eval_inst,eval_inst,erase h d,erase h e]

theorem prop_ext (h : holds ρ (hasSort p 0)) (k : holds ρ (hasSort q 0)) :
    holds ρ (eqv p q) ↔ (holds ρ p ↔ holds ρ q) := by
  rw [holds_eqv]
  constructor
  · intro e; unfold holds; rw [e]
  · intro e
    apply Ty.ext
    · intro v m
      have u : v = runtime .nil := (at_zero ..).mp h v m
      subst v; exact e.mp m
    · intro v m
      have u : v = runtime .nil := (at_zero ..).mp k v m
      subst v; exact e.mpr m

theorem prop_ext_code (h : holds ρ (typed x (sort 0))) (k : holds ρ (typed y (sort 0))) :
    holds ρ (eqv x y) ↔ (holds ρ (readSet x) ↔ holds ρ (readSet y)) := by
  rw [← prop_ext (decode h) (decode k),holds_eqv,holds_eqv]
  constructor
  · intro e
    funext z; simp only [eval_readSet,e]
  · intro e
    calc
      _ = _ := (name_decode h).symm
      _ = _ := by rw [eval_box,e]; rfl
      _ = _ := name_decode k

end ProofSTT.Foundation.Universe.Sorts
