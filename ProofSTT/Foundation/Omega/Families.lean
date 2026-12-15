import ProofSTT.Foundation.Omega.Computation
import ProofSTT.Foundation.Omega.Size

/-!
A family with one type at every finite level can be quantified over
in the algebra as a relation. There is no assignment of one limit value
to each such family. The non-enumerability statement itself is closed
object syntax.
-/
namespace ProofSTT.Foundation.Omega.Families
open Ty Term
open Hierarchy (Slot SetAt)

def familyGraph (F : Slot) : Subset := fun v =>
  ∃ i, v = .pair (num i) (.box i (F i))

theorem row (F : Slot) (i : Nat) (x : Obj) :
    familyGraph F (.pair (num i) x) ↔ x = .box i (F i) := by
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨p,q⟩ := Obj.pair.inj h
    obtain rfl := num_eq.mp p
    exact q
  · exact fun h => ⟨i,congrArg (Obj.pair _) h⟩

theorem injective : Function.Injective familyGraph := by
  intro F G h
  funext i
  have e : Obj.box i (F i) = .box i (G i) := (row ..).mp (by rw [← h]; exact ⟨i,rfl⟩)
  exact eq_of_heq (Obj.box.inj e).2

def entries := Term.iUnion numbers (.prod (.var 0) (universeAt (rankAt (.var 0))))
def isFamily (r : Term) := Term.meet (inc r entries) (every numbers
  (typed (fiber r.up (.var 0)) (universeAt (rankAt (.var 0)))))

theorem entries_iff (ρ v) :
    eval ρ entries v ↔ ∃ i, ∃ X : SetAt i, v = .pair (num i) (.box i X) := by
  rw [entries,eval_union]
  have at_i (i : Nat) (x) : eval (push (one (num i)) ρ) (universeAt (rankAt (.var 0))) x ↔
      ∃ X : SetAt i, x = .box i X := universe_iff (rank_eq rfl) x
  constructor
  · rintro ⟨n,k,t⟩
    obtain ⟨i,rfl⟩ := (eval_numbers ..).mp k
    cases v <;> try contradiction
    obtain ⟨rfl,p⟩ := t
    obtain ⟨X,rfl⟩ := (at_i ..).mp p
    exact ⟨_,X,rfl⟩
  · rintro ⟨i,X,rfl⟩
    exact ⟨_,(eval_numbers ..).mpr ⟨i,rfl⟩,rfl,(at_i ..).mpr ⟨X,rfl⟩⟩

theorem row_iff (ρ r i) :
    holds (push (one (num i)) ρ) (typed (fiber r.up (.var 0)) (universeAt (rankAt (.var 0)))) ↔
      ∃ X : SetAt i, ∀ x, eval ρ r (.pair (num i) x) ↔ x = .box i X := by
  let σ := push (one (num i)) ρ
  have e : eval σ (fiber r.up (.var 0)) = (fun x => eval ρ r (.pair (num i) x)) := by
    funext x; apply propext; rw [eval_fiber _ _ _ (u := num i) rfl]
    exact (congrFun (eval_up ..) _).to_iff
  rw [holds_typed,e]
  constructor
  · rintro ⟨z,k,m⟩
    obtain ⟨X,rfl⟩ := (universe_iff (rank_eq (i := i) rfl) z).mp m
    exact ⟨X,fun x => (congrFun k x).to_iff⟩
  · rintro ⟨X,k⟩
    exact ⟨_,funext fun x => propext (k x),(universe_iff (rank_eq (i := i) rfl) _).mpr ⟨X,rfl⟩⟩

theorem family_iff (ρ r) : holds ρ (isFamily r) ↔ ∃ F, eval ρ r = familyGraph F := by
  simp only [isFamily,holds_both,holds_inc,holds_numbers,row_iff]
  constructor
  · rintro ⟨b,h⟩
    let F (i) := Classical.choose (h i)
    have k (i x) : eval ρ r (.pair (num i) x) ↔ x = .box i (F i) := Classical.choose_spec (h i) _
    refine ⟨F,Ty.ext ?_ ?_⟩
    · intro v m
      obtain ⟨i,X,rfl⟩ := (entries_iff ..).mp (b v m)
      exact (row ..).mpr ((k i _).mp m)
    · rintro _ ⟨i,rfl⟩; exact (k ..).mpr rfl
  · rintro ⟨F,k⟩
    rw [k]
    exact ⟨by rintro _ ⟨i,rfl⟩; exact (entries_iff ..).mpr ⟨i,F i,rfl⟩,
      fun i => ⟨_,row F i⟩⟩

def everyFamily (p : Term) := everyType (imp (isFamily (.var 0)) p)
def someFamily (p : Term) := ex (.meet (isFamily (.var 0)) p)

theorem every_iff (ρ p) :
    holds ρ (everyFamily p) ↔ ∀ F, holds (push (familyGraph F) ρ) p := by
  simp [everyFamily,holds_type,holds_imp,family_iff,eval_var,push]

theorem some_iff (ρ p) :
    holds ρ (someFamily p) ↔ ∃ F, holds (push (familyGraph F) ρ) p := by
  have exists_iff (b) : holds ρ (ex b) ↔ ∃ A, holds (push A ρ) b := eval_ex ..
  simp only [someFamily,exists_iff,holds_both,family_iff,eval_var,push]
  constructor
  · rintro ⟨_,⟨F,rfl⟩,m⟩; exact ⟨F,m⟩
  · rintro ⟨F,m⟩; exact ⟨_,⟨F,rfl⟩,m⟩

theorem omitted (r : Obj → Subset) : ∃ F, ∀ x, familyGraph F ≠ r x := by
  apply Classical.byContradiction; intro bad
  have cover (F : Slot) : ∃ x, familyGraph F = r x := by
    exact Classical.byContradiction fun k => bad ⟨F,fun x u => k ⟨x,u⟩⟩
  let f (F : Slot) := Classical.choose (cover F)
  have e (F) : familyGraph F = r (f F) := Classical.choose_spec (cover F)
  exact Size.no_injection f fun {F G} k => injective ((e F).trans ((congrArg r k).trans (e G).symm))

def claim := everyType (someFamily (every top
  (notP (eqv (.var 1) (fiber (.var 2) (.var 0))))))

theorem valid_claim : claim.valid 0 := by decide +kernel

theorem separation (ρ : Env) : holds ρ claim := by
  rw [claim,holds_type]
  intro R
  rw [some_iff]
  obtain ⟨F,h⟩ := omitted (fun x y => R (.pair x y))
  refine ⟨F,(holds_every ..).mpr ?_⟩
  intro x _
  rw [holds_not,holds_eqv,eval_var,push,push]
  intro k; apply h x
  rw [k]
  exact funext fun y => propext (eval_fiber _ _ _ (u := x) rfl)

end ProofSTT.Foundation.Omega.Families
