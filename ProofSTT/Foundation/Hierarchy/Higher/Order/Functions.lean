import ProofSTT.Foundation.Hierarchy.Higher.Order.Values

/-!
Extensional tables for curried functions. Each lambda binds a *set*
representing the input. Its key is the input itself at ground type,
or its box for a higher-order argument. Output sets are written row by
row, with no extra box for currying.
-/
namespace ProofSTT.Foundation.Hierarchy.Higher.Kind
open Term Ty

def invoke (a b : Kind) (f x : Term) :=
  (output a b).back (fiber (fn a b).cost f ((input a b).send (a.key x)))

def abstractAt (a b : Kind) (guard body : Term) := ex a.cost
  (select guard (.prod ((input a b).send (a.key (.var 0))) ((output a b).send body)))

def allAt (a : Kind) (guard p : Term) := everyType a.cost (imp guard p)

def accepts : Kind → Term → Term
  | .num => fun t => typed 0 t numbers
  | .prop => fun t => typed 0 t bits
  | .fn a b => fun g =>
    let t := invoke a b g.up (.var 0)
    let guard := accepts a (.var 0)
    .meet (eqv (fn a b).cost g (abstractAt a b guard t)) (allAt a guard (accepts b t))

variable {a b : Kind} (ρ : Assignment)

theorem invoke_eval {g t : Term} {f : a.meaning → b.meaning} {x : a.meaning}
    (l : eval ρ (fn a b).cost g = (fn a b).image f) (r : eval ρ a.cost t = a.image x) :
    eval ρ b.cost (invoke a b g t) = b.image (f x) := by
  let v := output a b
  let u := input a b
  let σ := add (b.image (f x)) ρ
  have e : eval ρ (fn a b).cost (fiber (fn a b).cost g (u.send (a.key t))) =
      eval σ (fn a b).cost (v.send (.var 0)) := by
    funext z; apply propext
    rw [eval_fiber _ _ _ _ _ (u.singleton _ _ (key_eval _ r)),l,v.image,eval_var]
    simp only [σ,add_here]
    constructor
    · rintro ⟨y,w,h,m⟩
      obtain ⟨s,rfl⟩ := (node_inj ..).mp h
      cases a.arg_inj (u.inj s)
      exact ⟨w,m,rfl⟩
    · rintro ⟨w,m,rfl⟩; exact ⟨x,w,rfl,m⟩
  exact (v.back_congr _ e).trans ((v.recover σ (.var 0)).trans (add_here ..))

theorem allAt_eval {guard p : Term} (h : ∀ X : SetAt a.cost,
    holds (add X ρ) guard ↔ ∃ x, X = a.image x) :
    holds ρ (allAt a guard p) ↔ ∀ x, holds (add (a.image x) ρ) p := by
  simp only [allAt,holds_everyType,holds_imp,h]
  constructor
  · exact fun d x => d _ ⟨x,rfl⟩
  · rintro d _ ⟨x,rfl⟩; exact d x

theorem abstract_eval {guard t : Term} (h : ∀ X : SetAt a.cost,
    holds (add X ρ) guard ↔ ∃ x, X = a.image x) (f : a.meaning → b.meaning)
    (p : ∀ x, eval (add (a.image x) ρ) b.cost t = b.image (f x)) :
    eval ρ (fn a b).cost (abstractAt a b guard t) = (fn a b).image f := by
  let u := input a b
  let v := output a b
  have row (x : a.meaning) (z : Domain (fn a b).cost) :
      eval (add (a.image x) ρ) (fn a b).cost
        (.prod (u.send (a.key (.var 0))) (v.send t)) z ↔
      ∃ y, z = node _ (u.point (a.arg x)) (v.point y) ∧ b.image (f x) y := by
    rw [eval_prod,u.singleton _ _ (key_eval _ (x := x) (by simp))]
    constructor
    · rintro ⟨_,w,e,rfl,s⟩
      obtain ⟨y,q,rfl⟩ := (v.image ..).mp s
      exact ⟨y,e,by rwa [← p x]⟩
    · rintro ⟨y,rfl,s⟩
      exact ⟨_,_,rfl,rfl,(v.image ..).mpr ⟨y,by rwa [p x],rfl⟩⟩
  funext z; apply propext
  simp only [abstractAt,eval_ex,eval_select,h]
  constructor
  · rintro ⟨_,⟨x,rfl⟩,s⟩; exact ⟨x,(row x z).mp s⟩
  · rintro ⟨x,s⟩; exact ⟨_,⟨x,rfl⟩,(row x z).mpr s⟩

theorem accepts_iff (a : Kind) (t : Term) :
    holds ρ (a.accepts t) ↔ ∃ x, eval ρ a.cost t = a.image x := by
  induction a generalizing ρ t with
  | num =>
    rw [accepts,holds_typed]
    simp only [nats.full]
    constructor
    · rintro ⟨_,e,x,rfl⟩; exact ⟨x,e⟩
    · rintro ⟨x,e⟩; exact ⟨_,e,x,rfl⟩
  | prop =>
    rw [accepts,holds_typed]
    simp only [props.full]
    constructor
    · rintro ⟨_,e,x,rfl⟩; exact ⟨x,e⟩
    · rintro ⟨x,e⟩; exact ⟨_,e,x,rfl⟩
  | fn a b l r =>
    let q := invoke a b t.up (.var 0)
    have h (X : SetAt a.cost) : holds (add X ρ) (a.accepts (.var 0)) ↔ ∃ x, X = a.image x := by
      rw [l,eval_var,add_here]
    rw [accepts,holds_meet,holds_eqv,allAt_eval ρ h]
    constructor
    · rintro ⟨eq,values⟩
      have m (x) := (r (add (a.image x) ρ) q).mp (values x)
      let f := fun x => Classical.choose (m x)
      exact ⟨f,eq.trans (abstract_eval ρ h f (fun x => Classical.choose_spec (m x)))⟩
    · rintro ⟨f,e⟩
      have d (x) : eval (add (a.image x) ρ) b.cost q = b.image (f x) :=
        invoke_eval _ (by rw [eval_up,e]) (by simp)
      exact ⟨e.trans (abstract_eval ρ h f d).symm,fun x => (r _ _).mpr ⟨f x,d x⟩⟩

theorem gate (a : Kind) (X : SetAt a.cost) :
    holds (add X ρ) (a.accepts (.var 0)) ↔ ∃ x, X = a.image x := by
  rw [accepts_iff,eval_var,add_here]

end ProofSTT.Foundation.Hierarchy.Higher.Kind
