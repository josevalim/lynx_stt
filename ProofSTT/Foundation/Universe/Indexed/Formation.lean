import ProofSTT.Foundation.Universe.Indexed.Dispatch

/-! Formation evidence includes the index type, fields, result,
recursive position type and index requested at each position. -/
namespace ProofSTT.Foundation.Universe.Indexed
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u


variable {ρ : Env.{u}} {x y a b c p q t r s f g z : Term} {v w l i j o m F G : Obj.{u}}
  {d : Decl} {k k' : Constructor} {bs : List Branch} {n : Nat} {u₀ : Term}

def Constructor.spec (d : Decl) (u₀ : Term) (k : Constructor) :=
  Term.meet (named u₀ k.fields) (every k.fields
    (.meet (typed k.result d.indices.up) (.meet (named u₀.up k.arity)
      (every k.arity (typed k.request d.indices.up.up)))))

def Decl.spec (u₀ : Term) (d : Decl) :=
  Term.meet (closedTy u₀) (.meet (named u₀ d.indices)
    (d.constructors.foldr (fun k t => .meet (Constructor.spec d u₀ k) t) truth))

structure Admitted (ρ : Env.{u}) (d : Decl) (u₀ : Term) : Prop where
  closed : Closed (eval ρ u₀)
  index : InU (eval ρ u₀) (eval ρ d.indices)
  fields : ∀ k ∈ d.constructors, InU (eval ρ u₀) (eval ρ k.fields)
  result : ∀ k ∈ d.constructors, ∀ v, eval ρ k.fields v →
    ∃ i, family ρ k.result v = one i ∧ eval ρ d.indices i
  arity : ∀ k ∈ d.constructors, ∀ v, eval ρ k.fields v →
    InU (eval ρ u₀) (family ρ k.arity v)
  request : ∀ k ∈ d.constructors, ∀ v, eval ρ k.fields v → ∀ j, family ρ k.arity v j →
    ∃ i, condition ρ k.request v j = one i ∧ eval ρ d.indices i

theorem conjunction (ρ : Env.{u}) (ks : List Constructor) (f : Constructor → Term) :
    holds ρ (ks.foldr (fun k t => .meet (f k) t) truth) ↔ ∀ k ∈ ks, holds ρ (f k) := by
  induction ks with
  | nil => exact ⟨fun _ _ h => (List.not_mem_nil h).elim,fun _ => rfl⟩
  | cons k ks ih => simp [holds_both,ih]

theorem spec_iff (ρ : Env.{u}) (d u₀) : holds ρ (Decl.spec u₀ d) ↔ Admitted ρ d u₀ := by
  simp only [Decl.spec,holds_both,holds_closed,holds_named,conjunction,Constructor.spec,
    holds_every,holds_typed,eval_up]
  constructor
  · rintro ⟨c,i,h⟩
    exact ⟨c,i,fun k p => (h k p).1,fun k p v m => ((h k p).2 v m).1,
      fun k p v m => ((h k p).2 v m).2.1,fun k p v m => ((h k p).2 v m).2.2⟩
  · intro h
    exact ⟨h.closed,h.index,fun k p => ⟨h.fields k p,fun v m =>
      ⟨h.result k p v m,h.arity k p v m,h.request k p v m⟩⟩⟩

namespace Admitted

theorem space (h : Admitted ρ d u₀) (m : k ∈ d.constructors) :
    InU (eval ρ u₀) (eval ρ k.space) := by
  have tag : InU (eval ρ u₀) (one (runtime (.atom k.tag))) :=
    h.closed.point h.closed.base ⟨_,trivial,rfl⟩
  apply h.closed.down (h.closed.prod h.index (h.closed.prod tag (h.fields k m)))
  intro z q
  obtain ⟨v,p,t⟩ := q
  obtain ⟨i,e,f⟩ := h.result k m v p
  have r : z = mark k i v := (congrFun (label_at e) z).mp t
  rw [r]
  exact at_node.mpr ⟨f,at_node.mpr ⟨rfl,p⟩⟩

theorem labels (h : Admitted ρ d u₀) : InU (eval ρ u₀) (eval ρ d.labels) := by
  suffices v : ∀ ks : List Constructor, ks ⊆ d.constructors →
      InU (eval ρ u₀) (eval ρ (alternatives Constructor.space ks)) from v _ (fun _ p => p)
  intro ks
  induction ks with
  | nil => exact fun _ => h.closed.bot
  | cons k ks ih =>
    intro p
    exact h.closed.join (h.space (p List.mem_cons_self)) (ih (fun _ q => p (List.mem_cons_of_mem _ q)))

theorem ports (h : Admitted ρ d u₀) (ok : d.valid n) (l) (m : eval ρ d.labels l) :
    InU (eval ρ u₀) (family ρ d.ports l) := by
  obtain ⟨k,w,v,q,i,_,rfl⟩ := (eval_labels ..).mp m
  rw [eval_ports ok w]
  exact h.arity k w v q

theorem all (h : Admitted ρ d u₀) (ok : d.valid n) :
    InU (eval ρ u₀) (eval ρ d.all) := by
  rw [Decl.all,eval_data]
  exact formation h.closed h.labels (h.ports ok)

theorem atIndex (h : Admitted ρ d u₀) (ok : d.valid n) (x : Term) :
    InU (eval ρ u₀) (eval ρ (d.atIndex x)) :=
  h.closed.down (h.all ok) (fun _ p => p.1)

end Admitted

end ProofSTT.Foundation.Universe.Indexed
