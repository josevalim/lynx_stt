import ProofSTT.Foundation.Universe.Quotients.Laws

/-! Dependent quotient elimination requires the branch to respect
the generating edges. Agreement then extends to every finite zigzag. -/
namespace ProofSTT.Foundation.Universe.Quotients
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u

variable {ρ : Env.{u}} {x y a b p q t r s f g d z : Term}
  {A B U R S : Subset.{u}} {v w l z₀ : Obj.{u}} {i j k n : Nat}

theorem respects_iff (ρ : Env.{u}) (a r t : Term) :
    holds ρ (respects a r t) ↔
      ∀ v w, eval ρ a v → eval ρ a w → eval ρ r (node v w) → family ρ t v = family ρ t w := by
  simp only [respects,holds_every,holds_imp,holds_inc,holds_eqv,eval_prod,eval_up,
    eval_under,eval_var,push,product_one,one_le,family]
  exact ⟨fun h x y p q => h x p y q,fun h x p y q => h x y p q⟩

theorem congr (c : holds ρ (respects a r t))
    (h : Link (eval ρ a) (eval ρ r) v w) : family ρ t v = family ρ t w := by
  induction h with
  | refl => rfl
  | edge p q k => exact (respects_iff ..).mp c _ _ p q k
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

theorem reduction (c : holds ρ (respects a r t)) (k : eval ρ a v)
    (e : eval ρ q = one w) (g : boxes (Link (eval ρ a) (eval ρ r) v) w) :
    eval ρ (descend q t) = family ρ t v := by
  funext y
  rw [descend,eval_union,read_one _ e,contents_eq g]
  apply propext
  refine ⟨?_,fun h => ⟨v,.refl k,h⟩⟩
  rintro ⟨l,p,m⟩
  exact (congrFun (congr c p) _).mpr m

theorem beta (d : IsSmall (eval ρ a)) (c : holds ρ (respects a r t))
    (h : holds ρ (typed x a)) :
    holds ρ (eqv (descend (rep a r x) t) (t.inst x)) := by
  obtain ⟨v,e,k⟩ := holds_typed.mp h
  have g : IsSmall (Link (eval ρ a) (eval ρ r) v) := d.sub Link.sub
  rw [holds_eqv,eval_inst,e]
  exact reduction c k ((eval_rep e k _).trans (boxed g.witness)) g.witness

/-- Return a representative in the proof. The expression itself need
not select one, and the theorem also handles an empty quotient. -/
theorem casesOf (h : holds ρ (typed q (quotient a r))) :
    ∃ v, eval ρ a v ∧ eval ρ q = family ρ (rep a.up r.up (.var 0)) v := by
  obtain ⟨w,e,j⟩ := holds_typed.mp h
  obtain ⟨v,k,g⟩ := (eval_quotient ..).mp j
  exact ⟨v,k,e.trans ((eval_local k r).trans (boxed g)).symm⟩

def atRep (a r b : Term) := b.under.inst (rep a.up r.up (.var 0))

theorem at_rep (h : eval ρ q = family ρ (rep a.up r.up (.var 0)) v) (b : Term) :
    eval ρ (b.inst q) = family ρ (atRep a r b) v := by
  rw [eval_inst,h,family,atRep,family,eval_inst,eval_under]

theorem elim (c : holds ρ (respects a r t)) (h : holds ρ (typed q (quotient a r)))
    (d : ∀ v, eval ρ a v → holds (push (one v) ρ) (typed t (atRep a r b))) :
    holds ρ (typed (descend q t) (b.inst q)) := by
  obtain ⟨w,e,j⟩ := holds_typed.mp h
  obtain ⟨v,k,g⟩ := (eval_quotient ..).mp j
  rw [holds_typed,reduction c k e g,at_rep (a := a) (r := r)
    (v := v) (e.trans ((eval_local k r).trans (boxed g)).symm)]
  exact holds_typed.mp (d v k)

theorem induction (d : ∀ v, eval ρ a v → holds (push (one v) ρ) (atRep a r p)) :
    holds ρ (every (quotient a r) p) := by
  rw [holds_every]
  intro w j
  obtain ⟨v,k,g⟩ := (eval_quotient ..).mp j
  have h := d v k
  unfold holds at h ⊢
  rw [atRep,eval_inst,eval_under] at h
  have e : family ρ (rep a.up r.up (.var 0)) v = one w := (eval_local k r).trans (boxed g)
  unfold family at e
  rwa [e] at h

/-- A representative computation factors through the quotient iff it
respects the generators. Any two such computations agree on the image. -/
def Factors (ρ : Env.{u}) (a r t p : Term) :=
  ∀ v, eval ρ a v → eval (push (family ρ (rep a.up r.up (.var 0)) v) ρ) p = family ρ t v

theorem factor_iff (d : IsSmall (eval ρ a)) (r t) :
    (∃ p : Term, Factors ρ a r t p) ↔ holds ρ (respects a r t) := by
  constructor
  · rintro ⟨p,h⟩
    rw [respects_iff]
    intro v w k l e
    rw [← h v k,← h w l,eval_local k,eval_local l,(Link.edge k l e).same]
  · intro c
    refine ⟨descend (.var 0) t.under,?_⟩
    intro v m
    have j : IsSmall (Link (eval ρ a) (eval ρ r) v) := d.sub Link.sub
    rw [eval_local m,boxed j.witness]
    funext y
    rw [descend,eval_union,read_one (push (one j.code) ρ) (z := .var 0) (x := j.code) rfl,j.decode]
    apply propext
    simp only [eval_under]
    exact ⟨by rintro ⟨_,q,e⟩; exact (congrFun (congr c q) y).mpr e,fun h => ⟨v,.refl m,h⟩⟩

theorem unique (p₁ : Factors ρ a r t p) (p₂ : Factors ρ a r t q)
    (k : eval ρ (quotient a r) v) : family ρ p v = family ρ q v := by
  obtain ⟨x,m,h⟩ := (eval_quotient ..).mp k
  have e := (p₁ x m).trans (p₂ x m).symm
  rw [eval_local m,boxed h] at e
  exact e

end ProofSTT.Foundation.Universe.Quotients
