import ProofSTT.Algebra.Upper
import ProofSTT.Algebra.Kernel

/-!
Countability and diagonal limits. The no-decoder theorem is stronger than
a cardinality argument about powersets. It already rules out a single
*definable* relation covering every closed expression in this grammar.
-/
namespace ProofSTT.Algebra.Limits
open Ty

/-- A concrete, injective coding. All the quotes are themselves nameable. -/
def quote : T → Val
  | .bot => .atom "bottom"
  | .nil => .atom "nil"
  | .atom a => .cons (.atom "atom") (.atom a)
  | .lam b => .cons (.atom "lambda") (.closure b [])
  | .var i => .cons (.atom "var") (T.encode i)
  | .join a b => .cons (.atom "join") (.cons (quote a) (quote b))
  | .meet a b => .cons (.atom "meet") (.cons (quote a) (quote b))
  | .neg a => .cons (.atom "neg") (quote a)
  | .prod a b => .cons (.atom "prod") (.cons (quote a) (quote b))
  | .arr a b => .cons (.atom "arr") (.cons (quote a) (quote b))
  | .all b => .cons (.atom "all") (quote b)

def name : T → T
  | .bot => .atom "bottom"
  | .nil => .atom "nil"
  | .atom a => .prod (.atom "atom") (.atom a)
  | .lam b => .prod (.atom "lambda") (.lam b)
  | .var i => .prod (.atom "var") (T.numeral i)
  | .join a b => .prod (.atom "join") (.prod (name a) (name b))
  | .meet a b => .prod (.atom "meet") (.prod (name a) (name b))
  | .neg a => .prod (.atom "neg") (name a)
  | .prod a b => .prod (.atom "prod") (.prod (name a) (name b))
  | .arr a b => .prod (.atom "arr") (.prod (name a) (name b))
  | .all b => .prod (.atom "all") (name b)

theorem quote_inj (a b : T) : quote a = quote b ↔ a = b := by
  have n (i j) : T.encode i = T.encode j ↔ i = j := ⟨Vector.injective,congrArg _⟩
  induction a generalizing b <;> cases b <;> simp [quote, *]

theorem name_closed (a : T) : (name a).scopedAt 0 := by
  have n (i) : (T.numeral i).scopedAt 0 := by
    induction i <;> simp [T.numeral,T.succ,T.scopedAt, *]
  induction a <;> simp [name,T.scopedAt, *]

theorem name_den (ρ : Model) (a : T) : (name a).den ρ = one (quote a) := by
  have pair_eq {x y : Val} {l r : T} (p : l.den ρ = one x) (q : r.den ρ = one y) :
      (T.prod l r).den ρ = one (.cons x y) := by
    change pair (l.den ρ) (r.den ρ) = _
    rw [p,q,T.pair_one]
  induction a with
  | bot | nil => rfl
  | atom | lam => exact pair_eq rfl rfl
  | var i => exact pair_eq rfl (T.numeral_den _ _)
  | neg _ h | all _ h => exact pair_eq rfl h
  | join _ _ i j | meet _ _ i j | prod _ _ i j | arr _ _ i j =>
    exact pair_eq rfl (pair_eq i j)

/-- Full set quantification ranges over genuinely more sets than the
denotations of all finite expressions in any fixed environment. -/
theorem missing_set (ρ : Model) : ∃ A : SetV, ∀ t : T, t.den ρ ≠ A := by
  let A : SetV := fun v => ∃ t, v = quote t ∧ ¬ t.den ρ v
  refine ⟨A,fun t e => ?_⟩
  have h : ¬ t.den ρ (quote t) := by
    intro m
    have k : A (quote t) := e ▸ m
    obtain ⟨s,w,n⟩ := k
    cases (quote_inj _ _).mp w
    exact n m
  exact h ((congrFun e _).mpr ⟨t,rfl,h⟩)

def anti (r : T) : T :=
  T.collect (.neg (T.inc (.prod (.var 0) (.var 0)) r.up))

theorem anti_closed {r : T} (h : r.scopedAt 0) : (anti r).scopedAt 0 := by
  have k := T.scoped_up h
  simp [anti,T.collect,T.someVal,T.ex,T.bounded,T.single,T.inc,T.top,T.scopedAt,T.up,T.rename]
  exact k

theorem anti_iff (ρ : Model) (r : T) (v : Val) :
    (anti r).den ρ v ↔ ¬ r.den ρ (.cons v v) := by
  rw [anti,T.den_collect,T.den_neg,T.den_inc,T.den_up]
  change (¬ pair (one v) (one v) ⊑ r.den ρ) ↔ _
  rw [T.pair_one,T.one_sub]

/-- Every closed relation misses an explicitly constructed closed type,
regardless of what convention is used for codes. -/
theorem no_self_universe (ρ : Model) {r : T} (h : r.scopedAt 0) :
    ∃ a : T, a.scopedAt 0 ∧ ∀ c, Cantor.row (r.den ρ) c ≠ a.den ρ := by
  refine ⟨anti r,anti_closed h,?_⟩
  intro c e
  have p := anti_iff ρ r c
  rw [← e] at p
  exact (fun n => n (p.mpr n)) (fun k => p.mp k k)

/-- Even the diagonal fragment of a universal membership test is impossible. -/
theorem no_truth (ρ : Model) {test : T} (h : test.scopedAt 0) :
    ¬ ∀ a : T, a.scopedAt 0 → (test.den ρ (quote a) ↔ a.den ρ (quote a)) := by
  intro t
  have p := t (.neg test) h
  exact (fun n => n (p.mpr n)) (fun k => p.mp k k)

def Provable (a : T) : Prop := ∃ rs, Certificate.check ⟨name a,a,rs⟩ = true

theorem provable_sound {a : T} (p : Provable a) (ρ : Model) : a.den ρ (quote a) := by
  obtain ⟨rs,h⟩ := p
  have q : (name a).den ρ (quote a) := by rw [name_den]; rfl
  exact Certificate.sound h ρ _ q

/-- Conditional diagonal argument. Its hypothesis concerns representation of
the *proof relation*. We do not assume or postulate that hypothesis. -/
theorem if_provability_represented (ρ : Model) {test : T} (h : test.scopedAt 0)
    (captures : ∀ a : T, a.scopedAt 0 → (test.den ρ (quote a) ↔ Provable a)) :
    ¬ Provable (.neg test) ∧ Upper.ValidInclusion (name (.neg test)) (.neg test) := by
  have k := captures (.neg test) h
  have no : ¬ Provable (.neg test) := fun p => provable_sound p ρ (k.mpr p)
  refine ⟨no,fun σ => ?_⟩
  rw [name_den,T.one_sub,T.den_neg]
  have e : test.den σ = test.den ρ := T.closed_eval h (by intros; omega) _
  rw [e]
  exact fun m => no (k.mp m)

end ProofSTT.Algebra.Limits
