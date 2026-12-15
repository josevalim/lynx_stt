import ProofSTT.Foundation.Hierarchy.Proof.Instantiation.Dependent

/-!
Verified simultaneous substitution lifts from single instructions to
arbitrary open scripts. It preserves the order and number of rules,
even for scripts mixing structural, operational and dependent steps.
-/
namespace ProofSTT.Foundation.Hierarchy
open Term

namespace Instantiation
namespace Change

def rewrite (m : Change) : Rule → Rule
  | .order r => .order (m.order r)
  | .bind r => .bind (m.binder r)
  | .bridge r => .bridge (m.bridge r)
  | .calculate r => .calculate (m.calculation r)
  | .map i j r => .map i j (m.map r)
  | .pair i j r => .pair i j (m.pair r)

def children (m : Change) : Rule → List Change
  | .order r => m.orderKids r
  | .bind r => m.binderKids r
  | .bridge r => m.bridgeKids r
  | .calculate r => m.calculationKids r
  | .map _ _ r => m.mapKids r
  | .pair _ _ r => m.pairKids r

theorem preserves (m : Change) (r : Rule) :
    Preserves m r.step (m.rewrite r).step (m.children r) := by
  cases r with
  | order r => exact m.order_ok r
  | bind r => exact m.binder_ok r
  | bridge r => exact m.bridge_ok r
  | calculate r => exact m.calculation_ok r
  | map i j r => exact m.map_ok i j r
  | pair i j r => exact m.pair_ok i j r

end Change

def translate : List Change → List Rule → List Rule
  | m::ms, r::rs => m.rewrite r :: translate (m.children r ++ ms) rs
  | _, rs => rs

@[simp] theorem length (ms : List Change) (rs : List Rule) :
    (translate ms rs).length = rs.length := by
  induction rs generalizing ms with
  | nil => cases ms <;> rfl
  | cons r rs ih => cases ms <;> simp [translate,ih]

theorem translates {ms : List Change} {rs : List Rule} {gs hs : List Goal}
    (h : Stack ms gs hs) (p : replay rs gs) : replay (translate ms rs) hs := by
  induction rs generalizing gs hs ms with
  | nil => cases h <;> first | rfl | contradiction
  | cons r rs ih =>
    cases h with
    | nil => contradiction
    | @cons Γ Δ Θ Ξ m ms gs hs i a b f t =>
      simp only [replay,Bool.and_eq_true] at p
      obtain ⟨s,p⟩ := p
      split at p <;> try contradiction
      rename_i ps e
      obtain ⟨qs,u,v⟩ := m.preserves r f e
      simp only [translate,replay,f.sorted s,u]
      exact ih (v.append t) p

end Instantiation

namespace Derivation
open Instantiation
variable {Γ Θ : Scope} {Δ Ξ : Context} {i j : Nat} {a b d : Term}

/-- Simultaneous substitution, permitting any reindexing of the
assumptions which preserves their substituted endpoints. -/
def instantiateIn (q : Derivation Γ Δ i a b) {m : Change} (f : Fits m Γ Δ Θ Ξ) :
    Derivation Θ Ξ i (a.bind m.σ) (b.bind m.σ) :=
  ⟨translate [m] q.code,translates (f.one i a b) q.checked⟩

theorem instantiate_length (q : Derivation Γ Δ i a b) {m : Change} (f : Fits m Γ Δ Θ Ξ) :
    (q.instantiateIn f).code.length = q.code.length := length ..

/-- Add a new assumption. -/
def insert (q : Derivation Γ Δ i a b) (s : d.valid Γ j) {e : Term} (t : e.valid Γ j) :
    Derivation Γ (⟨j,d,e⟩::Δ) i a b := by
  let m := Change.mk Term.var Nat.succ
  have f : Fits m Γ Δ Γ (⟨j,d,e⟩::Δ) := by
    refine ⟨fun n k h => by simp [m,valid,h],?_,fun w => w.cons s t⟩
    intro n c h
    change Δ[n]? = some (c.subst Term.var)
    simp [h,Claim.subst]
  exact (q.instantiateIn f).convert (bind_id a) (bind_id b)

/-- Add a free type variable. -/
def shift (q : Derivation Γ Δ i a b) (j : Nat) :
    Derivation (j::Γ) (liftCtx Δ) i a.up b.up := by
  let m := Change.mk (Term.var ∘ Nat.succ) id
  have f : Fits m Γ Δ (j::Γ) (liftCtx Δ) := by
    refine ⟨fun n k h => by simp [m,valid,h],?_,fun w => w.lift j⟩
    intro n c h
    simp [liftCtx,m,h,Claim.subst,Claim.up,Term.up,← bind_rename]
  exact (q.instantiateIn f).convert
    (by simp [m,Term.up,← bind_rename]) (by simp [m,Term.up,← bind_rename])

/-- Add a new dependent value variable. -/
def weaken (q : Derivation Γ Δ i a b) (s : d.valid Γ j) :
    Derivation (j::Γ) (extend Δ j d) i a.up b.up :=
  let v := valid_here Γ j
  ((q.shift j).insert v (valid_up s _)).insert (a := a.up) (d := truth) rfl (valid_single v)

def weakenTerm (u : Proof Γ Δ (typed i a b)) (s : d.valid Γ j) :
    Proof (j::Γ) (extend Δ j d) (typed i a.up b.up) :=
  (u.weaken s).convert rfl (up_typed ..)

end Derivation
end ProofSTT.Foundation.Hierarchy
