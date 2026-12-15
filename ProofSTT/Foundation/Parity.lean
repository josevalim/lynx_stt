import ProofSTT.Foundation.FixedProof
import ProofSTT.Foundation.LocalNumbers

/-!
Product elimination and a concrete numerical separation. All parity
inclusions below compile to ordinary finite proof streams. Only the
semantic characterization at an arbitrary numeral uses Lean induction.
-/
namespace ProofSTT.Foundation
open T

namespace D
variable {Γ : Context} {a b c d : T}

def unpack (u : D (extend (extend Γ a) b.up) (.prod (.var 1) (.var 0)) c.up.up) :
    D Γ (.prod a b) c := one (.bind .unpack) u rfl

def nilApart : D Γ nil (.neg (.prod a b)) := close (.order .apart) rfl

def tailApart (u : D Γ a (.neg b)) : D Γ (.prod c a) (.neg (.prod d b)) :=
  one (.order (.prodApart false)) u rfl

/-- A case split on the second component. In the counterexample branch
the fresh value must be the same as the tail, by singleton uniqueness. -/
def prodCases (l : D Γ (.prod a b) d) (r : D Γ (.prod a c) d) :
    D Γ (.prod a (.join b c)) d := by
  apply trans _ (casesOnJoin l r)
  apply unpack
  apply split (.var 0) b.up.up
  · exact ((hyp 4).prod (hyp 0)).inl
  · let Δ := extend (extend (extend Γ a)
      (T.join b c).up) (diff (.var 0) b.up.up)
    have k : D Δ (.var 1) (.neg b.up.up.up) :=
      (unique (hyp 2) (hyp 0) ((hyp 1).projectL)).trans (hyp 1).projectR
    have e : D Δ (.var 1) c.up.up.up :=
      ((hyp 3).both k).trans
        (law (.meet (.join (.var 0) (.var 1)) (.neg (.var 0))) (.var 1) [b.up.up.up,c.up.up.up])
    exact ((hyp 5).prod e).inr

end D

namespace Parity
open D

def body := T.join nil (succ (succ (.var 0)))
def even := mu body
def odd := succ even
def partition := T.join even odd

theorem positive : body.positive := rfl

def zero {Γ} : D Γ nil even := (D.refl _).inl.trans (D.fold body)
def two {Γ} : D Γ (succ odd) even := (D.refl _).inr.trans (D.fold body)
def step {Γ} : D Γ (succ T.nat) T.nat := (D.refl _).inr.trans (D.fold natBody)

def even_nat {Γ} : D Γ even T.nat :=
  least body T.nat
    (casesOnJoin ((D.refl _).inl.trans (D.fold natBody)) (((D.refl nil).prod step).trans step))

def coverage {Γ} : D Γ T.nat partition :=
  least natBody partition (casesOnJoin zero.inl (prodCases (D.refl _).inr two.inl))

def sound {Γ} : D Γ partition T.nat :=
  casesOnJoin even_nat (((D.refl nil).prod even_nat).trans step)

def disjoint {Γ} : D Γ even (.neg odd) := by
  apply D.induction body (.neg odd) _ positive
  apply casesOnJoin nilApart
  apply tailApart
  apply D.disjoint
  apply trans (D.unroll body)
  exact casesOnJoin nilApart (tailApart (D.disjoint (right (D.refl _))))

def proof : D [] truth (.meet (eqv T.nat partition) (inc even (.neg odd))) :=
  (reflectEq coverage sound).both disjoint.reflect

theorem accepted : proof.certificate.check := proof.checked rfl rfl

theorem even_iff (ρ) : ∀ n, even.den ρ (encode n) ↔ n % 2 = 0
  | 0 => iff_of_true (T.fold ρ positive _ (.inl rfl)) rfl
  | 1 => iff_of_false (by
      intro h; rcases T.unroll ρ positive _ h with e|k
      · contradiction
      · exact k.2) (by decide)
  | n+2 => by
    have e : even.den ρ (encode (n+2)) ↔ even.den ρ (encode n) := by
      constructor
      · intro m; rcases T.unroll ρ positive _ m with k|u
        · contradiction
        · exact u.2.2
      · exact fun m => T.fold ρ positive _ (.inr ⟨rfl,rfl,m⟩)
    rw [e,even_iff ρ n]; omega

theorem no_local (t : T) (s : t.scopedAt 0) (p : Boundary.plain t) :
    t.den LocalNumbers.emptyModel ≠ even.den LocalNumbers.emptyModel := by
  intro e
  apply LocalNumbers.parity
  exact (LocalNumbers.exact_base _).mp ⟨t,s,p,fun n => by rw [e,even_iff]⟩

end Parity
end ProofSTT.Foundation
