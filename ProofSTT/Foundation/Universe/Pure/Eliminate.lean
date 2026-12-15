import ProofSTT.Foundation.Universe.Pure.Translate

/-! No arrows, no boxing, and [] as the only literal. The same
algorithm preserves numerical observations at every stratum. -/
namespace ProofSTT.Foundation.Universe.Pure
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Strata
open Omega.Pure (Small data ClosedAt)
universe u

variable {ρ : Env.{u}} {a b d p j : Term}

variable {A B D U V : Subset.{u}} {x y : Obj.{u}}
variable (c : Hereditary U)
open Omega.Pure (result result_valid translate translate_valid space)
open Omega.Reduction (plain)

def project (t) := result 0 (Reduction.hide t)
def query (n a b) := result n (Reduction.query a b)

theorem project_valid {t} (s : valid 0 t) : ClosedAt 0 (project t) :=
  result_valid (Reduction.valid_hide s)
theorem query_valid {n a b} (s : valid n a) (k : valid n b) :
    ClosedAt n (query n a b) := result_valid (Reduction.valid_query s k)

noncomputable def decoded (c : Hereditary U) (ρ : Env.{u}) : Env.{u} :=
  fun i => decode c (ρ i)

include c

theorem mask_eq {i n} (m : i < n) (ρ : Env.{u}) :
    within (domain U) ρ (Omega.Pure.mask n i) = inputs c (decoded c ρ) i := by
  rw [Omega.Pure.mask,ite_eq_left m,within,carrier c,within,inputs,decoded,
    mask (A := decode c (ρ i)) (fun _ p => p.1),restore]
  exact absorb (img_bound c (Ty.refl _)) _

theorem unmask (ρ : Env.{u}) (t : Term) :
    within (domain U) (decoded c (inputs c ρ)) t = within (domain U) ρ t := by
  apply Relative.agree
  intro i
  funext x; simp only [Ty.meet,decoded,inputs,decode,at_img c,and_self_left]

theorem result_iff {t n} (s : valid n t) (p : plain t) (ρ : Env.{u}) (m) :
    within (domain U) ρ (result n t) (num m) ↔ within (domain U) (decoded c ρ) t (num m) := by
  have h := Relative.agree_on (D := domain U) (translate_valid s).1 (fun _ k => mask_eq c k ρ)
  rw [result,read_iff c,Relative.subst c,h,translate_eval c _ p,← enc_runtime c,at_img c]; rfl

theorem project_iff {t} (s : valid 0 t) (ρ : Env.{u}) (m) :
    within (domain U) ρ (project t) (num m) ↔ within (domain U) ρ t (num m) := by
  rw [project,result_iff c (Reduction.valid_hide s) (Reduction.plain_hide _),
    num,Relative.runtime_iff c s,Relative.closed s _ ρ]

theorem validity {n a b} (s : valid n a) (k : valid n b) :
    (∀ ρ, satisfies U ρ (query n a b)) ↔ ∀ ρ, within (domain U) ρ a ⊑ within (domain U) ρ b := by
  rw [← Relative.validity c a b]
  have at_nil (ρ) : satisfies U ρ (query n a b) ↔
      satisfies U (decoded c ρ) (Reduction.query a b) :=
    result_iff c (Reduction.valid_query s k) (Reduction.plain_query ..) ρ 0
  constructor
  · intro h ρ
    have e := (at_nil _).mp (h (inputs c ρ))
    rwa [satisfies,unmask] at e
  · exact fun h ρ => (at_nil _).mpr (h _)

end ProofSTT.Foundation.Universe.Pure
