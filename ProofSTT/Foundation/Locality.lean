import ProofSTT.Foundation.Functions

/-!
How essential is the value binder? Without it, a type at a point can
depend on its free variables only through points reachable by projections
or by non-diverging calls. Quantification over *all* sets preserves this
locality. It rules out a uniform definition of totality even if callers
promise an inhabited domain.
-/
namespace ProofSTT.Foundation.Boundary
open T Ty Execution

/-- With the flag off, no indexed unions. With the flag on, the
only allowed body is Top, which cannot mention the bound variable. -/
def fragment (allow : Bool) : T → Bool
  | .iUnion a b => allow && b == top && fragment allow a
  | .join a b | .meet a b | .arr a b | .prod a b => fragment allow a && fragment allow b
  | .all b | .neg b => fragment allow b
  | _ => true

abbrev plain := fragment false

structure Closed (S : VTy) : Prop where
  components : ∀ x y, S (.cons x y) → S x ∧ S y
  call : ∀ f, S f → callable f → ∀ x, ¬Diverges (.call f x) → S x
  result : ∀ f, S f → ∀ x y, (Cmd.call f x).Runs y → S y

def Agrees (S : VTy) (ρ σ : Model) := ∀ n z, S z → (ρ n z ↔ σ n z)

theorem local_arrow {S A B C D : VTy} (k : Closed S)
    (a : ∀ x, S x → (A x ↔ C x)) (b : ∀ y, S y → (B y ↔ D y))
    {f : Val} (m : S f) (p : ordinary A B f) : ordinary C D f := by
  refine ⟨p.1,fun x c => ?_⟩
  by_cases d : Diverges (.call f x)
  · obtain ⟨u,v⟩ := (Execution.diverges_iff ..).mp d
    exact ⟨u,fun y h => (v ⟨y,h⟩).elim⟩
  obtain ⟨h,r⟩ := p.2 x ((a x (k.call f m p.1 x d)).mpr c)
  exact ⟨h,fun y q => (b y (k.result f m x y q)).mp (r y q)⟩

theorem locality {S : VTy} (k : Closed S) {t : T} (p : plain t) {ρ σ : Model}
    (h : Agrees S ρ σ) (v : Val) (m : S v) : t.den ρ v ↔ t.den σ v := by
  induction t generalizing ρ σ v <;> simp only [plain,fragment,Bool.and_eq_true] at p
  case var n => exact h n v m
  case lit => rfl
  case bot => rfl
  case neg _ ih => exact not_congr (ih p h v m)
  case join _ _ l r => exact or_congr (l p.1 h v m) (r p.2 h v m)
  case meet _ _ l r => exact and_congr (l p.1 h v m) (r p.2 h v m)
  case prod _ _ l r =>
    cases v <;> try rfl
    obtain ⟨x,y⟩ := k.components _ _ m
    exact and_congr (l p.1 h _ x) (r p.2 h _ y)
  case arr _ _ l r =>
    have e : Agrees S σ ρ := fun n x u => (h n x u).symm
    exact ⟨local_arrow k (l p.1 h) (r p.2 h) m,local_arrow k (l p.1 e) (r p.2 e) m⟩
  case all _ ih =>
    apply forall_congr'
    intro X
    exact ih p (fun n => by cases n with
      | zero => exact fun _ _ => Iff.rfl
      | succ n => exact h n) _ m
  case iUnion => cases p.1.1

theorem data_closed : Closed (one .nil) where
  components := by intro x y e; cases e
  call := by rintro _ rfl h; contradiction
  result := by rintro _ rfl _ _ h; exact False.elim (ordinary.success_callable h)

theorem nil_local {t : T} (p : plain t) {ρ σ : Model} (h : ∀ n, ρ n .nil ↔ σ n .nil) :
    holds ordinary ρ t ↔ holds ordinary σ t :=
  locality data_closed p (by rintro n _ rfl; exact h n) .nil rfl

theorem no_emptiness :
    ¬∃ t : T, plain t ∧ ∀ ρ, holds ordinary ρ t ↔ ρ 0 ⊑ empty := by
  rintro ⟨t,p,k⟩
  let ρ : Model := fun _ => empty
  let σ : Model := fun _ => one (.atom "other")
  have e : ∀ n, ρ n .nil ↔ σ n .nil := by simp [ρ,σ,empty,one]
  exact (k σ).mp ((nil_local p e).mp ((k ρ).mpr (Ty.refl _))) _ rfl

theorem no_squash :
    ¬∃ t : T, plain t ∧ ∀ ρ, t.den ρ = (squash (.var 0)).den ρ := by
  rintro ⟨t,p,k⟩
  apply no_emptiness
  refine ⟨.neg t,p,fun ρ => ?_⟩
  change ¬ t.den ρ .nil ↔ _
  rw [k]
  simp [den,Ty.sub,empty]

end ProofSTT.Foundation.Boundary
