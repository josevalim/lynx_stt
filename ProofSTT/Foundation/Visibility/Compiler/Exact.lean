import ProofSTT.Foundation.Visibility.Compiler.Graph

/-! Exact classification for compilation of *closed syntax*. A fixed
domain and a uniformly given set parameter are different problems.
The positive direction here constructs a functional relation on codes
and a Lean algorithm for the appropriate class. -/
namespace ProofSTT.Foundation.Boundary.Visibility.Compiler
open Ty T
open Point (idFn member singleton swap)
open Decision (blank Permitted Selected)
open Hierarchy.Truth (code parse unary binary index)

variable {a b t : T} {A B M : VTy} {ρ σ : Model} {v x y z f e : Val} {n k : Nat}
variable {F : VTy → Prop}

/-- Which cases occur among the promised closed types? -/
inductive Case where
  | empty | nil | wide
  deriving Repr

def Case.accepts : Case → VTy → Prop
  | .empty, A => A = Ty.empty
  | .nil, A => A = one .nil
  | .wide, A => Wide A

def Case.run : Case → T → T
  | .empty, _ => funs
  | .nil, _ => atNil top
  | .wide, t => compile (totality t)

def Case.rep : Case → T
  | .empty => .prod top (.lit (code funs))
  | .nil => .prod top (.lit (code (atNil top)))
  | .wide => relation

theorem Case.graph (d : Case) (ρ : Model) (a : T) (v) :
    d.rep.den ρ (.cons (code a) v) ↔ v = code (d.run a) := by
  cases d with
  | empty | nil => exact ⟨And.right,fun p => ⟨fun x => x,p⟩⟩
  | wide => exact relation_iff ..

theorem Case.scope (d : Case) : d.rep.scopedAt 0 := by
  cases d <;> first | rfl | exact relation_scoped

theorem Case.syntax (d : Case) (h : a.scopedAt 0) :
    plain (d.run a) ∧ (d.run a).scopedAt 0 := by
  cases d with
  | empty | nil => exact ⟨rfl,rfl⟩
  | wide => exact ⟨plain_compile _,scoped_compile (scope_total h rfl)⟩

theorem same_restriction (ρ : Model) (a : T) : (compile a).den ρ = (restrict a).den ρ := by
  rw [restrict_eq]
  exact funext fun v => propext (compile_iff ρ a v)

theorem inactive : ¬ awake Selective.fn := by
  intro u
  have v := (awake_iff blank _).mpr u
  exact v.2 (Selective.outside (Γ := []) |>.proves.valid blank (by simp [Satisfies]) _ rfl)

/-- These three targets work in disjoint cases, even for an open domain
at one fixed assignment. Testing just two closure values already forces
the choice. -/
theorem Case.correct_iff (d : Case) (ρ : Model) (a : T) :
    (d.run a).den ρ = (totality a).den ρ ↔ d.accepts (a.den ρ) := by
  have zero (b : T) : (totality b).den ρ Execution.forever ↔ b.den ρ = Ty.empty :=
    (totality_iff ..).trans (Decision.at_zero _)
  have first (b : T) : (totality b).den ρ Selective.fn ↔ b.den ρ ⊑ one .nil :=
    (totality_iff ..).trans (Decision.at_one _)
  cases d with
  | empty =>
    refine ⟨fun h => (zero _).mp ?_,fun k => on_empty k⟩
    rw [← h,Case.run,den_funs]
    trivial
  | nil =>
    refine ⟨fun h => ?_,fun k => on_nil k⟩
    have e : (totality .nil).den ρ = (totality a).den ρ :=
      (on_nil (a := .nil) rfl).symm.trans h
    have m := (first a).mp (e ▸ (first .nil).mpr (Ty.refl _))
    rcases narrow (A := a.den ρ) (by rintro ⟨x,u,v⟩; exact v (m _ u)) with p|p
    · have z := (zero .nil).mp (e.symm ▸ (zero a).mpr p)
      have bad : Ty.empty Val.nil := z ▸ (show T.nil.den ρ .nil from rfl)
      contradiction
    · exact p
  | wide =>
    refine ⟨fun h => ?_,fun k => Compiler.wide k⟩
    change Wide _
    apply Classical.byContradiction
    intro k
    have m := (first a).mpr (fun x u => Classical.byContradiction fun v => k ⟨x,u,v⟩)
    rw [← h,Case.run,compile_iff] at m
    exact inactive m.1

theorem Case.correct {d : Case} (k : d.accepts (a.den blank)) (h : a.scopedAt 0)
    (ρ : Model) : (d.run a).den ρ = (totality a).den ρ := by
  have e : a.den ρ = a.den blank := closed ρ h
  exact (d.correct_iff ρ a).mpr (e.symm ▸ k)

def UniformCase (F : VTy → Prop) (d : Case) :=
  ∀ a, Permitted F a → d.accepts (a.den blank)

/-- A full selector provides a unique plain closed output and preserves
the denotation at all points, including with any ambient assignment. -/
def Generates (F : VTy → Prop) (r : T) := r.scopedAt 0 ∧
  ∀ a, Permitted F a → ∃ t, plain t ∧ t.scopedAt 0 ∧
    (∀ ρ, t.den ρ = (totality a).den ρ) ∧
    ∀ ρ c, r.den ρ (.cons (code a) c) ↔ c = code t

theorem generates {d} (h : UniformCase F d) : Generates F d.rep := by
  refine ⟨d.scope,fun a k => ⟨d.run a,(d.syntax k.1).1,(d.syntax k.1).2,
    Case.correct (h a k) k.1,fun ρ => d.graph ρ a⟩⟩

theorem Generates.selected (h : Generates F t) : Selected F := by
  refine ⟨_,h.1,fun a k mode => ?_⟩
  obtain ⟨u,p,_,e,m⟩ := h.2 a k
  exact ⟨⟨_,(m blank _).mpr rfl⟩,fun v q => ⟨_,(m _ _).mp q,p,by rw [e]⟩⟩

theorem cases_of_selected (h : Selected F) : ∃ d, UniformCase F d := by
  by_cases z : ∃ a, Permitted F a ∧ a.den blank = empty
  · obtain ⟨a,u,v⟩ := z
    exact ⟨.empty,fun _ m => h.empty u m v⟩
  by_cases n : ∃ a, Permitted F a ∧ a.den blank = one .nil
  · obtain ⟨a,u,v⟩ := n
    exact ⟨.nil,fun _ m => h.nil u m v⟩
  refine ⟨.wide,fun a k => ?_⟩
  change Wide _
  exact Classical.byContradiction fun p => (narrow p).elim (fun e => z ⟨a,k,e⟩)
    (fun e => n ⟨a,k,e⟩)

theorem exact (F : VTy → Prop) : (∃ r, Generates F r) ↔ ∃ d, UniformCase F d :=
  ⟨by rintro ⟨_,k⟩; exact cases_of_selected k.selected,
   by rintro ⟨_,k⟩; exact ⟨_,generates k⟩⟩

theorem weak_iff (F : VTy → Prop) : Selected F ↔ ∃ r, Generates F r :=
  ⟨fun h => (exact F).mpr (cases_of_selected h),by rintro ⟨_,k⟩; exact k.selected⟩

end ProofSTT.Foundation.Boundary.Visibility.Compiler
