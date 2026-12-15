import ProofSTT.Foundation.Static.Multiplicity

/-!
Quantified data with a fixed finite collection of closed arrow tests.
A compatible edge is allowed by every test in the collection.
-/
namespace ProofSTT.Foundation.Static
open Ty Algebra.Static

theorem graph_closed {n q t} (h : allowed q n t) {σ τ : Assignment}
    (e : ∀ i, i < n → σ i = τ i) : t.den σ = t.den τ := by
  have ext {σ τ : Assignment} {n} (e : ∀ i, i < n → σ i = τ i) (x : SetD) :
      ∀ i, i < n+1 → Algebra.push x σ i = Algebra.push x τ i := by
    rintro (_|i) l
    · rfl
    · exact e i (Nat.lt_of_succ_lt_succ l)
  unfold Form.den
  induction t generalizing n q σ τ <;> simp only [allowed,Bool.and_eq_true] at h <;>
    simp only [Form.eval]
  case var i => exact e i (of_decide_eq_true h)
  case neg ih => rw [ih h e]
  case join l r | meet l r | prod l r => rw [l h.1 e,r h.2 e]
  case arr l r =>
    have u : ∀ i, i < 0 → σ i = τ i := by intro i v; omega
    rw [l h.1 u,r h.2 u]
  case all ih | least ih =>
    funext x; apply propext; exact forall_congr' fun A => by rw [ih (by first | exact h.1 | exact h.2) (ext e A)]
  case guarded t ih =>
    have k : (fun A => t.den (Algebra.push A σ)) = (fun A => t.den (Algebra.push A τ)) :=
      funext fun A => ih h.1.1 (ext e A)
    unfold Form.den at k
    rw [k]
  all_goals rfl

structure Test where
  input : Form
  output : Form
  src : regular input
  dst : regular output

def Test.form (t : Test) := Form.arr t.input t.output

theorem Test.ok (t : Test) : regular t.form := Bool.and_eq_true_iff.mpr ⟨t.src,t.dst⟩

theorem Test.fixed (t : Test) (σ τ : Assignment) : t.form.den σ = t.form.den τ :=
  graph_closed t.ok (by intro i h; omega)

namespace Tests

def within (ts : List Test) (t : Form) :=
  allowed true 0 t ∧ ∀ u ∈ observations t, u ∈ ts.map Test.form

def preservesAll (ts : List Test) (ρ : Model) (σ : Assignment) :=
  ∀ a b, within ts a → within ts b → (a.den σ ⊑ b.den σ) →
    (convert a).den ρ ⊑ (convert b).den ρ

abbrev Edge := Option Value × Option Value

def allows (ts : List Test) (e : Edge) : Prop :=
  ∀ t ∈ ts, ∀ σ : Assignment,
    Graph.accepts (t.input.den σ) e.1 → Graph.returns (t.output.den σ) e.2

def common (ts : List Test) := ∃ e, allows ts e

def together : List Test → Form
  | [] => .neg .bot
  | t::ts => .meet t.form (together ts)

theorem covered (ts : List Test) : within ts (.prod (together ts) (together ts)) := by
  have h : within ts (together ts) := by
    induction ts with
    | nil => exact ⟨rfl,fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons t ts ih =>
      refine ⟨Bool.and_eq_true_iff.mpr ⟨?_,ih.1⟩,?_⟩
      · exact t.ok
      · intro u k
        simp only [together,Test.form,observations,List.mem_append,List.mem_singleton] at k
        exact List.mem_cons.mpr (k.imp_right (ih.2 u))
  refine ⟨Bool.and_eq_true_iff.mpr ⟨h.1,h.1⟩,fun u k => ?_⟩
  exact h.2 u ((List.mem_append.mp k).elim id id)

theorem all_iff (ts : List Test) (v : Value) (σ : Assignment) :
    (together ts).den σ v ↔ ∀ t ∈ ts, t.form.den σ v := by
  induction ts with
  | nil => exact ⟨fun _ _ h => False.elim (List.not_mem_nil h),fun _ h => h⟩
  | cons t ts ih =>
    rw [List.forall_mem_cons]
    exact and_congr Iff.rfl ih

theorem only_empty {ts : List Test} (h : ¬common ts) {σ : Assignment} {v}
    (m : (together ts).den σ v) : v = Value.graph .nil := by
  have k (t) (l : t ∈ ts) (τ : Assignment) : t.form.den τ v :=
    (congrFun (t.fixed σ τ) v).mp ((all_iff ..).mp m t l)
  cases v with
  | graph g =>
    cases g with
    | nil => rfl
    | add i o rest =>
      exact False.elim (h ⟨(i.get,o.get),fun t l τ => k t l τ _ _ (.head _)⟩)
  | _ => exact False.elim (h ⟨(none,none),fun t l τ => False.elim (k t l τ)⟩)

theorem on_idle (ts : List Test) (ρ : Model) (v : Val) :
    (convert (together ts)).den ρ (Multiplicity.idle v) := by
  induction ts with
  | nil => exact fun m => m
  | cons t ts ih =>
    refine ⟨⟨trivial,fun x _ => ?_⟩,ih⟩
    have d := (Execution.diverges_iff _).mp (Multiplicity.diverges v x)
    exact ⟨d.1,fun y r => False.elim (d.2 ⟨y,r⟩)⟩

theorem necessary {ts : List Test} {ρ σ} (h : preservesAll ts ρ σ) : common ts := by
  apply Classical.byContradiction
  intro k
  have d : within ts Multiplicity.diagonal :=
    ⟨rfl,fun _ u => False.elim (List.not_mem_nil u)⟩
  have bad := h _ _ (covered ts) d (by
    intro x p
    cases x with
    | pair a b =>
      exact (Multiplicity.graph_diag σ a b).mpr ((only_empty k p.1).trans (only_empty k p.2).symm)
    | _ => contradiction)
  have e := (Multiplicity.closure_diag ρ (Multiplicity.idle .nil)
    (Multiplicity.idle (.atom "other"))).mp (bad _ ⟨on_idle _ _ _,on_idle _ _ _⟩)
  exact Val.noConfusion (Multiplicity.idle_inj e)

end Tests
end ProofSTT.Foundation.Static
