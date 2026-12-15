import ProofSTT.Algebra.Static.Carrier
import ProofSTT.Algebra.Pure

/-!
One change to the finite interpretation. At a single distinguished value,
the arrow behaves like the graph of the identity on the whole domain. At all
other values its definition is unchanged. This value is an infinite observation,
outside the finite-graph model. In particular guarded recursion laws from that
model are not assumed here. The translation emits no recursive binders.
-/
namespace ProofSTT.Algebra.Static.Observer
open Ty

def hybrid (A B : SetD) : SetD
  | .observer => ∀ x, Graph.accepts A (some x) → Graph.returns B (some x)
  | v => arrow A B v

theorem unchanged (A B : SetD) {v : Value} (h : v ≠ .observer) :
    hybrid A B v ↔ arrow A B v := by
  cases v <;> first | rfl | contradiction

theorem finite (A B : SetD) (g : Graph Value) :
    hybrid A B (.graph (.of g)) ↔ Graph.arrow A B g := by
  change Graph.arrow A B (Edges.of g).get ↔ _
  rw [Edges.get_of]

theorem sees (A B : SetD) : hybrid A B .observer ↔ A ⊑ B := Iff.rfl

def identitySample (g : Graph Value) : Prop :=
  ∀ i o, (i,o) ∈ g → ∃ x, i = some x ∧ o = some x

theorem all_samples (A B : SetD) :
    hybrid A B .observer ↔ ∀ g, identitySample g → Graph.arrow A B g := by
  constructor
  · intro h g s i o m
    obtain ⟨x,rfl,rfl⟩ := s i o m
    exact h x
  · intro h x
    have correct : identitySample [(some x,some x)] := by
      intro i o m
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
      exact ⟨x,rfl,rfl⟩
    exact h _ correct _ _ (List.mem_singleton_self _)

theorem hybrid_sub {A B C D : SetD} :
    hybrid A B ⊑ hybrid C D ↔ C ⊑ A ∧ B ⊑ D := by
  constructor
  · intro h
    apply Graph.arrow_sub.mp
    intro g m
    exact (finite C D g).mp (h _ ((finite A B g).mpr m))
  · rintro ⟨ca,bd⟩ v m
    by_cases h : v = .observer
    · subst v
      exact Ty.trans ca (Ty.trans m bd)
    · exact (unchanged _ _ h).mpr (arrow_sub.mpr ⟨ca,bd⟩ v ((unchanged _ _ h).mp m))

theorem incompatible (A : SetD) (h : ∃ v, A v) :
    ¬ hybrid A empty .observer ∧ Graph.arrow A empty [] := by
  obtain ⟨v,m⟩ := h
  exact ⟨fun k => k _ m,Graph.vacuous _ _⟩

abbrev E (a : Form) (ρ : Assignment) := a.eval hybrid ρ
abbrev atId (a : Form) (ρ : Assignment) := E a ρ .observer

def top : Form := .neg .bot
def imp (p q : Form) := Form.join (.neg p) q
def ex (p : Form) := Form.neg (.all (.neg p))
def same (a b : Form) := Form.meet (.arr a b) (.arr b a)
def iffF (p q : Form) := Form.meet (imp p q) (imp q p)
def name (p k : Form) := ex (.meet p k)

variable {ρ : Assignment} {p q : Form}

theorem imp_iff : atId (imp p q) ρ ↔ (atId p ρ → atId q ρ) := by
  change (¬ atId p ρ ∨ atId q ρ) ↔ _
  grind

theorem iff_iff : atId (iffF p q) ρ ↔ (atId p ρ ↔ atId q ρ) := by
  change atId (imp p q) ρ ∧ atId (imp q p) ρ ↔ _
  rw [imp_iff,imp_iff]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem ex_iff : atId (ex p) ρ ↔ ∃ A : SetD, atId p (push A ρ) := by
  change (¬ ∀ A : SetD, ¬ atId p (push A ρ)) ↔ _
  simp

theorem same_iff : atId (same p q) ρ ↔ E p ρ = E q ρ :=
  ⟨fun h => Ty.ext h.1 h.2,fun e => show E p ρ ⊑ E q ρ ∧ E q ρ ⊑ E p ρ from
    e ▸ ⟨Ty.refl _,Ty.refl _⟩⟩

theorem name_iff {A : SetD} (e : ∀ X, atId p (push X ρ) ↔ X = A) :
    atId (name p q) ρ ↔ atId q (push A ρ) := by
  rw [name,ex_iff]
  change (∃ X, atId p (push X ρ) ∧ atId q (push X ρ)) ↔ _
  simp only [e,exists_eq_left]

def truth (z : Nat) : Form :=
  let test := Form.arr (.var 0) .bot
  .meet (imp test (same (.var z) top)) (imp (.neg test) (same (.var z) .bot))

theorem truth_iff (ρ : Assignment) (z : Nat) (A : SetD) :
    atId (truth (z+1)) (push A ρ) ↔ ρ z = fun _ => A ⊑ empty := by
  let t := Form.arr (.var 0) .bot
  change atId (imp t _) (push A ρ) ∧ atId (imp (.neg t) _) (push A ρ) ↔ _
  rw [imp_iff,imp_iff,same_iff,same_iff]
  change ((A ⊑ empty → ρ z = ∼ₜ empty) ∧ (¬ A ⊑ empty → ρ z = empty)) ↔ _
  by_cases e : A ⊑ empty
  · have tt : (∼ₜ (empty : SetD)) = fun _ => True := by funext v; simp [Ty.neg,empty]
    simp [e,tt]
  · simp [e]
    rfl

theorem forall_iff : atId (.all p) ρ ↔ ∀ A : SetD, atId p (push A ρ) := Iff.rfl

/-- Characterize a greatest lower bound by comparison with arbitrary Z.
If Z is a lower bound, check every A. Otherwise choose a refuting A.
Naming the chosen input X lets the recursive subexpression p occur once. -/
def glb (z : Nat) (p : Form) : Form :=
  let lower := Form.arr (.var 4) (.var (z+5))
  let check := Form.arr (.var 4) (.var 0)
  let yes := same (.var 1) (.var 2)
  let no := same (.var 1) (.var 3)
  .all (ex (.all (ex (ex (.meet p (.meet (imp lower yes)
    (.meet (imp (.neg lower) no) (iffF lower check))))))))

abbrev AtFive (ρ : Assignment) (Z B A X Y : SetD) :=
  push Y (push X (push A (push B (push Z ρ))))

theorem glb_iff (z : Nat) {F : SetD → SetD}
    (e : ∀ Z B A X Y, atId p (AtFive ρ Z B A X Y) ↔ Y = F X) :
    atId (glb z p) ρ ↔ ρ z = (fun v => ∀ A, F A v) := by
  have unfoldAt : atId (glb z p) ρ ↔
      ∀ Z, ∃ B, ∀ A, ∃ X, (Z ⊑ ρ z → X = A) ∧
        (¬ Z ⊑ ρ z → X = B) ∧ (Z ⊑ ρ z ↔ Z ⊑ F X) := by
    rw [glb,forall_iff]
    apply forall_congr'
    intro Z
    rw [ex_iff]
    apply exists_congr
    intro B
    rw [forall_iff]
    apply forall_congr'
    intro A
    rw [ex_iff]
    apply exists_congr
    intro X
    rw [ex_iff]
    let env := AtFive ρ Z B A X
    let l := Form.arr (.var 4) (.var (z+5))
    change (∃ Y, atId p (env Y) ∧ atId (imp l _) (env Y) ∧
      atId (imp (.neg l) _) (env Y) ∧ atId (iffF l _) (env Y)) ↔ _
    simp only [env,e,imp_iff,same_iff,iff_iff,exists_eq_left]
    rfl
  rw [unfoldAt]
  constructor
  · intro h
    have comp (Z : SetD) : Z ⊑ ρ z ↔ ∀ A, Z ⊑ F A := by
      obtain ⟨B,k⟩ := h Z
      constructor
      · intro u A
        obtain ⟨X,p,_,r⟩ := k A
        rw [← p u]
        exact r.mp u
      · intro u
        obtain ⟨X,_,_,r⟩ := k B
        exact r.mpr (u X)
    exact Ty.ext (fun v m A => (comp _).mp (Ty.refl _) A v m)
      ((comp _).mpr (fun A _ m => m A))
  · rintro eq Z
    rw [eq]
    by_cases h : Z ⊑ fun v => ∀ A, F A v
    · exact ⟨empty,fun A => ⟨A,fun _ => rfl,fun n => (n h).elim,
        ⟨fun m v t => m v t A,fun _ => h⟩⟩⟩
    · have bad : ∃ B, ¬ Z ⊑ F B := by
        apply Classical.byContradiction
        intro n
        exact h (fun v m B => Classical.byContradiction (fun k => n ⟨B,fun le => k (le v m)⟩))
      obtain ⟨B,b⟩ := bad
      exact ⟨B,fun A => ⟨B,fun m => (h m).elim,fun _ => rfl,
        ⟨fun m => (h m).elim,fun m => (b m).elim⟩⟩⟩

end ProofSTT.Algebra.Static.Observer
