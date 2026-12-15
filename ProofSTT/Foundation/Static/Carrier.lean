import ProofSTT.Foundation.Static.Canonical

/-!
Extensional finite graphs really do form a submodel. A canonical
value's entire support is canonical. Quantification and pre-fixed
points can therefore range over subsets of this carrier alone.
-/
namespace ProofSTT.Foundation.Static.Relation
open Ty Algebra.Static

variable {v y : Value}

private theorem values {g : Graph Value} (h : ∀ e ∈ g, Valid e)
    (m : y ∈ (Edges.of g).values) : Canonical y := by
  induction g with
  | nil => contradiction
  | cons p g ih =>
    obtain ⟨i,o⟩ := p
    have l := h _ (.head _)
    simp only [Edges.of,Edges.values,List.mem_append] at m
    rcases m with (m|m)|m
    · cases i <;> try contradiction
      exact l y (.inl (congrArg some (List.mem_singleton.mp m).symm))
    · cases o <;> try contradiction
      exact l y (.inr (congrArg some (List.mem_singleton.mp m).symm))
    · exact ih (fun e u => h _ (.tail _ u)) m

theorem Canonical.child (p : Canonical v) (m : y ∈ children v) : Canonical y := by
  cases p with
  | nil | atom => contradiction
  | pair l r =>
    simp [children] at m
    rcases m with rfl|rfl <;> assumption
  | graph _ k => exact values k m

theorem Canonical.supported (p : Canonical v) (m : y ∈ support v) : Canonical y := by
  have aux {a} (h : Canonical a) (n : Nat) (k : y ∈ hull n a) : Canonical y := by
    induction n generalizing a with
    | zero => exact (List.mem_singleton.mp k).symm ▸ h
    | succ n ih =>
      rcases List.mem_cons.mp k with rfl|u
      · exact h
      · obtain ⟨x,l,r⟩ := List.mem_flatMap.mp u
        exact ih (h.child l) r
  exact aux p _ (mem_support.mp m)

theorem local_iff {σ τ : Assignment} (p : Canonical v) (t : Form)
    (e : ∀ i x, Canonical x → (σ i x ↔ τ i x)) :
    t.den σ v ↔ t.den τ v :=
  local_at _ _ (fun i x m => e i x (p.supported m))

abbrev Point := {x : Value // Canonical x}
abbrev Env := Nat → Ty Point

def restrict (σ : Assignment) : Env := fun i x => σ i x.val
def supply (σ : Env) : Assignment := fun i x => ∃ h : Canonical x, σ i ⟨x,h⟩
def eval (σ : Env) (t : Form) : Ty Point := fun x => t.den (supply σ) x.val

theorem extend (σ : Env) : restrict (supply σ) = σ := by
  funext i x; apply propext
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨x.property,h⟩⟩

theorem restrict_eval (σ : Assignment) (t : Form) (x : Point) :
    eval (restrict σ) t x ↔ t.den σ x.val :=
  local_iff x.property _ (fun _ _ k => ⟨fun ⟨_,h⟩ => h,fun h => ⟨k,h⟩⟩)

theorem sub_iff (σ : Assignment) (a b : Form) :
    Sub σ a b ↔ (eval (restrict σ) a ⊑ eval (restrict σ) b) :=
  ⟨fun h x m => (restrict_eval ..).mpr (h x.val x.property ((restrict_eval ..).mp m)),
   fun h v p m => (restrict_eval σ b ⟨v,p⟩).mp (h _ ((restrict_eval ..).mpr m))⟩

theorem push_eval (σ : Env) (A : SetD) (t : Form) (x : Point) :
    t.den (Algebra.push A (supply σ)) x.val ↔
      eval (Algebra.push (fun y : Point => A y.val) σ) t x := by
  have e : restrict (Algebra.push A (supply σ)) =
      Algebra.push (fun y : Point => A y.val) σ := by
    funext i; cases i with
    | zero => rfl
    | succ i => exact congrFun (extend σ) i
  rw [← e,restrict_eval]

theorem eval_all (σ : Env) (b : Form) (x : Point) :
    eval σ (.all b) x ↔ ∀ A : Ty Point, eval (Algebra.push A σ) b x := by
  constructor
  · intro h A
    let B : SetD := fun y => ∃ p : Canonical y, A ⟨y,p⟩
    have e : (fun y : Point => B y.val) = A :=
      funext fun y => propext ⟨fun ⟨_,k⟩ => k,fun k => ⟨y.property,k⟩⟩
    rw [← e,← push_eval]; exact h B
  · exact fun h B => (push_eval ..).mpr (h _)

theorem eval_least (σ : Env) (b : Form) (x : Point) :
    eval σ (.least b) x ↔ ∀ A : Ty Point, eval (Algebra.push A σ) b ⊑ A → A x := by
  constructor
  · intro h A k
    let B : SetD := fun y => ∀ p : Canonical y, A ⟨y,p⟩
    have e : (fun y : Point => B y.val) = A :=
      funext fun y => propext ⟨fun u => u y.property,fun u _ => u⟩
    apply h B _ x.property
    intro v m p
    have u := (push_eval σ B b ⟨v,p⟩).mp m
    rw [e] at u; exact k ⟨v,p⟩ u
  · intro h B k
    exact h (fun y => B y.val) (fun y m => k _ ((push_eval ..).mpr m))

theorem eval_guarded (σ : Env) (b : Form) (x : Point) :
    eval σ (.guarded b) x ↔
      iter (fun A => eval (Algebra.push A σ) b) Ty.empty (rank x.val+1) x := by
  let f := fun A => b.den (Algebra.push A (supply σ))
  have aux (n) : (fun y : Point => iter f Ty.empty n y.val) =
      iter (fun A => eval (Algebra.push A σ) b) Ty.empty n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext y
      apply propext
      rw [iter,iter,← ih]
      exact push_eval ..
  exact (congrFun (aux _) x).to_iff

end ProofSTT.Foundation.Static.Relation
