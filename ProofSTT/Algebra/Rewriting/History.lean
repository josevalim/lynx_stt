import ProofSTT.Algebra.Rewriting.System
import ProofSTT.Algebra.Static.Enumeration

/-!
Run histories are finite values. Each record stores the current and next
state. The final record holds the last state and nil. Adjacent records must
agree on their shared state, checked by one repeated pattern variable.
-/
namespace ProofSTT.Algebra.Rewriting
open Ty Static

variable {M : System} {goal : Tree} {x y t : Value}

inductive History (M : System) (goal : Tree) : Value → Value → Prop
  | done {x : Value} : Instance finite goal x → History M goal x (.pair (.pair x .nil) .nil)
  | more {x y t : Value} : Step finite M x y → History M goal y t → History M goal x (.pair (.pair x y) t)

theorem History.reaches (h : History M goal x t) :
    ∃ z, Reach finite M x z ∧ Instance finite goal z := by
  induction h with
  | done g => exact ⟨_,.done,g⟩
  | more s _ ih =>
    obtain ⟨z,k,g⟩ := ih
    exact ⟨z,.more s k,g⟩

theorem History.head (h : History M goal x t) : ∃ a b, t = .pair (.pair x a) b := by
  cases h <;> exact ⟨_,_,rfl⟩

theorem Reach.history (h : Reach finite M x y) (k : Instance finite goal y) :
    ∃ t, History M goal x t := by
  induction h with
  | done => exact ⟨_,.done k⟩
  | more s _ ih =>
    obtain ⟨_,m⟩ := ih k
    exact ⟨_,.more s m⟩

def link := Tree.pair (.pair (.var 0) (.var 1)) (.pair (.pair (.var 1) (.var 2)) (.var 3))

theorem link_iff (ρ : Assignment) (x y z a b : Value) :
    link.compile.static.den ρ (.pair (.pair x y) (.pair (.pair z a) b)) ↔ y = z := by
  rw [Test.static_iff,Tree.compile_iff]
  constructor
  · rintro ⟨θ,h⟩
    change Value.pair (.pair x y) (.pair (.pair z a) b) =
      .pair (.pair (θ 0) (θ 1)) (.pair (.pair (θ 1) (θ 2)) (θ 3)) at h
    cases h
    rfl
  · rintro rfl
    exact ⟨push x (push y (push a (fun _ => b))),rfl⟩

def stop (goal : Tree) : Form := .prod (.prod goal.compile.static .nil) .nil

def layer (M : System) (goal : Tree) : Form :=
  .join (stop goal) (.meet (.prod (stepTest M).static (.var 0)) link.compile.static)

def histories (M : System) (goal : Tree) : Form := .least (layer M goal)

def starts (p : Tree) : Form :=
  .prod (.prod p.compile.static (.neg .bot)) (.neg .bot)

def query (M : System) (start goal : Tree) : Form :=
  .meet (histories M goal) (starts start)

theorem stop_iff (ρ : Assignment) (g : Tree) (v : Value) :
    (stop g).den ρ v ↔ ∃ z, v = .pair (.pair z .nil) .nil ∧ Instance finite g z := by
  cases v with
  | pair a b =>
    cases a <;> simp [stop,Form.den,Form.eval,product,one,and_assoc]
    simp only [Test.static_iff,Tree.compile_iff,Instance]
    exact ⟨fun ⟨u,n,m⟩ => ⟨n,m,u⟩,fun ⟨n,m,u⟩ => ⟨u,n,m⟩⟩
  | _ => simp [stop,Form.den,Form.eval,product]

def allHistories (M : System) (goal : Tree) : SetD := fun v => ∃ x, History M goal x v

theorem sound_layer (ρ : Assignment) (M : System) (goal : Tree) :
    step ρ (layer M goal) (allHistories M goal) ⊑ allHistories M goal := by
  let σ := push (allHistories M goal) ρ
  rintro v (h|⟨p,q⟩)
  · obtain ⟨_,rfl,k⟩ := (stop_iff σ goal _).mp h
    exact ⟨_,.done k⟩
  · cases v with
    | pair xy t =>
      obtain ⟨r,z,w⟩ := p
      obtain ⟨x,y,rfl,s⟩ := (stepTest_iff finite M _ _).mp ((Test.static_iff _ σ _).mp r)
      obtain ⟨a,b,rfl⟩ := History.head w
      obtain rfl := (link_iff σ x y z a b).mp q
      exact ⟨_,.more s w⟩
    | _ => contradiction

theorem History.closedUnder (h : History M goal x t) (ρ : Assignment) (A : SetD)
    (k : step ρ (layer M goal) A ⊑ A) : A t := by
  induction h with
  | done m =>
    apply k
    left
    exact (stop_iff _ _ _).mpr ⟨_,rfl,m⟩
  | @more x y t s m i =>
    obtain ⟨a,b,rfl⟩ := m.head
    apply k
    right
    exact ⟨⟨(Test.static_iff _ _ _).mpr ((step_iff finite M _ x y).mpr s),i⟩,
      (link_iff _ x y y a b).mpr rfl⟩

theorem histories_iff (ρ : Assignment) (M : System) (goal : Tree) (v : Value) :
    (histories M goal).den ρ v ↔ ∃ x, History M goal x v := by
  constructor
  · exact fun h => h _ (sound_layer ρ M goal)
  · rintro ⟨x,h⟩ A k
    exact h.closedUnder ρ A k

theorem starts_iff (ρ : Assignment) (p : Tree) (h : History M goal x t) :
    (starts p).den ρ t ↔ Instance finite p x := by
  obtain ⟨a,b,rfl⟩ := h.head
  change ((p.compile.static.den ρ x ∧ ¬ False) ∧ ¬ False) ↔ _
  simp [Test.static_iff,Tree.compile_iff,Instance]

theorem query_iff (ρ : Assignment) (M : System) (start goal : Tree) (v : Value) :
    (query M start goal).den ρ v ↔ ∃ x, History M goal x v ∧ Instance finite start x := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨x,h⟩ := (histories_iff ..).mp a
    exact ⟨x,h,(starts_iff ρ _ h).mp b⟩
  · rintro ⟨x,h,b⟩
    exact ⟨(histories_iff ..).mpr ⟨x,h⟩,(starts_iff ρ _ h).mpr b⟩

theorem existence (ρ : Assignment) (M : System) (start goal : Tree) :
    (∃ v, (query M start goal).den ρ v) ↔ Possible finite M start goal := by
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨x,t,s⟩ := (query_iff ..).mp h
    obtain ⟨y,r,p⟩ := t.reaches
    exact ⟨x,y,s,r,p⟩
  · rintro ⟨x,y,i,h,k⟩
    obtain ⟨v,w⟩ := h.history k
    exact ⟨v,(query_iff ..).mpr ⟨x,w,i⟩⟩

/-- Absence of *all* finite runs is a single static inclusion. -/
theorem exclusion (ρ : Assignment) (M : System) (start goal : Tree) :
    (query M start goal).den ρ ⊑ empty ↔ ¬ Possible finite M start goal := by
  rw [← existence ρ]
  exact ⟨fun h ⟨x,m⟩ => h x m,fun h x m => h ⟨x,m⟩⟩

theorem executable (M : System) (start goal : Tree) :
    Possible finite M start goal ↔ ∃ v, (query M start goal).member v := by
  simp only [member_iff,existence]

end ProofSTT.Algebra.Rewriting
