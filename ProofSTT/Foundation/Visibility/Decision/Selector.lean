import ProofSTT.Foundation.Visibility.Decision.Diagonal

/-! Composition with the finite-point evaluator turns a proposed
selector for plain totality types into a test on closed input codes.
The theorem also applies to the graph of any executable closure. -/
namespace ProofSTT.Foundation.Boundary.Visibility.Decision
open Ty Execution T
open Hierarchy.Truth (code parse unary binary index)

variable {a b t : T} {A B M : VTy} {ρ σ : Model} {v x y z f e : Val} {n k : Nat}
variable {mode side : Bool}
variable {F : VTy → Prop}

def select (mode : Bool) (r : T) : T :=
  collect (existsV (accepts mode) (inc (.prod (.var 1) (.var 0)) r.up.up))

theorem select_scoped (h : t.scopedAt 0) : (select mode t).scopedAt 0 := by
  have e := scoped_up (scoped_up h)
  have f := T.weaken (accepts_scoped mode) (Nat.zero_le 1)
  simp [select,collect,refinement,whenTrue,top,existsV,inc,notP,diff,nil,truth,squash,
    scopedAt,e,f]
  rfl

theorem select_iff (mode) (r : T) (v) : (select mode r).den blank v ↔
    ∃ c, (accepts mode).den (push (one v) blank) c ∧ r.den blank (.cons v c) := by
  have k : (existsV (accepts mode) (inc (.prod (.var 1) (.var 0)) r.up.up)).Proposition := by
    intro op σ x h
    obtain ⟨_,_,u⟩ := (eval_iUnion ..).mp h
    exact (inc_prop _ _ op _ x) u
  rw [select,den,collect_iff _ _ _ k,holds_existsV]
  simp only [holds_inc,product,eval_var,push,pair_one,one_sub,eval_up]

def Computes (mode : Bool) (r : T) (a : T) :=
  (∃ c, r.den blank (.cons (code a) c)) ∧ ∀ c, r.den blank (.cons (code a) c) →
    ∃ t, c = code t ∧ plain t ∧ (t.den blank (point mode true) ↔ (totality a).den blank (point mode true))

theorem outcome (h : Computes mode t a) :
    (select mode t).den blank (code a) ↔ (totality a).den blank (point mode true) := by
  rw [select_iff]
  constructor
  · rintro ⟨_,k,m⟩
    obtain ⟨b,rfl,p,q⟩ := h.2 _ m
    exact q.mp ((accepts_iff mode _ p).mp k)
  · intro m
    obtain ⟨_,k⟩ := h.1
    obtain ⟨b,rfl,p,q⟩ := h.2 _ k
    exact ⟨_,(accepts_iff mode _ p).mpr (q.mpr m),k⟩

def Chooses (F : VTy → Prop) (r : T) :=
  ∀ a : T, Permitted F a → ∀ mode, Computes mode r a

def Selected (F : VTy → Prop) := ∃ r : T, r.scopedAt 0 ∧ Chooses F r

def Compiles (F : VTy → Prop) (f : Val) :=
  ∀ a : T, Permitted F a →
    ∃ t, (Cmd.call f (code a)).Runs (code t) ∧ plain t ∧ t.den blank = (totality a).den blank

theorem graph_at (f x v) :
    (graph (.lit f)).den blank (.cons x v) ↔ (Cmd.call f x).Runs v := by
  rw [graph,graph_iff _ _ _ (f := .lit f) (F := f) rfl]
  exact ⟨by rintro ⟨_,_,p,_,k⟩; cases p; exact k,fun k => ⟨_,_,rfl,fun e => e,k⟩⟩

theorem Compiles.selected (h : Compiles F f) : Selected F := by
  refine ⟨graph (.lit f),rfl,fun a k mode => ?_⟩
  obtain ⟨t,c,p,e⟩ := h a k
  refine ⟨⟨_,(graph_at ..).mpr c⟩,fun v q => ⟨t,Cmd.deterministic ((graph_at ..).mp q) c,p,?_⟩⟩
  rw [e]

theorem Selected.constant (h : Selected F) (mode) :
    ConstantOn F (fun A => Done A (point mode true)) := by
  obtain ⟨r,s,k⟩ := h
  refine (property_iff _ _).mp ?_
  refine ⟨_,select_scoped (mode := mode) s,fun a m => ?_⟩
  exact (outcome (k a m mode)).trans (totality_iff ..)

theorem at_zero (A) : Done A (point false true) ↔ A = empty := by
  constructor
  · intro h
    apply Ty.ext _ (fun _ m => m.elim)
    intro x m
    obtain ⟨_,k⟩ := h.2 x m
    exact Behavior.never (forever_diverges x) ((Execution.success ..).mpr k)
  · rintro rfl; exact ⟨trivial,fun _ m => m.elim⟩

theorem at_one (A) : Done A (point true true) ↔ A ⊑ one .nil := by
  change callable Selective.fn ∧ A ⊑ successfulDomain Selective.fn ↔ _
  rw [Selective.successful,and_iff_right (by trivial)]

theorem Selected.empty (h : Selected F) (u : Permitted F a) (v : Permitted F b)
    (k : a.den blank = Ty.empty) : b.den blank = Ty.empty :=
  (at_zero _).mp (h.constant false _ _ u v ((at_zero _).mpr k))

theorem Selected.nil (h : Selected F) (u : Permitted F a) (v : Permitted F b)
    (k : a.den blank = one .nil) : b.den blank = one .nil := by
  have t := (at_one _).mp (h.constant true _ _ u v ((at_one _).mpr (by rw [k]; exact Ty.refl _)))
  rcases narrow (A := b.den blank) (by rintro ⟨x,m,p⟩; exact p (t x m)) with e|e
  · have no := h.empty v u e
    rw [k] at no
    have q : one (.nil : Val) .nil := rfl
    rw [no] at q
    exact q.elim
  exact e

/-- It already fails with only the two possible domains {[]} and
{[],[[]]}. Subtype and term equality are never decided by the checker. -/
def twoChoices (A : VTy) := A = one .nil ∨ A = one .nil ⋓ one (encode 1)

theorem inhabited (h : twoChoices A) : A .nil := by
  rcases h with rfl|rfl
  · rfl
  exact .inl rfl

theorem no_selector : ¬Selected twoChoices := by
  intro h
  have a : Permitted twoChoices .nil := ⟨rfl,.inl rfl⟩
  have b : Permitted twoChoices (.join .nil (.lit (encode 1))) := ⟨rfl,.inr rfl⟩
  have k := h.nil a b rfl
  have e : (T.join .nil (.lit (encode 1))).den blank (encode 1) := .inr rfl
  rw [k] at e
  cases e

theorem no_program (f : Val) : ¬Compiles twoChoices f := fun h => no_selector h.selected

end ProofSTT.Foundation.Boundary.Visibility.Decision
