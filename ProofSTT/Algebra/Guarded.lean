import ProofSTT.Algebra.Recursive
import ProofSTT.Types

/-!
The project already uses total arrows with a callable tag. On the empty
domain they denote the callable kind, whereas a bare contract holds everywhere.
Here we compile *inclusions*, including ones with nested dependencies, into the
original model. Intermediate types are named by quantified variables. Their
definitions are checked at a callable observer. No change to Val or arr is needed.
-/
namespace ProofSTT.Algebra.Guarded
open Ty T

abbrev G (t : T) (ρ : Model) := T.eval ProofSTT.arr ρ t

theorem call_kind {v x : Val} {B : SetV} (h : (Cmd.call v x).Has B) : callable v := by
  obtain ⟨_,⟨n,k⟩,_⟩ := h
  cases v <;> try trivial
  all_goals cases n <;> simp [Cmd.run, Cmd.layer] at k

theorem agree {A B : SetV} {x : Val} (hx : A x) : contract A B = (A ⇛ B) :=
  Ty.ext (fun _ f => ⟨call_kind (f x hx),f⟩) (fun _ f => f.2)

theorem empty_domain (B : SetV) :
    contract empty B = any ∧ (empty ⇛ B) = callable := by
  exact ⟨Ty.ext (fun _ _ => trivial) (fun _ _ _ a => False.elim a),
    Ty.ext (fun _ h => h.1) (fun _ h => ⟨h,fun _ a => False.elim a⟩)⟩

theorem pi_agrees (ρ : Model) (a b : T) :
    callable ⋒ (pi a b).den ρ = dep (a.den ρ) (fun x => b.den (push (one x) ρ)) :=
  funext fun v => propext (and_congr_right (fun _ => den_pi ρ a b v))

theorem sigma_agrees (ρ : Model) (a b : T) :
    (sigma a b).den ρ = cell (a.den ρ) (fun x => b.den (push (one x) ρ)) := by
  funext v
  apply propext
  rw [den_sigma]
  cases v <;> simp [cell]
  exact ⟨by rintro ⟨_,_,⟨rfl,rfl⟩,h,k⟩; exact ⟨h,k⟩,fun h => ⟨_,_,⟨rfl,rfl⟩,h⟩⟩

theorem list_agrees (ρ : Model) (a : T) : (listOf a).den ρ = lists (a.den ρ) := by
  funext v
  apply propext
  rw [listOf,den_mu]
  have h (X : SetV) : (listBody a).den (push X ρ) = (listOp (a.den ρ)).step X := by
    change one Val.nil ⋓ pair (a.up.den (push X ρ)) X = _
    rw [den_up]
    funext w
    cases w <;> rfl
  simp only [h]
  rfl

variable {ρ : Model} {v : Val}

theorem g_inc (hv : callable v) (a b : T) :
    G (inc a b) ρ v ↔ G a ρ ⊑ G b ρ := by
  rw [Ty.sub_iff_empty]
  constructor
  · intro h x hx
    obtain ⟨_,_,e⟩ := h.2 x hx
    exact e
  · exact fun h => ⟨hv,fun x hx => False.elim (h x hx)⟩

theorem g_eqv (hv : callable v) (a b : T) :
    G (eqv a b) ρ v ↔ G a ρ = G b ρ := by
  change G (inc a b) ρ v ∧ G (inc b a) ρ v ↔ _
  rw [g_inc hv,g_inc hv]
  exact ⟨fun h => Ty.ext h.1 h.2, fun e => e ▸ ⟨Ty.refl _,Ty.refl _⟩⟩

theorem g_imp (a b : T) : G (imp a b) ρ v ↔ (G a ρ v → G b ρ v) := by
  change (¬ G a ρ v ∨ G b ρ v) ↔ _
  exact ⟨fun h x => h.elim (fun n => (n x).elim) id, fun h =>
    (Classical.em (G a ρ v)).elim (fun ha => .inr (h ha)) Or.inl⟩

theorem g_ex (a : T) : G (ex a) ρ v ↔ ∃ A : SetV, G a (push A ρ) v := by
  change (¬ ∀ A : SetV, ¬ G a (push A ρ) v) ↔ _
  simp

/-- Name the value of a subexpression by a fresh set, then use its name. -/
def named (p k : T) := ex (.meet p k)

theorem g_named {p k : T} {A : SetV}
    (h : ∀ X, G p (push X ρ) v ↔ X = A) :
    G (named p k) ρ v ↔ G k (push A ρ) v := by
  rw [named,g_ex]
  change (∃ X, G p (push X ρ) v ∧ G k (push X ρ) v) ↔ _
  simp only [h,exists_eq_left]

def bicond (p q : T) : T := .meet (imp p q) (imp q p)

theorem g_bicond (p q : T) : G (bicond p q) ρ v ↔ (G p ρ v ↔ G q ρ v) := by
  change G (imp p q) ρ v ∧ G (imp q p) ρ v ↔ _
  rw [g_imp,g_imp]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

/-- Express that z is the contract on a and b, using only guarded arrows. -/
def contractEq (z a b : T) : T :=
  .meet (imp (inc a .bot) (eqv z top))
        (imp (.neg (inc a .bot)) (eqv z (.arr a b)))

theorem g_contractEq (hv : callable v) (z a b : T) :
    G (contractEq z a b) ρ v ↔ G z ρ = contract (G a ρ) (G b ρ) := by
  change G (imp _ _) ρ v ∧ G (imp _ _) ρ v ↔ _
  rw [g_imp, g_imp, g_eqv hv, g_eqv hv, g_inc hv]
  change ((G a ρ ⊑ empty → G z ρ = G top ρ) ∧
    (¬ G (inc a .bot) ρ v → G z ρ = (G a ρ ⇛ G b ρ))) ↔ _
  rw [g_inc hv]
  by_cases e : ∃ x, G a ρ x
  · obtain ⟨x,hx⟩ := e
    have ne : ¬ G a ρ ⊑ empty := fun k => k _ hx
    change (_ ∧ (¬ G a ρ ⊑ empty → _)) ↔ _
    simp [ne,agree hx]
  · have h : G a ρ = empty := Ty.ext (fun x u => e ⟨x,u⟩) (fun _ f => False.elim f)
    have tt : G top ρ = any := den_top ρ
    change (_ ∧ (¬ G a ρ ⊑ empty → _)) ↔ _
    simp [h,Ty.refl,tt,(empty_domain _).1]

abbrev Ren := Nat → Nat
def shift (r : Ren) : Ren := fun i => r i + 1
def under (r : Ren) : Ren := push 1 (shift (shift (shift r)))

/-- Universal quantification is specified by its lower bounds. The variables
in the inner implication name the body result, input and candidate bound. -/
def glbEq (z p : T) := T.all (bicond (inc (.var 0) z.up)
  (.all (.all (imp p (inc (.var 2) (.var 0))))))

theorem g_glbEq (hv : callable v) {z p : T} {F : SetV → SetV}
    (h : ∀ Z A X, G p (push X (push A (push Z ρ))) v ↔ X = F A) :
    G (glbEq z p) ρ v ↔ G z ρ = fun x => ∀ A, F A x := by
  change (∀ Z, G (bicond _ _) (push Z ρ) v) ↔ _
  have bound (Z : SetV) : G (inc (.var 0) z.up) (push Z ρ) v ↔ Z ⊑ G z ρ := by
    rw [g_inc hv]
    simp only [G,eval_up]
    rfl
  have lower (Z : SetV) :
      G (.all (.all (imp p (inc (.var 2) (.var 0))))) (push Z ρ) v ↔
      ∀ A, Z ⊑ F A := by
    change (∀ A X, G (imp _ _) (push X (push A (push Z ρ))) v) ↔ _
    simp only [g_imp,g_inc hv,h,forall_eq]
    rfl
  simp only [g_bicond,bound,lower]
  constructor
  · intro eq
    exact Ty.ext (fun x m A => (eq _).mp (Ty.refl _) A x m)
      ((eq _).mpr (fun A _ m => m A))
  · intro e Z
    rw [e]
    exact ⟨fun s A x m => s x m A,fun s x m A => s A x m⟩

/-- Relational translation. r locates original free variables under the
extra name binders. z is the target expression for the result set. -/
def spec : T → Ren → T → T
  | .bot, _, z => eqv z .bot
  | .nil, _, z => eqv z .nil
  | .atom a, _, z => eqv z (.atom a)
  | .lam b, _, z => eqv z (.lam b)
  | .var i, r, z => eqv z (.var (r i))
  | .neg a, r, z => named (spec a (shift r) (.var 0)) (eqv z.up (.neg (.var 0)))
  | .join a b, r, z => named (spec a (shift r) (.var 0))
      (named (spec b (shift (shift r)) (.var 0)) (eqv z.up.up (.join (.var 1) (.var 0))))
  | .meet a b, r, z => named (spec a (shift r) (.var 0))
      (named (spec b (shift (shift r)) (.var 0)) (eqv z.up.up (.meet (.var 1) (.var 0))))
  | .prod a b, r, z => named (spec a (shift r) (.var 0))
      (named (spec b (shift (shift r)) (.var 0)) (eqv z.up.up (.prod (.var 1) (.var 0))))
  | .arr a b, r, z => named (spec a (shift r) (.var 0))
      (named (spec b (shift (shift r)) (.var 0)) (contractEq z.up.up (.var 1) (.var 0)))
  | .all b, r, z => glbEq z (spec b (under r) (.var 0))

theorem spec_iff (hv : callable v) (a : T) (r : Ren) (z : T) (ρ : Model) :
    G (spec a r z) ρ v ↔ G z ρ = a.den (ρ ∘ r) := by
  induction a generalizing r ρ z with
  | bot | nil | atom | lam | var => rw [spec,g_eqv hv]; rfl
  | neg a ih =>
    rw [spec,g_named (A := a.den (ρ ∘ r)) (fun X => ih _ _ _),g_eqv hv]
    simp only [G,eval_up]
    rfl
  | all b ih =>
    rw [spec]
    apply g_glbEq (F := fun A => b.den (push A (ρ ∘ r))) hv
    intro Z A X
    rw [ih]
    have e : push X (push A (push Z ρ)) ∘ under r = push A (ρ ∘ r) := by
      funext i
      cases i <;> rfl
    rw [e]
    rfl
  | join a b ia ib | meet a b ia ib | prod a b ia ib | arr a b ia ib =>
    rw [spec,g_named (A := a.den (ρ ∘ r)) (fun X => ia _ _ _),
      g_named (A := b.den (ρ ∘ r)) (fun X => ib _ _ _)]
    first | rw [g_eqv hv] | rw [g_contractEq hv]
    simp only [G,eval_up]
    rfl

def observer : T := .lam (.var 0)
def checkAt (a b : T) := named (spec a (shift id) (.var 0))
  (named (spec b (shift (shift id)) (.var 0)) (inc (.var 1) (.var 0)))

/-- Every inclusion, in either direction, is expressible using the original
tagged function semantics. No unguarded arrow occurs in the target model. -/
theorem translate_iff (a b : T) (ρ : Model) :
    G observer ρ ⊑ G (checkAt a b) ρ ↔ a.den ρ ⊑ b.den ρ := by
  let f := Val.closure (.var 0) []
  have hv : callable f := trivial
  change one f ⊑ _ ↔ _
  rw [one_sub,checkAt,g_named (A := a.den ρ) (fun _ => spec_iff hv _ _ _ _),
     g_named (A := b.den ρ) (fun _ => spec_iff hv _ _ _ _),g_inc hv]
  rfl

end ProofSTT.Algebra.Guarded
