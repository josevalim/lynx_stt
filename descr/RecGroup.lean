module

public import Erlang.program
public import RecInstance

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The nodes of a group are finitely many: equations hold finitely many constructor arguments, and evaluating them
only makes nodes of those arguments. -/

/-- Equations whose constructor arguments lie in `A`. -/
inductive SynA (Nm : Term → Prop) (A : List Term) : Bool → Term → Prop
  | leaf {x : Term} (arg : Bool) : ElemTerm x → SynA Nm A arg x
  | var {n : Term} (arg : Bool) : Nm n → SynA Nm A arg (.tuple #[.atom "var", n])
  | or {l r : Term} (arg : Bool) : SynA Nm A Bool.false l → SynA Nm A Bool.false r →
      SynA Nm A arg (.tuple #[.atom "or", l, r])
  | and {l r : Term} (arg : Bool) : SynA Nm A Bool.false l → SynA Nm A Bool.false r →
      SynA Nm A arg (.tuple #[.atom "and", l, r])
  | diff {l r : Term} (arg : Bool) : SynA Nm A Bool.false l → SynA Nm A Bool.false r →
      SynA Nm A arg (.tuple #[.atom "diff", l, r])
  | not {x : Term} (arg : Bool) : SynA Nm A Bool.false x → SynA Nm A arg (.tuple #[.atom "not", x])
  | list {x : Term} (arg : Bool) : x ∈ A → SynA Nm A Bool.true x → SynA Nm A arg (.tuple #[.atom "list", x])
  | nel {x : Term} (arg : Bool) : x ∈ A → SynA Nm A Bool.true x →
      SynA Nm A arg (.tuple #[.atom "non_empty_list", x])
  | nelt {x y : Term} (arg : Bool) : x ∈ A → y ∈ A → SynA Nm A Bool.true x → SynA Nm A Bool.true y →
      SynA Nm A arg (.tuple #[.atom "non_empty_list", x, y])
  | tuple {l : List Term} (arg : Bool) : (∀ a ∈ l, a ∈ A) → (∀ a ∈ l, SynA Nm A Bool.true a) →
      SynA Nm A arg (.tuple #[.atom "tuple", Term.list l])
  | otuple {l : List Term} (arg : Bool) : (∀ a ∈ l, a ∈ A) → (∀ a ∈ l, SynA Nm A Bool.true a) →
      SynA Nm A arg (.tuple #[.atom "open_tuple", Term.list l])
  | fn {l : List Term} {r : Term} (arg : Bool) : (∀ a ∈ l, a ∈ A) → (∀ a ∈ l, SynA Nm A Bool.true a) → r ∈ A →
      SynA Nm A Bool.true r → SynA Nm A arg (.tuple #[.atom "fun", Term.list l, r])

theorem SynA.mono {Nm : Term → Prop} {A A' : List Term} (sub : ∀ a ∈ A, a ∈ A') {arg : Bool} {x : Term}
    (h : SynA Nm A arg x) : SynA Nm A' arg x := by
  induction h with
  | leaf arg e => exact .leaf arg e
  | var arg n => exact .var arg n
  | or arg _ _ ihl ihr => exact .or arg ihl ihr
  | and arg _ _ ihl ihr => exact .and arg ihl ihr
  | diff arg _ _ ihl ihr => exact .diff arg ihl ihr
  | not arg _ ih => exact .not arg ih
  | list arg m _ ih => exact .list arg (sub _ m) ih
  | nel arg m _ ih => exact .nel arg (sub _ m) ih
  | nelt arg mx my _ _ ihx ihy => exact .nelt arg (sub _ mx) (sub _ my) ihx ihy
  | tuple arg ml _ ih => exact .tuple arg (fun a ma => sub _ (ml a ma)) ih
  | otuple arg ml _ ih => exact .otuple arg (fun a ma => sub _ (ml a ma)) ih
  | fn arg ml _ mr _ ih ihr => exact .fn arg (fun a ma => sub _ (ml a ma)) ih (sub _ mr) ihr

/-- Finitely many sets of arguments, each closed for one item, merge into one closed for all. -/
theorem args_list {α : Type} {Nm : Term → Prop} (P : List Term → α → Prop)
    (mono : ∀ {A A' : List Term}, (∀ a ∈ A, a ∈ A') → ∀ x, P A x → P A' x) :
    ∀ l : List α, (∀ x ∈ l, ∃ A : List Term, P A x ∧ ∀ a ∈ A, SynA Nm A Bool.true a) →
      ∃ A : List Term, (∀ x ∈ l, P A x) ∧ ∀ a ∈ A, SynA Nm A Bool.true a
  | [], _ => ⟨[], by simp, by simp⟩
  | x :: xs, h => by
    obtain ⟨A₁, h₁, c₁⟩ := h x List.mem_cons_self
    obtain ⟨A₂, h₂, c₂⟩ := args_list P mono xs fun y m => h y (List.mem_cons_of_mem _ m)
    have s₁ : ∀ a ∈ A₁, a ∈ A₁ ++ A₂ := fun a m => List.mem_append_left _ m
    have s₂ : ∀ a ∈ A₂, a ∈ A₁ ++ A₂ := fun a m => List.mem_append_right _ m
    refine ⟨A₁ ++ A₂, fun y my => ?_, fun a ma => ?_⟩
    · rcases List.mem_cons.mp my with rfl | my
      · exact mono s₁ _ h₁
      · exact mono s₂ _ (h₂ y my)
    · rcases List.mem_append.mp ma with ma | ma
      · exact (c₁ a ma).mono s₁
      · exact (c₂ a ma).mono s₂

/-- Equations hold finitely many constructor arguments, closed under taking arguments. -/
theorem syn_args {Nm : Term → Prop} {arg : Bool} {x : Term} (h : Syn Nm arg x) :
    ∃ A : List Term, SynA Nm A arg x ∧ ∀ a ∈ A, SynA Nm A Bool.true a := by
  have two : ∀ {u v : Term} {bu bv : Bool}, (∃ A, SynA Nm A bu u ∧ ∀ a ∈ A, SynA Nm A Bool.true a) →
      (∃ A, SynA Nm A bv v ∧ ∀ a ∈ A, SynA Nm A Bool.true a) →
      ∃ A, SynA Nm A bu u ∧ SynA Nm A bv v ∧ ∀ a ∈ A, SynA Nm A Bool.true a := by
    rintro u v bu bv ⟨A₁, h₁, c₁⟩ ⟨A₂, h₂, c₂⟩
    have s₁ : ∀ a ∈ A₁, a ∈ A₁ ++ A₂ := fun a m => List.mem_append_left _ m
    have s₂ : ∀ a ∈ A₂, a ∈ A₁ ++ A₂ := fun a m => List.mem_append_right _ m
    refine ⟨A₁ ++ A₂, h₁.mono s₁, h₂.mono s₂, fun a ma => ?_⟩
    rcases List.mem_append.mp ma with ma | ma
    · exact (c₁ a ma).mono s₁
    · exact (c₂ a ma).mono s₂
  have cons1 : ∀ {u : Term} (A : List Term), SynA Nm A Bool.true u → (∀ a ∈ A, SynA Nm A Bool.true a) →
      ∀ a ∈ u :: A, SynA Nm (u :: A) Bool.true a := by
    intro u A hu c a ma
    have s : ∀ b ∈ A, b ∈ u :: A := fun b m => List.mem_cons_of_mem _ m
    rcases List.mem_cons.mp ma with rfl | ma
    · exact hu.mono s
    · exact (c a ma).mono s
  induction h with
  | leaf arg e => exact ⟨[], .leaf arg e, by simp⟩
  | var arg n => exact ⟨[], .var arg n, by simp⟩
  | or arg _ _ ihl ihr =>
    obtain ⟨A, hl, hr, c⟩ := two ihl ihr; exact ⟨A, .or arg hl hr, c⟩
  | and arg _ _ ihl ihr =>
    obtain ⟨A, hl, hr, c⟩ := two ihl ihr; exact ⟨A, .and arg hl hr, c⟩
  | diff arg _ _ ihl ihr =>
    obtain ⟨A, hl, hr, c⟩ := two ihl ihr; exact ⟨A, .diff arg hl hr, c⟩
  | not arg _ ih =>
    obtain ⟨A, hx, c⟩ := ih; exact ⟨A, .not arg hx, c⟩
  | @list x arg _ ih =>
    obtain ⟨A, hx, c⟩ := ih
    have s : ∀ b ∈ A, b ∈ x :: A := fun b m => List.mem_cons_of_mem _ m
    exact ⟨x :: A, .list arg List.mem_cons_self (hx.mono s), cons1 A hx c⟩
  | @nel x arg _ ih =>
    obtain ⟨A, hx, c⟩ := ih
    have s : ∀ b ∈ A, b ∈ x :: A := fun b m => List.mem_cons_of_mem _ m
    exact ⟨x :: A, .nel arg List.mem_cons_self (hx.mono s), cons1 A hx c⟩
  | @nelt x y arg _ _ ihx ihy =>
    obtain ⟨A, hx, hy, c⟩ := two ihx ihy
    have s : ∀ b ∈ A, b ∈ x :: y :: A := fun b m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
    refine ⟨x :: y :: A, .nelt arg List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (hx.mono s)
      (hy.mono s), fun a ma => ?_⟩
    rcases List.mem_cons.mp ma with rfl | ma
    · exact hx.mono s
    rcases List.mem_cons.mp ma with rfl | ma
    · exact hy.mono s
    · exact (c a ma).mono s
  | @tuple l arg _ ih =>
    obtain ⟨A, h, c⟩ := args_list (Nm := Nm) (fun A a => SynA Nm A Bool.true a) (fun s _ h => h.mono s) l ih
    have s : ∀ b ∈ A, b ∈ l ++ A := fun b m => List.mem_append_right _ m
    refine ⟨l ++ A, .tuple arg (fun a ma => List.mem_append_left _ ma) (fun a ma => (h a ma).mono s), fun a ma => ?_⟩
    rcases List.mem_append.mp ma with ma | ma
    · exact (h a ma).mono s
    · exact (c a ma).mono s
  | @otuple l arg _ ih =>
    obtain ⟨A, h, c⟩ := args_list (Nm := Nm) (fun A a => SynA Nm A Bool.true a) (fun s _ h => h.mono s) l ih
    have s : ∀ b ∈ A, b ∈ l ++ A := fun b m => List.mem_append_right _ m
    refine ⟨l ++ A, .otuple arg (fun a ma => List.mem_append_left _ ma) (fun a ma => (h a ma).mono s), fun a ma => ?_⟩
    rcases List.mem_append.mp ma with ma | ma
    · exact (h a ma).mono s
    · exact (c a ma).mono s
  | @fn l r arg _ _ ih ihr =>
    obtain ⟨A, h, c⟩ := args_list (Nm := Nm) (fun A a => SynA Nm A Bool.true a) (fun s _ h => h.mono s) (r :: l)
      (fun a ma => by
        rcases List.mem_cons.mp ma with rfl | ma
        · exact ihr
        · exact ih a ma)
    have s : ∀ b ∈ A, b ∈ (r :: l) ++ A := fun b m => List.mem_append_right _ m
    refine ⟨(r :: l) ++ A, .fn arg (fun a ma => List.mem_append_left _ (List.mem_cons_of_mem _ ma))
      (fun a ma => (h a (List.mem_cons_of_mem _ ma)).mono s) (List.mem_append_left _ List.mem_cons_self)
      ((h r List.mem_cons_self).mono s), fun a ma => ?_⟩
    rcases List.mem_append.mp ma with ma | ma
    · exact (h a ma).mono s
    · exact (c a ma).mono s

end Elixir.STTDescrProofsTest.Nest
