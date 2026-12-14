import SetTT.Syntax

/-!
# Substitution lemmas

The usual algebra of de Bruijn renamings and substitutions, for terms and types.
-/

namespace SetTT

@[simp] theorem scons_zero {α : Type} (a : α) (σ : Nat → α) : (a ⊳ σ) 0 = a := rfl
@[simp] theorem scons_succ {α : Type} (a : α) (σ : Nat → α) (i : Nat) : (a ⊳ σ) (i + 1) = σ i := rfl
@[simp] theorem upr_zero (r : Nat → Nat) : upr r 0 = 0 := rfl
@[simp] theorem upr_succ (r : Nat → Nat) (i : Nat) : upr r (i + 1) = r i + 1 := rfl

theorem scons_comp {α β : Type} (f : α → β) (a : α) (σ : Nat → α) :
    (fun i => f ((a ⊳ σ) i)) = (f a ⊳ fun i => f (σ i)) := by
  funext i; cases i <;> rfl

theorem scons_comp_upr {α : Type} (a : α) (σ : Nat → α) (r : Nat → Nat) :
    (fun i => (a ⊳ σ) (upr r i)) = (a ⊳ fun i => σ (r i)) := by
  funext i; cases i <;> rfl

theorem scons_eta {α : Type} (σ : Nat → α) : (σ 0 ⊳ fun i => σ (i + 1)) = σ := by
  funext i; cases i <;> rfl

theorem upr_comp (r s : Nat → Nat) : (fun i => upr s (upr r i)) = upr (fun i => s (r i)) := by
  funext i; cases i <;> rfl

theorem upr_id : upr (fun i => i) = fun i => i := by
  funext i; cases i <;> rfl

theorem upr_succ_comp (r : Nat → Nat) : (fun i => upr r (Nat.succ i)) = fun i => Nat.succ (r i) := by
  funext i; rfl

namespace Tm

theorem rename_rename (t : Tm) : ∀ (r s : Nat → Nat), (t.rename r).rename s = t.rename fun i => s (r i) := by
  induction t with
  | var i => intro r s; rfl
  | atom | int | clo => intro r s; rfl
  | pair a b iha ihb => intro r s; simp [rename, iha, ihb]
  | code f a b iha ihb => intro r s; simp [rename, iha, ihb]
  | prim p a b iha ihb => intro r s; simp [rename, iha, ihb]
  | fst a ih => intro r s; simp [rename, ih]
  | snd a ih => intro r s; simp [rename, ih]
  | fix b ih => intro r s; simp [rename, ih, upr_comp]
  | app f a ihf iha => intro r s; simp [rename, ihf, iha]
  | case e t e₁ e₂ ih ih₁ ih₂ => intro r s; simp [rename, ih, ih₁, ih₂]

theorem rename_id (t : Tm) : t.rename (fun i => i) = t := by
  induction t with
  | var i => rfl
  | atom | int | clo => rfl
  | pair a b iha ihb => simp [rename, iha, ihb]
  | code f a b iha ihb => simp [rename, iha, ihb]
  | prim p a b iha ihb => simp [rename, iha, ihb]
  | fst a ih => simp [rename, ih]
  | snd a ih => simp [rename, ih]
  | fix b ih => simp [rename, upr_id, ih]
  | app f a ihf iha => simp [rename, ihf, iha]
  | case e t e₁ e₂ ih ih₁ ih₂ => simp [rename, ih, ih₁, ih₂]

theorem ups_upr (σ : Nat → Tm) (r : Nat → Nat) :
    (fun i => ups σ (upr r i)) = ups fun i => σ (r i) := by
  funext i; cases i <;> rfl

theorem subst_rename (t : Tm) : ∀ (r : Nat → Nat) (σ : Nat → Tm), (t.rename r).subst σ = t.subst fun i => σ (r i) := by
  induction t with
  | var i => intro r σ; rfl
  | atom | int | clo => intro r σ; rfl
  | pair a b iha ihb => intro r σ; simp [rename, subst, iha, ihb]
  | code f a b iha ihb => intro r σ; simp [rename, subst, iha, ihb]
  | prim p a b iha ihb => intro r σ; simp [rename, subst, iha, ihb]
  | fst a ih => intro r σ; simp [rename, subst, ih]
  | snd a ih => intro r σ; simp [rename, subst, ih]
  | fix b ih => intro r σ; simp [rename, subst, ih, ups_upr]
  | app f a ihf iha => intro r σ; simp [rename, subst, ihf, iha]
  | case e t e₁ e₂ ih ih₁ ih₂ => intro r σ; simp [rename, subst, ih, ih₁, ih₂]

theorem upr_ups (σ : Nat → Tm) (r : Nat → Nat) :
    (fun i => (ups σ i).rename (upr r)) = ups fun i => (σ i).rename r := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp only [ups, scons_succ, shift, rename_rename]; rfl

theorem rename_subst (t : Tm) : ∀ (σ : Nat → Tm) (r : Nat → Nat),
    (t.subst σ).rename r = t.subst fun i => (σ i).rename r := by
  induction t with
  | var i => intro σ r; rfl
  | atom | int | clo => intro σ r; rfl
  | pair a b iha ihb => intro σ r; simp [rename, subst, iha, ihb]
  | code f a b iha ihb => intro σ r; simp [rename, subst, iha, ihb]
  | prim p a b iha ihb => intro σ r; simp [rename, subst, iha, ihb]
  | fst a ih => intro σ r; simp [rename, subst, ih]
  | snd a ih => intro σ r; simp [rename, subst, ih]
  | fix b ih => intro σ r; simp [rename, subst, ih, upr_ups]
  | app f a ihf iha => intro σ r; simp [rename, subst, ihf, iha]
  | case e t e₁ e₂ ih ih₁ ih₂ => intro σ r; simp [rename, subst, ih, ih₁, ih₂]

theorem ups_comp (σ τ : Nat → Tm) :
    (fun i => (ups σ i).subst (ups τ)) = ups fun i => (σ i).subst τ := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [ups, scons_succ, shift, subst_rename, rename_subst]

theorem subst_subst (t : Tm) : ∀ (σ τ : Nat → Tm), (t.subst σ).subst τ = t.subst fun i => (σ i).subst τ := by
  induction t with
  | var i => intro σ τ; rfl
  | atom | int | clo => intro σ τ; rfl
  | pair a b iha ihb => intro σ τ; simp [subst, iha, ihb]
  | code f a b iha ihb => intro σ τ; simp [subst, iha, ihb]
  | prim p a b iha ihb => intro σ τ; simp [subst, iha, ihb]
  | fst a ih => intro σ τ; simp [subst, ih]
  | snd a ih => intro σ τ; simp [subst, ih]
  | fix b ih => intro σ τ; simp [subst, ih, ups_comp]
  | app f a ihf iha => intro σ τ; simp [subst, ihf, iha]
  | case e t e₁ e₂ ih ih₁ ih₂ => intro σ τ; simp [subst, ih, ih₁, ih₂]

theorem ups_var : ups Tm.var = Tm.var := by
  funext i; cases i <;> rfl

theorem subst_var (t : Tm) : t.subst Tm.var = t := by
  induction t with
  | var i => rfl
  | atom | int | clo => rfl
  | pair a b iha ihb => simp [subst, iha, ihb]
  | code f a b iha ihb => simp [subst, iha, ihb]
  | prim p a b iha ihb => simp [subst, iha, ihb]
  | fst a ih => simp [subst, ih]
  | snd a ih => simp [subst, ih]
  | fix b ih => simp [subst, ups_var, ih]
  | app f a ihf iha => simp [subst, ihf, iha]
  | case e t e₁ e₂ ih ih₁ ih₂ => simp [subst, ih, ih₁, ih₂]

theorem rename_eq_subst (t : Tm) (r : Nat → Nat) : t.rename r = t.subst fun i => .var (r i) := by
  rw [← subst_var (t.rename r), subst_rename]

theorem close_rename (t : Tm) (r : Nat → Nat) (ρ : Env) : (t.rename r).close ρ = t.close fun i => ρ (r i) := by
  simp [close, subst_rename]

@[simp] theorem close_shift (t : Tm) (v : Val) (ρ : Env) : t.shift.close (v ⊳ ρ) = t.close ρ := by
  simp [shift, close_rename]

theorem close_subst (t : Tm) (σ : Nat → Tm) (ρ : Env) :
    (t.subst σ).close ρ = t.subst fun i => (σ i).close ρ := by
  simp [close, subst_subst]

/-- Substituting a closed term (one whose variables are all replaced by values) again changes
nothing. -/
theorem _root_.SetTT.Val.tm_subst (v : Val) (σ : Nat → Tm) : v.tm.subst σ = v.tm := by
  induction v with
  | pair v w ihv ihw => simp [Val.tm, subst, ihv, ihw]
  | code f v w ihv ihw => simp [Val.tm, subst, ihv, ihw]
  | _ => rfl

theorem _root_.SetTT.Val.tm_rename (v : Val) (r : Nat → Nat) : v.tm.rename r = v.tm := by
  rw [rename_eq_subst, Val.tm_subst]

theorem subst_close (t : Tm) (ρ : Env) (σ : Nat → Tm) : (t.close ρ).subst σ = t.close ρ := by
  simp [close, subst_subst, Val.tm_subst]

end Tm

namespace Ty

theorem rename_rename (A : Ty) : ∀ (r s : Nat → Nat), (A.rename r).rename s = A.rename fun i => s (r i) := by
  induction A with
  | prod A B iha ihb | or A B iha ihb | and A B iha ihb => intro r s; simp [rename, iha, ihb]
  | arr A B iha ihb | all A B iha ihb | ex A B iha ihb => intro r s; simp [rename, iha, ihb, upr_comp]
  | not A ih | mu A ih | lfp A ih | allT A ih | exT A ih => intro r s; simp [rename, ih]
  | eq a b | lt a b | ext a b => intro r s; simp [rename, Tm.rename_rename]
  | sing a => intro r s; simp [rename, Tm.rename_rename]
  | el a => intro r s; simp [rename, Tm.rename_rename]
  | univL a => intro r s; simp [rename, Tm.rename_rename]
  | holds a => intro r s; simp [rename, Tm.rename_rename]
  | _ => intro r s; rfl

theorem subst_rename (A : Ty) : ∀ (r : Nat → Nat) (σ : Nat → Tm), (A.rename r).subst σ = A.subst fun i => σ (r i) := by
  induction A with
  | prod A B iha ihb | or A B iha ihb | and A B iha ihb => intro r σ; simp [rename, subst, iha, ihb]
  | arr A B iha ihb | all A B iha ihb | ex A B iha ihb =>
    intro r σ; simp [rename, subst, iha, ihb, Tm.ups_upr]
  | not A ih | mu A ih | lfp A ih | allT A ih | exT A ih => intro r σ; simp [rename, subst, ih]
  | eq a b | lt a b | ext a b => intro r σ; simp [rename, subst, Tm.subst_rename]
  | sing a => intro r σ; simp [rename, subst, Tm.subst_rename]
  | el a => intro r σ; simp [rename, subst, Tm.subst_rename]
  | univL a => intro r σ; simp [rename, subst, Tm.subst_rename]
  | holds a => intro r σ; simp [rename, subst, Tm.subst_rename]
  | _ => intro r σ; rfl

theorem rename_subst (A : Ty) : ∀ (σ : Nat → Tm) (r : Nat → Nat),
    (A.subst σ).rename r = A.subst fun i => (σ i).rename r := by
  induction A with
  | prod A B iha ihb | or A B iha ihb | and A B iha ihb => intro σ r; simp [rename, subst, iha, ihb]
  | arr A B iha ihb | all A B iha ihb | ex A B iha ihb =>
    intro σ r; simp [rename, subst, iha, ihb, Tm.upr_ups]
  | not A ih | mu A ih | lfp A ih | allT A ih | exT A ih => intro σ r; simp [rename, subst, ih]
  | eq a b | lt a b | ext a b => intro σ r; simp [rename, subst, Tm.rename_subst]
  | sing a => intro σ r; simp [rename, subst, Tm.rename_subst]
  | el a => intro σ r; simp [rename, subst, Tm.rename_subst]
  | univL a => intro σ r; simp [rename, subst, Tm.rename_subst]
  | holds a => intro σ r; simp [rename, subst, Tm.rename_subst]
  | _ => intro σ r; rfl

theorem subst_subst (A : Ty) : ∀ (σ τ : Nat → Tm), (A.subst σ).subst τ = A.subst fun i => (σ i).subst τ := by
  induction A with
  | prod A B iha ihb | or A B iha ihb | and A B iha ihb => intro σ τ; simp [subst, iha, ihb]
  | arr A B iha ihb | all A B iha ihb | ex A B iha ihb =>
    intro σ τ; simp [subst, iha, ihb, Tm.ups_comp]
  | not A ih | mu A ih | lfp A ih | allT A ih | exT A ih => intro σ τ; simp [subst, ih]
  | eq a b | lt a b | ext a b => intro σ τ; simp [subst, Tm.subst_subst]
  | sing a => intro σ τ; simp [subst, Tm.subst_subst]
  | el a => intro σ τ; simp [subst, Tm.subst_subst]
  | univL a => intro σ τ; simp [subst, Tm.subst_subst]
  | holds a => intro σ τ; simp [subst, Tm.subst_subst]
  | _ => intro σ τ; rfl

theorem subst_var (A : Ty) : A.subst Tm.var = A := by
  induction A with
  | prod A B iha ihb | or A B iha ihb | and A B iha ihb => simp [subst, iha, ihb]
  | arr A B iha ihb | all A B iha ihb | ex A B iha ihb => simp [subst, iha, ihb, Tm.ups_var]
  | not A ih | mu A ih | lfp A ih | allT A ih | exT A ih => simp [subst, ih]
  | eq a b | lt a b | ext a b => simp [subst, Tm.subst_var]
  | sing a => simp [subst, Tm.subst_var]
  | el a => simp [subst, Tm.subst_var]
  | univL a => simp [subst, Tm.subst_var]
  | holds a => simp [subst, Tm.subst_var]
  | _ => rfl

theorem rename_eq_subst (A : Ty) (r : Nat → Nat) : A.rename r = A.subst fun i => .var (r i) := by
  rw [← subst_var (A.rename r), subst_rename]

end Ty

end SetTT
