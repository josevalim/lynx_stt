import ProofSTT.Algebra.Functions
import ProofSTT.Algebra.Terms

/-!
Computational terms for a dependent fragment. A pair is a two-element list
so both projections can be implemented with the existing list recursor.
Projection types require exactly this shape. Open terms are represented by
their sets of possible results, which may be empty before a typing proof.
-/
namespace ProofSTT.Algebra
open Ty

namespace T
variable (R : Behavior) (ρ : Model) (a b : T) (v : Val)

theorem interp_someVal : (someVal a b).interp R ρ v ↔
    ∃ x, a.interp R ρ x ∧ b.interp R (push (one x) ρ) v := by
  simp only [someVal,interp_ex,interp_meet,interp_bounded]
  constructor
  · rintro ⟨_,⟨x,rfl,hx⟩,h⟩
    exact ⟨x,hx,h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨_,⟨x,rfl,hx⟩,h⟩

theorem interp_collect : (collect b).interp R ρ v ↔ b.interp R (push (one v) ρ) v := by
  simp only [collect,interp_someVal,interp_top,interp_meet,interp_var,push,any,one]
  simp

theorem interp_applyTo {f x : Val} (hf : a.interp R ρ = one f) (hx : b.interp R ρ = one x) :
    (applyTo a b).interp R ρ v ↔ R.returns f x v := by
  rw [applyTo,interp_collect,interp_inc,interp_up,hf,one_sub]
  change R.arrow (b.up.interp R _) (one v) f ↔ _
  rw [interp_up,hx]
  constructor
  · intro h
    obtain ⟨_,r,e⟩ := h x rfl
    exact (show _ = v from e) ▸ r
  · intro h y e
    exact ⟨v,(show y = x from e).symm ▸ h,rfl⟩

theorem interp_call : (call a b).interp R ρ v ↔
    ∃ f x, a.interp R ρ f ∧ b.interp R ρ x ∧ R.returns f x v := by
  simp only [call,interp_someVal,interp_up]
  constructor
  · rintro ⟨f,hf,x,hx,h⟩
    exact ⟨f,x,hf,hx,(interp_applyTo _ _ _ _ _ (f := f) (x := x) rfl rfl).mp h⟩
  · rintro ⟨f,x,hf,hx,h⟩
    exact ⟨f,hf,x,hx,(interp_applyTo _ _ _ _ _ (f := f) (x := x) rfl rfl).mpr h⟩

theorem interp_sigma : (sigma a b).interp R ρ v ↔
    ∃ x y, v = .cons x y ∧ a.interp R ρ x ∧ b.interp R (push (one x) ρ) y := by
  rw [sigma,interp_someVal]
  cases v <;> simp [interp,eval,pair,push,one]
  constructor
  · rintro ⟨_,h,rfl,k⟩
    exact ⟨_,_,⟨rfl,rfl⟩,h,k⟩
  · rintro ⟨_,_,⟨rfl,rfl⟩,h,k⟩
    exact ⟨_,h,rfl,k⟩

end T

namespace Dependent
open T

def tuple (x y : T) := T.prod x (.prod y .nil)
def sum (a b : T) := T.sigma a (.prod b .nil)

def fst (p : T) :=
  T.collect (T.someVal T.top (T.inc (tuple (.var 1) (.var 0)) p.up.up))
def snd (p : T) :=
  T.collect (T.someVal T.top (T.inc (tuple (.var 0) (.var 1)) p.up.up))

def pack (x y : Val) := Val.cons x (.cons y .nil)

inductive Term where
  | var (index : Nat)
  | nil
  | atom (name : String)
  | pair (left right : Term)
  | fst (p : Term)
  | snd (p : Term)
  | app (fn arg : Term)
  | lam (body : Term)
  deriving Repr, DecidableEq

def project (first : Bool) (e : Expr) : Expr :=
  let head := Expr.recList .nil (.var 1)
  if first then .app head e else .app head (.app (.recList .nil (.var 2)) e)

def Term.erase : Term → Expr
  | .var i => .var i
  | .nil => .nil
  | .atom a => .atom a
  | .pair x y => .cons x.erase (.cons y.erase .nil)
  | .fst p => project true p.erase
  | .snd p => project false p.erase
  | .app f x => .app f.erase x.erase
  | .lam b => .lam b.erase

def Term.out (ts : List T) : Term → T
  | .var i => ts[i]?.getD .bot
  | .nil => .nil
  | .atom a => .atom a
  | .pair x y => tuple (x.out ts) (y.out ts)
  | .fst p => Dependent.fst (p.out ts)
  | .snd p => Dependent.snd (p.out ts)
  | .app f x => T.call (f.out ts) (x.out ts)
  | .lam b => T.close ts b.erase

def typed (v a : T) := T.meet (single v) (inc v a)
def named : List T → T
  | [] => top
  | x :: ts => .meet (single x) (named ts)

variable {R : Behavior} {ρ : Model} {ts : List T} {σ : Env}

theorem typed_iff (R : Behavior) (ρ : Model) (v a : T) (w : Val) :
    (typed v a).interp R ρ w ↔ ∃ x, v.interp R ρ = one x ∧ a.interp R ρ x := by
  rw [typed,interp_meet,interp_single,interp_inc]
  constructor
  · rintro ⟨⟨x,k⟩,u⟩
    exact ⟨x,k,u _ (by rw [k]; rfl)⟩
  · rintro ⟨x,k,u⟩
    exact ⟨⟨x,k⟩,by rw [k,one_sub]; exact u⟩

inductive Names (R : Behavior) (ρ : Model) : List T → Env → Prop where
  | nil : Names R ρ [] []
  | cons {t x ts σ} : t.interp R ρ = one x → Names R ρ ts σ → Names R ρ (t::ts) (x::σ)

theorem named_iff (R : Behavior) (ρ : Model) (ts) (w : Val) :
    (named ts).interp R ρ w ↔ ∃ σ, Names R ρ ts σ := by
  induction ts with
  | nil => exact ⟨fun _ => ⟨_,.nil⟩,fun _ n => n⟩
  | cons t ts i =>
    rw [named,interp_meet,interp_single,i]
    constructor
    · rintro ⟨⟨x,k⟩,⟨σ,h⟩⟩
      exact ⟨_,.cons k h⟩
    · rintro ⟨σ,h⟩
      cases h with
      | cons k p => exact ⟨⟨_,k⟩,⟨_,p⟩⟩

theorem Names.close (h : Names R ρ ts σ) (e : Expr) :
    (T.close ts e).interp R ρ = one (.closure e σ) := by
  induction h generalizing e with
  | nil => rfl
  | @cons t x ts σ m _ i =>
    funext v
    apply propext
    rw [T.close,interp_applyTo R _ _ _ _ (i _) m]
    have r : R.returns (.closure (.lam e) σ) x (.closure e (x::σ)) := R.includes ⟨2,rfl⟩
    exact ⟨fun s => R.unique s r,fun k => (show v = _ from k).symm ▸ r⟩

theorem Names.get (h : Names R ρ ts σ) (i : Nat) (v) :
    (ts[i]?.getD .bot).interp R ρ v ↔ σ[i]? = some v := by
  induction h generalizing i with
  | nil => simp [interp_bot,empty]
  | cons m _ k =>
    cases i with
    | zero => simp [m,one,eq_comm]
    | succ i => exact k i

theorem tuple_iff (R : Behavior) (ρ : Model) (a b : T) (v : Val) :
    (tuple a b).interp R ρ v ↔
      ∃ x y, v = pack x y ∧ a.interp R ρ x ∧ b.interp R ρ y := by
  cases v with
  | cons x t => cases t <;> simp [tuple,pack,interp,eval,Algebra.pair,one,and_assoc] <;> grind
  | _ => simp [tuple,pack,interp,eval,Algebra.pair]

theorem sum_iff (R : Behavior) (ρ : Model) (a b : T) (v : Val) :
    (sum a b).interp R ρ v ↔
      ∃ x y, v = pack x y ∧ a.interp R ρ x ∧ b.interp R (push (one x) ρ) y := by
  rw [sum,interp_sigma]
  constructor
  · rintro ⟨x,t,rfl,k,p⟩
    cases t <;> try contradiction
    obtain ⟨u,rfl⟩ := p
    exact ⟨_,_,rfl,k,u⟩
  · rintro ⟨x,y,rfl,k,u⟩
    exact ⟨_,_,rfl,k,u,rfl⟩

theorem tuple_one (x y) : Algebra.pair (one x) (Algebra.pair (one y) (one .nil)) = one (pack x y) :=
  by rw [pair_one,pair_one]; rfl

theorem fst_iff (R : Behavior) (ρ : Model) (p : T) (v : Val) :
    (fst p).interp R ρ v ↔ ∃ y, p.interp R ρ (pack v y) := by
  simp only [fst,interp_collect,interp_someVal,interp_top,any,true_and,interp_inc,interp_up]
  change (∃ y, Algebra.pair (one v) (Algebra.pair (one y) (one .nil)) ⊑ p.interp R ρ) ↔ _
  simp only [tuple_one,one_sub]

theorem snd_iff (R : Behavior) (ρ : Model) (p : T) (v : Val) :
    (snd p).interp R ρ v ↔ ∃ x, p.interp R ρ (pack x v) := by
  simp only [snd,interp_collect,interp_someVal,interp_top,any,true_and,interp_inc,interp_up]
  change (∃ x, Algebra.pair (one x) (Algebra.pair (one v) (one .nil)) ⊑ p.interp R ρ) ↔ _
  simp only [tuple_one,one_sub]

end Dependent
end ProofSTT.Algebra
