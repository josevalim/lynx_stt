import ProofSTT.Foundation.Hierarchy.Lifting
import ProofSTT.Foundation.Arithmetic
import ProofSTT.Algebra.Math.Cuts

/-!
Dedekind cuts as level-one data. A real has exactly one representation.
Its payload contains the natural codes of *all* representatives in the
cut, with every non-code removed. The two arithmetic tests compile to
the arrow-free fragment of the revised foundation.
-/
namespace ProofSTT.Foundation.Hierarchy.Reals
open Term Ty Algebra.Arithmetic Algebra.Math Algebra.Math.Cuts
open Algebra.Upper (tuple nv tuple_val)

def token (x : Rep) := Algebra.T.encode (Cuts.encode x)
def partOf (A : VTy) : Pred := fun x => A (token x)
def code (P : Pred) : VTy := fun v => ∃ x, v = token x ∧ P x
def val (P : Pred) := Hierarchy.box (i := 0) (code P)

theorem token_inj {x y : Rep} (h : token x = token y) : x = y := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨d,f,g⟩ := y
  simpa [Cuts.encode] using Algebra.Vector.injective h

@[simp] theorem part_code (P : Pred) : partOf (code P) = P := by
  funext x; apply propext
  exact ⟨by rintro ⟨y,e,h⟩; exact (token_inj e).symm ▸ h,fun h => ⟨x,rfl,h⟩⟩

theorem code_order (P Q : Pred) : code P ⊑ code Q ↔ P ⊑ Q := by
  constructor
  · intro h x m
    have e : partOf (code Q) x := h _ ⟨x,rfl,m⟩
    rwa [part_code] at e
  · rintro h _ ⟨x,rfl,m⟩
    exact ⟨_,rfl,h x m⟩

theorem val_inj {P Q : Pred} (h : val P = val Q) : P = Q := by
  have e := (box_eq (i := 0) (code P) (code Q)).mp h
  simpa using congrArg partOf e

/-- All free number occurrences and all free set occurrences point to
their respective single argument. -/
def arith (p : Formula) (e s : Algebra.T) :=
  base (Upper.erase (p.compile (fun _ => e) (fun _ => s)))

theorem arith_valid {p : Formula} {e s : Algebra.T} (h : e.scopedAt 1) (k : s.scopedAt 1)
    (Γ : Scope) : (arith p e s).valid (0::Γ) 0 :=
  valid_append (Γ := [0]) (base_valid (n := 1) (Upper.erase_scope (p.scoped
    (e := fun _ => e) (s := fun _ => s) (fun _ => h) (fun _ => k)))) Γ

theorem arith_iff (ρ : Assignment) (p : Formula) {e s : Algebra.T} (n : Nat) (A : Ty Nat)
    (be : e.bare) (bs : s.bare) (h : e.den (ground ρ) = one (Algebra.T.encode n))
    (k : ∀ m, s.den (ground ρ) (Algebra.T.encode m) ↔ A m) :
    holds ρ (arith p e s) ↔ p.holds (fun _ => n) (fun _ => A) := by
  rw [holds,arith,base_eval,T.den,Upper.erase_den _ _ (p.bare (e := fun _ => e)
    (s := fun _ => s) (fun _ => be) (fun _ => bs))]
  exact p.correct _ (fun _ => h) (fun _ => k)

def isCut := arith (cut (.plain 0)) .nil (.var 0)
def hasCode : Formula := Q.ex (.eq (nv 3) (tuple (nv 2) (tuple (nv 1) (nv 0))))
def isCode := arith hasCode (.var 0) .bot
def numerals := base (Upper.erase Algebra.T.nat)
def codes := refineBy 0 numerals isCode
def reals := ex 0 (select isCut (.box (.meet (.var 0) codes.up)))

theorem valid_numerals (Γ : Scope) : numerals.valid Γ 0 :=
  valid_append (Γ := []) (base_valid (n := 0) (Upper.erase_scope (Algebra.T.scoped_nat 0))) Γ

theorem valid_codes (Γ : Scope) : codes.valid Γ 0 := by
  have h : isCode.valid (0::Γ) 0 := arith_valid (e := .var 0) (s := .bot) rfl rfl Γ
  exact Bool.and_eq_true_iff.mpr ⟨valid_numerals Γ,valid_select h (valid_here Γ 0)⟩

theorem valid_reals (Γ : Scope) : reals.valid Γ 1 := by
  have h : isCut.valid (0::Γ) 0 := arith_valid (e := .nil) (s := .var 0) rfl rfl Γ
  exact valid_ex (valid_select h (valid_box (a := .meet (.var 0) codes.up)
    (i := 0) (Bool.and_eq_true_iff.mpr ⟨valid_here Γ 0,valid_up (valid_codes Γ) 0⟩)))

variable (ρ : Assignment)

theorem isCut_iff (A : SetAt 0) : holds (add A ρ) isCut ↔ Cut (partOf A) := by
  let S : Ty Nat := fun n => A (Algebra.T.encode n)
  rw [isCut,arith_iff _ _ 0 S rfl rfl rfl (by
    intro m; change add A ρ 0 0 _ ↔ A _; rw [add_here]),cut_iff]
  rfl

theorem isCode_iff (n : Nat) : holds (add (i := 0) (one (Algebra.T.encode n)) ρ) isCode ↔
    ∃ r : Rep, n = Cuts.encode r := by
  rw [isCode,arith_iff _ _ n empty rfl rfl (by
    exact add_here (i := 0) _ ρ) (by intro; rfl)]
  simp only [hasCode,existsRep,Formula.holds,tuple_val]
  rfl

theorem eval_numerals (v : Val) : eval ρ 0 numerals v ↔ ∃ n, v = Algebra.T.encode n := by
  rw [numerals,base_eval,T.den,Upper.erase_den _ _ (by decide),Algebra.T.nat_den]

theorem eval_codes (v : Val) : eval ρ 0 codes v ↔ ∃ r, v = token r := by
  rw [codes,eval_refine,eval_numerals]
  constructor
  · rintro ⟨⟨n,rfl⟩,h⟩
    obtain ⟨r,rfl⟩ := (isCode_iff ..).mp h
    exact ⟨r,rfl⟩
  · rintro ⟨r,rfl⟩
    exact ⟨⟨_,rfl⟩,(isCode_iff ..).mpr ⟨r,rfl⟩⟩

theorem canonical (A : SetAt 0) :
    eval (add A ρ) 0 (.meet (.var 0) codes.up) = code (partOf A) := by
  funext v
  apply propext
  rw [eval_meet,eval_var,add_here,eval_up,eval_codes]
  exact ⟨by rintro ⟨u,x,rfl⟩; exact ⟨x,rfl,u⟩,by rintro ⟨x,rfl,h⟩; exact ⟨h,x,rfl⟩⟩

theorem eval_reals (z : Domain 1) :
    eval ρ 1 reals z ↔ ∃ P, Cut P ∧ z = val P := by
  rw [reals,eval_ex]
  simp only [eval_select,isCut_iff,eval_box,canonical,one]
  constructor
  · rintro ⟨A,h,e⟩
    exact ⟨_,h,e⟩
  · rintro ⟨P,h,rfl⟩
    exact ⟨code P,by rw [part_code]; exact ⟨h,rfl⟩⟩

@[simp] theorem eval_val (P : Pred) : eval ρ 1 reals (val P) ↔ Cut P := by
  rw [eval_reals]
  exact ⟨by rintro ⟨Q,h,e⟩; rwa [val_inj e],fun h => ⟨P,h,rfl⟩⟩

end ProofSTT.Foundation.Hierarchy.Reals
