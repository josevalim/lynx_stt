import ProofSTT.Foundation.Recursive
import ProofSTT.Algebra.Guarded

/-!
Two exact translations from the earlier syntax. Its bare contracts
quantify over all values. Intersection over singleton inputs preserves
that convention even at the empty domain. For the callable-only total
model, translate each arrow directly to the derived total arrow.
-/
namespace ProofSTT.Foundation.Legacy
open Ty

abbrev Old := Algebra.T
abbrev Constructor := T → T → T

def translate (arrow : Constructor) : Old → T
  | .bot => .bot
  | .nil => .nil
  | .atom a => .atom a
  | .lam e => .lam e
  | .var n => .var n
  | .join a b => .join (translate arrow a) (translate arrow b)
  | .meet a b => .meet (translate arrow a) (translate arrow b)
  | .neg a => .neg (translate arrow a)
  | .prod a b => .prod (translate arrow a) (translate arrow b)
  | .arr a b => arrow (translate arrow a) (translate arrow b)
  | .all b => .all (translate arrow b)

def contract (a b : T) := T.iInter a (T.total (.var 0) b.up)
abbrev embed := translate contract
abbrev guarded := translate T.total

theorem contract_den (ρ : Model) (a b : T) :
    (contract a b).den ρ = Algebra.contract (a.den ρ) (b.den ρ) := by
  funext f
  apply propext
  rw [contract,T.den,T.eval_iInter]
  constructor
  · intro h x m
    obtain ⟨y,e,k⟩ := ((T.total_iff ..).mp (h x m)).2 x rfl
    exact ⟨y,e,by simpa only [T.den,T.eval_up] using k⟩
  · intro h x m
    obtain ⟨y,e,k⟩ := h x m
    refine (T.total_iff ..).mpr ⟨ordinary.success_callable e,?_⟩
    rintro z (r : z = x); subst z
    exact ⟨y,e,by simpa only [T.den,T.eval_up] using k⟩

theorem push_eq (X : VTy) (ρ : Model) : push X ρ = Algebra.push X ρ := by
  funext i; cases i <;> rfl

theorem pair_eq (A B : VTy) : pair A B = Algebra.pair A B := by funext v; cases v <;> rfl

theorem translate_den (op : Arrow) (arrow : Constructor)
    (h : ∀ ρ a b, (arrow a b).den ρ = op (a.den ρ) (b.den ρ)) (ρ : Model) (a : Old) :
    (translate arrow a).den ρ = Algebra.T.eval op ρ a := by
  have binary (f : Arrow) {a b c d : VTy} (l : a = b) (r : c = d) : f a c = f b d := by rw [l,r]
  induction a generalizing ρ with
  | arr a b i j => rw [translate,h,i,j]; rfl
  | all b i =>
    funext v; apply propext
    change (∀ X, (translate arrow b).den (push X ρ) v) ↔ _
    simp only [i,push_eq]; rfl
  | join a b i j => exact binary Ty.join (i ρ) (j ρ)
  | meet a b i j => exact binary Ty.meet (i ρ) (j ρ)
  | prod a b i j => exact (binary pair (i ρ) (j ρ)).trans (pair_eq ..)
  | neg a i => exact congrArg Ty.neg (i ρ)
  | _ => rfl

theorem translate_scope {arrow : Constructor}
    (h : ∀ {a b : T} {n}, a.scopedAt n → b.scopedAt n → (arrow a b).scopedAt n)
    {a : Old} {n} (s : a.scopedAt n) : (translate arrow a).scopedAt n := by
  induction a generalizing n <;>
    simp only [translate,Algebra.T.scopedAt,T.scopedAt,Bool.and_eq_true] at s ⊢
  case arr u v i j => exact h (i s.1) (j s.2)
  all_goals first | rfl | assumption | (try constructor) <;> solve_by_elim [And.left, And.right]

theorem total_scope {a b : T} {n} (ha : a.scopedAt n) (hb : b.scopedAt n) :
    (T.total a b).scopedAt n := by simp [T.total,T.diff,T.scopedAt,ha,hb]

theorem embed_scoped {a : Old} {n} (h : a.scopedAt n) : (embed a).scopedAt n := by
  apply translate_scope _ h
  intro u v m p q
  exact Bool.and_eq_true_iff.mpr ⟨p,total_scope (a := .var 0) (by simp [T.scopedAt]) (T.scoped_up q)⟩

theorem guarded_scoped {a : Old} {n} (h : a.scopedAt n) : (guarded a).scopedAt n :=
  translate_scope total_scope h

variable (ρ : Model) (a b : Old)

theorem den_embed : (embed a).den ρ = a.den ρ := translate_den _ _ contract_den ρ a
theorem den_guarded : (guarded a).den ρ = Algebra.Guarded.G a ρ :=
  translate_den _ _ T.den_total ρ a

theorem inclusion : (embed a).den ρ ⊑ (embed b).den ρ ↔ a.den ρ ⊑ b.den ρ := by
  rw [den_embed,den_embed]

theorem inclusion_prop :
    (embed (a.inc b)).den ρ = (T.whenTrue (T.inc (embed a) (embed b)) .top).den ρ := by
  funext v; apply propext
  rw [den_embed,Algebra.T.den_inc,T.den,T.eval_when]
  simp only [T.eval_inc,T.eval_top,any,and_true,exists_eq_left]
  rw [← T.den,← T.den,den_embed,den_embed]

theorem union :
    (embed (a.someVal b)).den ρ = (T.iUnion (embed a) (embed b)).den ρ := by
  funext v; apply propext
  rw [den_embed,Algebra.T.den_someVal]
  change _ ↔ ∃ x, (embed a).den ρ x ∧ (embed b).den (push (one x) ρ) v
  simp only [push_eq,den_embed]

theorem inter :
    (embed (a.every b)).den ρ = (T.iInter (embed a) (embed b)).den ρ := by
  funext v; apply propext
  rw [den_embed,Algebra.T.den_every,T.den,T.eval_iInter]
  change _ ↔ ∀ x, (embed a).den ρ x → (embed b).den (push (one x) ρ) v
  simp only [push_eq,den_embed]

theorem sigma :
    (embed (a.sigma b)).den ρ = (T.sigma (embed a) (embed b)).den ρ := by
  funext v; apply propext
  rw [den_embed,Algebra.T.den_sigma,T.sigma_iff]
  simp only [push_eq,den_embed]

theorem pi :
    callable ⋒ (embed (a.pi b)).den ρ = (T.pi (embed a) (embed b)).den ρ := by
  rw [den_embed,Algebra.Guarded.pi_agrees,T.den_pi]
  simp only [push_eq,den_embed]

theorem pi_nonempty {x : Val} (h : a.den ρ x) :
    (embed (a.pi b)).den ρ = (T.pi (embed a) (embed b)).den ρ := by
  rw [← pi,den_embed]
  exact Ty.ext (fun v k => ⟨Algebra.Guarded.call_kind ((Algebra.T.den_pi ..).mp k x h),k⟩)
    (fun _ k => k.2)

theorem pi_difference :
    (embed (.pi .bot b)).den ρ .nil ∧ ¬(T.pi .bot (embed b)).den ρ .nil := by
  rw [den_embed,Algebra.T.den_pi,T.pi_empty]
  exact ⟨fun _ e => False.elim e,id⟩

theorem application {f x : Val} (hf : a.den ρ = one f) (hx : b.den ρ = one x) :
    (embed (a.applyTo b)).den ρ = (T.image (embed a) (embed b)).den ρ := by
  funext v; apply propext
  rw [den_embed,Algebra.T.den_applyTo _ _ _ _ hf hx,
    T.image_iff _ _ ((den_embed ..).trans hf) ((den_embed ..).trans hx)]

theorem mu : (embed a.mu).den ρ = (embed a).mu.den ρ := by
  funext v; apply propext
  rw [den_embed,Algebra.T.den_mu,T.den_mu]
  simp only [push_eq,den_embed]

theorem monotone (h : a.positive) : (embed a).MonotoneAt ρ := by
  intro X Y sub
  rw [push_eq,push_eq,den_embed,den_embed]
  exact Algebra.T.mono h ρ sub

end ProofSTT.Foundation.Legacy
