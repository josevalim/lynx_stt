import ProofSTT.Foundation.Universe.Reduction.Transport

/-!
Translate through a single relation variable. Ordinary arrows, pairing,
Boolean operations and both binders commute with change of labels.
-/
namespace ProofSTT.Foundation.Universe.Reduction
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Reduction (plain base)
universe u

def convert (e : Term) : Term → Term
  | .bot => .bot
  | .lit v => .lit v
  | .var n => .var n
  | .neg b => .neg (convert e b)
  | .join a b => .join (convert e a) (convert e b)
  | .meet a b => .meet (convert e a) (convert e b)
  | .arr a b => .arr (convert e a) (convert e b)
  | .prod a b => .prod (convert e a) (convert e b)
  | .all b => .all (convert e.up b)
  | .iUnion a b => .iUnion (convert e a) (convert e.up b)
  | .box a => rebox e (convert e a)

theorem convert_plain {t : Term} (h : plain t) (e : Term) : convert e t = t := by
  induction t generalizing e <;> simp only [plain,Bool.and_eq_true] at h <;> simp only [convert]
  all_goals first | contradiction | rfl | (rename_i k; rw [k h]) |
    (rename_i a b; rw [a h.1,b h.2])

def Compatible (p : Endo.{u}) (ρ : Env.{u}) (e : Term) :=
  ∀ A, pull p (label (fiber (eval ρ e)) A) = boxes (pull p A)

theorem transport {p : Endo.{u}} (s : Symmetry p) (t : Term)
    {ρ : Env.{u}} {e : Term} (k : plain t ∨ Compatible p ρ e) :
    pull p (eval ρ (convert e t)) = eval (adjust p ρ) t := by
  have shift {ρ e} (m : Compatible p ρ e) (A) :
      Compatible p (push A ρ) e.up := by
    unfold Compatible; rw [eval_up]; exact m
  induction t generalizing e ρ with
  | bot | var => rfl
  | lit v => exact s.pull_runtime v
  | neg a ih =>
    rw [convert,eval_neg,eval_neg,← ih (e := e) k]; rfl
  | join a b u v | meet a b u v | arr a b u v | prod a b u v =>
    simp only [plain,Bool.and_eq_true] at k
    have x := u (k.imp_left And.left)
    have y := v (k.imp_left And.right)
    simp only [convert,eval,← x,← y]
    first | rfl | exact s.pull_arrow _ _ | exact s.pull_prod _ _
  | all b ih =>
    have h (A) := ih ((show plain b ∨ Compatible p ρ e from k).imp_right (fun m => shift m A))
    funext x; apply propext
    constructor
    · intro u A
      have m := (congrFun (h (direct p A)) x).mp (u (direct p A))
      rwa [adjust_push,s.pull_onto] at m
    · intro u A
      apply (congrFun (h A) x).mpr
      rw [adjust_push]; exact u _
  | iUnion a b u v =>
    simp only [plain,Bool.and_eq_true] at k
    have d := u (k.imp_left And.left)
    have h (x) := v ((k.imp_left And.right).imp_right
      (fun m => shift m (one (p x))))
    funext z; apply propext
    constructor
    · rintro ⟨x,m,n⟩
      obtain ⟨x,rfl⟩ := s.onto x
      refine ⟨x,(congrFun d x).mp m,?_⟩
      have q := (congrFun (h x) z).mp n
      rwa [s.adjust_single] at q
    · rintro ⟨x,m,n⟩
      refine ⟨p x,(congrFun d x).mpr m,(congrFun (h x) z).mpr ?_⟩
      rwa [s.adjust_single]
  | box a ih =>
    have m : Compatible p ρ e := k.resolve_left (by simp [plain])
    rw [convert,eval_rebox,m _,ih (.inr m)]; rfl

theorem symmetry {p : Endo.{u}} (s : Symmetry p) (ρ) {t} (h : plain t) :
    pull p (eval ρ t) = eval (adjust p ρ) t := by
  simpa only [convert_plain h] using transport s t (ρ := ρ) (e := .bot) (.inl h)

theorem convert_eval {ρ : Env.{u}} {e} (t : Term)
    (m : Frame (fiber (eval ρ e))) :
    pull m.permute (eval ρ (convert e t)) = eval (adjust m.permute ρ) t :=
  transport m.symmetry t (.inr m.representation)

end ProofSTT.Foundation.Universe.Reduction
