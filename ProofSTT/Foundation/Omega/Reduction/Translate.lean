import ProofSTT.Foundation.Omega.Reduction.Transport

/-!
Replace every occurrence of componentwise boxing by the corresponding
set of names in a bound presentation. All other operations, including
the two binders, remain unchanged.
-/
namespace ProofSTT.Foundation.Omega.Reduction
open Term Ty

def plain : Term → Bool
  | .box _ => false
  | .all b | .neg b => plain b
  | .meet a b | .join a b | .arr a b | .prod a b | .iUnion a b => plain a && plain b
  | _ => true

def convert (l e : Term) : Term → Term
  | .bot => .bot
  | .lit v => .lit v
  | .var n => .var n
  | .neg b => .neg (convert l e b)
  | .join a b => .join (convert l e a) (convert l e b)
  | .meet a b => .meet (convert l e a) (convert l e b)
  | .arr a b => .arr (convert l e a) (convert l e b)
  | .prod a b => .prod (convert l e a) (convert l e b)
  | .all b => .all (convert l.up e.up b)
  | .iUnion a b => .iUnion (convert l e a) (convert l.up e.up b)
  | .box a => rebox l e (convert l e a)

theorem convert_plain {t : Term} (h : plain t) (l e : Term) : convert l e t = t := by
  induction t generalizing l e <;> simp only [plain,Bool.and_eq_true] at h <;> simp only [convert]
  all_goals first | contradiction | rfl | (rename_i k; rw [k h]) |
    (rename_i a b; rw [a h.1,b h.2])

def Compatible (p : Obj → Obj) (ρ : Env) (l e : Term) :=
  ∀ A, pull p (boxFor (levels (eval ρ l)) (row (eval ρ e)) A) = boxes (pull p A)

theorem transport {p : Obj → Obj} (s : Symmetry p) (t : Term)
    {ρ : Env} {l e : Term} (k : plain t ∨ Compatible p ρ l e) :
    pull p (eval ρ (convert l e t)) = eval (adjust p ρ) t := by
  have shift {ρ l e} (m : Compatible p ρ l e) (A) :
      Compatible p (push A ρ) l.up e.up := by
    unfold Compatible; rw [eval_up,eval_up]; exact m
  induction t generalizing l e ρ with
  | bot | var => rfl
  | lit v => exact s.pull_runtime v
  | neg a ih =>
    rw [convert,eval_neg,eval_neg,← ih (l := l) (e := e) k]; rfl
  | join a b u v | meet a b u v | arr a b u v | prod a b u v =>
    simp only [plain,Bool.and_eq_true] at k
    have x := u (k.imp_left And.left)
    have y := v (k.imp_left And.right)
    simp only [convert,eval,← x,← y]
    first | rfl | exact s.pull_arrow _ _ | exact s.pull_prod _ _
  | all b ih =>
    have h (A) := ih ((show plain b ∨ Compatible p ρ l e from k).imp_right (fun m => shift m A))
    funext x; apply propext
    constructor
    · intro u A
      have m := (congrFun (h (image p A)) x).mp (u (image p A))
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
    have m : Compatible p ρ l e := k.resolve_left (by simp [plain])
    rw [convert,eval_rebox,m _,ih (.inr m)]; rfl

theorem symmetry {p} (s : Symmetry p) (ρ) {t} (h : plain t) :
    pull p (eval ρ t) = eval (adjust p ρ) t := by
  simpa only [convert_plain h] using transport s t (ρ := ρ) (l := .bot) (e := .bot) (.inl h)

theorem convert_eval {ρ : Env} {l e} (t : Term)
    (m : Tower (levels (eval ρ l)) (row (eval ρ e))) :
    pull m.permute (eval ρ (convert l e t)) = eval (adjust m.permute ρ) t :=
  transport m.symmetry t (.inr m.representation)

end ProofSTT.Foundation.Omega.Reduction
