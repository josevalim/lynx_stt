import ProofSTT.Foundation.Probe
import ProofSTT.Foundation.Recursive

/-!
While the plain fragment cannot construct certain sets of values, it can
express queries about them. Use the existing executable identity at *one*
point to test subtyping. No new observer is added to the runtime carrier.
-/
namespace ProofSTT.Foundation.Boundary.Point
open Ty T Execution

def idFn := Val.closure (.var 0) []
def atId (ρ : Model) (t : T) := t.den ρ idFn

def implies (a b : T) := T.join (.neg a) b
def singleton := T.meet (.neg (.arr (.var 0) .bot))
  (.all (.join (.arr (.var 1) (.var 0)) (.arr (.var 1) (.neg (.var 0)))))
def someOne (p : T) := ex (.meet singleton p)
def allOne (p : T) := T.all (implies singleton p)
def swap (t : T) := t.rename (push 1 (push 0 (fun i => i+2)))

/-- Test the outcome at the query f on input x against the singleton y.
Local environment in evaluation order is [y,x,f,...]. -/
def finished := T.arr (.var 2) (.diff (.arr (.var 1) (.var 0)) (.arr (.var 1) .bot))

/-- The extra slot at index 0 holds the point whose membership we ask
about. Under a quantifier use swap to keep this convention. -/
def member : T → T
  | .bot => .bot
  | .lit v => .arr (.var 0) (.lit v)
  | .var n => .arr (.var 0) (.var (n+1))
  | .join a b => .join (member a) (member b)
  | .meet a b => .meet (member a) (member b)
  | .neg a => .neg (member a)
  | .all b => .all (swap (member b))
  | .iUnion a b => someOne (.meet (member a).under (swap (member b)))
  | .prod a b => someOne (.meet (member a).under (someOne
      (.meet (member b).under.under (.arr (.var 2) (.prod (.var 1) (.var 0))))))
  | .arr a b => .meet (.arr (.var 0) funs)
      (allOne (implies (member a).under
        (.meet (.arr (.var 1) (.arr (.var 0) top))
          (allOne (implies finished (member b).under.under)))))

def claim (a b : T) := T.meet (.lit idFn) (allOne (implies (member a) (member b)))

variable (ρ : Model) (a b : T)

@[simp] theorem test_arrow : atId ρ (.arr a b) ↔ a.den ρ ⊑ b.den ρ := by
  constructor
  · intro h x m; exact ((h.2 x m).2 x (identity x))
  · intro h
    exact ⟨trivial,fun x k => ⟨success_no_error (identity x),
      fun _ r => Cmd.deterministic (identity x) r ▸ h x k⟩⟩

@[simp] theorem and_iff : atId ρ (.meet a b) ↔ atId ρ a ∧ atId ρ b := Iff.rfl
@[simp] theorem or_iff : atId ρ (.join a b) ↔ atId ρ a ∨ atId ρ b := Iff.rfl
@[simp] theorem neg_iff : atId ρ (.neg a) ↔ ¬atId ρ a := Iff.rfl
@[simp] theorem implies_iff : atId ρ (implies a b) ↔ (atId ρ a → atId ρ b) := by
  rw [implies,or_iff,neg_iff]
  exact Classical.or_iff_not_imp_left.trans (by simp)

theorem one_iff : atId ρ singleton ↔ ∃ x, ρ 0 = one x := by
  rw [singleton,and_iff,neg_iff,test_arrow]
  change ¬(ρ 0 ⊑ empty) ∧ (∀ X, atId (push X ρ) (.join _ _)) ↔ _
  simp only [or_iff,test_arrow,den,eval,push]
  constructor
  · rintro ⟨ne,s⟩
    have e : ∃ v, ρ 0 v := Classical.byContradiction fun n => ne fun v m => (n ⟨v,m⟩).elim
    obtain ⟨x,m⟩ := e
    exact ⟨x,Ty.ext ((s (one x)).resolve_right fun q => q x m rfl) ((one_sub ..).mpr m)⟩
  · rintro ⟨x,h⟩; rw [h]
    exact ⟨fun n => n x rfl,fun S => by rw [one_sub,one_sub]; exact Classical.em _⟩

@[simp] theorem some_iff :
    atId ρ (someOne a) ↔ ∃ x, atId (push (one x) ρ) a := by
  rw [someOne,atId,den,eval_ex]
  change (∃ X, atId (push X ρ) (.meet singleton a)) ↔ _
  simp only [and_iff,one_iff,push]
  exact ⟨by rintro ⟨_,⟨x,rfl⟩,m⟩; exact ⟨x,m⟩,by rintro ⟨x,m⟩; exact ⟨_,⟨x,rfl⟩,m⟩⟩

@[simp] theorem all_iff :
    atId ρ (allOne a) ↔ ∀ x, atId (push (one x) ρ) a := by
  change (∀ X, atId (push X ρ) (implies singleton a)) ↔ _
  simp only [implies_iff,one_iff,push]
  exact ⟨fun h x => h _ ⟨x,rfl⟩,by rintro h _ ⟨x,rfl⟩; exact h x⟩

@[simp] theorem below (X Y : VTy) :
    atId (push Y (push X ρ)) a.under ↔ atId (push Y ρ) a := by
  rw [atId,den,eval_under]; rfl

@[simp] theorem exchange (X Y : VTy) :
    atId (push X (push Y ρ)) (swap a) ↔ atId (push Y (push X ρ)) a := by
  have eq : push X (push Y ρ) ∘ push 1 (push 0 (fun i => i+2)) = push Y (push X ρ) := by
    funext i; match i with | 0 | 1 | _+2 => rfl
  rw [atId,swap,den,eval_rename,eq]; rfl

theorem success_iff (f x y : Val) :
    atId (push (one y) (push (one x) (push (one f) ρ))) finished ↔ (Cmd.call f x).Runs y := by
  rw [finished,test_arrow]
  change one f ⊑ (ordinary (one x) (one y) ⋒ ∼ₜ (ordinary (one x) empty)) ↔ _
  rw [one_sub,show (ordinary (one x) (one y) ⋒ ∼ₜ (ordinary (one x) empty)) f ↔
      (Cmd.call f x).Has (one y) from ordinary.success ..]
  exact ⟨by rintro ⟨_,m,rfl⟩; exact m,fun k => ⟨y,k,rfl⟩⟩

theorem member_iff (t : T) (v : Val) :
    atId (push (one v) ρ) (member t) ↔ t.den ρ v := by
  induction t generalizing ρ v with
  | bot => rfl
  | lit | var => rw [member,test_arrow]; exact one_sub ..
  | neg _ ih => rw [member,neg_iff,ih]; rfl
  | join _ _ l r => rw [member,or_iff,l,r]; rfl
  | meet _ _ l r => rw [member,and_iff,l,r]; rfl
  | all b ih =>
    change (∀ X, atId (push X _) (swap (member b))) ↔ ∀ X, b.den (push X ρ) v
    simp only [exchange,ih]
  | iUnion a b l r =>
    simp only [member,some_iff,and_iff,below,exchange,l,r]; rfl
  | prod a b l r =>
    simp only [member,some_iff,and_iff,below,l,r,test_arrow,den,eval,push,pair_one,one_sub]
    cases v <;> simp [pair,one]
  | arr a b l r =>
    simp only [member,and_iff,test_arrow,all_iff,below,implies_iff,success_iff,l,r]
    change one v ⊑ funs.den _ ∧ (∀ x, a.den ρ x → one v ⊑ ordinary (one x) (top.den _) ∧
        ∀ y, (Cmd.call v x).Runs y → b.den ρ y) ↔ ordinary (a.den ρ) (b.den ρ) v
    rw [den_funs,one_sub]
    simp only [one_sub,ordinary.one_iff,den,eval_top,any,implies_true,and_true]
    exact ⟨fun ⟨c,h⟩ => ⟨c,fun x m => ⟨(h x m).1.2,(h x m).2⟩⟩,
      fun h => ⟨h.1,fun x m => ⟨⟨h.1,(h.2 x m).1⟩,(h.2 x m).2⟩⟩⟩

theorem claim_iff : (.lit idFn : T).den ρ ⊑ (claim a b).den ρ ↔ a.den ρ ⊑ b.den ρ := by
  rw [den,eval_lit,one_sub]
  change atId ρ (claim a b) ↔ _
  rw [claim,and_iff,and_iff_right (show atId ρ (.lit idFn) from rfl),all_iff]
  simp only [implies_iff,member_iff,Ty.sub]

end ProofSTT.Foundation.Boundary.Point
