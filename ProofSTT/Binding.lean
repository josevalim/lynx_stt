import ProofSTT.Certificates

/-! A Pi binds a singleton type at parameter zero. Shifting under this binder
is separate from de Bruijn indexing of program variables. -/
namespace ProofSTT.Portable.Code
open Ty

def liftRen (r : Nat → Nat) := extend 0 (fun i => (r i).succ)

def rename : (Nat → Nat) → Code → Code
  | r, .param i => .param (r i)
  | r, .join a b => .join (rename r a) (rename r b)
  | r, .meet a b => .meet (rename r a) (rename r b)
  | r, .neg a => .neg (rename r a)
  | r, .cell a b => .cell (rename r a) (rename r b)
  | r, .arr a b => .arr (rename r a) (rename r b)
  | r, .list a => .list (rename r a)
  | r, .pi a b => .pi (rename r a) (rename (liftRen r) b)
  | _, c => c

theorem den_rename (c : Code) (r : Nat → Nat) (M : Model) :
    (c.rename r).den M = c.den (M ∘ r) := by
  induction c generalizing r M <;> simp [rename,den, *]
  have h (x : Val) : extend (one x) M ∘ liftRen r = extend (one x) (M ∘ r) := by
    funext i
    cases i <;> rfl
  simp [h]

def up := rename Nat.succ
theorem den_up (c : Code) (A : VTy) (M : Model) : c.up.den (extend A M) = c.den M :=
  den_rename c _ _

def liftSub (s : Nat → Code) := extend (.param 0) (fun i => (s i).up)

def bind : (Nat → Code) → Code → Code
  | s, .param i => s i
  | s, .join a b => .join (bind s a) (bind s b)
  | s, .meet a b => .meet (bind s a) (bind s b)
  | s, .neg a => .neg (bind s a)
  | s, .cell a b => .cell (bind s a) (bind s b)
  | s, .arr a b => .arr (bind s a) (bind s b)
  | s, .list a => .list (bind s a)
  | s, .pi a b => .pi (bind s a) (bind (liftSub s) b)
  | _, c => c

theorem den_bind (c : Code) (s : Nat → Code) (M : Model) :
    (c.bind s).den M = c.den (fun i => (s i).den M) := by
  induction c generalizing s M <;> simp [bind,den, *]
  have h (x : Val) : (fun i => (liftSub s i).den (extend (one x) M)) =
      extend (one x) (fun i => (s i).den M) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact den_up (s i) _ _
  simp [h]

def inst (body arg : Code) := body.bind (extend arg Code.param)

theorem den_inst (body arg : Code) (M : Model) :
    (body.inst arg).den M = body.den (extend (arg.den M) M) := by
  unfold inst
  rw [den_bind]
  congr 1
  funext i
  cases i <;> rfl

/-- Syntactically known singleton domains, used to specialize a Pi. -/
def singleton : Code → Bool
  | .nil | .atom _ => true
  | .cell a b => a.singleton && b.singleton
  | _ => false

theorem singleton_sound (M : Model) {a : Code} (h : a.singleton = true) :
    ∃ x, a.den M = one x := by
  induction a <;> try contradiction
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
  · rename_i a b i j
    simp [singleton] at h
    obtain ⟨x,hx⟩ := i h.1
    obtain ⟨y,hy⟩ := j h.2
    refine ⟨.cons x y,?_⟩
    funext v
    cases v <;> simp [den,hx,hy,ProofSTT.cell,one]
end ProofSTT.Portable.Code
