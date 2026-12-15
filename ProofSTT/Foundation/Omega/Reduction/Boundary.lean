import ProofSTT.Foundation.Omega.Reduction.Eliminate

/-!
Numerical expressiveness survives the removal of boxes. Uniformly
naming the original abstract leaves is impossible. A relabeling can
swap every box with the box of its complement.
-/
namespace ProofSTT.Foundation.Omega.Reduction
open Term Ty

def flip : Obj → Obj
  | .base v h => .base v h
  | .pair x y => .pair (flip x) (flip y)
  | .box i X => .box i (∼ₜ X)

theorem flip_involutive (x : Obj) : flip (flip x) = x := by
  induction x with
  | base => rfl
  | pair x y l r => rw [flip,flip,l,r]
  | box i X =>
    have e : ∼ₜ (∼ₜ X) = X := funext fun _ => propext Classical.not_not
    rw [flip,flip,e]

theorem flip_runtime (x : Val) : flip (runtime x) = runtime x := by
  cases x with
  | cons a b => rw [runtime,flip,flip_runtime a,flip_runtime b]
  | _ => rfl

theorem flip_symmetry : Symmetry flip where
  inj := fun _ _ h => by simpa only [flip_involutive] using congrArg flip h
  onto := fun x => ⟨_,flip_involutive x⟩
  runtime := flip_runtime
  pair := fun _ _ => rfl

theorem no_box (t : Term) (h : plain t) :
    eval emptyEnv t ≠ eval emptyEnv (.box .bot) := by
  intro k
  have e := symmetry flip_symmetry emptyEnv h
  rw [adjust_empty,k,eval_box,eval_bot] at e
  have r : boxes empty (.box 0 empty) := (box_eq ..).mpr rfl
  have u := (congrFun e _).mpr r
  have c := (box_eq (i := 0) (∼ₜ empty) empty).mp u
  exact (show slice 0 empty Val.nil from (congrFun c Val.nil).mp (fun z => z))

theorem no_single_code (i : Nat) (X : Hierarchy.SetAt i) (t : Term) (h : plain t) :
    eval emptyEnv t ≠ one (.box i X) := by
  intro k
  have e := symmetry flip_symmetry emptyEnv h
  rw [adjust_empty,k] at e
  have q : Obj.box i (∼ₜ X) = .box i X :=
    (congrFun e (.box i X)).mpr rfl
  have p : ∼ₜ X = X := eq_of_heq (Obj.box.inj q).2
  obtain ⟨_,x,rfl⟩ := inhabited i
  have d : X x ↔ ¬X x := (congrFun p x).symm.to_iff
  exact (fun n => n (d.mpr n)) fun u => d.mp u u

end ProofSTT.Foundation.Omega.Reduction
