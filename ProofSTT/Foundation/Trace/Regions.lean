import ProofSTT.Foundation.Trace.Criterion
import ProofSTT.Foundation.Behavior.Consequences

/-! Inputs receiving a row label cannot belong to any domain which
rejects that row. Moreover a finite collection of contextual upper
bounds on the region limits the number of labels it can return. -/
namespace ProofSTT.Foundation.Trace
open Ty Execution
open T (encode)

variable {f g x y z p : Val} {r : Result} {i o : Option Val} {A B C : VTy}
variable {S : Family} {xs : Inputs} {G : Graph Val} {n : Nat}
open Behavior (Below)

def region (S : Family) (A : VTy) (i : Option Val) : VTy :=
  fun x => A x ∧ ∀ B ∈ S, B x → Graph.accepts B i

def Infinite (A : VTy) := ∀ xs : List Val, ∃ x, A x ∧ x ∉ xs

def Rich (S : Family) := ∀ A ∈ S, ∀ i, Graph.accepts A i → Infinite (region S A i)

def active (S : Family) : VTy := fun x => ∃ A ∈ S, A x

theorem numbers {n m : Nat} (h : Below (encode n) (encode m)) : n = m := by
  induction n generalizing m with
  | zero =>
    have t := (Behavior.unfold h).shape
    cases m <;> first | rfl | contradiction
  | succ n ih =>
    cases m with
    | zero => have t := (Behavior.unfold h).shape; contradiction
    | succ m =>
      obtain ⟨_,_,e,_,_,b⟩ := (Behavior.unfold h).cell _ _ rfl (proper m)
      cases e
      exact congrArg Nat.succ (ih b)

private theorem fresh (ys : List Val) (R : Val → Nat → Prop)
    (det : ∀ y i j, R y i → R y j → i = j) :
    ∃ n, n ≤ ys.length ∧ ∀ y ∈ ys, ¬R y n := by
  induction ys generalizing R with
  | nil => exact ⟨0,Nat.le_refl _,by simp⟩
  | cons y ys ih =>
    by_cases h : ∃ n, R y n
    · obtain ⟨k,t⟩ := h
      let skip (m : Nat) := if m < k then m else m+1
      have inj : Function.Injective skip := by
        intro a b eq
        unfold skip at eq
        split at eq <;> split at eq <;> omega
      obtain ⟨n,l,p⟩ := ih (fun z m => R z (skip m)) (fun z a b u v => inj (det z _ _ u v))
      refine ⟨skip n,by simp [skip]; split <;> omega,?_⟩
      intro z w e
      rcases List.mem_cons.mp w with rfl|u
      · have d := det _ _ _ t e
        unfold skip at d; split at d <;> omega
      exact p z u e
    · obtain ⟨n,l,p⟩ := ih R det
      refine ⟨n,by simp; omega,?_⟩
      intro z w e
      rcases List.mem_cons.mp w with rfl|u
      · exact h ⟨_,e⟩
      exact p z u e

theorem Routes.larger (h : Routes S xs p) (s : (Cmd.call p x).Runs (encode n))
    (k : Below x y) (m : active S y) : (Cmd.call p y).Runs (encode n) := by
  obtain ⟨B,b,r⟩ := m
  have t := ((h.2 B b).1.2 y r)
  obtain ⟨u,v,w⟩ := Behavior.apply_both (Behavior.refl p) k _ ((success ..).mpr s)
  cases u with
  | error => exact (t.1 v).elim
  | ok z =>
    have q := (success ..).mp v
    obtain ⟨j,_,_,_,rfl⟩ := t.2 _ q
    exact (numbers w).symm ▸ q

theorem Routable.escapes (h : Routable S) (a : A ∈ S) (e : Graph.accepts A i)
    (ys : List Val) :
    ∃ x, region S A i x ∧ ∀ y ∈ ys, active S y → ¬Below x y := by
  obtain ⟨p,k⟩ := h (List.replicate (ys.length+1) i)
  obtain ⟨j,b,l⟩ := fresh ys (fun y n => (Cmd.call p y).Runs (encode n))
    (fun _ _ _ u v => numbers (by rw [Cmd.deterministic u v]; apply Behavior.refl))
  have r := List.getElem?_replicate_of_lt (a := i) (Nat.lt_succ_of_le b)
  obtain ⟨x,c,t⟩ := (k.2 A a).2 _ _ r e
  refine ⟨x,⟨c,?_⟩,fun y m u v => l y m (k.larger t v u)⟩
  intro B w d
  obtain ⟨n,u,f,g,_⟩ := ((k.2 B w).1.2 x d).2 _ t
  rw [List.getElem?_replicate] at f
  split at f
  · cases f; exact g
  contradiction

theorem Routable.rich (h : Routable S) : Rich S := by
  intro A a i t ys
  obtain ⟨x,c,k⟩ := h.escapes a t ys
  exact ⟨x,c,fun w => k x w ⟨A,a,c.1⟩ (Behavior.refl _)⟩

end ProofSTT.Foundation.Trace
