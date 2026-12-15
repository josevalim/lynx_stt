import ProofSTT.Foundation.Trace.Separated

/-! Any collection of domains drawn from the unary numerals admits
relative singleton tests. The exact criterion now uses only the
cardinalities of certain differences between domains. -/
namespace ProofSTT.Foundation.Trace
open Ty Execution
open T (encode)

variable {f g x y z p : Val} {r : Result} {i o : Option Val} {A B C : VTy}
variable {S : Family} {xs : Inputs} {G : Graph Val} {n : Nat}

def numerals : VTy := fun x => ∃ n, x = encode n

def test : Nat → Val
  | 0 => idVal
  | n+1 => select idVal (reply (some (.atom "no"))) (Observation.seq Behavior.tail (test n))

theorem test_runs (n k : Nat) :
    ∃ z, (Cmd.call (test n) (encode k)).Runs z ∧ (z = .nil ↔ encode k = encode n) := by
  induction n generalizing k with
  | zero => exact ⟨_,identity _,Iff.rfl⟩
  | succ n ih =>
    cases k with
    | zero => exact ⟨.atom "no",⟨5,rfl⟩,by simp [encode]⟩
    | succ k =>
      obtain ⟨z,t,m⟩ := ih k
      refine ⟨z,?_,by simpa [encode] using m⟩
      change observes (test (n+1)) (encode (k+1)) (some z)
      rw [test,select_seen (p := idVal) (identity _),ite_eq_right (by simp [encode]),seen]
      exact Observation.seq_after (Behavior.project (proper k) .nil).2 ((success ..).mpr t)

theorem numerals_separated (s : A ⊑ numerals) : Separated A := by
  intro x a
  obtain ⟨n,rfl⟩ := s x a
  refine ⟨test n,fun y b => ?_⟩
  obtain ⟨k,rfl⟩ := s y b
  exact test_runs n k

def leftover (S : Family) (A : VTy) (P : VTy → Prop) : VTy :=
  fun x => A x ∧ ∀ B ∈ S, P B → ¬ B x

/-- Each tested set is inhabited. Removing any union of other
tested sets either exhausts it or leaves infinitely many inputs. -/
def Unbounded (S : Family) :=
  ∀ A ∈ S, (∃ x, A x) ∧ ∀ P, (∃ x, leftover S A P x) → Infinite (leftover S A P)

theorem rich_iff : Rich S ↔ Unbounded S := by
  constructor
  · intro h A m
    obtain ⟨x,u,_⟩ := h A m none trivial []
    refine ⟨⟨_,u.1⟩,?_⟩
    rintro P ⟨y,v,k⟩ ys
    obtain ⟨z,⟨r,d⟩,t⟩ := h A m (some y) v ys
    exact ⟨z,⟨r,fun B b p e => k B b p (d B b e)⟩,t⟩
  · intro h A m i t ys
    let P := fun B => ¬Graph.accepts B i
    have k : ∃ x, leftover S A P x := by
      cases i with
      | none =>
        obtain ⟨x,a⟩ := (h A m).1
        exact ⟨x,a,fun _ _ p => (p trivial).elim⟩
      | some x => exact ⟨x,t,fun _ _ p => p⟩
    obtain ⟨z,⟨r,d⟩,w⟩ := (h A m).2 P k ys
    exact ⟨z,⟨r,fun B b e => Classical.byContradiction fun p => d B b p e⟩,w⟩

theorem numbers_iff (s : active S ⊑ numerals) : Reverse S ↔ Unbounded S :=
  (separated_iff (numerals_separated s)).trans rich_iff

theorem single_rich (A : VTy) : Rich [A] ↔ Infinite A := by
  constructor
  · intro h ys
    obtain ⟨x,c,t⟩ := h _ (.head _) none trivial ys
    exact ⟨x,c.1,t⟩
  · intro h B m i r ys
    obtain rfl := List.mem_singleton.mp m
    obtain ⟨x,b,t⟩ := h ys
    exact ⟨x,⟨b,fun C u _ => by cases List.mem_singleton.mp u; exact r⟩,t⟩

theorem single_iff (s : A ⊑ numerals) : Reverse [A] ↔ Infinite A := by
  refine (separated_iff (numerals_separated ?_)).trans (single_rich _)
  rintro x ⟨B,m,t⟩
  cases List.mem_singleton.mp m; exact s x t

theorem infinite_numbers : Infinite numerals := by
  intro ys
  have huge (k) : k < sizeOf (encode k) := by
    induction k with
    | zero => decide
    | succ k ih => simp [encode] at *; omega
  have bound (y : Val) (m : y ∈ ys) : sizeOf y < sizeOf ys := List.sizeOf_lt_of_mem m
  exact ⟨_,⟨sizeOf ys,rfl⟩,fun e => Nat.lt_asymm (huge _) (bound _ e)⟩

theorem full : Reverse [numerals] := (single_iff (Ty.refl _)).mpr infinite_numbers

end ProofSTT.Foundation.Trace
