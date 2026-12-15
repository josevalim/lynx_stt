import ProofSTT.Foundation.Trace.Routing

/-! A finite batch of positive and negative tests recovers a router
from any procedure realizing all joint arrow profiles. -/
namespace ProofSTT.Foundation.Trace
open Ty Execution
open T (encode)

variable {f g x y z p : Val} {r : Result} {i o : Option Val} {A B C : VTy}
variable {S : Family} {xs : Inputs} {G : Graph Val} {n : Nat}

def labels (xs : Inputs) : Graph Val :=
  xs.zipIdx.map fun (a,n) => (a,some (encode n))

def checks (S : Family) (xs : Inputs) : Tests :=
  S.flatMap fun A => (A,allowed xs A) ::
    xs.zipIdx.map fun (_,n) => (A,∼ₜone (encode n))

theorem checks_over (S : Family) (xs : Inputs) : Over S (checks S xs) := by
  intro A B m
  obtain ⟨C,c,k⟩ := List.mem_flatMap.mp m
  rcases List.mem_cons.mp k with e|k
  · cases e; exact c
  obtain ⟨⟨_,_⟩,_,e⟩ := List.mem_map.mp k
  cases e; exact c

theorem label_mem (h : xs[n]? = some i) : (i,some (encode n)) ∈ labels xs :=
  List.mem_map.mpr ⟨(i,n),List.mem_zipIdx_iff_getElem?.mpr h,rfl⟩

theorem label_safe (A : VTy) (xs : Inputs) : Graph.arrow A (allowed xs A) (labels xs) := by
  intro i o m a
  obtain ⟨⟨j,n⟩,k,e⟩ := List.mem_map.mp m
  cases e
  exact ⟨n,_,List.mem_zipIdx_iff_getElem?.mp k,a,rfl⟩

theorem routes_of_checks (q : callable p)
    (m : ∀ A B, (A,B) ∈ checks S xs → (ordinary A B p ↔ Graph.arrow A B (labels xs))) :
    Routes S xs p := by
  refine ⟨q,fun A a => ?_⟩
  have safe : ordinary A (allowed xs A) p :=
    (m A _ (List.mem_flatMap.mpr ⟨A,a,.head _⟩)).mpr (label_safe A xs)
  refine ⟨safe,fun n i t c => Classical.byContradiction fun no => ?_⟩
  have test : (A,∼ₜone (encode n)) ∈ checks S xs := by
    refine List.mem_flatMap.mpr ⟨A,a,.tail _ ?_⟩
    exact List.mem_map.mpr ⟨(i,n),List.mem_zipIdx_iff_getElem?.mpr t,rfl⟩
  have missing : ordinary A (∼ₜone (encode n)) p := by
    refine ⟨q,fun x k => ⟨(safe.2 x k).1,?_⟩⟩
    rintro y u e
    cases e
    exact no ⟨_,k,u⟩
  exact (m _ _ test).mp missing _ _ (label_mem t) c rfl

theorem Reverse.routable (h : Reverse S) : Routable S := by
  intro xs
  obtain ⟨p,q,m⟩ := h (checks S xs) (checks_over S xs) (labels xs)
  exact ⟨p,routes_of_checks q m⟩

theorem criterion (S : Family) : Reverse S ↔ Routable S :=
  ⟨Reverse.routable,Routable.reverse⟩

end ProofSTT.Foundation.Trace
