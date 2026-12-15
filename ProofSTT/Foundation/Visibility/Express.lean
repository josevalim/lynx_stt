import ProofSTT.Foundation.Visibility.Reach

/-! Uniform translation on a selected set of values is possible exactly
when those values can all see the executable identity at bounded depth. -/
namespace ProofSTT.Foundation.Boundary.Visibility
open Ty Execution T
open Point (idFn atId)

variable {a b : T} {A B S : VTy} {ρ σ : Model} {v x y z f : Val} {n k : Nat}

/-- Carry the current value along as a singleton. At the identity we
can verify singletonhood and evaluate the translated membership query. -/
def query (n : Nat) (a : T) : T :=
  ex (.meet (.var 0) (reach (.meet (.lit idFn) (.meet Point.singleton (Point.member a))) n))

theorem query_iff (ρ : Model) (n) (a : T) (v) :
    (query n a).den ρ v ↔ ball n v idFn ∧ a.den ρ v := by
  rw [query,den,eval_ex]
  change (∃ X, X v ∧ (reach _ n).den (push X ρ) v) ↔ _
  constructor
  · rintro ⟨X,p,m⟩
    obtain ⟨x,b,e,c,d⟩ := (reach_iff ..).mp m
    cases e
    obtain ⟨y,rfl⟩ := (Point.one_iff (push X ρ)).mp c
    cases p
    exact ⟨b,(Point.member_iff ..).mp d⟩
  · rintro ⟨b,m⟩
    exact ⟨one v,rfl,(reach_iff ..).mpr ⟨idFn,b,rfl,
      (Point.one_iff ..).mpr ⟨_,rfl⟩,(Point.member_iff ..).mpr m⟩⟩

theorem plain_query (n a) : plain (query n a) := by
  simp only [query,ex,plain,fragment,Bool.true_and]
  apply plain_reach
  simp [plain,fragment,Point.singleton,Point.plain_member]

theorem scoped_query (n) (h : a.scopedAt k) : (query n a).scopedAt k := by
  simp only [query,ex,scopedAt,Nat.zero_lt_succ,decide_true,Bool.true_and]
  apply scoped_reach
  simp [scopedAt,Point.singleton,Point.scoped_member h]

def Expressive (S : VTy) := ∀ n : Nat, ∀ t : T, t.scopedAt n →
  ∃ u : T, u.scopedAt n ∧ plain u ∧ ∀ ρ v, S v → (u.den ρ v ↔ t.den ρ v)

def Probe (S : VTy) (t : T) :=
  t.scopedAt 1 ∧ plain t ∧ ∀ ρ v, S v → (t.den ρ v ↔ ∃ x, ρ 0 x)

theorem Expressive.probe (h : Expressive S) : ∃ t, Probe S t := by
  obtain ⟨u,k,m,t⟩ := h 1 (.iUnion (.var 0) top) rfl
  refine ⟨u,k,m,fun ρ v b => ?_⟩
  rw [t ρ v b]
  simp [den,eval_iUnion,eval_top,eval_var,any]

theorem Probe.necessary (h : Probe S a) (m : S v) (x) : ball (radius a) v x := by
  apply Classical.byContradiction
  intro no
  let ρ : Model := fun _ => one x
  let σ : Model := fun _ => empty
  have eq : Agrees (ball (radius a) v) ρ σ := by
    intro i y t
    exact iff_of_false (fun e : y = x => no (e ▸ t)) id
  have d := (locality h.2.1 (Nat.le_refl _) eq).mp ((h.2.2 ρ v m).mpr ⟨x,rfl⟩)
  obtain ⟨_,e⟩ := (h.2.2 σ v m).mp d
  exact e

theorem translates (h : ∀ v, S v → ball n v idFn) : Expressive S :=
  fun _ a s => ⟨query n a,scoped_query _ s,plain_query ..,fun ρ v m =>
    (query_iff ρ n a v).trans (and_iff_right (h v m))⟩

theorem exact (S : VTy) : Expressive S ↔ ∃ n, ∀ v, S v → ball n v idFn := by
  constructor
  · intro h
    obtain ⟨a,p⟩ := h.probe
    exact ⟨radius a,fun _ m => p.necessary m _⟩
  · rintro ⟨_,h⟩; exact translates h

theorem probe_iff (S : VTy) : (∃ t, Probe S t) ↔ Expressive S :=
  ⟨by rintro ⟨a,p⟩; exact translates (n := radius a) (fun _ m => p.necessary m _),
    Expressive.probe⟩

end ProofSTT.Foundation.Boundary.Visibility
