import ProofSTT.Boolean
import ProofSTT.Graph

/-! Exact Boolean subtyping for a finite collection of arrow tests.
A finite partition of values suffices even for an infinite carrier. -/
namespace ProofSTT.Graph
open Ty BExpr
universe u
variable {D : Type u} {n : Nat}

structure Test (D : Type u) where
  dom : D → Bool
  cod : D → Bool

abbrev Edge (D : Type u) := Option D × Option D

def Test.ok (t : Test D) (e : Edge D) : Bool :=
  !(e.1.elim true t.dom) || e.2.elim false t.cod

def Test.ty (t : Test D) := arrow (fun x => t.dom x) (fun x => t.cod x)

private theorem bool_imp (a b : Bool) : (a = true → b = true) ↔ a = false ∨ b = true := by
  cases a <;> simp
theorem Test.reflect (t : Test D) (g : Graph D) :
    g.all t.ok = true ↔ t.ty g := by
  simp only [List.all_eq_true, Test.ty, arrow, Prod.forall]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro o
  cases i <;> cases o <;> simp [Test.ok, accepts, returns, Option.elim, bool_imp]

variable (ts : Fin n → Test D)

/-- It suffices to realize each possible vector of edge test results once. -/
def Covers (edges : List (Edge D)) : Prop :=
  ∀ e : Edge D, ∃ d ∈ edges, ∀ i, (ts i).ok d = (ts i).ok e

def edgesOf (xs : List D) : List (Edge D) :=
  let opts := none :: xs.map some
  opts.flatMap fun i => opts.map fun o => (i,o)

theorem covers_of_partition {xs : List D}
    (h : ∀ x, ∃ y ∈ xs, ∀ i, (ts i).dom y = (ts i).dom x ∧ (ts i).cod y = (ts i).cod x) :
    Covers ts (edgesOf xs) := by
  have lift (x : Option D) : ∃ y ∈ (none :: xs.map some), ∀ i,
      y.elim true (ts i).dom = x.elim true (ts i).dom ∧
      y.elim false (ts i).cod = x.elim false (ts i).cod := by
    cases x with
    | none => exact ⟨none,List.mem_cons_self,fun _ => ⟨rfl,rfl⟩⟩
    | some x =>
      obtain ⟨y,m,e⟩ := h x
      exact ⟨some y,List.mem_cons_of_mem _ (List.mem_map_of_mem m),e⟩
  rintro ⟨i,o⟩
  obtain ⟨j,mj,hj⟩ := lift i
  obtain ⟨p,mp,hp⟩ := lift o
  refine ⟨(j,p),List.mem_flatMap.mpr ⟨j,mj,List.mem_map_of_mem (f := fun z => (j,z)) mp⟩,?_⟩
  intro k
  simp only [Test.ok,(hj k).1,(hp k).2]

/-- Largest graph over the representatives satisfying every selected arrow. -/
def candidate (es : List (Edge D)) (s : Fin n → Bool) : Graph D :=
  es.filter fun e => (List.finRange n).all fun i => !(s i) || (ts i).ok e

theorem mem_candidate {es : List (Edge D)} {s : Fin n → Bool} {e : Edge D} :
    e ∈ candidate ts es s ↔ e ∈ es ∧ ∀ i, s i = true → (ts i).ok e = true := by
  simp [candidate,List.all_eq_true,bool_imp]

def profile (g : Graph D) (i : Fin n) := g.all (ts i).ok

theorem represented {es : List (Edge D)} (cover : Covers ts es) (g : Graph D) :
    profile ts (candidate ts es (profile ts g)) = profile ts g := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [profile,List.all_eq_true]
  constructor
  · intro h e m
    obtain ⟨d,md,eq⟩ := cover e
    rw [← eq i]
    apply h
    refine (mem_candidate ts).mpr ⟨md,fun j ok => ?_⟩
    rw [eq j]
    exact List.all_eq_true.mp ok _ m
  · intro h e m
    exact ((mem_candidate ts).mp m).2 i (List.all_eq_true.mpr h)

def check (es : List (Edge D)) (a b : BExpr (Fin n)) : Bool :=
  every n fun s =>
    let v := profile ts (candidate ts es s)
    !(a.eval v) || b.eval v

theorem check_iff {es : List (Edge D)} (cover : Covers ts es) (a b : BExpr (Fin n)) :
    check ts es a b = true ↔
      a.denote (fun i => (ts i).ty) ⊑ b.denote (fun i => (ts i).ty) := by
  have link (g : Graph D) (i) : profile ts g i = true ↔ (ts i).ty g := (ts i).reflect g
  rw [check,every_iff]
  constructor
  · intro h g ha
    have hg := h (profile ts g)
    rw [represented ts cover g] at hg
    simpa [(reflect (link g) a).mpr ha, reflect (link g) b] using hg
  · intro h s
    let g := candidate ts es s
    by_cases e : a.eval (profile ts g) = true
    · have t := (reflect (link g) b).mpr (h g ((reflect (link g) a).mp e))
      simp [g] at t
      simp [t]
    · simp [g] at e
      simp [e]

end ProofSTT.Graph
