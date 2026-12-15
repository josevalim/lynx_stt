import ProofSTT.Foundation.Trace.Dispatch

/-!
Test domains and outputs live on the runtime carrier in this comparison.
A router may diverge. On each tested domain its range must be precisely
the row numbers accepted by that domain, with no error. A probe row
therefore needs a witness in every tested domain.
-/
namespace ProofSTT.Foundation.Trace
open Ty Execution
open T (encode)

variable {f g x y z p : Val} {r : Result} {i o : Option Val} {A B C : VTy}

abbrev Family := List VTy
abbrev Inputs := List (Option Val)

def allowed (xs : Inputs) (A : VTy) : VTy :=
  fun y => ∃ n i, xs[n]? = some i ∧ Graph.accepts A i ∧ y = encode n

def Routes (S : Family) (xs : Inputs) (f : Val) :=
  callable f ∧ ∀ A ∈ S, ordinary A (allowed xs A) f ∧
    ∀ n i, xs[n]? = some i → Graph.accepts A i →
      ∃ x, A x ∧ (Cmd.call f x).Runs (encode n)

def Routable (S : Family) : Prop := ∀ xs, ∃ f, Routes S xs f

def Over (S : Family) (ts : Tests) := ∀ A B, (A,B) ∈ ts → A ∈ S

/-- Can one program match all the answers to the given finite tests? -/
def Reverse (S : Family) : Prop :=
  ∀ ts, Over S ts → ∀ G, ∃ f, callable f ∧
    ∀ A B, (A,B) ∈ ts → (ordinary A B f ↔ Graph.arrow A B G)

variable {S : Family} {xs : Inputs} {G : Graph Val} {n : Nat}

def table (p : Val) (G : Graph Val) : Val := Observation.seq p (decode (G.map Prod.snd))

theorem table_seen (k : (Cmd.call p x).Runs (encode n)) (h : G[n]? = some (i,o)) :
    observes (table p G) x o := by
  apply seen.mpr
  apply Observation.seq_after k
  apply seen.mp
  apply decode_runs
  simp [h]

theorem Routes.exact (k : Routes S (G.map Prod.fst) p) (m : A ∈ S) (B : VTy) :
    ordinary A B (table p G) ↔ Graph.arrow A B G := by
  obtain ⟨safe,rich⟩ := k.2 A m
  rw [pointwise]
  constructor
  · intro h j v e a
    obtain ⟨n,t⟩ := List.mem_iff_getElem?.mp e
    obtain ⟨x,u,s⟩ := rich n j (by simp [t]) a
    exact h.2 x v u (table_seen s t)
  · intro h
    refine ⟨trivial,fun x v a r => ?_⟩
    rcases trichotomy (.call p x) with ⟨y,d⟩|u|u
    · obtain ⟨n,j,t,c,rfl⟩ := (safe.2 x a).2 _ d
      rw [List.getElem?_map] at t
      cases w : G[n]? with
      | none => rw [w] at t; contradiction
      | some e =>
        obtain ⟨q,b⟩ := e
        rw [w] at t
        cases t
        have eq := (seen_iff (table_seen d w)).mp r
        exact eq.symm ▸ h q b (List.mem_iff_getElem?.mpr ⟨_,w⟩) c
    · exact ((safe.2 _ a).1 u).elim
    · exact (never_seen (Observation.seq_diverges _ u) r).elim

theorem Routable.reverse (h : Routable S) : Reverse S := by
  intro ts over G
  obtain ⟨p,k⟩ := h (G.map Prod.fst)
  exact ⟨table p G,trivial,fun A B m => k.exact (over A B m) B⟩

end ProofSTT.Foundation.Trace
