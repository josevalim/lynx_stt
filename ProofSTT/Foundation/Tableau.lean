import ProofSTT.Foundation.Goals

/-! Bounded Boolean reasoning treats each non-Boolean expression as
an atom. Context inclusions are instantiated pointwise at a putative
counterexample. This uses full complement, even for the singleton truth. -/
namespace ProofSTT.Foundation
open Ty

variable {R : Arrow}

namespace Tableau
abbrev Test := Bool × T

def expand : Test → List (List Test)
  | (true, .bot) => []
  | (s, .neg a) => [[(!s,a)]]
  | (true, .meet a b) => [[(true,a),(true,b)]]
  | (false, .meet a b) => [[(false,a)],[(false,b)]]
  | (true, .join a b) => [[(true,a)],[(true,b)]]
  | (false, .join a b) => [[(false,a),(false,b)]]
  | _ => [[]]

def flip (t : Test) : Test := (!t.1,t.2)

abbrev Branch := List Test × List Test

/-- Count total expansions across the entire search tree. A split consumes
the same budget as any other expansion, shared between both continuations. -/
def refute : Nat → List Branch → Bool
  | _, [] => true
  | 0, _::_ | _+1, ([],_)::_ => false
  | n+1, (t::ts,seen)::rest =>
    if flip t ∈ seen then refute n rest
    else refute n (((expand t).map fun us => (us ++ ts,t::seen)) ++ rest)

def assumptions (Γ : Context) : List Test :=
  Γ.map fun (a,b) => (true,T.join (.neg a) b)

def prove (n : Nat) (Γ : Context) (a b : T) : Bool :=
  refute n [((true,a)::(false,b)::assumptions Γ,[])]

private def Holds (R : Arrow) (ρ : Model) (v : Val) (t : Test) : Prop :=
  if t.1 then T.eval R ρ t.2 v else ¬ T.eval R ρ t.2 v

private def Sat (R : Arrow) (ρ : Model) (v : Val) (ts : List Test) : Prop :=
  ∀ t ∈ ts, Holds R ρ v t

variable {ρ : Model} {v : Val}

private theorem sat_cons {t : Test} {ts : List Test} :
    Sat R ρ v (t::ts) ↔ Holds R ρ v t ∧ Sat R ρ v ts := by
  simp [Sat]

private theorem expanded {t : Test} (h : Holds R ρ v t) :
    ∃ us ∈ expand t, Sat R ρ v us := by
  obtain ⟨s,a⟩ := t
  cases s <;> cases a <;>
    simp [expand, Sat, Holds, empty] at h ⊢ <;> try assumption
  all_goals grind

private theorem clash {t : Test} (h : Holds R ρ v t) : ¬ Holds R ρ v (flip t) := by
  obtain ⟨s,a⟩ := t
  cases s <;> simp_all [Holds,flip]

private theorem refute_sound {n : Nat} {work : List Branch} (ok : refute n work)
    {ts seen : List Test} (m : (ts,seen) ∈ work) (h : Sat R ρ v ts) (k : Sat R ρ v seen) :
    False := by
  induction n generalizing work ts seen with
  | zero => cases work <;> contradiction
  | succ n ih =>
    cases work with
    | nil => contradiction
    | cons b rest =>
      obtain ⟨l,s⟩ := b
      cases l with
      | nil => contradiction
      | cons t l =>
        rw [refute] at ok
        rcases List.mem_cons.mp m with eq | r
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          obtain ⟨u,w⟩ := sat_cons.mp h
          split at ok
          · exact clash u (k _ (by assumption))
          · obtain ⟨us,a,b⟩ := expanded u
            apply ih ok (List.mem_append_left _ (List.mem_map.mpr ⟨us,a,rfl⟩))
              _ (sat_cons.mpr ⟨u,k⟩)
            intro z mz
            exact (List.mem_append.mp mz).elim (b _) (w _)
        · split at ok
          · exact ih ok r h k
          · exact ih ok (List.mem_append_right _ r) h k

theorem sound {Γ : Context} {n : Nat} {a b : T} (ok : prove n Γ a b)
    (h : Satisfies R ρ Γ) : T.eval R ρ a ⊑ T.eval R ρ b := by
  intro x u
  apply Classical.byContradiction
  intro w
  apply refute_sound (R := R) (ρ := ρ) (v := x) ok (List.mem_singleton_self _) _ (by simp [Sat])
  refine sat_cons.mpr ⟨u,sat_cons.mpr ⟨w,?_⟩⟩
  intro t m
  obtain ⟨⟨c,d⟩,k,rfl⟩ := List.mem_map.mp m
  exact Classical.or_iff_not_imp_left.mpr fun p => h (c,d) k x (Classical.byContradiction p)

end Tableau
end ProofSTT.Foundation
