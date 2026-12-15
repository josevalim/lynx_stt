import ProofSTT.Algebra.Recursive

/-! A bounded Boolean tactic for inclusion goals. It treats products, arrows
and type intersections over a bound variable as opaque tests. -/
namespace ProofSTT.Algebra
open Ty

abbrev Context := List (T × T)
def ValidIn (R : Behavior) (ρ : Model) (Γ : Context) : Prop :=
  ∀ c ∈ Γ, c.1.interp R ρ ⊑ c.2.interp R ρ

abbrev Valid := ValidIn runtime

variable {R : Behavior}

theorem ValidIn.extend {ρ : Model} {Γ : Context} {a b : T} (h : ValidIn R ρ Γ)
    (s : a.interp R ρ ⊑ b.interp R ρ) : ValidIn R ρ ((a,b)::Γ) := by
  intro c m
  rcases List.mem_cons.mp m with rfl | k
  · exact s
  · exact h c k

def liftCtx (Γ : Context) : Context := Γ.map fun (a,b) => (a.up,b.up)

theorem ValidIn.lift {ρ : Model} {Γ : Context} (h : ValidIn R ρ Γ) (A : SetV) :
    ValidIn R (push A ρ) (liftCtx Γ) := by
  intro c m
  obtain ⟨⟨a,b⟩,k,rfl⟩ := List.mem_map.mp m
  simp only [T.interp_up]
  exact h _ k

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
  Γ.map fun (a,b) => (true,T.imp a b)

def prove (n : Nat) (Γ : Context) (a b : T) : Bool :=
  refute n [((true,a)::(false,b)::assumptions Γ,[])]

private def Holds (R : Behavior) (ρ : Model) (v : Val) (t : Test) : Prop :=
  if t.1 then t.2.interp R ρ v else ¬ t.2.interp R ρ v

private def Sat (R : Behavior) (ρ : Model) (v : Val) (ts : List Test) : Prop :=
  ∀ t ∈ ts, Holds R ρ v t

variable {ρ : Model} {v : Val}

private theorem sat_cons {t : Test} {ts : List Test} :
    Sat R ρ v (t::ts) ↔ Holds R ρ v t ∧ Sat R ρ v ts := by
  simp [Sat]

private theorem expanded {t : Test} (h : Holds R ρ v t) :
    ∃ us ∈ expand t, Sat R ρ v us := by
  obtain ⟨s,a⟩ := t
  cases s <;> cases a <;>
    simp [expand, Sat, Holds, T.interp_meet, T.interp_join, T.interp_neg, T.interp_bot, empty] at h ⊢ <;> try assumption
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
    (h : ValidIn R ρ Γ) : a.interp R ρ ⊑ b.interp R ρ := by
  intro x u
  apply Classical.byContradiction
  intro w
  apply refute_sound (R := R) (ρ := ρ) (v := x) ok (List.mem_singleton_self _) _ (by simp [Sat])
  refine sat_cons.mpr ⟨u,sat_cons.mpr ⟨w,?_⟩⟩
  intro t m
  obtain ⟨⟨c,d⟩,k,rfl⟩ := List.mem_map.mp m
  exact (T.interp_imp ρ c d x R).mpr (h _ k x)

end Tableau
end ProofSTT.Algebra
