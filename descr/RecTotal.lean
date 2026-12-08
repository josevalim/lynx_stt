module

public import Erlang.program
public import RecHashDescr

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Termination of emptiness checks by induction on the keys of a finite universe that the seen set has not seen
yet: every check either finds its key seen and stops, or adds a key of the universe, leaving fewer to see. -/

/-- Strong induction on how many keys of `U` a seen set has not seen. -/
theorem seen_induction (U : List Term) {Good : List (Term × Term) → Prop}
    (step : ∀ S, (∀ S', left U S' < left U S → Good S') → Good S) : ∀ S, Good S := by
  suffices h : ∀ n S, left U S ≤ n → Good S from fun S => h _ S (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro S hS; exact step S fun S' h => absurd h (by omega)
  | succ n ih => intro S hS; exact step S fun S' h => ih S' (by omega)

/-- Putting a key of the universe that is not seen yet leaves fewer keys to see. -/
theorem put_left {U : List Term} {S S' : List (Term × Term)} {k : Term} (mk : k ∈ U)
    (fresh : S.any (fun e => decide (Term.compareExact (Term.fuel k e.1) k e.1 = .eq)) = Bool.false)
    (put : Erlang.maps.«put/3» k (.atom "true") (.map S) = .ok (.map S')) : left U S' < left U S := by
  simp only [Erlang.maps.«put/3», Except.ok.injEq, Term.map.injEq] at put
  subst put
  rw [mapPut_fresh fresh]
  exact left_lt mk fresh

/-- Seen sets with fewer keys of `U` left than `S`. -/
def Below (U : List Term) (S : List (Term × Term)) (S' : List (Term × Term)) : Prop := left U S' < left U S

/-- What seen sets with fewer keys left decide gives element types that decide their emptiness there. -/
theorem elemOk_below {E : Term → Prop} {K : Nat} (U : List Term) (S : List (Term × Term))
    (hterm : E (.atom "term"))
    (hinter : ∀ {a b}, E a → E b → ∃ c, E c ∧ ∀ m, K ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c)
    (hnone : E (.map [])) (hpos : 1 ≤ K)
    (IH : ∀ S', left U S' < left U S →
      (∀ a, E a → ∃ b : Bool, ∀ m, K ≤ m →
        Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S') = .ok (boolAtom b)) ∧
      (∀ a b, E a → E b → ∃ s : Bool, ∀ m, K ≤ m →
        Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map S') = .ok (boolAtom s)) ∧
      (∀ a b, E a → E b → ∃ s : Bool, ∀ m, K ≤ m →
        Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map S') = .ok (boolAtom s))) :
    ElemOk E K (Below U S) :=
  ⟨hterm, hinter, fun ha S' h => (IH S' h.holds).1 _ ha, hnone, hpos,
    fun ha hb S' h => (IH S' h.holds).2.1 _ _ ha hb, fun ha hb S' h => (IH S' h.holds).2.2 _ _ ha hb⟩

end Elixir.STTDescrProofsTest.Nest
