import ProofSTT.Algebra.Rewriting.Cuts
import ProofSTT.Algebra.Rewriting.History

/-! Syntactic bounds for the two reductions. Both work with closed types.
The first has no arrows, the second has no recursive binders. -/
namespace ProofSTT.Algebra.Rewriting
open Static Ty

def fragment (arrows recursive : Bool) (n : Nat) : Form → Bool
  | .nil | .atom _ | .bot => true
  | .observer => false
  | .var i => decide (i < n)
  | .arr a b => arrows && fragment arrows recursive n a && fragment arrows recursive n b
  | .prod a b | .meet a b | .join a b => fragment arrows recursive n a && fragment arrows recursive n b
  | .neg a => fragment arrows recursive n a
  | .all b => fragment arrows recursive (n+1) b
  | .least b | .guarded b => recursive && b.guards 0 && fragment arrows recursive (n+1) b

theorem Test.fragment_ok (p : Test) (a r : Bool) (n : Nat) (k : p.bound ∨ 0 < n) :
    fragment a r n p.static := by
  induction p generalizing n with
  | var => simpa [static,fragment] using (k.resolve_left (by decide))
  | pair _ _ i j | meet _ _ i j | join _ _ i j =>
    simp only [bound,Bool.and_eq_true] at k
    simp [static,fragment,i n (k.imp_left And.left),j n (k.imp_left And.right)]
  | neg _ i => exact i _ k
  | all _ i => exact i _ (.inr (Nat.zero_lt_succ n))
  | _ => rfl

theorem layer_guarded (M : System) (g : Tree) : (layer M g).guards 0 := rfl

theorem history_fragment (M : System) (s g : Tree) : fragment false true 0 (query M s g) := by
  simp only [query,histories,starts,fragment,layer_guarded,Bool.true_and]
  have ok := link.compile.fragment_ok false true 1 (.inr (by decide))
  simp [layer,stop,fragment,ok,(stepTest M).fragment_ok false true 1 (.inr (by decide)),
    g.compile.fragment_ok false true 1 (.inr (by decide)),
    s.compile.fragment_ok false true 0 (.inl s.compile_bound)]

theorem graph_fragment (M : System) (s g : Tree) :
    fragment true false 0 (Cuts.query M s g) := by
  simp [Cuts.query,fragment,(Cuts.cut M s g).fragment_ok true false 1 (.inr (by decide))]

theorem layer_mono (M : System) (g : Tree) (ρ : Assignment) {A B} (h : A ⊑ B) :
    step ρ (layer M g) A ⊑ step ρ (layer M g) B := by
  intro v m
  rcases m with m|⟨p,q⟩
  · exact .inl ((stop_iff ..).mpr ((stop_iff ..).mp m))
  · right
    have inv (σ : Assignment) : link.compile.static.den σ v ↔ Instance finite link v :=
      (Test.static_iff ..).trans (Tree.compile_iff ..)
    refine ⟨?_,(inv _).mpr ((inv _).mp q)⟩
    cases v with
    | pair xy t =>
      have rel (σ : Assignment) : (stepTest M).static.den σ xy ↔
          ∃ x y, xy = Value.pair x y ∧ Step finite M x y :=
        (Test.static_iff ..).trans (stepTest_iff ..)
      exact ⟨(rel _).mpr ((rel _).mp p.1),h _ p.2⟩
    | _ => contradiction

theorem history_guarded (M : System) (g : Tree) (ρ : Assignment) :
    (layer M g).guarded.den ρ = (histories M g).den ρ :=
  guarded_eq_least ρ (layer_guarded ..) (layer_mono M g ρ)

theorem agree (M : System) (s g : Tree) (ρ σ : Assignment) :
    (query M s g).den ρ ⊑ empty ↔ (Cuts.query M s g).den σ ⊑ empty :=
  (exclusion ..).trans (Cuts.exclusion ..).symm

end ProofSTT.Algebra.Rewriting
