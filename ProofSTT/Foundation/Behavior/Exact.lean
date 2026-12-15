import ProofSTT.Foundation.Behavior.Contexts

/-! All tests are captured by the applicative simulation. In
particular, singly-bound divergence contracts completely determine
the contextual preorder, even at higher order. -/
namespace ProofSTT.Foundation.Behavior
open Ty Execution

variable {x y z f g a b u v : Val} {σ τ : Env} {c d e : Cmd} {r s : Result}

def head := Val.recList .nil (.var 1) []
def tail := Val.recList .nil (.var 2) []

theorem project (k : Proper y) (x : Val) :
    (Cmd.call head (.cons x y)).Runs x ∧ (Cmd.call tail (.cons x y)).Runs y := by
  refine lists.induction (A := any) (P := fun y => ∀ x,
    (Cmd.call head (.cons x y)).Runs x ∧ (Cmd.call tail (.cons x y)).Runs y) ?_ ?_ y k x
  · intro x; exact ⟨⟨2,rfl⟩,⟨2,rfl⟩⟩
  · intro a b _ _ ih x
    obtain ⟨⟨n,u⟩,⟨m,v⟩⟩ := ih a
    have hu := Cmd.mono (Nat.le_succ n) u
    have hv := Cmd.mono (Nat.le_succ m) v
    unfold head at hu ⊢
    unfold tail at hv ⊢
    exact ⟨⟨n+2,by rw [Cmd.run,Cmd.layer,hu]; rfl⟩,
      ⟨m+2,by rw [Cmd.run,Cmd.layer,hv]; rfl⟩⟩

theorem Tests.cell (p : Tests x y) : Cell Tests x y := by
  rintro a b rfl m
  have t := project m a
  have l := p.call head
  have k : Proper x := Classical.byContradiction fun h => l.no_error t.1 (malformed _ _ _ _ h)
  rcases cases_proper k with rfl|⟨u,v,rfl,w⟩
  · exact (Bool.noConfusion (show true = false from p.shape))
  have s := project w u
  exact ⟨_,_,rfl,w,l.outputs s.1 t.1,(p.call tail).outputs s.2 t.2⟩

theorem test_order : Below x y ↔ Tests x y := by
  refine ⟨fun p f => (apply_both (refl f) p).diverges,?_⟩
  exact coinduct (R := Tests) (fun p => ⟨p.shape,p.cell,p.app⟩)

theorem observed_iff : observed (one y) x ↔ Below x y := by
  rw [test_order]
  constructor
  · intro p f k
    have t : callable f := by
      cases f <;> first | trivial | exact (never k (r := .error) ⟨1,rfl⟩).elim
    exact ((ordinary.diverges ..).mp (p f ((ordinary.diverges ..).mpr ⟨t,k⟩))).2
  · intro p f k
    exact (ordinary.diverges ..).mpr ⟨k.1,p f ((ordinary.diverges ..).mp k).2⟩

theorem singleton :
    ordinary (one y) empty ⊑ ordinary (one x) empty ↔ Below x y :=
  observed_iff

theorem same_iff :
    Same x y ↔ ∀ f, Diverges (.call f x) ↔ Diverges (.call f y) := by
  simp only [Same,test_order,Tests]
  exact ⟨fun ⟨l,r⟩ f => ⟨r f,l f⟩,fun p => ⟨fun f => (p f).mpr,fun f => (p f).mp⟩⟩

theorem fn_iff (p : callable f) (q : callable g) :
    Below f g ↔ ∀ z, Lift Below (.call f z) (.call g z) := by
  refine ⟨fun k => (unfold k).app,fun k => fold ⟨?_,?_,k⟩⟩
  · cases f <;> cases g <;> first | rfl | contradiction
  · rintro a b rfl; contradiction

theorem pointwise (p : callable f) (q : callable g) :
    Same f g ↔ ∀ z,
      (Diverges (.call f z) ∧ Diverges (.call g z)) ∨
      (Fails (.call f z) ∧ Fails (.call g z)) ∨
      ∃ x y, (Cmd.call f z).Runs x ∧ (Cmd.call g z).Runs y ∧ Same x y := by
  rw [Same,fn_iff p q,fn_iff q p]
  constructor
  · rintro ⟨l,r⟩ z
    rcases trichotomy (.call f z) with ⟨a,h⟩|h|h
    · rcases trichotomy (.call g z) with ⟨b,t⟩|t|t
      · exact .inr (.inr ⟨a,b,h,t,(l z).outputs h t,(r z).outputs t h⟩)
      · exact ((r z).no_error h t).elim
      · exact (never ((l z).diverges t) ((success ..).mpr h)).elim
    · obtain ⟨s,t,u⟩ := l z _ h
      cases s with
      | error => exact .inr (.inl ⟨h,t⟩)
      | ok => contradiction
    · exact .inl ⟨h,(r z).diverges h⟩
  · intro k
    constructor <;> intro z r h <;> rcases k z with ⟨v,w⟩|⟨v,w⟩|⟨a,b,v,w,t,u⟩
    · exact (never v h).elim
    · exact ⟨_,w,by cases r <;> trivial⟩
    · cases unique h ((success ..).mpr v); exact ⟨_,(success ..).mpr w,t⟩
    · exact (never w h).elim
    · exact ⟨_,v,by cases r <;> trivial⟩
    · cases unique h ((success ..).mpr w); exact ⟨_,(success ..).mpr v,u⟩

end ProofSTT.Foundation.Behavior
