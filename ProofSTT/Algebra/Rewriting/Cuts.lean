import ProofSTT.Algebra.Rewriting.System
import ProofSTT.Algebra.Static.Enumeration

/-!
A second reduction to the finite-graph language, this time without any
recursive binder. A run supplies a finite sample that meets every cut.
Conversely use the particular cut consisting of all reachable states.
-/
namespace ProofSTT.Algebra.Rewriting.Cuts
open Ty Static

def crosses (M : System) (start goal : Tree) (X : SetD) (v : Value) :=
  (Instance finite start v ∧ ¬ X v) ∨
  (∃ x y, v = .pair x y ∧ Step finite M x y ∧ X x ∧ ¬ X y) ∨
  (Instance finite goal v ∧ X v)

def cut (M : System) (start goal : Tree) : Test :=
  .join (.meet start.compile (.neg .var)) (.join
    (.meet (stepTest M) (.pair .var (.neg .var))) (.meet goal.compile .var))

theorem cut_iff (M : System) (start goal : Tree) (X : SetD) (v : Value) :
    (cut M start goal).holds finite X v ↔ crosses M start goal X v := by
  apply or_congr (and_congr (Tree.compile_iff ..) Iff.rfl)
  apply or_congr _ (and_congr (Tree.compile_iff ..) Iff.rfl)
  constructor
  · rintro ⟨step,x,y,rfl,u,w⟩
    exact ⟨x,y,rfl,(step_iff ..).mp step,u,w⟩
  · rintro ⟨x,y,rfl,s,u,w⟩
    exact ⟨(step_iff finite M X x y).mpr s,x,y,rfl,u,w⟩

/-- The first arrow excludes the universal input marker. The second
tests whether the current cut is witnessed by some input of this graph.
No information about outputs is needed. -/
def query (M : System) (start goal : Tree) : Form :=
  .meet (.arr .bot .bot) (.all (.neg (.arr (cut M start goal).static .bot)))

def Sample (M : System) (start goal : Tree) (g : Graph Value) :=
  (∀ o, (none,o) ∉ g) ∧ ∀ X, ∃ v o, (some v,o) ∈ g ∧ crosses M start goal X v

theorem query_iff (ρ : Assignment) (M : System) (start goal : Tree) (g : Edges) :
    (query M start goal).den ρ (.graph g) ↔ Sample M start goal g.get := by
  constructor
  · rintro ⟨n,k⟩
    have clean (o) (m : (none,o) ∈ g.get) : False := by
      have h := n none o m trivial
      cases o <;> exact h
    refine ⟨clean,fun X => ?_⟩
    apply Classical.byContradiction
    intro w
    apply k X
    intro i o m h
    cases i with
    | none => exact (clean o m).elim
    | some v =>
      exact (w ⟨v,o,m,(cut_iff M start goal X v).mp
        ((Test.static_iff _ (push X ρ) _).mp h)⟩).elim
  · rintro ⟨n,k⟩
    constructor
    · intro i o m h
      cases i with
      | none => exact (n _ m).elim
      | some v => exact False.elim h
    · intro X h
      obtain ⟨v,o,m,c⟩ := k X
      have e := h _ o m ((Test.static_iff _ (push X ρ) _).mpr ((cut_iff ..).mpr c))
      cases o <;> exact e

def From (M : System) (start : Tree) : SetD :=
  fun x => ∃ a, Instance finite start a ∧ Reach finite M a x

theorem extend {M : System} {x y z : Value} (h : Reach finite M x y)
    (s : Step finite M y z) : Reach finite M x z := by
  induction h with
  | done => exact .more s .done
  | more p _ i => exact .more p (i s)

theorem sound {M : System} {start goal : Tree} {g} (h : Sample M start goal g) :
    Possible finite M start goal := by
  obtain ⟨v,_,_,k⟩ := h.2 (From M start)
  rcases k with ⟨s,n⟩|⟨x,y,_,s,⟨a,p,r⟩,n⟩|⟨m,a,p,r⟩
  · exact (n ⟨v,s,.done⟩).elim
  · exact (n ⟨a,p,extend r s⟩).elim
  · exact ⟨a,v,p,r,m⟩

theorem samples {M : System} {x y : Value} (h : Reach finite M x y) :
    ∃ l : List Value, ∀ X : SetD, X x → ¬ X y → ∃ a b, .pair a b ∈ l ∧
      Step finite M a b ∧ X a ∧ ¬ X b := by
  induction h with
  | done => exact ⟨[],fun _ p n => (n p).elim⟩
  | @more x z y s _ ih =>
    obtain ⟨l,k⟩ := ih
    refine ⟨.pair x z :: l,fun X u v => ?_⟩
    by_cases w : X z
    · obtain ⟨a,b,m,p⟩ := k X w v
      exact ⟨a,b,.tail _ m,p⟩
    · exact ⟨x,z,.head _,s,u,w⟩

def graph (xs : List Value) : Graph Value := xs.map fun x => (some x,none)

theorem complete {M : System} {start goal : Tree} (h : Possible finite M start goal) :
    ∃ g, Sample M start goal g := by
  obtain ⟨x,y,u,r,v⟩ := h
  obtain ⟨l,k⟩ := samples r
  let L := x :: y :: l
  have add (a : Value) (m : a ∈ L) : (some a,none) ∈ graph L := List.mem_map_of_mem m
  refine ⟨graph L,by simp [graph],?_⟩
  intro X
  by_cases a : X x
  · by_cases b : X y
    · exact ⟨y,_,add y (.tail _ (.head _)),.inr (.inr ⟨v,b⟩)⟩
    · obtain ⟨i,j,m,p⟩ := k X a b
      exact ⟨_,_,add _ (.tail _ (.tail _ m)),.inr (.inl ⟨i,j,rfl,p⟩)⟩
  · exact ⟨x,_,add x (.head _),.inl ⟨u,a⟩⟩

theorem existence (ρ : Assignment) (M : System) (start goal : Tree) :
    (∃ v, (query M start goal).den ρ v) ↔ Possible finite M start goal := by
  constructor
  · rintro ⟨v,h⟩
    cases v with
    | graph g => exact sound ((query_iff ..).mp h)
    | _ => exact False.elim h.1
  · intro p
    obtain ⟨g,s⟩ := complete p
    refine ⟨.graph (.of g),(query_iff ..).mpr ?_⟩
    rwa [Edges.get_of]

theorem exclusion (ρ : Assignment) (M : System) (start goal : Tree) :
    (query M start goal).den ρ ⊑ empty ↔ ¬ Possible finite M start goal := by
  rw [← existence ρ]
  exact ⟨fun h ⟨x,m⟩ => h x m,fun h x m => h ⟨x,m⟩⟩

theorem executable (M : System) (start goal : Tree) :
    Possible finite M start goal ↔ ∃ v, (query M start goal).member v := by
  simp only [member_iff,existence]

end ProofSTT.Algebra.Rewriting.Cuts
