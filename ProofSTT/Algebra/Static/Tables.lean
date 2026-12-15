import ProofSTT.Algebra.Static.Rank

/-!
For a fixed finite support a binary relation can name every subset.
This permits one set of triples (environment, syntax, value) to record
an entire evaluation, even when the syntax has nested set quantifiers.
-/
namespace ProofSTT.Algebra.Static.Coding
open Ty

def covers (W R : SetV) :=
  ∀ X : SetV, ∃ i : Val, ∀ v, W v → (row R i v ↔ X v)

private def names : List Value → Val
  | [] => .nil
  | x :: t => cell (value x) (names t)

private theorem names_inj (a b) : names a = names b ↔ a = b := by
  induction a generalizing b <;> cases b <;> simp [names,cell, *]

def rows : SetV := fun x => ∃ l v, x = cell (names l) (value v) ∧ v ∈ l

theorem rows_cover (s : List Value) : covers (within s) rows := by
  intro X
  obtain ⟨l,_,u⟩ := cover (fun x => X (value x)) s
  refine ⟨names l,?_⟩
  rintro _ ⟨v,m,rfl⟩
  refine Iff.trans ?_ (u _ m).symm
  simp [row,rows,cell,names_inj,bits,lift,and_assoc]

def project (R : SetV) (i : Val) : SetD := fun v => row R i (value v)

variable {s : List Value} {R W : SetV}

theorem complete (h : covers (within s) R) (A : SetD) :
    ∃ i, On s (project R i) A := by
  obtain ⟨i,u⟩ := h (fun x => ∃ v, x = value v ∧ A v)
  refine ⟨i,fun x m => ?_⟩
  simpa [project] using u _ ((within_iff _ _).mpr m)

def assignments (R : SetV) : Val → Assignment
  | .cons i e => push (project R i) (assignments R e)
  | _ => fun _ => empty

def prefixed (W R : SetV) (F : Val → SetV) (v : Val) :=
  ∀ i, (∀ x, W x → F i x → row R i x) → row R i v

def zero (W R : SetV) (i : Val) := ∀ y, W y → ¬ row R i y
def advance (W R : SetV) (F : Val → SetV) (i j : Val) :=
  ∀ y, W y → (F i y ↔ row R j y)
def walk (W R : SetV) (F : Val → SetV) (n i : Val) :=
  ∀ D : SetV, (∀ j, zero W R j → row D .nil j) →
    (∀ m j k, row D m j → advance W R F j k → row D (next m) k) → row D n i
def approximate (W R : SetV) (F : Val → SetV) (v : Val) :=
  ∀ n, weight v n → ∀ i, walk W R F (next n) i → row R i v

def Matches (s : List Value) (R : SetV) (F : Val → SetV) (ρ : Assignment) (b : Form) :=
  ∀ i x, x ∈ s → (F i (value x) ↔ b.den (push (project R i) ρ) x)

variable {F : Val → SetV} {ρ : Assignment} {b : Form} {v : Value}
    (c : Closed s) (h : covers (within s) R) (u : Matches s R F ρ b)

theorem Matches.at_set (u : Matches s R F ρ b) (c : Closed s)
    {i : Val} {A : SetD} (e : On s (project R i) A) {x} (m : x ∈ s) :
    F i (value x) ↔ step ρ b A x :=
  (u i x m).trans (locality b c
    ((show Agree s ρ ρ from fun _ _ _ => Iff.rfl).extend e) _ m)

include c h u in
theorem forall_test (m : v ∈ s) : (∀ i, F i (value v)) ↔ b.all.den ρ v := by
  constructor
  · intro t A
    obtain ⟨i,e⟩ := complete h A
    exact (u.at_set c e m).mp (t i)
  · exact fun t i => (u _ _ m).mpr (t _)

include c h u in
theorem pre_test (m : v ∈ s) : prefixed (within s) R F (value v) ↔ b.least.den ρ v := by
  constructor
  · intro t A p
    obtain ⟨i,e⟩ := complete h A
    apply (e _ m).mp
    apply t i
    rintro _ ⟨x,k,rfl⟩ f
    exact (e _ k).mpr (p _ ((u.at_set c e k).mp f))
  · intro t i p
    let A : SetD := fun x => x ∈ s → project R i x
    have e : On s (project R i) A := fun _ k => ⟨fun a _ => a,fun a => a k⟩
    apply t A _ m
    intro x g k
    exact p _ ((within_iff _ _).mpr k) ((u.at_set c e k).mpr g)

include c u in
theorem walk_sound {i : Val} (n : Nat) (w : walk (within s) R F (T.encode n) i) :
    On s (project R i) (iter (step ρ b) empty n) := by
  let D : SetV := fun x => ∃ n j, x = cell (T.encode n) j ∧
    On s (project R j) (iter (step ρ b) empty n)
  have base (j : Val) (p : zero (within s) R j) : row D .nil j := by
    refine ⟨0,j,rfl,fun x k => ⟨p _ ((within_iff _ _).mpr k),False.elim⟩⟩
  have move (m j k) (p : row D m j) (a : advance (within s) R F j k) : row D (next m) k := by
    obtain ⟨t,l,e,f⟩ := p
    obtain ⟨rfl,rfl⟩ := Val.cons.inj e
    exact ⟨t+1,k,rfl,fun x q =>
      (a _ ((within_iff _ _).mpr q)).symm.trans (u.at_set c f q)⟩
  obtain ⟨t,l,e,f⟩ := w D base move
  obtain ⟨p,rfl⟩ := Val.cons.inj e
  exact Vector.injective p ▸ f

include c h u in
theorem walk_exists (n : Nat) : ∃ i, walk (within s) R F (T.encode n) i := by
  induction n with
  | zero =>
    obtain ⟨i,e⟩ := complete h empty
    refine ⟨i,fun _ k _ => k i ?_⟩
    rintro _ ⟨x,m,rfl⟩
    exact (e x m).mp
  | succ n ih =>
    obtain ⟨i,a⟩ := ih
    obtain ⟨j,e⟩ := complete h (iter (step ρ b) empty (n+1))
    have q := walk_sound c u n a
    refine ⟨j,fun D z r => r _ i j (a D z r) ?_⟩
    rintro _ ⟨x,m,rfl⟩
    exact (u.at_set c q m).trans (e _ m).symm

include c h u in
theorem approximation_test (m : v ∈ s) :
    approximate (within s) R F (value v) ↔ b.guarded.den ρ v := by
  simp only [approximate,weight_iff,forall_eq]
  constructor
  · intro t
    obtain ⟨i,w⟩ := walk_exists c h u (rank v+1)
    exact (walk_sound c u _ w v m).mp (t i w)
  · intro t i w
    exact (walk_sound c u (rank v+1) w v m).mpr t

end ProofSTT.Algebra.Static.Coding
