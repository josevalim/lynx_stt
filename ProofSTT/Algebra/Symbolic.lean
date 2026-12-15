import ProofSTT.Algebra.Programs

/-!
Symbolic computation on the relational encoding of structural programs.
A symbolic expression is a hint for expanding a type, never a new type
constructor. Open variables stand for singletons, checked by separate
inclusions. Unknown inputs can leave a computation stuck.
-/
namespace ProofSTT.Algebra
open Ty

namespace T
/-- Arrows with empty range depend only on emptiness of their domain. -/
def independent : T → Bool
  | .arr a .bot => independent a
  | .arr .. => false
  | .join a b | .meet a b | .prod a b => independent a && independent b
  | .neg a | .all a => independent a
  | _ => true

theorem independent_rename {a : T} (h : a.independent) (r : Nat → Nat) :
    (a.rename r).independent := by
  induction a generalizing r with
  | join _ _ i j | meet _ _ i j | prod _ _ i j =>
    simp only [independent,Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨i h.1 _,j h.2 _⟩
  | neg _ i | all _ i => exact i h _
  | arr x y i j => cases y <;> first | contradiction | exact i h _
  | _ => rfl

theorem independent_sound (R : Behavior) (ρ : Model) {a : T} (h : a.independent) :
    a.interp R ρ = a.den ρ := by
  induction a generalizing ρ with
  | join _ _ i j | meet _ _ i j | prod _ _ i j =>
    simp only [independent,Bool.and_eq_true] at h
    simp only [interp,den] at *
    simp only [eval,i _ h.1,j _ h.2]
  | neg a i => exact congrArg Ty.neg (i ρ h)
  | all a i =>
    funext v
    exact propext (forall_congr' fun A => iff_of_eq (congrFun (i (push A ρ) h) v))
  | arr a b i j =>
    cases b <;> try contradiction
    change R.arrow (a.interp R ρ) empty = contract (a.den ρ) empty
    rw [i ρ h]
    exact Ty.ext (fun f m x u => by obtain ⟨_,_,e⟩ := m x u; exact False.elim e)
      (fun f m x u => by obtain ⟨_,_,e⟩ := m x u; exact False.elim e)
  | _ => rfl

theorem independent_fiber {a b : T} (h : a.independent) (k : b.independent) :
    (a.fiber b).independent := by
  simp [fiber,collect,someVal,top,ex,bounded,single,inc,independent,up,rename]
  exact ⟨independent_rename k _,independent_rename h _⟩

theorem interp_fiber (R : Behavior) {ρ : Model} {b : T} (a : T) {x : Val}
    (h : b.interp R ρ = one x) (v : Val) :
    (fiber a b).interp R ρ v ↔ a.interp R ρ (.cons x v) := by
  have coll (p : T) : p.collect.interp R ρ v ↔ p.interp R (push (one v) ρ) v := by
    simp only [collect,someVal,interp_ex,interp_meet,interp_bounded,interp_top,interp_var,push,any]
    constructor
    · rintro ⟨_,⟨x,rfl,_⟩,s,e⟩
      exact (show v = x from e).symm ▸ s
    · exact fun k => ⟨one v,⟨v,rfl,trivial⟩,k,rfl⟩
  rw [fiber,coll,interp_inc,interp_up]
  change pair (b.up.interp R (push (one v) ρ)) (one v) ⊑ _ ↔ _
  rw [interp_up,h,pair_one,one_sub]

end T

namespace Program

theorem independent (p : Program) : p.compile.independent := by
  have tab {t : T} (h : t.independent) : (tabulate t).independent := by
    simp [tabulate,T.sigma,T.someVal,T.ex,T.bounded,T.single,T.inc,T.top,T.independent,
      T.up,T.rename,h]
  have lift {t : T} (h : t.independent) : t.up.independent := T.independent_rename h _
  have row {t : T} (h : t.independent) : (t.up.fiber x).independent :=
    T.independent_fiber (lift h) rfl
  induction p with
  | pair a b i j => exact tab (Bool.and_eq_true_iff.mpr ⟨row i,row j⟩)
  | thenDo a b i j => exact tab (T.independent_fiber (lift j) (row i))
  | ifNil a b i j =>
    have ai := row i
    have bj := row j
    rw [compile]
    apply tab
    simp only [choose,T.independent,ai,bj]
    rfl
  | fold a b i j =>
    have z := row (lift i)
    have s := T.independent_fiber (b := stepArgs) (lift (lift (lift j))) rfl
    have test : (T.inc x recursiveInput).independent := rfl
    let r := T.fiber (.var 1) (.prod x.first.second x.second)
    have rhs : (T.someVal r (b.compile.up.up.up.fiber stepArgs)).independent := by
      change ((T.bounded r).independent && (b.compile.up.up.up.fiber stepArgs).independent) = true
      exact Bool.and_eq_true_iff.mpr ⟨rfl,s⟩
    simp only [compile,T.mu,T.imp,T.inc,T.independent,Bool.and_true]
    unfold body
    apply tab
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨test,rhs⟩,
      Bool.and_eq_true_iff.mpr ⟨test,z⟩⟩
  | _ => rfl

theorem apply_in (R : Behavior) (p : Program) {ρ : Model} {t : T} {v : Val}
    (h : t.interp R ρ = one v) : (p.compile.fiber t).interp R ρ = one (p.run v) := by
  funext y
  apply propext
  rw [T.interp_fiber R _ h,T.independent_sound R ρ p.independent,total]
  rfl

end Program
end ProofSTT.Algebra

namespace ProofSTT.Algebra
open Ty

inductive Pattern where
  | var (index : Nat)
  | nil
  | atom (name : String)
  | pair (head tail : Pattern)
  | run (program : Program) (arg : Pattern)
  deriving Repr, DecidableEq

namespace Pattern

def type : Pattern → T
  | .var i => .var i
  | .nil => .nil
  | .atom a => .atom a
  | .pair a b => .prod a.type b.type
  | .run p a => p.compile.fiber a.type

def indices : Pattern → List Nat
  | .var i => [i]
  | .pair a b => a.indices ++ b.indices
  | .run _ a => a.indices
  | _ => []

def value (ν : Nat → Val) : Pattern → Val
  | .var i => ν i
  | .nil => .nil
  | .atom a => .atom a
  | .pair a b => .cons (a.value ν) (b.value ν)
  | .run p a => p.run (a.value ν)

theorem exact_type (R : Behavior) (ρ : Model) (ν : Nat → Val) (e : Pattern)
    (h : ∀ i ∈ e.indices, ρ i = one (ν i)) :
    e.type.interp R ρ = one (e.value ν) := by
  induction e with
  | var i => exact h i (.head _)
  | nil | atom => rfl
  | run p a i => exact p.apply_in R (i h)
  | pair a b i j =>
    change Algebra.pair (a.type.interp R ρ) (b.type.interp R ρ) = _
    rw [i (fun _ m => h _ (List.mem_append_left _ m)),
      j (fun _ m => h _ (List.mem_append_right _ m)),T.pair_one]
    rfl

theorem choose_inputs (ρ : Model) (is : List Nat)
    (h : ∀ i ∈ is, ∃ v, ρ i = one v) :
    ∃ ν : Nat → Val, ∀ i ∈ is, ρ i = one (ν i) := by
  let ν := fun i => if e : i ∈ is then Classical.choose (h i e) else Val.nil
  refine ⟨ν,fun i m => ?_⟩
  simp only [ν,dite_eq_left m]
  exact Classical.choose_spec (h i m)

/-- Reduce a single known head. A neutral term retains its graph lookup. -/
def head : Program → Pattern → Pattern
  | .input, x => x
  | .nil, _ => .nil
  | .atom a, _ => .atom a
  | .first, .pair a _ => a
  | .second, .pair _ b => b
  | .first, .nil | .first, .atom _ | .second, .nil | .second, .atom _ => .nil
  | .pair a b, x => .pair (.run a x) (.run b x)
  | .thenDo a b, x => .run b (.run a x)
  | .ifNil a _, .nil => .run a .nil
  | .ifNil _ b, .atom s => .run b (.atom s)
  | .ifNil _ b, .pair h t => .run b (.pair h t)
  | .fold z s, .pair (.pair a b) x =>
    .run s (.pair a (.pair b (.pair x (.run (.fold z s) (.pair b x)))))
  | .fold z _, .pair .nil x => .run z (.pair .nil x)
  | .fold z _, .pair (.atom a) x => .run z (.pair (.atom a) x)
  | .fold z _, .nil => .run z .nil
  | .fold z _, .atom a => .run z (.atom a)
  | p, x => .run p x

theorem head_value (ν : Nat → Val) (p : Program) (x : Pattern) :
    (head p x).value ν = p.run (x.value ν) := by
  cases p <;> cases x <;> try rfl
  all_goals first
    | (rw [head,value,value,Program.run,Program.recursor] <;> first | rfl | simp)
    | (rename_i a b; cases a <;> first | rfl |
        (simp only [head,value,Program.run]; rw [Program.recursor] <;> first | rfl | simp))

def pass : Pattern → Pattern
  | .pair a b => .pair a.pass b.pass
  | .run f x => head f x.pass
  | e => e

theorem pass_value (ν : Nat → Val) (e : Pattern) : e.pass.value ν = e.value ν := by
  induction e <;> simp [pass,value,head_value, *]

def reduce : Nat → Pattern → Pattern
  | 0, e => e
  | n+1, e => reduce n e.pass

theorem reduce_value (ν : Nat → Val) (e : Pattern) (n : Nat) :
    (e.reduce n).value ν = e.value ν := by
  induction n generalizing e <;> simp [reduce,pass_value, *]

theorem same (R : Behavior) (ρ : Model) {a b : Pattern} {n : Nat}
    (h : ∀ i ∈ a.indices ++ b.indices, ∃ v, ρ i = one v)
    (e : a.reduce n = b.reduce n) : a.type.interp R ρ = b.type.interp R ρ := by
  obtain ⟨ν,k⟩ := choose_inputs ρ _ h
  rw [a.exact_type R ρ ν (fun _ m => k _ (List.mem_append_left _ m)),
    b.exact_type R ρ ν (fun _ m => k _ (List.mem_append_right _ m))]
  rw [← reduce_value ν a n,← reduce_value ν b n,e]

end Pattern
end ProofSTT.Algebra
