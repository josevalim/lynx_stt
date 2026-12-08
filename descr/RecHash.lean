module

public import Erlang.program
public import RecTerm

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Hashes of BDD nodes stay bounded. Every BDD node the BDD operations build comes from `bdd_node_new/4`, which masks
its hash to 32 bits, and every other node they return is a node of their arguments. So when the BDD nodes of the
arguments, at any depth, have hashes in `(-N, N)` for some `N ≥ 2^32`, so do those of the results. The proofs go by
fixed-point induction on the translated functions, one unfolding at a time. -/

/-- Every BDD node inside a term, at any depth, has a hash in `(-N, N)`. -/
inductive HashD (N : Nat) : Term → Prop
  | integer (i : Int) : HashD N (.integer i)
  | float (f : FiniteFloat) : HashD N (.float f)
  | atom (s : String) : HashD N (.atom s)
  | reference (r : List Nat) : HashD N (.reference r)
  | function (e : Bool) (m n : String) (a : Nat) (caps : Array Term) : (∀ x ∈ caps.toList, HashD N x) →
      HashD N (.function e m n a caps)
  | pid (p : PID) : HashD N (.pid p)
  | tuple (l : List Term) : (∀ x ∈ l, HashD N x) →
      (∀ (h : Int) (a b c d : Term), l = [.integer h, a, b, c, d] → h.natAbs < N) → HashD N (.tuple ⟨l⟩)
  | map (es : List (Term × Term)) : (∀ e ∈ es, HashD N e.1) → (∀ e ∈ es, HashD N e.2) → HashD N (.map es)
  | nil : HashD N .nil
  | cons (a b : Term) : HashD N a → HashD N b → HashD N (.cons a b)
  | bitstring (bs : ByteArray) (lb : Fin 8) (v : Bitstring.Valid bs lb) : HashD N (.bitstring bs lb v)

theorem hashD_tuple {N : Nat} {l : List Term} :
    HashD N (.tuple ⟨l⟩) ↔ (∀ x ∈ l, HashD N x) ∧
      (∀ (h : Int) (a b c d : Term), l = [.integer h, a, b, c, d] → h.natAbs < N) := by
  constructor
  · intro h; cases h; exact ⟨by assumption, by assumption⟩
  · intro ⟨h₁, h₂⟩; exact .tuple l h₁ h₂

@[simp] theorem hashD_tuple5 {N : Nat} {h : Int} {a b c d : Term} :
    HashD N (.tuple #[.integer h, a, b, c, d]) ↔ h.natAbs < N ∧ HashD N a ∧ HashD N b ∧ HashD N c ∧ HashD N d := by
  rw [show (#[.integer h, a, b, c, d] : Array Term) = ⟨[.integer h, a, b, c, d]⟩ from rfl, hashD_tuple]
  constructor
  · rintro ⟨all, hh⟩
    exact ⟨hh h a b c d rfl, all _ (by simp), all _ (by simp), all _ (by simp), all _ (by simp)⟩
  · rintro ⟨hh, ha, hb, hc, hd⟩
    refine ⟨fun x mx => ?_, fun h' a' b' c' d' e => ?_⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at mx
      rcases mx with rfl | rfl | rfl | rfl | rfl
      · exact .integer _
      all_goals assumption
    · simp only [List.cons.injEq, Term.integer.injEq] at e
      obtain ⟨rfl, -⟩ := e; exact hh

@[simp] theorem hashD_atom {N : Nat} {s : String} : HashD N (.atom s) := .atom s
@[simp] theorem hashD_integer {N : Nat} {i : Int} : HashD N (.integer i) := .integer i
@[simp] theorem hashD_nil {N : Nat} : HashD N .nil := .nil

theorem hashD_tuple3 {N : Nat} {a b c : Term} :
    HashD N (.tuple #[a, b, c]) ↔ HashD N a ∧ HashD N b ∧ HashD N c := by
  rw [show (#[a, b, c] : Array Term) = ⟨[a, b, c]⟩ from rfl, hashD_tuple]
  constructor
  · rintro ⟨all, -⟩; exact ⟨all _ (by simp), all _ (by simp), all _ (by simp)⟩
  · rintro ⟨ha, hb, hc⟩
    refine ⟨fun x mx => ?_, fun h' a' b' c' d' e => by simp at e⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at mx
    rcases mx with rfl | rfl | rfl <;> assumption

theorem hashD_mem {N : Nat} {l : List Term} {x : Term} (h : HashD N (.tuple ⟨l⟩)) (m : x ∈ l) : HashD N x :=
  (hashD_tuple.mp h).1 x m

/-- Computations whose returns keep node hashes in `(-N, N)`. -/
@[irreducible] def RetD (N : Nat) (e : Except Exception Term) : Prop := ∀ v, e = .ok v → HashD N v

theorem retD_iff {N : Nat} {e : Except Exception Term} : RetD N e ↔ ∀ v, e = .ok v → HashD N v := by
  unfold RetD; rfl

theorem RetD.pure {N : Nat} {x : Term} (h : HashD N x) : RetD N (pure x) := by
  rw [retD_iff]; intro v e; cases e; exact h

theorem RetD.ok {N : Nat} {x : Term} (h : HashD N x) : RetD N (.ok x) := by
  rw [retD_iff]; intro v e; cases e; exact h

theorem RetD.error {N : Nat} {x : Exception} : RetD N (.error x) := by
  rw [retD_iff]; intro v e; cases e

theorem RetD.bind {N : Nat} {e : Except Exception Term} {f : Term → Except Exception Term} (he : RetD N e)
    (hf : ∀ x, HashD N x → RetD N (f x)) : RetD N (e >>= f) := by
  rw [retD_iff] at he ⊢
  intro v h
  cases e with
  | error x => cases h
  | ok x => exact retD_iff.mp (hf x (he x rfl)) v h

theorem RetD.guard {N : Nat} {c : Except Exception Term} {body next : Unit → Except Exception Term}
    (hb : RetD N (body ())) (hn : RetD N (next ())) : RetD N (Lynx.Except.guard c body next) := by
  rw [retD_iff] at hb hn ⊢
  intro v h
  rw [Lynx.Except.guard_eq] at h
  cases c with
  | error x =>
    cases x <;> simp only [Lynx.Except.tryWith] at h <;> first | exact hn v h | cases h
  | ok x =>
    simp only [Lynx.Except.tryWith] at h
    split at h
    · exact hb v h
    · exact hn v h

/-- Computations that only return atoms. -/
theorem RetD.atoms {N : Nat} {e : Except Exception Term} (h : ∀ v, e = .ok v → ∃ s, v = .atom s) : RetD N e := by
  rw [retD_iff]; intro v e'; obtain ⟨s, rfl⟩ := h v e'; exact .atom s

theorem node_new_hashD {N : Nat} (hN : 2 ^ 32 ≤ N) {lit c u d : Term} (hl : HashD N lit) (hc : HashD N c)
    (hu : HashD N u) (hd : HashD N d) : RetD N (Elixir.Module.Types.Descr.«bdd_node_new/4» lit c u d) := by
  rw [retD_iff]; intro t h
  obtain ⟨k, rfl, lo, hi⟩ := node_new_bounded h
  simp only [hashD_tuple5]
  exact ⟨by omega, hl, hc, hu, hd⟩

theorem RetD.lt {N : Nat} {a b : Term} : RetD N (Erlang.erlang.«</2» a b) :=
  RetD.ok (by split <;> exact .atom _)
theorem RetD.gt {N : Nat} {a b : Term} : RetD N (Erlang.erlang.«>/2» a b) :=
  RetD.ok (by split <;> exact .atom _)
theorem RetD.eqv {N : Nat} {a b : Term} : RetD N (Erlang.erlang.«==/2» a b) :=
  RetD.ok (by split <;> exact .atom _)
theorem RetD.exact {N : Nat} {a b : Term} : RetD N (Erlang.erlang.«=:=/2» a b) :=
  RetD.ok (by split <;> exact .atom _)

theorem RetD.andAlso {N : Nat} {l r : Except Exception Term} {bb : Bool} (hr : RetD N r) :
    RetD N (Lynx.Except.andAlso l r bb) := by
  rw [retD_iff] at hr ⊢
  intro v h
  cases l with
  | error x => cases h
  | ok x =>
    change (match x with
      | .atom "true" => r
      | .atom "false" => .ok (.atom "false")
      | other => .error _) = .ok v at h
    split at h
    · exact hr v h
    · cases h; exact .atom _
    · cases h

theorem RetD.orElse {N : Nat} {l r : Except Exception Term} {bb : Bool} (hr : RetD N r) :
    RetD N (Lynx.Except.orElse l r bb) := by
  rw [retD_iff] at hr ⊢
  intro v h
  cases l with
  | error x => cases h
  | ok x =>
    change (match x with
      | .atom "true" => Except.ok (Term.atom "true")
      | .atom "false" => r
      | other => Except.error _) = Except.ok v at h
    split at h
    · cases h; exact .atom _
    · exact hr v h
    · cases h

/-- Postconditions of a translated function of two arguments: node hashes of returns stay in `(-N, N)`. -/
def Post2 (N : Nat) (f : Term → Term → Except Exception Term) : Prop :=
  ∀ a b v, f a b = .ok v → HashD N a → HashD N b → HashD N v

theorem RetD.post2 {N : Nat} {f : Term → Term → Except Exception Term} (h : Post2 N f) {a b : Term}
    (ha : HashD N a) (hb : HashD N b) : RetD N (f a b) := retD_iff.mpr fun v e => h a b v e ha hb

def Post1 (N : Nat) (f : Term → Except Exception Term) : Prop :=
  ∀ a v, f a = .ok v → HashD N a → HashD N v

def Post3 (N : Nat) (f : Term → Term → Term → Except Exception Term) : Prop :=
  ∀ a b c v, f a b c = .ok v → HashD N a → HashD N b → HashD N c → HashD N v

def Post4 (N : Nat) (f : Term → Term → Term → Term → Except Exception Term) : Prop :=
  ∀ a b c d v, f a b c d = .ok v → HashD N a → HashD N b → HashD N c → HashD N d → HashD N v

theorem RetD.post1 {N : Nat} {f : Term → Except Exception Term} (h : Post1 N f) {a : Term}
    (ha : HashD N a) : RetD N (f a) := retD_iff.mpr fun v e => h a v e ha

theorem RetD.post3 {N : Nat} {f : Term → Term → Term → Except Exception Term} (h : Post3 N f) {a b c : Term}
    (ha : HashD N a) (hb : HashD N b) (hc : HashD N c) : RetD N (f a b c) :=
  retD_iff.mpr fun v e => h a b c v e ha hb hc

theorem RetD.post4 {N : Nat} {f : Term → Term → Term → Term → Except Exception Term} (h : Post4 N f)
    {a b c d : Term} (ha : HashD N a) (hb : HashD N b) (hc : HashD N c) (hd : HashD N d) : RetD N (f a b c d) :=
  retD_iff.mpr fun v e => h a b c d v e ha hb hc hd

/-- From a postcondition on returns, as fixed-point induction gives it. -/
theorem RetD.of2 {N : Nat} {f : Term → Term → Except Exception Term}
    (h : ∀ a b v, f a b = .ok v → HashD N a → HashD N b → HashD N v) {a b : Term} (ha : HashD N a)
    (hb : HashD N b) : RetD N (f a b) := retD_iff.mpr fun v e => h a b v e ha hb

/-- Pushes `RetD` through a translated body: binds, guards, matches, returns. -/
macro "retd" : tactic => `(tactic| repeat' (first
  | with_reducible exact RetD.error
  | with_reducible exact RetD.lt | with_reducible exact RetD.gt | with_reducible exact RetD.eqv
  | with_reducible exact RetD.exact
  | (with_reducible apply RetD.andAlso)
  | (with_reducible apply RetD.orElse)
  | with_reducible exact RetD.same_lit
  | (with_reducible apply RetD.guard)
  | (with_reducible apply RetD.bind)
  | (intro _ _)
  | (with_reducible apply RetD.ok)
  | (with_reducible apply RetD.pure)
  | assumption
  | (exact .atom _) | (exact .integer _) | (exact .nil)
  | (rw [hashD_tuple3]; refine ⟨?_, ?_, ?_⟩)
  | (rw [hashD_tuple5]; refine ⟨by omega, ?_, ?_, ?_, ?_⟩)
  | (with_reducible apply node_new_hashD (by assumption))
  | (with_reducible apply RetD.post2 (by assumption))
  | (with_reducible apply RetD.post1 (by assumption))
  | (with_reducible apply RetD.post3 (by assumption))
  | (with_reducible apply RetD.post4 (by assumption))
  | (with_reducible apply compare_hashD (by assumption))
  | (refine (?_ : HashD _ _); simp_all only [hashD_tuple, List.forall_mem_cons, List.forall_mem_nil, and_true]; done)
  | split))

theorem RetD.same_lit {N : Nat} {a b : Term} : RetD N (Elixir.Module.Types.Descr.«same_lit?/2» a b) := by
  unfold Elixir.Module.Types.Descr.«same_lit?/2»
  dsimp only
  retd

theorem compare_hashD {N : Nat} (hN : 2 ^ 32 ≤ N) {a b : Term} (ha : HashD N a) (hb : HashD N b) :
    RetD N (Elixir.Module.Types.Descr.«bdd_compare/2» a b) := by
  unfold Elixir.Module.Types.Descr.«bdd_compare/2»
  retd


/-- Fixed-point induction for `Post2` over a mutual block of four functions of two arguments. -/
macro "post2_block" N:term "," ind:term : tactic => `(tactic| (
  refine $ind (Post2 $N) (Post2 $N) (Post2 $N) (Post2 $N)
    (Lynx.Except.admissible_returns2 (fun a b v => HashD $N a → HashD $N b → HashD $N v))
    (Lynx.Except.admissible_returns2 (fun a b v => HashD $N a → HashD $N b → HashD $N v))
    (Lynx.Except.admissible_returns2 (fun a b v => HashD $N a → HashD $N b → HashD $N v))
    (Lynx.Except.admissible_returns2 (fun a b v => HashD $N a → HashD $N b → HashD $N v)) ?_ ?_ ?_ ?_
  all_goals
    intros
    intro a b v run ha hb
    refine retD_iff.mp ?_ v run
    clear run
    dsimp only
    retd))

set_option maxHeartbeats 4000000 in
theorem union_hashD {N : Nat} (hN : 2 ^ 32 ≤ N) :
    Post2 N Elixir.Module.Types.Descr.«bdd_union/2» ∧ Post2 N Elixir.Module.Types.Descr.«bdd_remove/2» ∧
      Post2 N Elixir.Module.Types.Descr.«bdd_remove_leaf/2» ∧ Post2 N Elixir.Module.Types.Descr.«bdd_remove_bdd/2» := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · post2_block N, Elixir.Module.Types.Descr.«bdd_union/2».fixpoint_induct
    all_goals first | (apply compare_hashD hN <;> assumption) | exact RetD.same_lit
  · post2_block N, Elixir.Module.Types.Descr.«bdd_remove/2».fixpoint_induct
    all_goals first | (apply compare_hashD hN <;> assumption) | exact RetD.same_lit
  · post2_block N, Elixir.Module.Types.Descr.«bdd_remove_leaf/2».fixpoint_induct
    all_goals first | (apply compare_hashD hN <;> assumption) | exact RetD.same_lit
  · post2_block N, Elixir.Module.Types.Descr.«bdd_remove_bdd/2».fixpoint_induct
    all_goals first | (apply compare_hashD hN <;> assumption) | exact RetD.same_lit

/-- Steps of fixed-point induction for `PostK`: the body keeps node hashes, given the recursive calls do. -/
macro "post_step" : tactic => `(tactic| (
  intros
  first
    | intro a b c d v run ha hb hc hd
    | intro a b c v run ha hb hc
    | intro a b v run ha hb
    | intro a v run ha
  refine retD_iff.mp ?_ _ run
  clear run
  dsimp only
  retd))

set_option maxHeartbeats 4000000 in
theorem inter_hashD {N : Nat} (hN : 2 ^ 32 ≤ N) :
    Post2 N Elixir.Module.Types.Descr.«bdd_intersection/2» ∧ Post4 N Elixir.Module.Types.Descr.«bdd_intersection_eq/4» := by
  have hu := (union_hashD hN).1
  have adm2 := Lynx.Except.admissible_returns2 (fun a b v => HashD N a → HashD N b → HashD N v)
  have adm4 := Lynx.Except.admissible_returns4
    (fun a b c d v => HashD N a → HashD N b → HashD N c → HashD N d → HashD N v)
  refine ⟨?_, ?_⟩
  · refine Elixir.Module.Types.Descr.«bdd_intersection/2».fixpoint_induct (Post2 N) (Post4 N) adm2 adm4 ?_ ?_
    all_goals post_step
    all_goals first | (apply compare_hashD hN <;> assumption) | exact RetD.same_lit
  · refine Elixir.Module.Types.Descr.«bdd_intersection_eq/4».fixpoint_induct (Post2 N) (Post4 N) adm2 adm4 ?_ ?_
    all_goals post_step
    all_goals first | (apply compare_hashD hN <;> assumption) | exact RetD.same_lit

theorem neg_hashD {N : Nat} (hN : 2 ^ 32 ≤ N) : Post1 N Elixir.Module.Types.Descr.«bdd_negation/1» := by
  have hi := (inter_hashD hN).1
  have hu := (union_hashD hN).1
  suffices all : ∀ n a, sizeOf a ≤ n → HashD N a → RetD N (Elixir.Module.Types.Descr.«bdd_negation/1» a) from
    fun a v run ha => retD_iff.mp (all _ a (Nat.le_refl _) ha) v run
  intro n
  induction n with
  | zero => intro a h; exact absurd h (by cases a <;> simp)
  | succ n ih =>
    intro a le ha
    rw [Elixir.Module.Types.Descr.«bdd_negation/1».eq_def]
    split
    · exact RetD.pure (.atom _)
    · exact RetD.pure (.atom _)
    · exact node_new_hashD hN ha (.atom _) (.atom _) (.atom _)
    · rename_i h lit c u d
      have ch : sizeOf c < sizeOf (Term.tuple ⟨[h, lit, c, u, d]⟩) ∧ sizeOf u < sizeOf (Term.tuple ⟨[h, lit, c, u, d]⟩) ∧
          sizeOf d < sizeOf (Term.tuple ⟨[h, lit, c, u, d]⟩) := sizeOf_children h lit c u d
      have mem := (hashD_tuple.mp ha).1
      have hl := mem lit (by simp)
      have hc := mem c (by simp)
      have hu' := mem u (by simp)
      have hd := mem d (by simp)
      have rc := ih c (by omega) hc
      have rd := ih d (by omega) hd
      have ru := ih u (by omega) hu'
      retd
    · exact RetD.error

theorem neg_union_hashD {N : Nat} (hN : 2 ^ 32 ≤ N) : Post2 N Elixir.Module.Types.Descr.«bdd_negation_union/2» := by
  have hi := (inter_hashD hN).1
  have hn := neg_hashD hN
  intro a b v run ha hb
  refine retD_iff.mp ?_ v run
  unfold Elixir.Module.Types.Descr.«bdd_negation_union/2»
  retd

set_option maxHeartbeats 4000000 in
theorem diff_hashD {N : Nat} (hN : 2 ^ 32 ≤ N) :
    Post2 N Elixir.Module.Types.Descr.«bdd_difference/2» ∧ Post3 N Elixir.Module.Types.Descr.«bdd_difference_union/3» := by
  have hu := (union_hashD hN).1
  have hi := (inter_hashD hN).1
  have adm2 := Lynx.Except.admissible_returns2 (fun a b v => HashD N a → HashD N b → HashD N v)
  have adm3 := Lynx.Except.admissible_returns3 (fun a b c v => HashD N a → HashD N b → HashD N c → HashD N v)
  have hn := neg_hashD hN
  have hnu := neg_union_hashD hN
  refine ⟨?_, ?_⟩
  · refine Elixir.Module.Types.Descr.«bdd_difference/2».fixpoint_induct (Post2 N) (Post3 N) adm2 adm3 ?_ ?_
    all_goals post_step
    all_goals first | (apply compare_hashD hN <;> assumption) | exact RetD.same_lit
  · refine Elixir.Module.Types.Descr.«bdd_difference_union/3».fixpoint_induct (Post2 N) (Post3 N) adm2 adm3 ?_ ?_
    all_goals post_step
    all_goals first | (apply compare_hashD hN <;> assumption) | exact RetD.same_lit

end Elixir.STTDescrProofsTest.Nest
