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
inductive HashD (N : Nat) (Lf : Term → Prop) : Term → Prop
  | integer (i : Int) : HashD N Lf (.integer i)
  | float (f : FiniteFloat) : HashD N Lf (.float f)
  | atom (s : String) : HashD N Lf (.atom s)
  | reference (r : List Nat) : HashD N Lf (.reference r)
  | function (e : Bool) (m n : String) (a : Nat) (caps : Array Term) : (∀ x ∈ caps.toList, HashD N Lf x) →
      HashD N Lf (.function e m n a caps)
  | pid (p : PID) : HashD N Lf (.pid p)
  | tuple (l : List Term) : (∀ x ∈ l, HashD N Lf x) →
      (∀ (h : Int) (a b c d : Term), l = [.integer h, a, b, c, d] → h.natAbs < N) →
      (∀ (k : Int) (x y : Term), l = [.integer k, x, y] → Lf (.tuple ⟨l⟩)) → HashD N Lf (.tuple ⟨l⟩)
  | map (es : List (Term × Term)) : (∀ e ∈ es, HashD N Lf e.1) → (∀ e ∈ es, HashD N Lf e.2) →
      (∀ e ∈ es, ∀ i : Int, e.1 = .integer i → i.natAbs < N) → HashD N Lf (.map es)
  | nil : HashD N Lf .nil
  | cons (a b : Term) : HashD N Lf a → HashD N Lf b → HashD N Lf (.cons a b)
  | bitstring (bs : ByteArray) (lb : Fin 8) (v : Bitstring.Valid bs lb) : HashD N Lf (.bitstring bs lb v)

theorem hashD_tuple {N : Nat} {Lf : Term → Prop} {l : List Term} :
    HashD N Lf (.tuple ⟨l⟩) ↔ (∀ x ∈ l, HashD N Lf x) ∧
      (∀ (h : Int) (a b c d : Term), l = [.integer h, a, b, c, d] → h.natAbs < N) ∧
      (∀ (k : Int) (x y : Term), l = [.integer k, x, y] → Lf (.tuple ⟨l⟩)) := by
  constructor
  · intro h; cases h; exact ⟨by assumption, by assumption, by assumption⟩
  · intro ⟨h₁, h₂, h₃⟩; exact .tuple l h₁ h₂ h₃

@[simp] theorem hashD_tuple5 {N : Nat} {Lf : Term → Prop} {h : Int} {a b c d : Term} :
    HashD N Lf (.tuple #[.integer h, a, b, c, d]) ↔ h.natAbs < N ∧ HashD N Lf a ∧ HashD N Lf b ∧ HashD N Lf c ∧ HashD N Lf d := by
  rw [show (#[.integer h, a, b, c, d] : Array Term) = ⟨[.integer h, a, b, c, d]⟩ from rfl, hashD_tuple]
  constructor
  · rintro ⟨all, hh, -⟩
    exact ⟨hh h a b c d rfl, all _ (by simp), all _ (by simp), all _ (by simp), all _ (by simp)⟩
  · rintro ⟨hh, ha, hb, hc, hd⟩
    refine ⟨fun x mx => ?_, fun h' a' b' c' d' e => ?_, fun k x y e => by simp at e⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at mx
      rcases mx with rfl | rfl | rfl | rfl | rfl
      · exact .integer _
      all_goals assumption
    · simp only [List.cons.injEq, Term.integer.injEq] at e
      obtain ⟨rfl, -⟩ := e; exact hh

@[simp] theorem hashD_atom {N : Nat} {Lf : Term → Prop} {s : String} : HashD N Lf (.atom s) := .atom s
@[simp] theorem hashD_integer {N : Nat} {Lf : Term → Prop} {i : Int} : HashD N Lf (.integer i) := .integer i
@[simp] theorem hashD_nil {N : Nat} {Lf : Term → Prop} : HashD N Lf .nil := .nil

theorem hashD_tuple3 {N : Nat} {Lf : Term → Prop} {a b c : Term} :
    HashD N Lf (.tuple #[a, b, c]) ↔ HashD N Lf a ∧ HashD N Lf b ∧ HashD N Lf c ∧
      (∀ k : Int, a = .integer k → Lf (.tuple #[a, b, c])) := by
  rw [show (#[a, b, c] : Array Term) = ⟨[a, b, c]⟩ from rfl, hashD_tuple]
  constructor
  · rintro ⟨all, -, lf⟩
    exact ⟨all _ (by simp), all _ (by simp), all _ (by simp), fun k e => lf k b c (by rw [e])⟩
  · rintro ⟨ha, hb, hc, lf⟩
    refine ⟨fun x mx => ?_, fun h' a' b' c' d' e => by simp at e, fun k x y e => ?_⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at mx
      rcases mx with rfl | rfl | rfl <;> assumption
    · simp only [List.cons.injEq] at e
      exact lf k e.1

theorem hashD_mem {N : Nat} {Lf : Term → Prop} {l : List Term} {x : Term} (h : HashD N Lf (.tuple ⟨l⟩)) (m : x ∈ l) : HashD N Lf x :=
  (hashD_tuple.mp h).1 x m

/-- Computations whose returns keep node hashes in `(-N, N)`. -/
@[irreducible] def RetD (N : Nat) (Lf : Term → Prop) (e : Except Exception Term) : Prop := ∀ v, e = .ok v → HashD N Lf v

theorem retD_iff {N : Nat} {Lf : Term → Prop} {e : Except Exception Term} : RetD N Lf e ↔ ∀ v, e = .ok v → HashD N Lf v := by
  unfold RetD; rfl

theorem RetD.pure {N : Nat} {Lf : Term → Prop} {x : Term} (h : HashD N Lf x) : RetD N Lf (pure x) := by
  rw [retD_iff]; intro v e; cases e; exact h

theorem RetD.ok {N : Nat} {Lf : Term → Prop} {x : Term} (h : HashD N Lf x) : RetD N Lf (.ok x) := by
  rw [retD_iff]; intro v e; cases e; exact h

theorem RetD.error {N : Nat} {Lf : Term → Prop} {x : Exception} : RetD N Lf (.error x) := by
  rw [retD_iff]; intro v e; cases e

theorem RetD.bind {N : Nat} {Lf : Term → Prop} {e : Except Exception Term} {f : Term → Except Exception Term} (he : RetD N Lf e)
    (hf : ∀ x, HashD N Lf x → RetD N Lf (f x)) : RetD N Lf (e >>= f) := by
  rw [retD_iff] at he ⊢
  intro v h
  cases e with
  | error x => cases h
  | ok x => exact retD_iff.mp (hf x (he x rfl)) v h

theorem RetD.guard {N : Nat} {Lf : Term → Prop} {c : Except Exception Term} {body next : Unit → Except Exception Term}
    (hb : RetD N Lf (body ())) (hn : RetD N Lf (next ())) : RetD N Lf (Lynx.Except.guard c body next) := by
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
theorem RetD.atoms {N : Nat} {Lf : Term → Prop} {e : Except Exception Term} (h : ∀ v, e = .ok v → ∃ s, v = .atom s) : RetD N Lf e := by
  rw [retD_iff]; intro v e'; obtain ⟨s, rfl⟩ := h v e'; exact .atom s

theorem node_new_hashD {N : Nat} {Lf : Term → Prop} (hN : 2 ^ 32 ≤ N) {lit c u d : Term} (hl : HashD N Lf lit) (hc : HashD N Lf c)
    (hu : HashD N Lf u) (hd : HashD N Lf d) : RetD N Lf (Elixir.Module.Types.Descr.«bdd_node_new/4» lit c u d) := by
  rw [retD_iff]; intro t h
  obtain ⟨k, rfl, lo, hi⟩ := node_new_bounded h
  simp only [hashD_tuple5]
  exact ⟨by omega, hl, hc, hu, hd⟩

theorem RetD.lt {N : Nat} {Lf : Term → Prop} {a b : Term} : RetD N Lf (Erlang.erlang.«</2» a b) :=
  RetD.ok (by split <;> exact .atom _)
theorem RetD.gt {N : Nat} {Lf : Term → Prop} {a b : Term} : RetD N Lf (Erlang.erlang.«>/2» a b) :=
  RetD.ok (by split <;> exact .atom _)
theorem RetD.eqv {N : Nat} {Lf : Term → Prop} {a b : Term} : RetD N Lf (Erlang.erlang.«==/2» a b) :=
  RetD.ok (by split <;> exact .atom _)
theorem RetD.exact {N : Nat} {Lf : Term → Prop} {a b : Term} : RetD N Lf (Erlang.erlang.«=:=/2» a b) :=
  RetD.ok (by split <;> exact .atom _)

theorem RetD.andAlso {N : Nat} {Lf : Term → Prop} {l r : Except Exception Term} {bb : Bool} (hr : RetD N Lf r) :
    RetD N Lf (Lynx.Except.andAlso l r bb) := by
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

theorem RetD.orElse {N : Nat} {Lf : Term → Prop} {l r : Except Exception Term} {bb : Bool} (hr : RetD N Lf r) :
    RetD N Lf (Lynx.Except.orElse l r bb) := by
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
def Post2 (N : Nat) (Lf : Term → Prop) (f : Term → Term → Except Exception Term) : Prop :=
  ∀ a b v, f a b = .ok v → HashD N Lf a → HashD N Lf b → HashD N Lf v

theorem RetD.post2 {N : Nat} {Lf : Term → Prop} {f : Term → Term → Except Exception Term} (h : Post2 N Lf f) {a b : Term}
    (ha : HashD N Lf a) (hb : HashD N Lf b) : RetD N Lf (f a b) := retD_iff.mpr fun v e => h a b v e ha hb

def Post1 (N : Nat) (Lf : Term → Prop) (f : Term → Except Exception Term) : Prop :=
  ∀ a v, f a = .ok v → HashD N Lf a → HashD N Lf v

def Post3 (N : Nat) (Lf : Term → Prop) (f : Term → Term → Term → Except Exception Term) : Prop :=
  ∀ a b c v, f a b c = .ok v → HashD N Lf a → HashD N Lf b → HashD N Lf c → HashD N Lf v

def Post4 (N : Nat) (Lf : Term → Prop) (f : Term → Term → Term → Term → Except Exception Term) : Prop :=
  ∀ a b c d v, f a b c d = .ok v → HashD N Lf a → HashD N Lf b → HashD N Lf c → HashD N Lf d → HashD N Lf v

theorem RetD.post1 {N : Nat} {Lf : Term → Prop} {f : Term → Except Exception Term} (h : Post1 N Lf f) {a : Term}
    (ha : HashD N Lf a) : RetD N Lf (f a) := retD_iff.mpr fun v e => h a v e ha

theorem RetD.post3 {N : Nat} {Lf : Term → Prop} {f : Term → Term → Term → Except Exception Term} (h : Post3 N Lf f) {a b c : Term}
    (ha : HashD N Lf a) (hb : HashD N Lf b) (hc : HashD N Lf c) : RetD N Lf (f a b c) :=
  retD_iff.mpr fun v e => h a b c v e ha hb hc

theorem RetD.post4 {N : Nat} {Lf : Term → Prop} {f : Term → Term → Term → Term → Except Exception Term} (h : Post4 N Lf f)
    {a b c d : Term} (ha : HashD N Lf a) (hb : HashD N Lf b) (hc : HashD N Lf c) (hd : HashD N Lf d) : RetD N Lf (f a b c d) :=
  retD_iff.mpr fun v e => h a b c d v e ha hb hc hd

/-- From a postcondition on returns, as fixed-point induction gives it. -/
theorem RetD.of2 {N : Nat} {Lf : Term → Prop} {f : Term → Term → Except Exception Term}
    (h : ∀ a b v, f a b = .ok v → HashD N Lf a → HashD N Lf b → HashD N Lf v) {a b : Term} (ha : HashD N Lf a)
    (hb : HashD N Lf b) : RetD N Lf (f a b) := retD_iff.mpr fun v e => h a b v e ha hb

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
  | (rw [hashD_tuple3]; refine ⟨?_, ?_, ?_, fun _ h => by cases h⟩)
  | (rw [hashD_tuple5]; refine ⟨by omega, ?_, ?_, ?_, ?_⟩)
  | (with_reducible apply node_new_hashD (by assumption))
  | (with_reducible apply RetD.post2 (by assumption))
  | (with_reducible apply RetD.post1 (by assumption))
  | (with_reducible apply RetD.post3 (by assumption))
  | (with_reducible apply RetD.post4 (by assumption))
  | (with_reducible apply compare_hashD (by assumption))
  | (refine (?_ : HashD _ _ _); simp_all only [hashD_tuple, List.forall_mem_cons, List.forall_mem_nil, and_true]; done)
  | split))

theorem RetD.same_lit {N : Nat} {Lf : Term → Prop} {a b : Term} : RetD N Lf (Elixir.Module.Types.Descr.«same_lit?/2» a b) := by
  unfold Elixir.Module.Types.Descr.«same_lit?/2»
  dsimp only
  retd

theorem compare_hashD {N : Nat} {Lf : Term → Prop} (hN : 2 ^ 32 ≤ N) {a b : Term} (ha : HashD N Lf a) (hb : HashD N Lf b) :
    RetD N Lf (Elixir.Module.Types.Descr.«bdd_compare/2» a b) := by
  unfold Elixir.Module.Types.Descr.«bdd_compare/2»
  retd


/-- Fixed-point induction for `Post2` over a mutual block of four functions of two arguments. -/
macro "post2_block" N:term "," Lf:term "," ind:term : tactic => `(tactic| (
  refine $ind (Post2 $N $Lf) (Post2 $N $Lf) (Post2 $N $Lf) (Post2 $N $Lf)
    (Lynx.Except.admissible_returns2 (fun a b v => HashD $N $Lf a → HashD $N $Lf b → HashD $N $Lf v))
    (Lynx.Except.admissible_returns2 (fun a b v => HashD $N $Lf a → HashD $N $Lf b → HashD $N $Lf v))
    (Lynx.Except.admissible_returns2 (fun a b v => HashD $N $Lf a → HashD $N $Lf b → HashD $N $Lf v))
    (Lynx.Except.admissible_returns2 (fun a b v => HashD $N $Lf a → HashD $N $Lf b → HashD $N $Lf v)) ?_ ?_ ?_ ?_
  all_goals
    intros
    intro a b v run ha hb
    refine retD_iff.mp ?_ v run
    clear run
    dsimp only
    retd))

set_option maxHeartbeats 4000000 in
theorem union_hashD {N : Nat} {Lf : Term → Prop} (hN : 2 ^ 32 ≤ N) :
    Post2 N Lf Elixir.Module.Types.Descr.«bdd_union/2» ∧ Post2 N Lf Elixir.Module.Types.Descr.«bdd_remove/2» ∧
      Post2 N Lf Elixir.Module.Types.Descr.«bdd_remove_leaf/2» ∧ Post2 N Lf Elixir.Module.Types.Descr.«bdd_remove_bdd/2» := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · post2_block N, Lf, Elixir.Module.Types.Descr.«bdd_union/2».fixpoint_induct
    all_goals first | (apply compare_hashD (Lf := Lf) hN <;> assumption) | exact RetD.same_lit
  · post2_block N, Lf, Elixir.Module.Types.Descr.«bdd_remove/2».fixpoint_induct
    all_goals first | (apply compare_hashD (Lf := Lf) hN <;> assumption) | exact RetD.same_lit
  · post2_block N, Lf, Elixir.Module.Types.Descr.«bdd_remove_leaf/2».fixpoint_induct
    all_goals first | (apply compare_hashD (Lf := Lf) hN <;> assumption) | exact RetD.same_lit
  · post2_block N, Lf, Elixir.Module.Types.Descr.«bdd_remove_bdd/2».fixpoint_induct
    all_goals first | (apply compare_hashD (Lf := Lf) hN <;> assumption) | exact RetD.same_lit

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
theorem inter_hashD {N : Nat} {Lf : Term → Prop} (hN : 2 ^ 32 ≤ N) :
    Post2 N Lf Elixir.Module.Types.Descr.«bdd_intersection/2» ∧ Post4 N Lf Elixir.Module.Types.Descr.«bdd_intersection_eq/4» := by
  have hu := (union_hashD (Lf := Lf) hN).1
  have adm2 := Lynx.Except.admissible_returns2 (fun a b v => HashD N Lf a → HashD N Lf b → HashD N Lf v)
  have adm4 := Lynx.Except.admissible_returns4
    (fun a b c d v => HashD N Lf a → HashD N Lf b → HashD N Lf c → HashD N Lf d → HashD N Lf v)
  refine ⟨?_, ?_⟩
  · refine Elixir.Module.Types.Descr.«bdd_intersection/2».fixpoint_induct (Post2 N Lf) (Post4 N Lf) adm2 adm4 ?_ ?_
    all_goals post_step
    all_goals first | (apply compare_hashD (Lf := Lf) hN <;> assumption) | exact RetD.same_lit
  · refine Elixir.Module.Types.Descr.«bdd_intersection_eq/4».fixpoint_induct (Post2 N Lf) (Post4 N Lf) adm2 adm4 ?_ ?_
    all_goals post_step
    all_goals first | (apply compare_hashD (Lf := Lf) hN <;> assumption) | exact RetD.same_lit

theorem neg_hashD {N : Nat} {Lf : Term → Prop} (hN : 2 ^ 32 ≤ N) : Post1 N Lf Elixir.Module.Types.Descr.«bdd_negation/1» := by
  have hi := (inter_hashD (Lf := Lf) hN).1
  have hu := (union_hashD (Lf := Lf) hN).1
  suffices all : ∀ n a, sizeOf a ≤ n → HashD N Lf a → RetD N Lf (Elixir.Module.Types.Descr.«bdd_negation/1» a) from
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
    · exact node_new_hashD (Lf := Lf) hN ha (.atom _) (.atom _) (.atom _)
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

theorem neg_union_hashD {N : Nat} {Lf : Term → Prop} (hN : 2 ^ 32 ≤ N) : Post2 N Lf Elixir.Module.Types.Descr.«bdd_negation_union/2» := by
  have hi := (inter_hashD (Lf := Lf) hN).1
  have hn := neg_hashD (Lf := Lf) hN
  intro a b v run ha hb
  refine retD_iff.mp ?_ v run
  unfold Elixir.Module.Types.Descr.«bdd_negation_union/2»
  retd

set_option maxHeartbeats 4000000 in
theorem diff_hashD {N : Nat} {Lf : Term → Prop} (hN : 2 ^ 32 ≤ N) :
    Post2 N Lf Elixir.Module.Types.Descr.«bdd_difference/2» ∧ Post3 N Lf Elixir.Module.Types.Descr.«bdd_difference_union/3» := by
  have hu := (union_hashD (Lf := Lf) hN).1
  have hi := (inter_hashD (Lf := Lf) hN).1
  have adm2 := Lynx.Except.admissible_returns2 (fun a b v => HashD N Lf a → HashD N Lf b → HashD N Lf v)
  have adm3 := Lynx.Except.admissible_returns3 (fun a b c v => HashD N Lf a → HashD N Lf b → HashD N Lf c → HashD N Lf v)
  have hn := neg_hashD (Lf := Lf) hN
  have hnu := neg_union_hashD (Lf := Lf) hN
  refine ⟨?_, ?_⟩
  · refine Elixir.Module.Types.Descr.«bdd_difference/2».fixpoint_induct (Post2 N Lf) (Post3 N Lf) adm2 adm3 ?_ ?_
    all_goals post_step
    all_goals first | (apply compare_hashD (Lf := Lf) hN <;> assumption) | exact RetD.same_lit
  · refine Elixir.Module.Types.Descr.«bdd_difference_union/3».fixpoint_induct (Post2 N Lf) (Post3 N Lf) adm2 adm3 ?_ ?_
    all_goals post_step
    all_goals first | (apply compare_hashD (Lf := Lf) hN <;> assumption) | exact RetD.same_lit

/-! Library functions keep node hashes: their results are built from the entries of their arguments and from what
their callbacks return. -/

/-- Map keys that are integers lie in `(-N, N)`. -/
def KeyB (N : Nat) (k : Term) : Prop := ∀ i : Int, k = .integer i → i.natAbs < N

@[simp] theorem keyB_atom {N : Nat} {s : String} : KeyB N (.atom s) := fun _ h => by cases h

/-- Entries whose keys and values keep node hashes. -/
def HashDE (N : Nat) (Lf : Term → Prop) (es : List (Term × Term)) : Prop :=
  ∀ e ∈ es, HashD N Lf e.1 ∧ HashD N Lf e.2 ∧ KeyB N e.1

theorem hashD_map {N : Nat} {Lf : Term → Prop} {es : List (Term × Term)} : HashD N Lf (.map es) ↔ HashDE N Lf es := by
  constructor
  · intro h; cases h; rename_i h₁ h₂ h₃; exact fun e me => ⟨h₁ e me, h₂ e me, h₃ e me⟩
  · intro h; exact .map es (fun e me => (h e me).1) (fun e me => (h e me).2.1) (fun e me => (h e me).2.2)

theorem HashDE.cons {N : Nat} {Lf : Term → Prop} {e : Term × Term} {es : List (Term × Term)} (he : HashD N Lf e.1 ∧ HashD N Lf e.2 ∧ KeyB N e.1)
    (hs : HashDE N Lf es) : HashDE N Lf (e :: es) := by
  intro x mx
  rcases List.mem_cons.mp mx with rfl | mx
  · exact he
  · exact hs x mx

theorem HashDE.tail {N : Nat} {Lf : Term → Prop} {e : Term × Term} {es : List (Term × Term)} (h : HashDE N Lf (e :: es)) :
    HashDE N Lf es := fun x mx => h x (List.mem_cons_of_mem _ mx)

theorem HashDE.sub {N : Nat} {Lf : Term → Prop} {es es' : List (Term × Term)} (h : HashDE N Lf es) (sub : ∀ e ∈ es', e ∈ es) :
    HashDE N Lf es' := fun e me => h e (sub e me)

theorem hashDE_mapPut {N : Nat} {Lf : Term → Prop} {k v : Term} (hk : HashD N Lf k) (hv : HashD N Lf v) (kb : KeyB N k) :
    ∀ es : List (Term × Term), HashDE N Lf es → HashDE N Lf (Term.mapPut k v es)
  | [], _ => by
    intro x mx
    simp only [Term.mapPut, List.mem_cons, List.mem_nil_iff, or_false] at mx
    subst mx; exact ⟨hk, hv, kb⟩
  | e :: rest, h => by
    unfold Term.mapPut
    split
    · exact HashDE.cons ⟨(h e List.mem_cons_self).1, hv, (h e List.mem_cons_self).2.2⟩ h.tail
    · exact HashDE.cons (h e List.mem_cons_self) (hashDE_mapPut hk hv kb rest h.tail)

/-- Putting a key a map holds keeps its key. -/
theorem hashDE_mapPut_present {N : Nat} {Lf : Term → Prop} {k v : Term} (hv : HashD N Lf v) :
    ∀ es : List (Term × Term), (es.find? fun e => Term.equalExact (Term.fuel k e.1) k e.1).isSome →
      HashDE N Lf es → HashDE N Lf (Term.mapPut k v es)
  | [], hf, _ => by simp at hf
  | e :: rest, hf, h => by
    unfold Term.mapPut
    split
    · exact HashDE.cons ⟨(h e List.mem_cons_self).1, hv, (h e List.mem_cons_self).2.2⟩ h.tail
    · rename_i ne
      simp only [List.find?_cons] at hf
      have ne' : Term.equalExact (Term.fuel k e.1) k e.1 = Bool.false := by simpa using ne
      rw [ne'] at hf
      exact HashDE.cons (h e List.mem_cons_self) (hashDE_mapPut_present hv rest hf h.tail)

theorem hashDE_mapPutAll {N : Nat} {Lf : Term → Prop} : ∀ (ps es : List (Term × Term)), HashDE N Lf es → HashDE N Lf ps →
    HashDE N Lf (Term.mapPutAll es ps)
  | [], es, he, _ => by simpa [Term.mapPutAll] using he
  | p :: ps, es, he, hp => by
    have := hashDE_mapPutAll ps (Term.mapPut p.1 p.2 es)
      (hashDE_mapPut (hp p List.mem_cons_self).1 (hp p List.mem_cons_self).2.1 (hp p List.mem_cons_self).2.2 es he) hp.tail
    simpa [Term.mapPutAll] using this

theorem hashDE_mapEntries {N : Nat} {Lf : Term → Prop} {es : List (Term × Term)} (h : HashDE N Lf es) : HashDE N Lf (Term.mapEntries es) :=
  h.sub fun _ me => Term.mem_of_mem_mapEntries me

theorem hashDE_reverse {N : Nat} {Lf : Term → Prop} {es : List (Term × Term)} (h : HashDE N Lf es) : HashDE N Lf es.reverse :=
  h.sub fun _ me => List.mem_reverse.mp me

theorem hashD_lookup {N : Nat} {Lf : Term → Prop} {es : List (Term × Term)} {k v : Term} (h : HashDE N Lf es)
    (hl : (es.find? fun e => Term.equalExact (Term.fuel k e.1) k e.1).map Prod.snd = some v) : HashD N Lf v := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact (h e (List.mem_of_find?_eq_some he)).2.1

theorem hashD_mapLookup {N : Nat} {Lf : Term → Prop} {es : List (Term × Term)} {k v : Term} (h : HashDE N Lf es)
    (hl : Term.mapLookup es k = some v) : HashD N Lf v := hashD_lookup h hl

/-- Lists all of whose elements keep node hashes. -/
theorem mapM_all {α β : Type} {ε : Type} {f : α → Except ε β} (P : α → Prop) (Q : β → Prop)
    (hf : ∀ x, P x → ∀ y, f x = .ok y → Q y) :
    ∀ (xs : List α) (ys : List β), (∀ x ∈ xs, P x) → xs.mapM f = .ok ys → ∀ y ∈ ys, Q y
  | [], ys, _, h => by simp [List.mapM_nil, pure, Except.pure] at h; subst h; simp
  | x :: xs, ys, hx, h => by
    rw [List.mapM_cons] at h
    cases fx : f x with
    | error e => rw [fx] at h; cases h
    | ok y =>
      rw [fx] at h
      simp only [bind, Except.bind] at h
      cases fxs : xs.mapM f with
      | error e => rw [fxs] at h; cases h
      | ok ys' =>
        rw [fxs] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        intro z mz
        rcases List.mem_cons.mp mz with rfl | mz
        · exact hf x (hx x List.mem_cons_self) _ fx
        · exact mapM_all P Q hf xs ys' (fun x' m => hx x' (List.mem_cons_of_mem _ m)) fxs z mz

theorem RetD.mput {N : Nat} {Lf : Term → Prop} {k v m : Term} (hk : HashD N Lf k) (hv : HashD N Lf v) (kb : KeyB N k)
    (hm : HashD N Lf m) :
    RetD N Lf (Erlang.maps.«put/3» k v m) := by
  rw [retD_iff]; intro r e
  unfold Erlang.maps.«put/3» at e
  split at e
  · cases e; exact hashD_map.mpr (hashDE_mapPut hk hv kb _ (hashD_map.mp hm))
  · cases e

theorem RetD.mremove {N : Nat} {Lf : Term → Prop} {k m : Term} (hm : HashD N Lf m) : RetD N Lf (Erlang.maps.«remove/2» k m) := by
  rw [retD_iff]; intro r e
  unfold Erlang.maps.«remove/2» at e
  split at e
  · cases e; exact hashD_map.mpr ((hashD_map.mp hm).sub fun _ me => (List.mem_filter.mp me).1)
  · cases e

theorem RetD.mget {N : Nat} {Lf : Term → Prop} {k m : Term} (hm : HashD N Lf m) : RetD N Lf (Erlang.maps.«get/2» k m) := by
  rw [retD_iff]; intro r e
  unfold Erlang.maps.«get/2» at e
  split at e
  · split at e
    · cases e; exact hashD_lookup (hashD_map.mp hm) ‹_›
    · cases e
  · cases e

theorem RetD.mergeWith {N : Nat} {Lf : Term → Prop} {d : Dispatcher} {f l r : Term}
    (hc : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf (d.pure f #[a, b, c])) (hl : HashD N Lf l)
    (hr : HashD N Lf r) : RetD N Lf (Erlang.maps.«merge_with/3» d f l r : Except Exception Term) := by
  rw [retD_iff]; intro res e
  unfold Erlang.maps.«merge_with/3» at e
  split at e
  · rename_i l' r'
    have hl' := hashD_map.mp hl
    have hr' := hashD_map.mp hr
    obtain ⟨ys, mm, e⟩ := bind_ok_inv e
    cases e
    have all := mapM_all (fun (p : Term × Term) => HashD N Lf p.1 ∧ HashD N Lf p.2 ∧ KeyB N p.1)
      (fun (p : Term × Term) => HashD N Lf p.1 ∧ HashD N Lf p.2 ∧ KeyB N p.1)
      (fun x hx y fy => by
        split at fy
        · rename_i value hv
          obtain ⟨w, dc, fy⟩ := bind_ok_inv (show _ >>= _ = _ from fy)
          cases fy
          exact ⟨hx.1, retD_iff.mp (hc _ _ _ hx.1 (hashD_mapLookup hl' hv) hx.2.1) w dc, hx.2.2⟩
        · cases fy; exact hx)
      _ ys (hashDE_mapEntries hr') mm
    exact hashD_map.mpr (hashDE_mapPutAll _ _ hl' (hashDE_reverse all))
  all_goals cases e

theorem RetD.intersectWith {N : Nat} {Lf : Term → Prop} {d : Dispatcher} {f l r : Term}
    (hc : ∀ a b c, HashD N Lf a → HashD N Lf b → HashD N Lf c → RetD N Lf (d.pure f #[a, b, c])) (hl : HashD N Lf l)
    (hr : HashD N Lf r) : RetD N Lf (Erlang.maps.«intersect_with/3» d f l r : Except Exception Term) := by
  rw [retD_iff]; intro res e
  unfold Erlang.maps.«intersect_with/3» at e
  split at e
  · rename_i l' r'
    have hl' := hashD_map.mp hl
    have hr' := hashD_map.mp hr
    obtain ⟨ys, mm, e⟩ := bind_ok_inv e
    cases e
    have all := mapM_all (fun (p : Term × Term) => HashD N Lf p.1 ∧ HashD N Lf p.2 ∧ KeyB N p.1)
      (fun (o : Option (Term × Term)) => ∀ p, o = some p → HashD N Lf p.1 ∧ HashD N Lf p.2 ∧ KeyB N p.1)
      (fun x hx y fy => by
        split at fy
        · rename_i value hv
          obtain ⟨w, dc, fy⟩ := bind_ok_inv (show _ >>= _ = _ from fy)
          cases fy
          intro e he; cases he
          exact ⟨hx.1, retD_iff.mp (hc _ _ _ hx.1 hx.2.1 (hashD_mapLookup hr' hv)) w dc, hx.2.2⟩
        · cases fy; intro e he; cases he)
      _ ys (hashDE_mapEntries hl') mm
    refine hashD_map.mpr fun e me => ?_
    obtain ⟨o, mo, eo⟩ := List.mem_filterMap.mp (show e ∈ ys.filterMap id from me)
    exact all o mo e eo
  all_goals cases e

theorem elements_hashDE {N : Nat} {Lf : Term → Prop} {a : Term} (ha : HashD N Lf a) :
    ∀ l, Lynx.Sets.elements? a = some l → HashDE N Lf l := by
  intro l hl
  unfold Lynx.Sets.elements? at hl
  split at hl
  · split at hl
    · cases hl; exact hashD_map.mp ha
    · cases hl
  · cases hl

theorem RetD.sunion {N : Nat} {Lf : Term → Prop} {a b : Term} (ha : HashD N Lf a) (hb : HashD N Lf b) :
    RetD N Lf (Erlang.sets.«union/2» a b) := by
  rw [retD_iff]; intro r e
  unfold Erlang.sets.«union/2» at e
  split at e
  · rename_i l r' hl hr
    cases e
    exact hashD_map.mpr (hashDE_mapPutAll _ _ (elements_hashDE ha l hl) (hashDE_reverse (elements_hashDE hb r' hr)))
  · cases e

theorem RetD.sfilter {N : Nat} {Lf : Term → Prop} {a : Term} {keep : Term × Term → Bool} (ha : HashD N Lf a)
    (sh : ∀ l, Lynx.Sets.elements? a = some l → HashDE N Lf l) :
    ∀ l, Lynx.Sets.elements? a = some l →
      HashD N Lf (.map (((Term.mapEntries l).filter keep).map fun entry => (entry.1, Term.nil))) := by
  intro l hl
  refine hashD_map.mpr fun e me => ?_
  obtain ⟨e', me', rfl⟩ := List.mem_map.mp me
  have h := hashDE_mapEntries (sh l hl) e' ((List.mem_filter.mp me').1)
  exact ⟨h.1, .nil, h.2.2⟩

theorem RetD.sintersection {N : Nat} {Lf : Term → Prop} {a b : Term} (ha : HashD N Lf a) : RetD N Lf (Erlang.sets.«intersection/2» a b) := by
  rw [retD_iff]; intro r e
  unfold Erlang.sets.«intersection/2» at e
  split at e
  · rename_i l r' hl hr
    cases e
    exact RetD.sfilter ha (elements_hashDE ha) l hl
  · cases e

theorem RetD.ssubtract {N : Nat} {Lf : Term → Prop} {a b : Term} (ha : HashD N Lf a) : RetD N Lf (Erlang.sets.«subtract/2» a b) := by
  rw [retD_iff]; intro r e
  unfold Erlang.sets.«subtract/2» at e
  split at e
  · rename_i l r' hl hr
    cases e
    exact RetD.sfilter ha (elements_hashDE ha) l hl
  · cases e

theorem RetD.ssize {N : Nat} {Lf : Term → Prop} {a : Term} : RetD N Lf (Erlang.sets.«size/1» a) := by
  rw [retD_iff]; intro r e
  unfold Erlang.sets.«size/1» at e
  split at e
  · cases e; exact .integer _
  · cases e

end Elixir.STTDescrProofsTest.Nest
