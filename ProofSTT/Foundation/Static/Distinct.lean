import ProofSTT.Foundation.Static.Abundant

/-!
Test finite lower bounds on cardinality. A row is a nested product
ending in nil. Its first entry differs from every later entry if some
set contains the first and misses the others. Repeat on the tail.
All the sets are quantified outside the closed arrow tests.
-/
namespace ProofSTT.Foundation.Static.Relation
open Ty Algebra.Static
open Tests (together within)

def row (t : Form) : Nat → Form
  | 0 => .nil
  | n+1 => .prod t (row t n)

def fresh (n : Nat) : Form :=
  .neg (.all (.neg (.prod (.var 0) (row (.neg (.var 0)) n))))

def distinct : Nat → Form
  | 0 => .nil
  | n+1 => .meet (fresh n) (.prod (.neg .bot) (distinct n))

def many (ts : List Test) (n : Nat) := Form.meet (row (together ts) n) (distinct n)

theorem row_scope {a : Form} {k} (h : allowed true k a) (n) :
    allowed true k (row a n) := by
  induction n with
  | zero => rfl
  | succ _ ih => exact Bool.and_eq_true_iff.mpr ⟨h,ih⟩

theorem row_observed {a : Form} (n) (u) (h : u ∈ observations (row a n)) :
    u ∈ observations a := by
  induction n with
  | zero => contradiction
  | succ _ ih => exact (List.mem_append.mp h).elim id ih

theorem distinct_scope (n) : allowed true 0 (distinct n) ∧ observations (distinct n) = [] := by
  have clear (n) : observations (row (.neg (.var 0)) n) = [] := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have u : allowed true 0 (fresh n) :=
      Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
        ⟨rfl,row_scope (a := .neg (.var 0)) (k := 1) rfl n⟩⟩
    exact ⟨Bool.and_eq_true_iff.mpr ⟨u,Bool.and_eq_true_iff.mpr ⟨rfl,ih.1⟩⟩,
      by simp [distinct,fresh,observations,clear,ih.2]⟩

theorem many_within (ts : List Test) (n) : within ts (many ts n) := by
  have u := Tests.covered ts
  obtain ⟨p,h⟩ := distinct_scope n
  refine ⟨Bool.and_eq_true_iff.mpr ⟨row_scope (Bool.and_eq_true_iff.mp u.1).1 n,p⟩,?_⟩
  intro t m
  rcases List.mem_append.mp m with a|b
  · exact u.2 t (List.mem_append.mpr (.inl (row_observed n t a)))
  · rw [h] at b; contradiction

def tuple : List Value → Value
  | [] => .nil
  | v::vs => .pair v (tuple vs)

theorem tuple_row (a : Form) (σ : Assignment) (vs : List Value) :
    (row a vs.length).den σ (tuple vs) ↔ ∀ v ∈ vs, a.den σ v := by
  induction vs with
  | nil => exact ⟨fun _ _ h => False.elim (List.not_mem_nil h),fun _ => rfl⟩
  | cons _ _ ih => rw [List.forall_mem_cons]; exact and_congr Iff.rfl ih

theorem fresh_head (x : Value) (vs : List Value) (σ : Assignment)
    (h : (fresh vs.length).den σ (.pair x (tuple vs))) : x ∉ vs := by
  intro m
  apply h
  intro A k
  exact ((tuple_row _ _ vs).mp k.2 x m) k.1

theorem unpack {ts : List Test} {n} {σ : Assignment} {v} (h : Canonical v)
    (p : (many ts n).den σ v) :
    ∃ vs : List Value, v = tuple vs ∧ vs.length = n ∧ vs.Nodup ∧
      ∀ y ∈ vs, Canonical y ∧ (together ts).den σ y := by
  induction n generalizing v with
  | zero => exact ⟨[],p.1,rfl,.nil,fun _ e => False.elim (List.not_mem_nil e)⟩
  | succ n ih =>
    cases h with
    | pair l r =>
      obtain ⟨vs,rfl,rfl,d,w⟩ := ih r ⟨p.1.2,p.2.2.2⟩
      exact ⟨_::vs,rfl,rfl,List.nodup_cons.mpr ⟨fresh_head _ vs σ p.2.1,d⟩,
        List.forall_mem_cons.mpr ⟨⟨l,p.1.1⟩,w⟩⟩
    | _ => exact False.elim p.1

def vector : List Val → Val
  | [] => .nil
  | v::vs => .cons v (vector vs)

theorem vector_row (a : Form) (ρ : Model) (vs : List Val) :
    (convert (row a vs.length)).den ρ (vector vs) ↔ ∀ v ∈ vs, (convert a).den ρ v := by
  induction vs with
  | nil => exact ⟨fun _ _ h => False.elim (List.not_mem_nil h),fun _ => rfl⟩
  | cons _ _ ih => rw [List.forall_mem_cons]; exact and_congr Iff.rfl ih

theorem vector_distinct (ρ : Model) {vs : List Val} (h : vs.Nodup) :
    (convert (distinct vs.length)).den ρ (vector vs) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    refine ⟨?_,fun e => e,ih b⟩
    intro k
    apply k (one v)
    refine ⟨rfl,(vector_row (.neg (.var 0)) _ vs).mpr ?_⟩
    rintro x m (rfl : x = v)
    exact a m

theorem runtime_many (ts : List Test) (n) (ρ : Model) :
    ∃ v, (convert (many ts n)).den ρ v := by
  let f := fun k => Multiplicity.idle (.closure (.var k) [])
  have inj : Function.Injective f := by
    intro i j h
    exact Expr.var.inj (Val.closure.inj (Multiplicity.idle_inj h)).1
  let vs := (List.range n).map f
  have len : vs.length = n := by simp [vs]
  have ok : vs.Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_range).imp (fun h k => h (inj k))
  refine ⟨vector vs,?_⟩
  rw [← len]
  refine ⟨(vector_row _ _ _).mpr ?_,vector_distinct ρ ok⟩
  intro v m
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
  exact Tests.on_idle ..

end ProofSTT.Foundation.Static.Relation
