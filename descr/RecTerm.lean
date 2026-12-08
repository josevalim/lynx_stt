module

public import Erlang.program
public import RecExpand

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Termination of the checks that walk BDDs under seen sets. The checks key their seen sets by BDDs they compute,
and every BDD they compute is ordered, holds literals out of a finite list, and has node hashes in a finite range: so
the keys come out of a finite universe, and each step that adds one shrinks what is left of it. -/

/-! The literals a BDD may still hold below a node, out of a finite list of literals. -/

open Classical in
/-- How many literals of `Lit` satisfy `ok`. -/
noncomputable def cnt (Lit : List Term) (ok : Term → Prop) : Nat := Lit.countP fun t => decide (ok t)

theorem countP_lt {p q : Term → Bool} : ∀ (L : List Term), (∀ x ∈ L, q x = Bool.true → p x = Bool.true) →
    ∀ y ∈ L, p y = Bool.true → q y = Bool.false → L.countP q < L.countP p := by
  intro L
  induction L with
  | nil => intro _ y my; simp at my
  | cons x xs ih =>
    intro sub y my py qy
    have sub' : ∀ z ∈ xs, q z = Bool.true → p z = Bool.true := fun z mz => sub z (List.mem_cons_of_mem _ mz)
    have le : xs.countP q ≤ xs.countP p := List.countP_mono_left fun z mz h => sub' z mz h
    rcases List.mem_cons.mp my with rfl | my
    · simp only [List.countP_cons, py, qy]; simp; omega
    · have lt := ih sub' y my py qy
      simp only [List.countP_cons]
      cases hq : q x <;> cases hp : p x <;> simp
      · omega
      · omega
      · exact absurd (sub x List.mem_cons_self hq) (by simp [hp])
      · omega

open Classical in
theorem cnt_above {Lit : List Term} {ok : Term → Prop} {lit : Term} (ml : lit ∈ Lit) (okl : ok lit) :
    cnt Lit (Above ok lit) + 1 ≤ cnt Lit ok := by
  unfold cnt
  have := countP_lt (p := fun t => decide (ok t)) (q := fun t => decide (Above ok lit t)) Lit
    (fun x _ h => by simp only [decide_eq_true_eq] at h ⊢; exact h.1) lit ml (by simpa using okl)
    (by simp [Above])
  exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_of_eq (by congr; funext t; exact decide_eq_decide.mpr Iff.rfl)) this)

open Classical in
theorem cnt_pos {Lit : List Term} {ok : Term → Prop} {lit : Term} (ml : lit ∈ Lit) (okl : ok lit) :
    1 ≤ cnt Lit ok := by
  unfold cnt
  exact List.countP_pos_iff.mpr ⟨lit, ml, by simpa using okl⟩

/-! Hashes of BDD nodes: `bdd_node_new/4` masks them to 32 bits, so the nodes it builds have bounded hashes. -/

theorem bind_ok_inv {α β : Type} {x : Except Exception α} {f : α → Except Exception β} {r : β}
    (h : (x >>= f) = .ok r) : ∃ v, x = .ok v ∧ f v = .ok r := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok v => exact ⟨v, rfl, h⟩

theorem band_mask_bound {z r : Term} (h : Erlang.erlang.«band/2» z (.integer 4294967295) = .ok r) :
    ∃ k : Int, r = .integer k ∧ 0 ≤ k ∧ k < 2 ^ 32 := by
  cases z with
  | integer x =>
    rw [band_int] at h
    cases h
    refine ⟨_, rfl, ?_⟩
    cases x with
    | ofNat x =>
      have := Nat.lt_of_le_of_lt (Nat.and_le_right (n := x) (m := 4294967295)) (by decide : 4294967295 < 2 ^ 32)
      simp only [bandI, Int.ofNat_eq_coe]; omega
    | negSucc x =>
      have := Nat.xor_lt_two_pow (x := 4294967295) (y := 4294967295 &&& x) (n := 32) (by decide)
        (Nat.lt_of_le_of_lt Nat.and_le_left (by decide))
      simp only [bandI, Int.ofNat_eq_coe]; omega
  | _ => simp [Erlang.erlang.«band/2»] at h

/-- Nodes `bdd_node_new/4` builds have hashes in `[0, 2^32)`. -/
theorem node_new_bounded {lit c u d t : Term} (h : Elixir.Module.Types.Descr.«bdd_node_new/4» lit c u d = .ok t) :
    ∃ k : Int, t = .tuple #[.integer k, lit, c, u, d] ∧ 0 ≤ k ∧ k < 2 ^ 32 := by
  unfold Elixir.Module.Types.Descr.«bdd_node_new/4» at h
  obtain ⟨hash, run, ht⟩ := bind_ok_inv h
  simp only [pure, Except.pure, Except.ok.injEq] at ht
  subst ht
  unfold Elixir.Module.Types.Descr.«bdd_compute_hash/4» at run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨k, rfl, lo, hi⟩ := band_mask_bound run
  exact ⟨k, rfl, lo, hi⟩


/-! A finite universe of BDDs: ordered, with literals in a list, and node hashes in a range. -/

/-- The node hashes of a BDD lie in `(-N, N)`. -/
def HashB (N : Nat) : Term → Prop
  | .tuple ⟨[.integer h, _, c, u, d]⟩ => h.natAbs < N ∧ HashB N c ∧ HashB N u ∧ HashB N d
  | _ => True
termination_by b => sizeOf b
decreasing_by
  all_goals (try simp_wf)
  all_goals (try simp only [Term.tuple.sizeOf_spec, Array.mk.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec])
  all_goals omega

theorem hashB_node {N : Nat} {h : Int} {lit c u d : Term} :
    HashB N (.tuple #[.integer h, lit, c, u, d]) ↔ h.natAbs < N ∧ HashB N c ∧ HashB N u ∧ HashB N d := by
  rw [HashB]

/-- The integers of `(-N, N)`. -/
def ints (N : Nat) : List Int := (List.range N).flatMap fun (i : Nat) => ([(i : Int), -(i : Int)] : List Int)

theorem mem_ints {N : Nat} {h : Int} (lt : h.natAbs < N) : h ∈ ints N := by
  simp only [ints, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false]
  refine ⟨h.natAbs, lt, ?_⟩
  omega

theorem filter_above_lt {L : List Term} {lit : Term} (ml : lit ∈ L) :
    (L.filter fun t => decide (compare (fuel lit t) lit t = .lt)).length < L.length := by
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨lit, ml, by simp⟩

/-- The ordered BDDs whose literals are in `L` and whose node hashes lie in `(-N, N)`, with `n` bounding how many
literals a path may hold. -/
def bddsF (N : Nat) : Nat → List Term → List Term
  | 0, _ => [.atom "bdd_top", .atom "bdd_bot"]
  | n + 1, L => .atom "bdd_top" :: .atom "bdd_bot" :: (L ++ L.flatMap fun lit =>
    (ints N).flatMap fun h =>
      (bddsF N n (L.filter fun t => decide (compare (fuel lit t) lit t = .lt))).flatMap fun c =>
        (bddsF N n (L.filter fun t => decide (compare (fuel lit t) lit t = .lt))).flatMap fun u =>
          (bddsF N n (L.filter fun t => decide (compare (fuel lit t) lit t = .lt))).map fun d =>
            .tuple #[.integer h, lit, c, u, d])

/-- The ordered BDDs whose literals are in `L` and whose node hashes lie in `(-N, N)`. -/
def bdds (N : Nat) (L : List Term) : List Term := bddsF N L.length L

theorem mem_bddsF {N : Nat} {ok : Term → Prop} {b : Term} (wb : Bdd ok b) :
    ∀ (n : Nat) (L : List Term), L.length ≤ n → (∀ t, ok t → t ∈ L) → HashB N b → b ∈ bddsF N n L := by
  refine Bdd.induction (P := fun ok b => ∀ (n : Nat) (L : List Term), L.length ≤ n → (∀ t, ok t → t ∈ L) →
    HashB N b → b ∈ bddsF N n L) ?_ ?_ ?_ ?_ ok b wb
  · intro _ n L _ _ _; cases n <;> simp [bddsF]
  · intro _ n L _ _ _; cases n <;> simp [bddsF]
  · intro ok k x y okl n L len sub _
    cases n with
    | zero => have := sub _ okl; cases L <;> simp_all
    | succ n =>
      simp only [bddsF]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (sub _ okl)))
  · intro ok h lit c u d _ okl _ _ _ ic iu id n L len sub hb
    rw [hashB_node] at hb
    obtain ⟨hh, hc, hu, hd⟩ := hb
    have ml := sub _ okl
    cases n with
    | zero => cases L <;> simp_all
    | succ n =>
    have below : ∀ t, Above ok lit t → t ∈ L.filter fun t => decide (compare (fuel lit t) lit t = .lt) :=
      fun t ht => List.mem_filter.mpr ⟨sub t ht.1, by simpa using ht.2⟩
    have lt := filter_above_lt ml
    have len' : (L.filter fun t => decide (compare (fuel lit t) lit t = .lt)).length ≤ n := by omega
    simp only [bddsF]
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))
    refine List.mem_flatMap.mpr ⟨lit, ml, ?_⟩
    refine List.mem_flatMap.mpr ⟨h, mem_ints hh, ?_⟩
    refine List.mem_flatMap.mpr ⟨c, ic n _ len' below hc, ?_⟩
    refine List.mem_flatMap.mpr ⟨u, iu n _ len' below hu, ?_⟩
    exact List.mem_map.mpr ⟨d, id n _ len' below hd, rfl⟩

/-- Every ordered BDD over `L` with hashes in `(-N, N)` is one of `bdds N L`. -/
theorem mem_bdds {N : Nat} {ok : Term → Prop} {b : Term} (wb : Bdd ok b) (L : List Term)
    (sub : ∀ t, ok t → t ∈ L) (hb : HashB N b) : b ∈ bdds N L :=
  mem_bddsF wb L.length L (Nat.le_refl _) sub hb

/-! Seen sets over a finite universe of keys: adding a key of the universe that is not seen yet shrinks what is
left of it. -/

/-- Whether the seen set `S` holds the key `k`, as `is_map_key/2` finds it. -/
def seenK (S : List (Term × Term)) (k : Term) : Bool :=
  S.any fun e => decide (compareExact (fuel k e.1) k e.1 = .eq)

/-- How many keys of the universe `U` the seen set `S` does not hold yet. -/
def left (U : List Term) (S : List (Term × Term)) : Nat := U.countP fun k => !seenK S k

theorem seenK_append {S : List (Term × Term)} {k k' : Term} :
    seenK (S ++ [(k', .atom "true")]) k = (seenK S k || decide (compareExact (fuel k k') k k' = .eq)) := by
  simp [seenK, List.any_append]

/-- Seeing a key of the universe that is not seen yet leaves fewer keys to see. -/
theorem left_lt {U : List Term} {S : List (Term × Term)} {k : Term} (mk : k ∈ U) (fresh : seenK S k = Bool.false) :
    left U (S ++ [(k, .atom "true")]) < left U S := by
  unfold left
  refine countP_lt (p := fun k' => !seenK S k') (q := fun k' => !seenK (S ++ [(k, .atom "true")]) k') U
    (fun x _ h => ?_) k mk (by simp [fresh]) (by simp [seenK_append])
  simp only [seenK_append, Bool.not_or, Bool.and_eq_true] at h
  exact h.1

theorem left_le {U : List Term} {S : List (Term × Term)} (k : Term) :
    left U (S ++ [(k, .atom "true")]) ≤ left U S := by
  unfold left
  refine List.countP_mono_left fun x _ h => ?_
  simp only [seenK_append, Bool.not_or, Bool.and_eq_true] at h
  exact h.1

end Elixir.STTDescrProofsTest.Nest
