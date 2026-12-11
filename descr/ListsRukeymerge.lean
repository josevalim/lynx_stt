module

public import Erlang.program
public import MapSplitPairs
public import TupleInsertElements
public import ListsSortCompare

@[expose] public section

namespace Elixir.STTDescrProofsTest.USort
open Lynx

theorem le_ne_lt {a b : Term} (h : (Term.compare (Term.fuel a b) a b).isLE = true) (ne : ¬Term.compare (Term.fuel a b) a b = .eq) :
    Term.compare (Term.fuel a b) a b = .lt := by
  cases e : Term.compare (Term.fuel a b) a b <;> simp_all

theorem le_le {a b : Term} (h : Term.compare (Term.fuel a b) a b = .lt) : (Term.compare (Term.fuel a b) a b).isLE = true := by
  simp [h]

section
variable {κ : Term → Term} {Kd : Term → Prop}

theorem preD_BC {M B C : List Term} (p : PreD κ Kd M [] B C) : PreD κ Kd M B C [] :=
  ⟨p.sm, p.sb, p.sc, SD_nil, p.kb, p.kc, fun _ h => by simp at h, p.ub, p.uc, fun _ h => by simp at h⟩

theorem preD_AC {M A C : List Term} (p : PreD κ Kd M A [] C) : PreD κ Kd M A C [] :=
  ⟨p.sm, p.sa, p.sc, SD_nil, p.ka, p.kc, fun _ h => by simp at h, p.ua, p.uc, fun _ h => by simp at h⟩

/-- The head of a descending source is above the rest of it. -/
theorem sd_head {x y : Term} {B : List Term} (s : SD κ (x :: y :: B)) :
    Term.compare (Term.fuel (κ y) (κ x)) (κ y) (κ x) = .lt := c_lt_of_gt ((SD_cons.1 s).1 y (by simp))

end

section
variable {I : Term} {κ : Term → Term}

theorem rkm2 (n : Nat) :
    (∀ T1 H2 T2 M, 2 * (List.length T1 + List.length T2 + 1) + 1 ≤ n → (PreD κ (KdK I κ)) M T1 (H2 :: T2) [] →
      ∃ R, Erlang.lists.«rukeymerge2_1/6» I (Term.list T1) (κ H2) (Term.list T2) (Term.list M) H2 =
        .ok (Term.list R) ∧ ResD κ M T1 (H2 :: T2) [] R) ∧
    (∀ H1 T1 H2M T2 M, 2 * (List.length T1 + List.length T2 + 2) ≤ n → (PreD κ (KdK I κ)) M (H1 :: T1) (H2M :: T2) [] →
      (Term.compare (Term.fuel (κ H1) (κ H2M)) (κ H1) (κ H2M)).isLE = true →
      ∃ R, Erlang.lists.«rukeymerge2_2/8» I (Term.list T1) (κ H1) (Term.list T2) (Term.list M)
        (κ H2M) H2M H1 = .ok (Term.list R) ∧ ResD κ M (H1 :: T1) (H2M :: T2) [] R) := by
  induction n with
  | zero => refine ⟨?_, ?_⟩ <;> intros <;> omega
  | succ n ih =>
  obtain ⟨ih1, ih2⟩ := ih
  refine ⟨?_, ?_⟩
  · intro T1 H2 T2 M len p
    rw [Erlang.lists.«rukeymerge2_1/6».eq_def]
    cases T1 with
    | nil =>
      obtain ⟨p', tr⟩ := pushDB p (by simp) (by simp)
      exact ⟨_, by simpa using rev2 T2 (H2 :: M), tr _ (resD_congr (by simp) (resD_fin p'.sm p'.sb p'.ub))⟩
    | cons H1 T1 =>
      have k1 := (p.ka H1 (by simp)).1
      simp only [k1, Lynx.Except.ok_bind, le_ok, g_if]
      by_cases c12 : (Term.compare (Term.fuel (κ H1) (κ H2)) (κ H1) (κ H2)).isLE = true
      · simp only [c12, ↓reduceIte]
        exact ih2 H1 T1 H2 T2 M (by simp at len; omega) p c12
      simp only [c12]
      obtain ⟨p', tr⟩ := pushDA p (by simpa using not_le_lt c12) (by simp)
      obtain ⟨R, run, res⟩ := ih1 T1 H2 T2 (H1 :: M) (by simp at len; omega) p'
      exact ⟨R, by simpa using run, tr R res⟩
  · intro H1 T1 H2M T2 M len p c1
    rw [Erlang.lists.«rukeymerge2_2/8».eq_def]
    cases T2 with
    | nil =>
      simp only [eq_ok, g_if]
      by_cases e : Term.compare (Term.fuel (κ H1) (κ H2M)) (κ H1) (κ H2M) = .eq
      · simp only [e, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := dropDB p (a := H1) (by simp) e
        obtain ⟨p2, tr2⟩ := pushDA p1 (by simp) (by simp)
        exact ⟨_, by simpa using rev2 T1 (H1 :: M), tr1 _ (tr2 _ (resD_fin p2.sm p2.sa p2.ua))⟩
      simp only [e, ↓reduceIte]
      obtain ⟨p1, tr1⟩ := pushDB p (by simpa using le_ne_lt c1 e) (by simp)
      obtain ⟨p2, tr2⟩ := pushDA p1 (by simp) (by simp)
      exact ⟨_, by simpa using rev2 T1 (H1 :: H2M :: M),
        tr1 _ (tr2 _ (resD_fin p2.sm p2.sa p2.ua))⟩
    | cons H2 T2 =>
      have k2 := (p.kb H2 (by simp)).1
      have s2 := sd_head p.sb
      simp only [k2, Lynx.Except.ok_bind, le_ok, eq_ok, g_if]
      by_cases c12 : (Term.compare (Term.fuel (κ H1) (κ H2)) (κ H1) (κ H2)).isLE = true
      · simp only [c12, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := pushDB p (by simpa using c_le_lt c12 s2) (by simp)
        obtain ⟨R, run, res⟩ := ih2 H1 T1 H2 T2 (H2M :: M) (by simp at len; omega) p1 c12
        exact ⟨R, by simpa using run, tr1 R res⟩
      simp only [c12]
      have c21 := not_le_lt c12
      by_cases e : Term.compare (Term.fuel (κ H1) (κ H2M)) (κ H1) (κ H2M) = .eq
      · simp only [e, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := dropDB p (a := H1) (by simp) e
        obtain ⟨p2, tr2⟩ := pushDA p1 (by simpa using c21) (by simp)
        obtain ⟨R, run, res⟩ := ih1 T1 H2 T2 (H1 :: M) (by simp at len; omega) p2
        exact ⟨R, by simpa using run, tr1 R (tr2 R res)⟩
      simp only [e, ↓reduceIte]
      obtain ⟨p1, tr1⟩ := pushDB p (by simpa using le_ne_lt c1 e) (by simp)
      obtain ⟨p2, tr2⟩ := pushDA p1 (by simpa using c21) (by simp)
      obtain ⟨R, run, res⟩ := ih1 T1 H2 T2 (H1 :: H2M :: M) (by simp at len; omega) p2
      exact ⟨R, by simpa using run, tr1 R (tr2 R res)⟩

theorem rkm3 (n : Nat) :
    (∀ T1 H2 T2 H3 T3 M D1 D2, 2 * (List.length T1 + List.length T2 + List.length T3 + 2) + 1 ≤ n →
      (PreD κ (KdK I κ)) M T1 (H2 :: T2) (H3 :: T3) →
      ∃ R, Erlang.lists.«rukeymerge3_1/11» I (Term.list T1) D1 D2 (κ H2) H2 (Term.list T2) (Term.list M)
        (κ H3) H3 (Term.list T3) = .ok (Term.list R) ∧ ResD κ M T1 (H2 :: T2) (H3 :: T3) R) ∧
    (∀ H1 T1 H2M T2 H3 T3 M, 2 * (List.length T1 + List.length T2 + List.length T3 + 3) ≤ n →
      (PreD κ (KdK I κ)) M (H1 :: T1) (H2M :: T2) (H3 :: T3) → (Term.compare (Term.fuel (κ H1) (κ H2M)) (κ H1) (κ H2M)).isLE = true →
      Term.compare (Term.fuel (κ H3) (κ H2M)) (κ H3) (κ H2M) = .lt →
      ∃ R, Erlang.lists.«rukeymerge3_2/11» I (κ H1) H1 (Term.list T1) (Term.list T2) H2M (κ H2M)
        (Term.list M) (κ H3) H3 (Term.list T3) = .ok (Term.list R) ∧
        ResD κ M (H1 :: T1) (H2M :: T2) (H3 :: T3) R) ∧
    (∀ H1 T1 H2 T2 H3M T3 M, 2 * (List.length T1 + List.length T2 + List.length T3 + 3) ≤ n →
      (PreD κ (KdK I κ)) M (H1 :: T1) (H2 :: T2) (H3M :: T3) → (Term.compare (Term.fuel (κ H1) (κ H2)) (κ H1) (κ H2)).isLE = true →
      (Term.compare (Term.fuel (κ H2) (κ H3M)) (κ H2) (κ H3M)).isLE = true →
      ∃ R, Erlang.lists.«rukeymerge3_12_3/11» I (κ H1) H1 (Term.list T1) (κ H2) H2 (Term.list T2)
        (Term.list M) (κ H3M) H3M (Term.list T3) = .ok (Term.list R) ∧
        ResD κ M (H1 :: T1) (H2 :: T2) (H3M :: T3) R) ∧
    (∀ H1 T1 H2 T2 H3M T3 M, 2 * (List.length T1 + List.length T2 + List.length T3 + 3) ≤ n →
      (PreD κ (KdK I κ)) M (H1 :: T1) (H2 :: T2) (H3M :: T3) → Term.compare (Term.fuel (κ H2) (κ H1)) (κ H2) (κ H1) = .lt →
      (Term.compare (Term.fuel (κ H1) (κ H3M)) (κ H1) (κ H3M)).isLE = true →
      ∃ R, Erlang.lists.«rukeymerge3_21_3/11» I (κ H1) H1 (Term.list T1) (κ H2) H2 (Term.list T2)
        (Term.list M) (κ H3M) H3M (Term.list T3) = .ok (Term.list R) ∧
        ResD κ M (H1 :: T1) (H2 :: T2) (H3M :: T3) R) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  | succ n ih =>
  obtain ⟨ih1, ih2, ih12, ih21⟩ := ih
  have m2 := rkm2 (I := I) (κ := κ) n
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- rukeymerge3_1
    intro T1 H2 T2 H3 T3 M D1 D2 len p
    rw [Erlang.lists.«rukeymerge3_1/11».eq_def]
    cases T1 with
    | nil =>
      simp only [le_ok, g_if]
      by_cases c23 : (Term.compare (Term.fuel (κ H2) (κ H3)) (κ H2) (κ H3)).isLE = true
      · simp only [c23, ↓reduceIte]
        obtain ⟨R, run, res⟩ := m2.2 H2 T2 H3 T3 M (by simp at len; omega) (preD_BC p) c23
        exact ⟨R, run, resD_congr (by simp) res⟩
      simp only [c23]
      obtain ⟨p1, tr1⟩ := pushDB p (by simp) (by simpa using not_le_lt c23)
      obtain ⟨R, run, res⟩ := m2.1 T2 H3 T3 (H2 :: M) (by simp at len; omega) (preD_BC p1)
      exact ⟨R, by simpa using run, tr1 R (resD_congr (by simp) res)⟩
    | cons H1 T1 =>
      have k1 := (p.ka H1 (by simp)).1
      simp only [k1, Lynx.Except.ok_bind, le_ok, g_if]
      by_cases c12 : (Term.compare (Term.fuel (κ H1) (κ H2)) (κ H1) (κ H2)).isLE = true
      · simp only [c12, ↓reduceIte]
        by_cases c23 : (Term.compare (Term.fuel (κ H2) (κ H3)) (κ H2) (κ H3)).isLE = true
        · simp only [c23, ↓reduceIte]
          exact ih12 H1 T1 H2 T2 H3 T3 M (by simp at len; omega) p c12 c23
        simp only [c23]
        exact ih2 H1 T1 H2 T2 H3 T3 M (by simp at len; omega) p c12 (not_le_lt c23)
      simp only [c12]
      by_cases c13 : (Term.compare (Term.fuel (κ H1) (κ H3)) (κ H1) (κ H3)).isLE = true
      · simp only [c13, ↓reduceIte]
        exact ih21 H1 T1 H2 T2 H3 T3 M (by simp at len; omega) p (not_le_lt c12) c13
      simp only [c13]
      obtain ⟨p1, tr1⟩ := pushDA p (by simpa using not_le_lt c12) (by simpa using not_le_lt c13)
      obtain ⟨R, run, res⟩ := ih1 T1 H2 T2 H3 T3 (H1 :: M) D1 D2 (by simp at len; omega) p1
      exact ⟨R, by simpa using run, tr1 R res⟩
  · -- rukeymerge3_2
    intro H1 T1 H2M T2 H3 T3 M len p c1 c3
    rw [Erlang.lists.«rukeymerge3_2/11».eq_def]
    cases T2 with
    | nil =>
      simp only [le_ok, eq_ok, g_if]
      by_cases e : Term.compare (Term.fuel (κ H1) (κ H2M)) (κ H1) (κ H2M) = .eq
      · simp only [e, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := dropDB p (a := H1) (by simp) e
        obtain ⟨p2, tr2⟩ := pushDA p1 (by simp) (by simpa using c_lt_eq c3 (c_eq_symm e))
        obtain ⟨R, run, res⟩ := m2.1 T1 H3 T3 (H1 :: M) (by simp at len; omega) (preD_AC p2)
        exact ⟨R, by simpa using run, tr1 R (tr2 R (resD_congr (by simp) res))⟩
      simp only [e, ↓reduceIte]
      have l12 := le_ne_lt c1 e
      obtain ⟨p1, tr1⟩ := pushDB p (by simpa using l12) (by simpa using c3)
      by_cases c13 : (Term.compare (Term.fuel (κ H1) (κ H3)) (κ H1) (κ H3)).isLE = true
      · simp only [c13, ↓reduceIte]
        obtain ⟨R, run, res⟩ := m2.2 H1 T1 H3 T3 (H2M :: M) (by simp at len; omega) (preD_AC p1) c13
        exact ⟨R, by simpa using run, tr1 R (resD_congr (by simp) res)⟩
      simp only [c13]
      obtain ⟨p2, tr2⟩ := pushDA p1 (by simp) (by simpa using not_le_lt c13)
      obtain ⟨R, run, res⟩ := m2.1 T1 H3 T3 (H1 :: H2M :: M) (by simp at len; omega) (preD_AC p2)
      exact ⟨R, by simpa using run, tr1 R (tr2 R (resD_congr (by simp) res))⟩
    | cons H2 T2 =>
      have k2 := (p.kb H2 (by simp)).1
      have s2 := sd_head p.sb
      simp only [k2, Lynx.Except.ok_bind, le_ok, eq_ok, g_if]
      by_cases c12 : (Term.compare (Term.fuel (κ H1) (κ H2)) (κ H1) (κ H2)).isLE = true
      · simp only [c12, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := pushDB p (by simpa using c_le_lt c12 s2) (by simpa using c3)
        by_cases c23 : (Term.compare (Term.fuel (κ H2) (κ H3)) (κ H2) (κ H3)).isLE = true
        · simp only [c23, ↓reduceIte]
          obtain ⟨R, run, res⟩ := ih12 H1 T1 H2 T2 H3 T3 (H2M :: M) (by simp at len; omega) p1 c12 c23
          exact ⟨R, by simpa using run, tr1 R res⟩
        simp only [c23]
        obtain ⟨R, run, res⟩ := ih2 H1 T1 H2 T2 H3 T3 (H2M :: M) (by simp at len; omega) p1 c12
          (not_le_lt c23)
        exact ⟨R, by simpa using run, tr1 R res⟩
      simp only [c12]
      have c21 := not_le_lt c12
      by_cases e : Term.compare (Term.fuel (κ H1) (κ H2M)) (κ H1) (κ H2M) = .eq
      · simp only [e, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := dropDB p (a := H1) (by simp) e
        obtain ⟨p2, tr2⟩ := pushDA p1 (by simpa using c21) (by simpa using c_lt_eq c3 (c_eq_symm e))
        obtain ⟨R, run, res⟩ := ih1 T1 H2 T2 H3 T3 (H1 :: M) H1 (Term.list T1) (by simp at len; omega) p2
        exact ⟨R, by simpa using run, tr1 R (tr2 R res)⟩
      simp only [e, ↓reduceIte]
      have l12 := le_ne_lt c1 e
      obtain ⟨p1, tr1⟩ := pushDB p (by simpa using l12) (by simpa using c3)
      by_cases c13 : (Term.compare (Term.fuel (κ H1) (κ H3)) (κ H1) (κ H3)).isLE = true
      · simp only [c13, ↓reduceIte]
        obtain ⟨R, run, res⟩ := ih21 H1 T1 H2 T2 H3 T3 (H2M :: M) (by simp at len; omega) p1 c21 c13
        exact ⟨R, by simpa using run, tr1 R res⟩
      simp only [c13]
      obtain ⟨p2, tr2⟩ := pushDA p1 (by simpa using c21) (by simpa using not_le_lt c13)
      obtain ⟨R, run, res⟩ := ih1 T1 H2 T2 H3 T3 (H1 :: H2M :: M) H1 (Term.list T1)
        (by simp at len; omega) p2
      exact ⟨R, by simpa using run, tr1 R (tr2 R res)⟩
  · -- rukeymerge3_12_3
    intro H1 T1 H2 T2 H3M T3 M len p c12 c23
    rw [Erlang.lists.«rukeymerge3_12_3/11».eq_def]
    cases T3 with
    | nil =>
      simp only [eq_ok, g_if]
      by_cases e : Term.compare (Term.fuel (κ H2) (κ H3M)) (κ H2) (κ H3M) = .eq
      · simp only [e, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := dropDC p (a := H2) (by simp) e
        obtain ⟨R, run, res⟩ := m2.2 H1 T1 H2 T2 M (by simp at len; omega) p1 c12
        exact ⟨R, run, tr1 R res⟩
      simp only [e, ↓reduceIte]
      have l23 := le_ne_lt c23 e
      obtain ⟨p1, tr1⟩ := pushDC p (by simpa using c_le_lt c12 l23) (by simpa using l23)
      obtain ⟨R, run, res⟩ := m2.2 H1 T1 H2 T2 (H3M :: M) (by simp at len; omega) p1 c12
      exact ⟨R, by simpa using run, tr1 R res⟩
    | cons H3 T3 =>
      have k3 := (p.kc H3 (by simp)).1
      have s3 := sd_head p.sc
      simp only [k3, Lynx.Except.ok_bind, le_ok, eq_ok, g_if]
      by_cases c23' : (Term.compare (Term.fuel (κ H2) (κ H3)) (κ H2) (κ H3)).isLE = true
      · simp only [c23', ↓reduceIte]
        have l23 := c_le_lt c23' s3
        obtain ⟨p1, tr1⟩ := pushDC p (by simpa using c_le_lt c12 l23) (by simpa using l23)
        obtain ⟨R, run, res⟩ := ih12 H1 T1 H2 T2 H3 T3 (H3M :: M) (by simp at len; omega) p1 c12 c23'
        exact ⟨R, by simpa using run, tr1 R res⟩
      simp only [c23']
      have c32 := not_le_lt c23'
      by_cases e : Term.compare (Term.fuel (κ H2) (κ H3M)) (κ H2) (κ H3M) = .eq
      · simp only [e, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := dropDC p (a := H2) (by simp) e
        obtain ⟨R, run, res⟩ := ih2 H1 T1 H2 T2 H3 T3 M (by simp at len; omega) p1 c12 c32
        exact ⟨R, run, tr1 R res⟩
      simp only [e, ↓reduceIte]
      have l23 := le_ne_lt c23 e
      obtain ⟨p1, tr1⟩ := pushDC p (by simpa using c_le_lt c12 l23) (by simpa using l23)
      obtain ⟨R, run, res⟩ := ih2 H1 T1 H2 T2 H3 T3 (H3M :: M) (by simp at len; omega) p1 c12 c32
      exact ⟨R, by simpa using run, tr1 R res⟩
  · -- rukeymerge3_21_3
    intro H1 T1 H2 T2 H3M T3 M len p c21 c13
    rw [Erlang.lists.«rukeymerge3_21_3/11».eq_def]
    cases T3 with
    | nil =>
      simp only [eq_ok, g_if]
      by_cases e : Term.compare (Term.fuel (κ H1) (κ H3M)) (κ H1) (κ H3M) = .eq
      · simp only [e, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := dropDC p (a := H1) (by simp) e
        obtain ⟨p2, tr2⟩ := pushDA p1 (by simpa using c21) (by simp)
        obtain ⟨R, run, res⟩ := m2.1 T1 H2 T2 (H1 :: M) (by simp at len; omega) p2
        exact ⟨R, by simpa using run, tr1 R (tr2 R res)⟩
      simp only [e, ↓reduceIte]
      have l13 := le_ne_lt c13 e
      obtain ⟨p1, tr1⟩ := pushDC p (by simpa using l13) (by simpa using c_lt_trans c21 l13)
      obtain ⟨p2, tr2⟩ := pushDA p1 (by simpa using c21) (by simp)
      obtain ⟨R, run, res⟩ := m2.1 T1 H2 T2 (H1 :: H3M :: M) (by simp at len; omega) p2
      exact ⟨R, by simpa using run, tr1 R (tr2 R res)⟩
    | cons H3 T3 =>
      have k3 := (p.kc H3 (by simp)).1
      have s3 := sd_head p.sc
      simp only [k3, Lynx.Except.ok_bind, le_ok, eq_ok, g_if]
      by_cases c13' : (Term.compare (Term.fuel (κ H1) (κ H3)) (κ H1) (κ H3)).isLE = true
      · simp only [c13', ↓reduceIte]
        have l13 := c_le_lt c13' s3
        obtain ⟨p1, tr1⟩ := pushDC p (by simpa using l13) (by simpa using c_lt_trans c21 l13)
        obtain ⟨R, run, res⟩ := ih21 H1 T1 H2 T2 H3 T3 (H3M :: M) (by simp at len; omega) p1 c21 c13'
        exact ⟨R, by simpa using run, tr1 R res⟩
      simp only [c13']
      have c31 := not_le_lt c13'
      by_cases e : Term.compare (Term.fuel (κ H1) (κ H3M)) (κ H1) (κ H3M) = .eq
      · simp only [e, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := dropDC p (a := H1) (by simp) e
        obtain ⟨p2, tr2⟩ := pushDA p1 (by simpa using c21) (by simpa using c31)
        obtain ⟨R, run, res⟩ := ih1 T1 H2 T2 H3 T3 (H1 :: M) H1 (Term.list T1) (by simp at len; omega) p2
        exact ⟨R, by simpa using run, tr1 R (tr2 R res)⟩
      simp only [e, ↓reduceIte]
      have l13 := le_ne_lt c13 e
      obtain ⟨p1, tr1⟩ := pushDC p (by simpa using l13) (by simpa using c_lt_trans c21 l13)
      obtain ⟨p2, tr2⟩ := pushDA p1 (by simpa using c21) (by simpa using c31)
      obtain ⟨R, run, res⟩ := ih1 T1 H2 T2 H3 T3 (H1 :: H3M :: M) H1 (Term.list T1)
        (by simp at len; omega) p2
      exact ⟨R, by simpa using run, tr1 R (tr2 R res)⟩

end

end Elixir.STTDescrProofsTest.USort

namespace Elixir.STTDescrProofsTest.USort
open Lynx

section
variable {κ : Term → Term}

theorem eqv_ne_nil {R S : List Term} (e : Eqv κ R S) (h : S ≠ []) : R ≠ [] := by
  obtain ⟨x, S', rfl⟩ := List.exists_cons_of_ne_nil h
  intro hr
  have := e (κ x)
  simp [hr, lk_cons] at this

theorem lk_mem {s z : Term} {A : List Term} (h : lk κ s A = some z) : z ∈ A := by
  induction A with
  | nil => simp at h
  | cons y ys ih =>
    by_cases e : Term.compare (Term.fuel (κ y) s) (κ y) s = .eq
    · simp [lk_cons, e] at h; simp [h]
    · simp [lk_cons, e] at h; simp [ih h]

theorem lk_self {x : Term} {A : List Term}
    (h : A.Pairwise fun a b => Term.compare (Term.fuel (κ a) (κ b)) (κ a) (κ b) ≠ .eq) (hx : x ∈ A) :
    lk κ (κ x) A = some x := by
  induction A with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.pairwise_cons] at h
    simp only [List.mem_cons] at hx
    by_cases e : x = y
    · subst e; simp [lk_cons]
    · have hx' : x ∈ ys := hx.resolve_left e
      simp [lk_cons, h.1 x hx', ih h.2 hx']

theorem mem_of_eqv {R S : List Term} {x : Term}
    (h : R.Pairwise fun a b => Term.compare (Term.fuel (κ a) (κ b)) (κ a) (κ b) ≠ .eq) (e : Eqv κ R S) (hx : x ∈ R) :
    x ∈ S := lk_mem ((e (κ x)).symm.trans (lk_self h hx))

theorem eqv_acc {R M X : List Term} (P Q : List Term) (er : Eqv κ R (P ++ M ++ Q)) (em : Eqv κ M X) :
    Eqv κ R (P ++ X ++ Q) := er.trans (((Eqv.refl P).append em).append (Eqv.refl Q))

/-- Members of a merge of keyed sources are keyed. -/
theorem kd_of_eqv {Kd : Term → Prop} {M S : List Term}
    (h : M.Pairwise fun a b => Term.compare (Term.fuel (κ a) (κ b)) (κ a) (κ b) ≠ .eq) (e : Eqv κ M S)
    (k : ∀ x ∈ S, Kd x) : ∀ x ∈ M, Kd x := fun x hx => k x (mem_of_eqv h e hx)

/-- Nonempty runs of keyed elements, ascending or descending. -/
def RunsA (Kd : Term → Prop) (Rs : List (List Term)) : Prop :=
  ∀ r ∈ Rs, r ≠ [] ∧ SA κ r ∧ ∀ x ∈ r, Kd x

def RunsD (Kd : Term → Prop) (Rs : List (List Term)) : Prop :=
  ∀ r ∈ Rs, r ≠ [] ∧ SD κ r ∧ ∀ x ∈ r, Kd x

end

section
variable {I : Term} {κ : Term → Term}

theorem ukm_mergel (n : Nat) :
    (∀ Rs Acc, 4 * (List.length Rs + List.length Acc) + 2 * min (List.length Acc) 1 ≤ n →
      1 ≤ List.length Rs + List.length Acc → RunsA (κ := κ) (KdK I κ) Rs → RunsD (κ := κ) (KdK I κ) Acc →
      ∃ R, Erlang.lists.«ukeymergel/3» I (Term.list (Rs.map Term.list)) (Term.list (Acc.map Term.list)) =
        .ok (Term.list R) ∧ SA κ R ∧ Eqv κ R (Acc.reverse.flatten ++ Rs.flatten)) ∧
    (∀ Rs Acc, 4 * (List.length Rs + List.length Acc) + 2 * min (List.length Acc) 1 + 1 ≤ n →
      1 ≤ List.length Rs + List.length Acc → RunsD (κ := κ) (KdK I κ) Rs → RunsA (κ := κ) (KdK I κ) Acc →
      ∃ R, Erlang.lists.«rukeymergel/3» I (Term.list (Rs.map Term.list)) (Term.list (Acc.map Term.list)) =
        .ok (Term.list R) ∧ SA κ R ∧ Eqv κ R (Rs.reverse.flatten ++ Acc.flatten)) := by
  induction n with
  | zero => refine ⟨?_, ?_⟩ <;> intros <;> omega
  | succ n ih =>
  obtain ⟨ih1, ih2⟩ := ih
  refine ⟨?_, ?_⟩
  · intro Rs Acc len one ra rd
    rw [Erlang.lists.«ukeymergel/3».eq_def]
    match Rs with
    | [] =>
      simp only [List.map_nil]
      obtain ⟨R, run, sr, er⟩ := ih2 Acc [] (by simp at len one ⊢; omega) (by simpa using one) rd
        (by simp [RunsA])
      exact ⟨R, run, sr, by simpa using er⟩
    | [L] =>
      cases Acc with
      | nil =>
        obtain ⟨_, sl, _⟩ := ra L (by simp)
        exact ⟨L, by simp, sl, by simpa using Eqv.refl L⟩
      | cons A Acc =>
        obtain ⟨nl, sl, kl⟩ := ra L (by simp)
        have rv := rev2 L []
        simp only [List.append_nil] at rv
        simp only [List.map_cons, List.map_nil, ← Term.list_nil, rv,
          Lynx.Except.ok_bind]
        obtain ⟨R, run, sr, er⟩ := ih2 (L.reverse :: A :: Acc) [] (by simp at len ⊢; omega) (by simp)
          (by
            intro r hr
            simp only [List.mem_cons] at hr
            rcases hr with rfl | hr
            · exact ⟨by simpa using nl, SD_reverse.2 sl, fun x hx => kl x (by simpa using hx)⟩
            · exact rd r (by simp [hr]))
          (by simp [RunsA])
        refine ⟨R, by simpa using run, sr, er.trans ?_⟩
        simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
          List.append_nil, List.append_assoc]
        exact Eqv.append (Eqv.refl _) (Eqv.append (Eqv.refl _) (eqv_reverse sl.ne))
    | [r1, r2] =>
      obtain ⟨n1, s1, k1⟩ := ra r1 (by simp)
      obtain ⟨n2, s2, k2⟩ := ra r2 (by simp)
      obtain ⟨H1, T1, rfl⟩ := List.exists_cons_of_ne_nil n1
      obtain ⟨H2, T2, rfl⟩ := List.exists_cons_of_ne_nil n2
      have e1 := (k1 H1 (by simp)).1
      obtain ⟨M, run, sm, em⟩ := (ukm2 (I := I) (κ := κ) (T1.length + 1 + (H2 :: T2).length)).2 T1 H1 (H2 :: T2) []
        (by omega) ⟨SD_nil, s1, s2, SA_nil, k1, k2, by simp, fun _ _ _ h => by simp at h,
          fun _ _ => Or.inl fun _ h => by simp at h, by simp⟩ (fun _ _ _ h => by simp at h)
      simp only [List.map_cons, List.map_nil, e1, run,
        Lynx.Except.ok_bind]
      obtain ⟨R, run', sr, er⟩ := ih1 [] (M :: Acc) (by simp at len ⊢; omega) (by simp)
        (by simp [RunsA]) (by
          intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · exact ⟨eqv_ne_nil em (by simp), sm, kd_of_eqv sm.ne em (by
              intro x hx; simp only [List.nil_append, List.append_nil, List.mem_append] at hx
              rcases hx with hx | hx; exact k1 x hx; exact k2 x hx)⟩
          · exact rd r hr)
      refine ⟨R, by simpa using run', sr, ?_⟩
      have := eqv_acc Acc.reverse.flatten [] (by simpa using er) em
      simpa using this
    | r1 :: r2 :: r3 :: L =>
      obtain ⟨_, s1, k1⟩ := ra r1 (by simp)
      obtain ⟨n2, s2, k2⟩ := ra r2 (by simp)
      obtain ⟨n3, s3, k3⟩ := ra r3 (by simp)
      obtain ⟨H2, T2, rfl⟩ := List.exists_cons_of_ne_nil n2
      obtain ⟨H3, T3, rfl⟩ := List.exists_cons_of_ne_nil n3
      have e2 := (k2 H2 (by simp)).1
      have e3 := (k3 H3 (by simp)).1
      obtain ⟨M, run, sm, em⟩ := (ukm3 (I := I) (κ := κ) (r1.length + T2.length + T3.length + 2)).1
        r1 T2 T3 [] H2 H3 (.cons H2 H3) (Term.list (Acc.map Term.list)) (by omega)
        ⟨SD_nil, s1, s2, s3, k1, k2, k3, fun _ _ _ h => by simp at h,
          fun _ _ => Or.inl fun _ h => by simp at h, fun _ _ => Or.inl fun _ h => by simp at h⟩
        (fun x hx => by
          simp only [List.cons_append, List.mem_cons, List.mem_append] at hx
          rcases hx with h | h | h | h
          · subst h; exact (k2 x (by simp)).2 _ _
          · exact (k2 x (by simp [h])).2 _ _
          · subst h; exact (k3 x (by simp)).2 _ _
          · exact (k3 x (by simp [h])).2 _ _)
      simp only [List.map_cons, e2, e3, run, Lynx.Except.ok_bind]
      obtain ⟨R, run', sr, er⟩ := ih1 L (M :: Acc) (by simp at len ⊢; omega) (by simp only [List.length_cons]; omega)
        (fun r hr => ra r (by simp [hr])) (by
          intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · exact ⟨eqv_ne_nil em (by simp), sm, kd_of_eqv sm.ne em (by
              intro x hx; simp only [List.nil_append, List.mem_append] at hx
              rcases hx with (hx | hx) | hx
              · exact k1 x hx
              · exact k2 x hx
              · exact k3 x hx)⟩
          · exact rd r hr)
      refine ⟨R, by simpa using run', sr, ?_⟩
      have := eqv_acc Acc.reverse.flatten L.flatten (by simpa using er) em
      simpa using this
  · intro Rs Acc len one rd ra
    rw [Erlang.lists.«rukeymergel/3».eq_def]
    match Rs with
    | [] =>
      simp only [List.map_nil]
      obtain ⟨R, run, sr, er⟩ := ih1 Acc [] (by simp at len one ⊢; omega) (by simpa using one) ra
        (by simp [RunsD])
      exact ⟨R, run, sr, by simpa using er⟩
    | [L] =>
      obtain ⟨nl, sl, kl⟩ := rd L (by simp)
      have rv := rev2 L []
      simp only [List.append_nil] at rv
      simp only [List.map_cons, List.map_nil, ← Term.list_nil, rv,
        Lynx.Except.ok_bind]
      obtain ⟨R, run, sr, er⟩ := ih1 (L.reverse :: Acc) [] (by simp at len ⊢; omega) (by simp)
        (by
          intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · exact ⟨by simpa using nl, SA_reverse.2 sl, fun x hx => kl x (by simpa using hx)⟩
          · exact ra r hr)
        (by simp [RunsD])
      refine ⟨R, by simpa using run, sr, er.trans ?_⟩
      simp only [List.reverse_nil, List.flatten_nil, List.nil_append, List.flatten_cons,
        List.reverse_cons, List.append_nil]
      exact Eqv.append (eqv_reverse sl.ne) (Eqv.refl _)
    | [r2, r1] =>
      obtain ⟨n1, s1, k1⟩ := rd r1 (by simp)
      obtain ⟨n2, s2, k2⟩ := rd r2 (by simp)
      obtain ⟨H2, T2, rfl⟩ := List.exists_cons_of_ne_nil n2
      obtain ⟨H1, T1, rfl⟩ := List.exists_cons_of_ne_nil n1
      have e2 := (k2 H2 (by simp)).1
      obtain ⟨M, run, sm, em⟩ := (rkm2 (I := I) (κ := κ) (2 * ((H1 :: T1).length + T2.length + 1) + 1)).1
        (H1 :: T1) H2 T2 [] (by omega) ⟨SA_nil, s1, s2, SD_nil, k1, k2, by simp, fun _ _ _ h => by simp at h,
          fun _ _ _ h => by simp at h, by simp⟩
      simp only [List.map_cons, List.map_nil, e2, run,
        Lynx.Except.ok_bind]
      obtain ⟨R, run', sr, er⟩ := ih2 [] (M :: Acc) (by simp at len ⊢; omega) (by simp)
        (by simp [RunsD]) (by
          intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · exact ⟨eqv_ne_nil em (by simp), sm, kd_of_eqv sm.ne em (by
              intro x hx; simp only [List.nil_append, List.append_nil, List.mem_append] at hx
              rcases hx with hx | hx; exact k1 x hx; exact k2 x hx)⟩
          · exact ra r hr)
      refine ⟨R, by simpa using run', sr, ?_⟩
      have := eqv_acc [] Acc.flatten (by simpa using er) em
      simpa using this
    | r3 :: r2 :: r1 :: L =>
      obtain ⟨_, s1, k1⟩ := rd r1 (by simp)
      obtain ⟨n2, s2, k2⟩ := rd r2 (by simp)
      obtain ⟨n3, s3, k3⟩ := rd r3 (by simp)
      obtain ⟨H2, T2, rfl⟩ := List.exists_cons_of_ne_nil n2
      obtain ⟨H3, T3, rfl⟩ := List.exists_cons_of_ne_nil n3
      have e2 := (k2 H2 (by simp)).1
      have e3 := (k3 H3 (by simp)).1
      obtain ⟨M, run, sm, em⟩ := (rkm3 (I := I) (κ := κ)
        (2 * (r1.length + T2.length + T3.length + 2) + 1)).1
        r1 H2 T2 H3 T3 [] (Term.list (Acc.map Term.list)) .nil (by omega)
        ⟨SA_nil, s1, s2, s3, k1, k2, k3, fun _ _ _ h => by simp at h,
          fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩
      simp only [List.map_cons, e2, e3, run, Lynx.Except.ok_bind]
      obtain ⟨R, run', sr, er⟩ := ih2 L (M :: Acc) (by simp at len ⊢; omega) (by simp only [List.length_cons]; omega)
        (fun r hr => rd r (by simp [hr])) (by
          intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · exact ⟨eqv_ne_nil em (by simp), sm, kd_of_eqv sm.ne em (by
              intro x hx; simp only [List.nil_append, List.mem_append] at hx
              rcases hx with (hx | hx) | hx
              · exact k1 x hx
              · exact k2 x hx
              · exact k3 x hx)⟩
          · exact ra r hr)
      refine ⟨R, by simpa using run', sr, ?_⟩
      have := eqv_acc L.reverse.flatten Acc.flatten (by simpa using er) em
      simpa using this

end

end Elixir.STTDescrProofsTest.USort

namespace Elixir.STTDescrProofsTest.USort
open Lynx

section
variable {κ : Term → Term}

/-- An element moved into the middle of a run, past keys it does not share. -/
theorem ins_mid {P A B L : List Term} {z : Term}
    (h : ∀ y ∈ A ++ B, Term.compare (Term.fuel (κ y) (κ z)) (κ y) (κ z) ≠ .eq) :
    Eqv κ (P ++ (A ++ z :: B) ++ L) (P ++ (A ++ B) ++ z :: L) := by
  have e1 := eqv_move (κ := κ) (A := A) (B := B ++ L) (x := z) (fun y hy => h y (by simp [hy]))
  have e2 := eqv_move (κ := κ) (A := A ++ B) (B := L) (x := z) h
  simp only [List.append_assoc] at e1 e2 ⊢
  exact (Eqv.refl P).append (e1.trans e2.symm)

theorem drop_at {P L : List Term} {y z : Term} (hy : y ∈ P) (e : Term.compare (Term.fuel (κ y) (κ z)) (κ y) (κ z) = .eq) :
    Eqv κ (P ++ L) (P ++ z :: L) := (eqv_drop hy e).symm

theorem not_islt {a b : Term} (h : ¬Term.compare (Term.fuel a b) a b = .lt) : ¬(Term.compare (Term.fuel a b) a b).isLT = true := by
  cases e : Term.compare (Term.fuel a b) a b <;> simp_all

theorem lt_swap_of {a b : Term} (e : ¬Term.compare (Term.fuel a b) a b = .eq) (l : ¬Term.compare (Term.fuel a b) a b = .lt) :
    Term.compare (Term.fuel b a) b a = .lt := by
  cases e' : Term.compare (Term.fuel a b) a b
  · exact absurd e' l
  · exact absurd e' e
  · exact c_lt_of_gt e'

theorem nil_cmp {R : List Term} : Term.compare (Term.fuel (Term.list R) .nil) (Term.list R) .nil = .eq ↔ R = [] := by
  cases R <;> simp

end

section
variable {I : Term} {κ : Term → Term}

theorem uks1_end (X Y : Term) (R : List Term) (Rs : List (List Term)) (sc : SD κ (Y :: X :: R))
    (kc : ∀ x ∈ Y :: X :: R, (KdK I κ) x) (rs : RunsD (κ := κ) (KdK I κ) Rs) :
    ∃ Res, Erlang.lists.«ukeysplit_1/8» I X (κ X) Y (κ Y) (Term.list []) (Term.list R)
      (Term.list (Rs.map Term.list)) = .ok (Term.list Res) ∧ SA κ Res ∧
      Eqv κ Res (Rs.reverse.flatten ++ (Y :: X :: R) ++ []) := by
  rw [Erlang.lists.«ukeysplit_1/8».eq_def]
  obtain ⟨Res, run, sr, er⟩ := (ukm_mergel (I := I) (κ := κ) (4 * (Rs.length + 2) + 1)).2
    ((Y :: X :: R) :: Rs) [] (by simp; omega) (by simp) (by
      intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact ⟨by simp, sc, kc⟩
      · exact rs r hr) (by simp [RunsA])
  exact ⟨Res, by simpa using run, sr, by simpa using er⟩

theorem uks11_end (X Y S : Term) (R : List Term) (Rs : List (List Term)) (sc : SD κ (Y :: X :: R))
    (kc : ∀ x ∈ Y :: X :: R, (KdK I κ) x) (ks : (KdK I κ) S) (rs : RunsD (κ := κ) (KdK I κ) Rs) :
    ∃ Res, Erlang.lists.«ukeysplit_1_1/10» I X (κ X) Y (κ Y) (Term.list []) (Term.list R)
      (Term.list (Rs.map Term.list)) S (κ S) = .ok (Term.list Res) ∧ SA κ Res ∧
      Eqv κ Res (Rs.reverse.flatten ++ (Y :: X :: R) ++ [S]) := by
  rw [Erlang.lists.«ukeysplit_1_1/10».eq_def]
  obtain ⟨Res, run, sr, er⟩ := (ukm_mergel (I := I) (κ := κ) (4 * (Rs.length + 3) + 1)).2
    ([S] :: (Y :: X :: R) :: Rs) [] (by simp; omega) (by simp) (by
      intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | hr
      · exact ⟨by simp, by simp [SD], by simpa using ks⟩
      · exact ⟨by simp, sc, kc⟩
      · exact rs r hr) (by simp [RunsA])
  exact ⟨Res, by simpa using run, sr, by simpa using er⟩

theorem uks1 (n : Nat) :
    (∀ X Y L R Rs, List.length L ≤ n → SD κ (Y :: X :: R) → (∀ x ∈ Y :: X :: R, (KdK I κ) x) →
      RunsD (κ := κ) (KdK I κ) Rs → (∀ x ∈ L, (KdK I κ) x) →
      ∃ Res, Erlang.lists.«ukeysplit_1/8» I X (κ X) Y (κ Y) (Term.list L) (Term.list R)
        (Term.list (Rs.map Term.list)) = .ok (Term.list Res) ∧ SA κ Res ∧
        Eqv κ Res (Rs.reverse.flatten ++ (Y :: X :: R) ++ L)) ∧
    (∀ X Y L R Rs S, List.length L ≤ n → SD κ (Y :: X :: R) → (∀ x ∈ Y :: X :: R, (KdK I κ) x) →
      Term.compare (Term.fuel (κ S) (κ X)) (κ S) (κ X) = .lt → (KdK I κ) S → RunsD (κ := κ) (KdK I κ) Rs → (∀ x ∈ L, (KdK I κ) x) →
      ∃ Res, Erlang.lists.«ukeysplit_1_1/10» I X (κ X) Y (κ Y) (Term.list L) (Term.list R)
        (Term.list (Rs.map Term.list)) S (κ S) = .ok (Term.list Res) ∧ SA κ Res ∧
        Eqv κ Res (Rs.reverse.flatten ++ (Y :: X :: R) ++ S :: L)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro X Y L R Rs len sc kc rs _
      cases L with
      | cons => simp at len
      | nil => exact uks1_end X Y R Rs sc kc rs
    · intro X Y L R Rs S len sc kc _ ks rs _
      cases L with
      | cons => simp at len
      | nil => exact uks11_end X Y S R Rs sc kc ks rs
  | succ n ih =>
  obtain ⟨ih1, ih2⟩ := ih
  refine ⟨?_, ?_⟩
  · intro X Y L R Rs len sc kc rs kl
    cases L with
    | nil => exact uks1_end X Y R Rs sc kc rs
    | cons Z L =>
    have kz := kl Z (by simp)
    have kl' : ∀ x ∈ L, (KdK I κ) x := fun x hx => kl x (by simp [hx])
    have len' : L.length ≤ n := by simp at len; omega
    have sc' := SD_cons.1 sc
    have yx : Term.compare (Term.fuel (κ X) (κ Y)) (κ X) (κ Y) = .lt := c_lt_of_gt (sc'.1 X (by simp))
    rw [Erlang.lists.«ukeysplit_1/8».eq_def]
    simp only [kz.1, Lynx.Except.ok_bind, eq_ok, lt_ok, g_if]
    by_cases e1 : Term.compare (Term.fuel (κ Y) (κ Z)) (κ Y) (κ Z) = .eq
    · simp only [e1, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih1 X Y L R Rs len' sc kc rs kl'
      have dd := drop_at (κ := κ) (P := Rs.reverse.flatten ++ Y :: X :: R) (L := L) (y := Y) (z := Z)
        (by simp) e1
      exact ⟨Res, run, sr, er.trans (by simpa using dd)⟩
    simp only [e1, ↓reduceIte]
    have zy : Term.compare (Term.fuel (κ Z) (κ Y)) (κ Z) (κ Y) ≠ .eq := fun e => e1 (c_eq_symm e)
    by_cases l1 : Term.compare (Term.fuel (κ Y) (κ Z)) (κ Y) (κ Z) = .lt
    · simp only [l1, Ordering.isLT_lt, ↓reduceIte]
      have gz := SD.gt_all sc (c_gt_of_lt l1)
      obtain ⟨Res, run, sr, er⟩ := ih1 Y Z L (X :: R) Rs len' (SD_cons.2 ⟨gz, sc⟩)
        (fun x hx => by simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact kz; exact kc x (by simpa using hx))
        rs kl'
      have := ins_mid (κ := κ) (P := Rs.reverse.flatten) (A := []) (B := Y :: X :: R) (L := L) (z := Z)
        (fun y hy => by have := gz y (by simpa using hy); rw [c_swap, this]; simp)
      exact ⟨Res, by simpa using run, sr, er.trans (by simpa using this)⟩
    have l1' := not_islt l1
    simp only [l1', Bool.false_eq_true, ↓reduceIte]
    have gzy := lt_swap_of e1 l1
    by_cases e2 : Term.compare (Term.fuel (κ X) (κ Z)) (κ X) (κ Z) = .eq
    · simp only [e2, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih1 X Y L R Rs len' sc kc rs kl'
      have dd := drop_at (κ := κ) (P := Rs.reverse.flatten ++ Y :: X :: R) (L := L) (y := X) (z := Z)
        (by simp) e2
      exact ⟨Res, run, sr, er.trans (by simpa using dd)⟩
    simp only [e2, ↓reduceIte]
    have sx := SD_cons.1 sc'.2
    by_cases l2 : Term.compare (Term.fuel (κ X) (κ Z)) (κ X) (κ Z) = .lt
    · simp only [l2, Ordering.isLT_lt, ↓reduceIte]
      have gzx := SD.gt_all sc'.2 (c_gt_of_lt l2)
      obtain ⟨Res, run, sr, er⟩ := ih1 Z Y L (X :: R) Rs len'
        (SD_cons.2 ⟨fun w hw => by
            simp only [List.mem_cons] at hw
            rcases hw with rfl | hw
            · exact c_gt_of_lt gzy
            · exact sc'.1 w (by simpa using hw), SD_cons.2 ⟨gzx, sc'.2⟩⟩)
        (fun x hx => by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · exact kc x (by simp)
          · exact kz
          · exact kc x (by simp [hx]))
        rs kl'
      have := ins_mid (κ := κ) (P := Rs.reverse.flatten) (A := [Y]) (B := X :: R) (L := L) (z := Z)
        (fun y hy => by
          simp only [List.cons_append, List.nil_append, List.mem_cons] at hy
          rcases hy with rfl | hy
          · intro e; exact zy (c_eq_symm e)
          · have := gzx y (by simpa using hy); rw [c_swap, this]; simp)
      exact ⟨Res, by simpa using run, sr, er.trans (by simpa using this)⟩
    have l2' := not_islt l2
    simp only [l2', Bool.false_eq_true, ↓reduceIte]
    have gzx := lt_swap_of e2 l2
    cases R with
    | nil =>
      simp only [Term.compare_self, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih1 X Y L [Z] Rs len'
        (by simp [SD]; exact ⟨⟨sc'.1 X (by simp), c_gt_of_lt (c_lt_trans gzx yx)⟩, c_gt_of_lt gzx⟩)
        (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact kc x (by simp)
          · exact kc x (by simp)
          · exact kz)
        rs kl'
      exact ⟨Res, by simpa using run, sr, by simpa using er⟩
    | cons r R =>
      have : ¬Term.compare (Term.fuel (Term.list (r :: R)) .nil) (Term.list (r :: R)) .nil = .eq := by simp
      simp only [this, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih2 X Y L (r :: R) Rs Z len' sc kc gzx kz rs kl'
      exact ⟨Res, run, sr, by simpa using er⟩
  · intro X Y L R Rs S len sc kc sx ks rs kl
    cases L with
    | nil => exact uks11_end X Y S R Rs sc kc ks rs
    | cons Z L =>
    have kz := kl Z (by simp)
    have kl' : ∀ x ∈ L, (KdK I κ) x := fun x hx => kl x (by simp [hx])
    have len' : L.length ≤ n := by simp at len; omega
    have sc' := SD_cons.1 sc
    have yx : Term.compare (Term.fuel (κ X) (κ Y)) (κ X) (κ Y) = .lt := c_lt_of_gt (sc'.1 X (by simp))
    have sy := c_lt_trans sx yx
    rw [Erlang.lists.«ukeysplit_1_1/10».eq_def]
    simp only [kz.1, Lynx.Except.ok_bind, eq_ok, lt_ok, g_if]
    by_cases e1 : Term.compare (Term.fuel (κ Y) (κ Z)) (κ Y) (κ Z) = .eq
    · simp only [e1, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih2 X Y L R Rs S len' sc kc sx ks rs kl'
      have dd := drop_at (κ := κ) (P := Rs.reverse.flatten ++ Y :: X :: R ++ [S]) (L := L) (y := Y)
        (z := Z) (by simp) e1
      exact ⟨Res, run, sr, er.trans (by simpa using dd)⟩
    simp only [e1, ↓reduceIte]
    have zy : Term.compare (Term.fuel (κ Z) (κ Y)) (κ Z) (κ Y) ≠ .eq := fun e => e1 (c_eq_symm e)
    by_cases l1 : Term.compare (Term.fuel (κ Y) (κ Z)) (κ Y) (κ Z) = .lt
    · simp only [l1, Ordering.isLT_lt, ↓reduceIte]
      have gz := SD.gt_all sc (c_gt_of_lt l1)
      obtain ⟨Res, run, sr, er⟩ := ih2 Y Z L (X :: R) Rs S len' (SD_cons.2 ⟨gz, sc⟩)
        (fun x hx => by simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact kz; exact kc x (by simpa using hx))
        sy ks rs kl'
      have := ins_mid (κ := κ) (P := Rs.reverse.flatten) (A := []) (B := Y :: X :: R ++ [S]) (L := L)
        (z := Z) (fun y hy => by
          simp only [List.nil_append, List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · have := gz y hy; rw [c_swap, this]; simp
          · rw [c_lt_trans sy l1]; simp)
      exact ⟨Res, by simpa using run, sr, er.trans (by simpa using this)⟩
    have l1' := not_islt l1
    simp only [l1', Bool.false_eq_true, ↓reduceIte]
    have gzy := lt_swap_of e1 l1
    by_cases e2 : Term.compare (Term.fuel (κ X) (κ Z)) (κ X) (κ Z) = .eq
    · simp only [e2, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih2 X Y L R Rs S len' sc kc sx ks rs kl'
      have dd := drop_at (κ := κ) (P := Rs.reverse.flatten ++ Y :: X :: R ++ [S]) (L := L) (y := X)
        (z := Z) (by simp) e2
      exact ⟨Res, run, sr, er.trans (by simpa using dd)⟩
    simp only [e2, ↓reduceIte]
    by_cases l2 : Term.compare (Term.fuel (κ X) (κ Z)) (κ X) (κ Z) = .lt
    · simp only [l2, Ordering.isLT_lt, ↓reduceIte]
      have gzx := SD.gt_all sc'.2 (c_gt_of_lt l2)
      obtain ⟨Res, run, sr, er⟩ := ih2 Z Y L (X :: R) Rs S len'
        (SD_cons.2 ⟨fun w hw => by
            simp only [List.mem_cons] at hw
            rcases hw with rfl | hw
            · exact c_gt_of_lt gzy
            · exact sc'.1 w (by simpa using hw), SD_cons.2 ⟨gzx, sc'.2⟩⟩)
        (fun x hx => by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · exact kc x (by simp)
          · exact kz
          · exact kc x (by simp [hx]))
        (c_lt_trans sx l2) ks rs kl'
      have := ins_mid (κ := κ) (P := Rs.reverse.flatten) (A := [Y]) (B := X :: R ++ [S]) (L := L) (z := Z)
        (fun y hy => by
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
            List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | hy | rfl
          · intro e; exact zy (c_eq_symm e)
          · rw [c_swap, gzx _ (by simp)]; simp
          · rw [c_swap, gzx y (by simp [hy])]; simp
          · rw [c_lt_trans sx l2]; simp)
      exact ⟨Res, by simpa using run, sr, er.trans (by simpa using this)⟩
    have l2' := not_islt l2
    simp only [l2', Bool.false_eq_true, ↓reduceIte]
    have rs' : RunsD (κ := κ) (KdK I κ) ((Y :: X :: R) :: Rs) := by
      intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact ⟨by simp, sc, kc⟩
      · exact rs r hr
    by_cases e3 : Term.compare (Term.fuel (κ S) (κ Z)) (κ S) (κ Z) = .eq
    · simp only [e3, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih2 X Y L R Rs S len' sc kc sx ks rs kl'
      have dd := drop_at (κ := κ) (P := Rs.reverse.flatten ++ Y :: X :: R ++ [S]) (L := L) (y := S)
        (z := Z) (by simp) e3
      exact ⟨Res, run, sr, er.trans (by simpa using dd)⟩
    simp only [e3, ↓reduceIte]
    by_cases l3 : Term.compare (Term.fuel (κ S) (κ Z)) (κ S) (κ Z) = .lt
    · simp only [l3, Ordering.isLT_lt, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih1 S Z L [] ((Y :: X :: R) :: Rs) len'
        (by simp [SD]; exact c_gt_of_lt l3)
        (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact kz; exact ks)
        rs' kl'
      have := ins_mid (κ := κ) (P := Rs.reverse.flatten ++ Y :: X :: R) (A := []) (B := [S]) (L := L)
        (z := Z) (fun y hy => by simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hy; subst hy; exact e3)
      exact ⟨Res, by simpa using run, sr, er.trans (by simpa using this)⟩
    have l3' := not_islt l3
    simp only [l3', Bool.false_eq_true, ↓reduceIte]
    have gzs := lt_swap_of e3 l3
    obtain ⟨Res, run, sr, er⟩ := ih1 Z S L [] ((Y :: X :: R) :: Rs) len'
      (by simp [SD]; exact c_gt_of_lt gzs)
      (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact ks; exact kz)
      rs' kl'
    exact ⟨Res, by simpa using run, sr, by simpa using er⟩

end

end Elixir.STTDescrProofsTest.USort

namespace Elixir.STTDescrProofsTest.USort
open Lynx

section
variable {I : Term} {κ : Term → Term}

theorem uks2 (n : Nat) : ∀ Y L R, List.length L ≤ n → SA κ (Y :: R) → R ≠ [] → (∀ x ∈ Y :: R, (KdK I κ) x) →
    (∀ x ∈ L, (KdK I κ) x) →
    ∃ Res, Erlang.lists.«ukeysplit_2/5» I Y (κ Y) (Term.list L) (Term.list R) = .ok (Term.list Res) ∧
      SA κ Res ∧ Eqv κ Res ((Y :: R) ++ L) := by
  induction n with
  | zero =>
    intro Y L R len sr _ _ _
    cases L with
    | cons => simp at len
    | nil =>
      rw [Erlang.lists.«ukeysplit_2/5».eq_def]
      exact ⟨Y :: R, by simp, sr, by simpa using Eqv.refl (Y :: R)⟩
  | succ n ih =>
  intro Y L R len sr rn kr kl
  cases L with
  | nil =>
    rw [Erlang.lists.«ukeysplit_2/5».eq_def]
    exact ⟨Y :: R, by simp, sr, by simpa using Eqv.refl (Y :: R)⟩
  | cons Z L =>
  have kz := kl Z (by simp)
  have kl' : ∀ x ∈ L, (KdK I κ) x := fun x hx => kl x (by simp [hx])
  have len' : L.length ≤ n := by simp at len; omega
  have sr' := SA_cons.1 sr
  rw [Erlang.lists.«ukeysplit_2/5».eq_def]
  simp only [kz.1, Lynx.Except.ok_bind, eq_ok, lt_ok, g_if]
  by_cases e1 : Term.compare (Term.fuel (κ Y) (κ Z)) (κ Y) (κ Z) = .eq
  · simp only [e1, ↓reduceIte]
    obtain ⟨Res, run, s, er⟩ := ih Y L R len' sr rn kr kl'
    have dd := drop_at (κ := κ) (P := Y :: R) (L := L) (y := Y) (z := Z) (by simp) e1
    exact ⟨Res, run, s, er.trans dd⟩
  simp only [e1, ↓reduceIte]
  by_cases l1 : Term.compare (Term.fuel (κ Y) (κ Z)) (κ Y) (κ Z) = .lt
  · simp only [l1, Ordering.isLT_lt, ↓reduceIte]
    have rv := rev2 R []
    simp only [List.append_nil] at rv
    simp only [rv, Lynx.Except.ok_bind]
    obtain ⟨Res, run, s, er⟩ := (uks1 (I := I) (κ := κ) L.length).1 Y Z L [] [R.reverse] (by omega)
      (by simp [SD]; exact c_gt_of_lt l1)
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl; exact kz; exact kr _ (by simp))
      (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr
        exact ⟨by simpa using rn, SD_reverse.2 sr'.2, fun x hx => kr x (by simp at hx; simp [hx])⟩)
      kl'
    refine ⟨Res, by simpa using run, s, er.trans ?_⟩
    -- rev R ++ [Z, Y] ++ L ≈ Y :: R ++ Z :: L
    have e2 := eqv_move (κ := κ) (A := R ++ [Z]) (B := L) (x := Y) (by
      intro y hy
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with hy | rfl
      · rw [c_swap, sr'.1 y hy]; simp
      · intro e; exact e1 (c_eq_symm e))
    have e3 := (eqv_reverse (κ := κ) (SA.ne sr'.2)).append (Eqv.refl (Z :: Y :: L))
    simp only [List.append_assoc, List.cons_append, List.nil_append] at e2 e3 ⊢
    simpa using e3.trans e2
  have zy := lt_swap_of e1 l1
  simp only [not_islt l1, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨Res, run, s, er⟩ := ih Z L (Y :: R) len' (SA_cons.2 ⟨SA.lt_all sr zy, sr⟩) (by simp)
    (fun x hx => by simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact kz; exact kr x (by simpa using hx))
    kl'
  have := eqv_move (κ := κ) (A := Y :: R) (B := L) (x := Z) (fun y hy => by
    have := SA.lt_all sr zy y hy; rw [c_swap, this]; simp)
  exact ⟨Res, by simpa using run, s, er.trans (by simpa using this.symm)⟩

theorem uksort1 (n : Nat) : ∀ X L, List.length L ≤ n → (KdK I κ) X → (∀ x ∈ L, (KdK I κ) x) →
    ∃ Res, Erlang.lists.«ukeysort_1/4» I X (κ X) (Term.list L) = .ok (Term.list Res) ∧
      SA κ Res ∧ Eqv κ Res (X :: L) := by
  induction n with
  | zero =>
    intro X L len _ _
    cases L with
    | cons => simp at len
    | nil =>
      rw [Erlang.lists.«ukeysort_1/4».eq_def]
      exact ⟨[X], by simp, by simp [SA], Eqv.refl _⟩
  | succ n ih =>
  intro X L len kx kl
  cases L with
  | nil =>
    rw [Erlang.lists.«ukeysort_1/4».eq_def]
    exact ⟨[X], by simp, by simp [SA], Eqv.refl _⟩
  | cons Z L =>
  have kz := kl Z (by simp)
  have kl' : ∀ x ∈ L, (KdK I κ) x := fun x hx => kl x (by simp [hx])
  rw [Erlang.lists.«ukeysort_1/4».eq_def]
  simp only [kz.1, Lynx.Except.ok_bind, eq_ok, lt_ok, g_if]
  by_cases e1 : Term.compare (Term.fuel (κ X) (κ Z)) (κ X) (κ Z) = .eq
  · simp only [e1, ↓reduceIte]
    obtain ⟨Res, run, s, er⟩ := ih X L (by simp at len; omega) kx kl'
    exact ⟨Res, run, s, er.trans (drop_at (P := [X]) (y := X) (by simp) e1)⟩
  simp only [e1, ↓reduceIte]
  have swap : Eqv κ ([Z, X] ++ L) (X :: Z :: L) := by
    have := eqv_move (κ := κ) (A := [X]) (B := L) (x := Z) (fun y hy => by
      simp at hy; subst hy; exact e1)
    simpa using this.symm
  by_cases l1 : Term.compare (Term.fuel (κ X) (κ Z)) (κ X) (κ Z) = .lt
  · simp only [l1, Ordering.isLT_lt, ↓reduceIte]
    obtain ⟨Res, run, s, er⟩ := (uks1 (I := I) (κ := κ) L.length).1 X Z L [] [] (by omega)
      (by simp [SD]; exact c_gt_of_lt l1)
      (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact kz; exact kx)
      (by simp [RunsD]) kl'
    exact ⟨Res, by simpa using run, s, er.trans (by simpa using swap)⟩
  have zx := lt_swap_of e1 l1
  simp only [not_islt l1, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨Res, run, s, er⟩ := uks2 (I := I) (κ := κ) L.length Z L [X] (by omega)
    (by simp [SA]; exact zx) (by simp)
    (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact kz; exact kx)
    kl'
  exact ⟨Res, by simpa using run, s, er.trans (by simpa using swap)⟩

end

end Elixir.STTDescrProofsTest.USort

namespace Elixir.STTDescrProofsTest.USort
open Lynx

section
variable {κ : Term → Term}

theorem eqv_perm {A B : List Term} (p : A.Perm B)
    (h : A.Pairwise fun a b => Term.compare (Term.fuel (κ a) (κ b)) (κ a) (κ b) ≠ .eq) : Eqv κ A B := by
  induction p with
  | nil => exact Eqv.refl _
  | cons x _ ih => exact Eqv.cons x (ih (List.pairwise_cons.1 h).2)
  | swap x y l =>
    have hyx : Term.compare (Term.fuel (κ y) (κ x)) (κ y) (κ x) ≠ .eq := (List.pairwise_cons.1 h).1 x (by simp)
    have := eqv_move (κ := κ) (A := [y]) (B := l) (x := x) (by simpa using hyx)
    simpa using this
  | trans p1 _ ih1 ih2 =>
    exact (ih1 h).trans (ih2 ((p1.pairwise_iff fun e => fun e' => e (c_eq_symm e')).1 h))

end

section
variable {κ : Term → Term}

theorem and_tt : Erlang.erlang.«and/2» (.atom "true") (.atom "true") = .ok (.atom "true") := by
  simp [Erlang.erlang.«and/2»]

theorem small2 {a b : Term} (h : Term.compare (Term.fuel (κ a) (κ b)) (κ a) (κ b) = .lt) : SA κ [a, b] := by
  simp [SA, h]

theorem small3 {a b c : Term} (h1 : Term.compare (Term.fuel (κ a) (κ b)) (κ a) (κ b) = .lt) (h2 : Term.compare (Term.fuel (κ b) (κ c)) (κ b) (κ c) = .lt) :
    SA κ [a, b, c] := by
  simp [SA, h1, h2, c_lt_trans h1 h2]

/-- `lists:ukeysort/2` returns the strictly key-sorted list of the first element of each key. -/
theorem ukeysort_spec (i : Int) (hi : 0 < i) (L : List Term) (kl : ∀ x ∈ L, KdK (.integer i) κ x) :
    ∃ R, Erlang.lists.«ukeysort/2» (.integer i) (Term.list L) = .ok (Term.list R) ∧ SA κ R ∧
      Eqv κ R L := by
  rw [Erlang.lists.«ukeysort/2».eq_def]
  simp only [Erlang.erlang.«>/2_integers», hi, ↓reduceIte, Lynx.Except.ok_bind, Term.true, and_tt,
    Lynx.Except.guard_ok]
  match L with
  | [] => exact ⟨[], by simp, by simp, Eqv.refl _⟩
  | [x] => exact ⟨[x], by simp, by simp [SA], Eqv.refl _⟩
  | X :: Y :: T =>
  have kx := kl X (by simp)
  have ky := kl Y (by simp)
  have kt : ∀ x ∈ T, KdK (.integer i) κ x := fun x hx => kl x (by simp [hx])
  simp only [kx.1, ky.1, Lynx.Except.ok_bind, eq_ok, lt_ok, le_ok, g_if]
  by_cases e : Term.compare (Term.fuel (κ X) (κ Y)) (κ X) (κ Y) = .eq
  · simp only [e, ↓reduceIte]
    obtain ⟨R, run, s, er⟩ := uksort1 (I := .integer i) (κ := κ) T.length X T (by omega) kx kt
    exact ⟨R, run, s, er.trans (drop_at (P := [X]) (y := X) (by simp) e)⟩
  simp only [e, ↓reduceIte]
  by_cases l : Term.compare (Term.fuel (κ X) (κ Y)) (κ X) (κ Y) = .lt
  · simp only [l, Ordering.isLT_lt, ↓reduceIte]
    match T with
    | [] => exact ⟨[X, Y], by simp, small2 l, Eqv.refl _⟩
    | [Z] =>
      have kz := (kl Z (by simp)).1
      simp only [kz, Lynx.Except.ok_bind]
      by_cases e2 : Term.compare (Term.fuel (κ Y) (κ Z)) (κ Y) (κ Z) = .eq
      · simp only [e2, ↓reduceIte]
        exact ⟨[X, Y], by simp, small2 l, drop_at (P := [X, Y]) (L := []) (y := Y) (by simp) e2⟩
      simp only [e2, ↓reduceIte]
      by_cases l2 : Term.compare (Term.fuel (κ Y) (κ Z)) (κ Y) (κ Z) = .lt
      · simp only [l2, Ordering.isLT_lt, ↓reduceIte]
        exact ⟨[X, Y, Z], by simp, small3 l l2, Eqv.refl _⟩
      simp only [not_islt l2, Bool.false_eq_true, ↓reduceIte]
      have zy := lt_swap_of e2 l2
      by_cases e3 : Term.compare (Term.fuel (κ Z) (κ X)) (κ Z) (κ X) = .eq
      · simp only [e3, ↓reduceIte]
        exact ⟨[X, Y], by simp, small2 l,
          drop_at (P := [X, Y]) (L := []) (y := X) (by simp) (c_eq_symm e3)⟩
      simp only [e3, ↓reduceIte]
      have e3' : Term.compare (Term.fuel (κ X) (κ Z)) (κ X) (κ Z) ≠ .eq := fun h => e3 (c_eq_symm h)
      by_cases l3 : (Term.compare (Term.fuel (κ X) (κ Z)) (κ X) (κ Z)).isLE = true
      · simp only [l3, ↓reduceIte]
        have xz := le_ne_lt l3 e3'
        have s := small3 xz zy
        exact ⟨[X, Z, Y], by simp, s, eqv_perm (.cons X (.swap Y Z [])) s.ne⟩
      simp only [l3, Bool.false_eq_true, ↓reduceIte]
      have s := small3 (not_le_lt l3) l
      exact ⟨[Z, X, Y], by simp, s, eqv_perm (List.perm_append_singleton Z [X, Y]).symm s.ne⟩
    | Z :: W :: T' =>
      simp only []
      obtain ⟨R, run, s, er⟩ := (uks1 (I := .integer i) (κ := κ) (T'.length + 2)).1 X Y (Z :: W :: T') []
        [] (by simp) (by simp [SD]; exact c_gt_of_lt l)
        (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact ky; exact kx)
        (by simp [RunsD]) kt
      have := eqv_move (κ := κ) (A := [Y]) (B := Z :: W :: T') (x := X)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact fun h => e (c_eq_symm h))
      exact ⟨R, by simpa using run, s, er.trans (by simpa using this)⟩
  simp only [not_islt l, Bool.false_eq_true, ↓reduceIte]
  have yx := lt_swap_of e l
  have swap : ∀ T, Eqv κ (Y :: X :: T) (X :: Y :: T) := fun T => by
    have := eqv_move (κ := κ) (A := [Y]) (B := T) (x := X)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact fun h => e (c_eq_symm h))
    simpa using this
  match T with
  | [] => exact ⟨[Y, X], by simp, small2 yx, swap []⟩
  | [Z] =>
    have kz := (kl Z (by simp)).1
    simp only [kz, Lynx.Except.ok_bind]
    by_cases e2 : Term.compare (Term.fuel (κ X) (κ Z)) (κ X) (κ Z) = .eq
    · simp only [e2, ↓reduceIte]
      exact ⟨[Y, X], by simp, small2 yx,
        (swap []).trans (drop_at (P := [X, Y]) (L := []) (y := X) (by simp) e2)⟩
    simp only [e2, ↓reduceIte]
    by_cases l2 : Term.compare (Term.fuel (κ X) (κ Z)) (κ X) (κ Z) = .lt
    · simp only [l2, Ordering.isLT_lt, ↓reduceIte]
      exact ⟨[Y, X, Z], by simp, small3 yx l2, swap [Z]⟩
    simp only [not_islt l2, Bool.false_eq_true, ↓reduceIte]
    have zx := lt_swap_of e2 l2
    by_cases e3 : Term.compare (Term.fuel (κ Y) (κ Z)) (κ Y) (κ Z) = .eq
    · simp only [e3, ↓reduceIte]
      exact ⟨[Y, X], by simp, small2 yx,
        (swap []).trans (drop_at (P := [X, Y]) (L := []) (y := Y) (by simp) e3)⟩
    simp only [e3, ↓reduceIte]
    by_cases l3 : (Term.compare (Term.fuel (κ Y) (κ Z)) (κ Y) (κ Z)).isLE = true
    · simp only [l3, ↓reduceIte]
      have s := small3 (le_ne_lt l3 e3) zx
      exact ⟨[Y, Z, X], by simp, s, eqv_perm (List.perm_append_singleton X [Y, Z]) s.ne⟩
    simp only [l3, Bool.false_eq_true, ↓reduceIte]
    have s := small3 (not_le_lt l3) yx
    exact ⟨[Z, Y, X], by simp, s, eqv_perm (List.reverse_perm [X, Y, Z]) s.ne⟩
  | Z :: W :: T' =>
    simp only []
    obtain ⟨R, run, s, er⟩ := uks2 (I := .integer i) (κ := κ) (T'.length + 2) Y (Z :: W :: T') [X]
      (by simp) (small2 yx) (by simp)
      (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact ky; exact kx)
      kt
    exact ⟨R, by simpa using run, s, er.trans (by simpa using swap (Z :: W :: T'))⟩

end

end Elixir.STTDescrProofsTest.USort

namespace Elixir.STTDescrProofsTest.USort
open Lynx

/-- Elements of `usort/1` never equal a cons, the head sentinel of `umergel/3`. -/
def KdU (x : Term) : Prop := ∀ a b, Term.compare (Term.fuel x (.cons a b)) x (.cons a b) ≠ .eq

theorem um2 (n : Nat) :
    (∀ T1 T2 M H2 HdM, List.length T1 + List.length T2 + 1 ≤ n → Pre (fun x : Term => x) KdU M T1 (H2 :: T2) [] →
      HdOK (fun x : Term => x) M HdM (H2 :: T2) →
      ∃ R, Erlang.lists.«umerge2_1/5» (Term.list T1) (Term.list T2) (Term.list M) HdM H2 =
        .ok (Term.list R) ∧ Res (fun x : Term => x) M T1 (H2 :: T2) [] R) ∧
    (∀ T1 H1 T2 M, List.length T1 + 1 + List.length T2 ≤ n → Pre (fun x : Term => x) KdU M (H1 :: T1) T2 [] →
      (∀ y ∈ T2, Above (fun x : Term => x) M y) →
      ∃ R, Erlang.lists.«umerge2_2/4» (Term.list T1) (Term.list T2) (Term.list M) H1 =
        .ok (Term.list R) ∧ Res (fun x : Term => x) M (H1 :: T1) T2 [] R) := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ _ h => by omega, fun _ _ _ _ h => by omega⟩
  | succ n ih =>
  constructor
  · intro T1 T2 M H2 HdM len p hd
    have u2 := up_split hd (by simp) (p.ub H2 (by simp))
    cases T1 with
    | nil =>
      rw [Erlang.lists.«umerge2_1/5».eq_def]
      simp only [eq_ok, g_if]
      by_cases c2 : Term.compare (Term.fuel H2 HdM) H2 HdM = .eq
      · obtain ⟨p', ab, tr⟩ := dropB p (u2.1 c2)
        refine ⟨_, by simp only [c2, ite_true, rev2], tr _ (res_congr (by simp) (res_fin p'.sm p'.sb ab))⟩
      · obtain ⟨p', tr⟩ := pushB p (u2.2 c2) (by simp) (by simp)
        refine ⟨_, by simpa [c2] using rev2 T2 (H2 :: M), tr _ (res_congr (by simp)
          (res_fin p'.sm p'.sb fun y hy => above_cons (u2.2 c2) ((SA_cons.1 p.sb).1 y hy)))⟩
    | cons H1 T1 =>
      rw [Erlang.lists.«umerge2_1/5».eq_def]
      simp only [le_ok, eq_ok, g_if]
      by_cases c1 : (Term.compare (Term.fuel H1 H2) H1 H2).isLE = true
      · simp only [c1, ↓reduceIte]
        obtain ⟨p', tr⟩ := pushA p (by simpa using c1) (by simp)
        obtain ⟨R, run, res⟩ := ih.1 T1 T2 (H1 :: M) H2 H1 (by simp at len; omega) p' hd_self
        exact ⟨R, by simpa using run, tr R res⟩
      · simp only [c1, Bool.false_eq_true, ↓reduceIte]
        have c1' := not_le_lt c1
        by_cases c2 : Term.compare (Term.fuel H2 HdM) H2 HdM = .eq
        · simp only [c2, ↓reduceIte]
          obtain ⟨p', ab, tr⟩ := dropB p (u2.1 c2)
          obtain ⟨R, run, res⟩ := ih.2 T1 H1 T2 M (by simp at len; omega) p' ab
          exact ⟨R, run, tr R res⟩
        · simp only [c2, ↓reduceIte]
          obtain ⟨p', tr⟩ := pushB p (u2.2 c2) (by simpa using c1') (by simp)
          obtain ⟨R, run, res⟩ := ih.2 T1 H1 T2 (H2 :: M) (by simp at len; omega) p'
            (fun y hy => above_cons (u2.2 c2) ((SA_cons.1 p.sb).1 y hy))
          exact ⟨R, by simpa using run, tr R res⟩
  · intro T1 H1 T2 M len p ab
    cases T2 with
    | nil =>
      rw [Erlang.lists.«umerge2_2/4».eq_def]
      obtain ⟨p', tr⟩ := pushA p (by simp) (by simp)
      refine ⟨_, by simpa using rev2 T1 (H1 :: M), tr _ (res_fin p'.sm p'.sa p'.ua)⟩
    | cons H2 T2 =>
      rw [Erlang.lists.«umerge2_2/4».eq_def]
      simp only [le_ok, g_if]
      by_cases c1 : (Term.compare (Term.fuel H1 H2) H1 H2).isLE = true
      · simp only [c1, ↓reduceIte]
        obtain ⟨p', tr⟩ := pushA p (by simpa using c1) (by simp)
        obtain ⟨R, run, res⟩ := ih.1 T1 T2 (H1 :: M) H2 H1 (by simp at len; omega) p' hd_self
        exact ⟨R, by simpa using run, tr R res⟩
      · simp only [c1, Bool.false_eq_true, ↓reduceIte]
        have hx := ab H2 (by simp)
        obtain ⟨p', tr⟩ := pushB p hx (by simpa using not_le_lt c1) (by simp)
        obtain ⟨R, run, res⟩ := ih.2 T1 H1 T2 (H2 :: M) (by simp at len; omega) p'
          (fun y hy => above_cons hx ((SA_cons.1 p.sb).1 y hy))
        exact ⟨R, by simpa using run, tr R res⟩

theorem um3 (n : Nat) :
    (∀ T1 T2 T3 M H2 H3 HdM, List.length T1 + List.length T2 + List.length T3 + 2 ≤ n →
      (Pre (fun x : Term => x) KdU) M T1 (H2 :: T2) (H3 :: T3) → HdOK (fun x : Term => x) M HdM (H2 :: T2 ++ H3 :: T3) →
      ∃ R, Erlang.lists.«umerge3_1/7» (Term.list T1) HdM (Term.list T2) H2 (Term.list M)
        (Term.list T3) H3 = .ok (Term.list R) ∧ Res (fun x : Term => x) M T1 (H2 :: T2) (H3 :: T3) R) ∧
    (∀ H1 T1 T2 H3 T3 M HdM, List.length T1 + List.length T2 + List.length T3 + 2 ≤ n →
      (Pre (fun x : Term => x) KdU) M (H1 :: T1) T2 (H3 :: T3) → (∀ y ∈ T2, Above (fun x : Term => x) M y) → HdOK (fun x : Term => x) M HdM (H3 :: T3) →
      ∃ R, Erlang.lists.«umerge3_2/7» (Term.list T1) H1 (Term.list T2) HdM (Term.list M)
        (Term.list T3) H3 = .ok (Term.list R) ∧ Res (fun x : Term => x) M (H1 :: T1) T2 (H3 :: T3) R) ∧
    (∀ H1 T1 H2 T2 T3 M, List.length T1 + List.length T2 + List.length T3 + 2 ≤ n →
      (Pre (fun x : Term => x) KdU) M (H1 :: T1) (H2 :: T2) T3 → (∀ y ∈ H2 :: T2, Above (fun x : Term => x) M y) → (∀ y ∈ T3, Above (fun x : Term => x) M y) →
      (Term.compare (Term.fuel H1 H2) H1 H2).isLE →
      ∃ R, Erlang.lists.«umerge3_12_3/6» (Term.list T1) H1 (Term.list T2) H2
        (Term.list M) (Term.list T3) = .ok (Term.list R) ∧ Res (fun x : Term => x) M (H1 :: T1) (H2 :: T2) T3 R) ∧
    (∀ H1 T1 H2 T2 T3 M, List.length T1 + List.length T2 + List.length T3 + 2 ≤ n →
      (Pre (fun x : Term => x) KdU) M (H1 :: T1) (H2 :: T2) T3 → (∀ y ∈ H2 :: T2, Above (fun x : Term => x) M y) → (∀ y ∈ T3, Above (fun x : Term => x) M y) →
      Term.compare (Term.fuel H2 H1) H2 H1 = .lt →
      ∃ R, Erlang.lists.«umerge3_21_3/6» (Term.list T1) H1 (Term.list T2) H2
        (Term.list M) (Term.list T3) = .ok (Term.list R) ∧ Res (fun x : Term => x) M (H1 :: T1) (H2 :: T2) T3 R) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  | succ n ih =>
  obtain ⟨ih1, ih2, ih12, ih21⟩ := ih
  have m2 := um2 n
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- ukeymerge3_1
    intro T1 T2 T3 M H2 H3 HdM len p hd
    have u2 := up_split hd (by simp) (p.ub H2 (by simp))
    have u3 := up_split hd (by simp) (p.uc H3 (by simp))
    rw [Erlang.lists.«umerge3_1/7».eq_def]
    cases T1 with
    | nil =>
      simp only [le_ok, eq_ok, g_if]
      by_cases c2 : Term.compare (Term.fuel H2 HdM) H2 HdM = .eq
      · simp only [c2, ↓reduceIte]
        obtain ⟨p', ab, tr⟩ := dropB p (u2.1 c2)
        obtain ⟨R, run, res⟩ := m2.1 T2 T3 M H3 HdM (by simp at len; omega) (pre_BC p' ab)
          (hd_sub hd fun a ha => List.mem_append_right _ ha)
        exact ⟨R, run, tr R (res_congr (by simp) res)⟩
      simp only [c2, ↓reduceIte]
      have a2 := u2.2 c2
      by_cases c23 : (Term.compare (Term.fuel H2 H3) H2 H3).isLE = true
      · simp only [c23, ↓reduceIte]
        obtain ⟨p', tr⟩ := pushB p a2 (by simp) (by simpa using c23)
        obtain ⟨R, run, res⟩ := m2.1 T2 T3 (H2 :: M) H3 H2 (by simp at len; omega)
          (pre_BC p' (above_tail p.sb a2)) hd_self
        exact ⟨R, by simpa using run, tr R (res_congr (by simp) res)⟩
      simp only [c23, Bool.false_eq_true, ↓reduceIte]
      have c32 := not_le_lt c23
      by_cases c3 : Term.compare (Term.fuel H3 HdM) H3 HdM = .eq
      · simp only [c3, ↓reduceIte]
        obtain ⟨p', ac, tr⟩ := dropC p (u3.1 c3)
        obtain ⟨R, run, res⟩ := m2.2 T2 H2 T3 M (by simp at len; omega)
          (pre_BC p' (above_all p.sb a2)) ac
        exact ⟨R, run, tr R (res_congr (by simp) res)⟩
      simp only [c3, ↓reduceIte]
      have a3 := u3.2 c3
      obtain ⟨p', tr⟩ := pushC p a3 (by simp) (by simpa using c32)
      obtain ⟨R, run, res⟩ := m2.2 T2 H2 T3 (H3 :: M) (by simp at len; omega)
        (pre_BC p' (above_all p.sb (above_cons a3 c32))) (above_tail p.sc a3)
      exact ⟨R, by simpa using run, tr R (res_congr (by simp) res)⟩
    | cons H1 T1 =>
      have a1 := p.ua H1 (by simp)
      simp only [le_ok, eq_ok, g_if]
      by_cases c12 : (Term.compare (Term.fuel H1 H2) H1 H2).isLE = true
      · simp only [c12, ↓reduceIte]
        by_cases c13 : (Term.compare (Term.fuel H1 H3) H1 H3).isLE = true
        · simp only [c13, ↓reduceIte]
          obtain ⟨p', tr⟩ := pushA p (by simpa using c12) (by simpa using c13)
          obtain ⟨R, run, res⟩ := ih1 T1 T2 T3 (H1 :: M) H2 H3 H1 (by simp at len; omega) p' hd_self
          exact ⟨R, by simpa using run, tr R res⟩
        simp only [c13, Bool.false_eq_true, ↓reduceIte]
        have c31 := not_le_lt c13
        have b2 : ∀ y ∈ H2 :: T2, Above (fun x : Term => x) M y := above_all p.sb (by
          cases e : Term.compare (Term.fuel H1 H2) H1 H2
          · exact above_lt a1 e
          · exact fun m hm => c_lt_eq (a1 m hm) e
          · simp [e] at c12)
        by_cases c3 : Term.compare (Term.fuel H3 HdM) H3 HdM = .eq
        · simp only [c3, ↓reduceIte]
          obtain ⟨p', ac, tr⟩ := dropC p (u3.1 c3)
          obtain ⟨R, run, res⟩ := ih12 H1 T1 H2 T2 T3 M (by simp at len; omega) p' b2 ac c12
          exact ⟨R, run, tr R res⟩
        simp only [c3, ↓reduceIte]
        have a3 := u3.2 c3
        obtain ⟨p', tr⟩ := pushC p a3 (by simpa using c31) (by simpa using c_lt_le c31 c12)
        obtain ⟨R, run, res⟩ := ih12 H1 T1 H2 T2 T3 (H3 :: M) (by simp at len; omega) p'
          (above_all p.sb (above_cons a3 (c_lt_le c31 c12))) (above_tail p.sc a3) c12
        exact ⟨R, by simpa using run, tr R res⟩
      simp only [c12, Bool.false_eq_true, ↓reduceIte]
      have c21 := not_le_lt c12
      by_cases c2 : Term.compare (Term.fuel H2 HdM) H2 HdM = .eq
      · simp only [c2, ↓reduceIte]
        obtain ⟨p', ab, tr⟩ := dropB p (u2.1 c2)
        obtain ⟨R, run, res⟩ := ih2 H1 T1 T2 H3 T3 M H2 (by simp at len; omega) p' ab
          (by obtain ⟨m, M', hM, hm⟩ := u2.1 c2; subst hM; exact hm)
        exact ⟨R, run, tr R res⟩
      simp only [c2, ↓reduceIte]
      have a2 := u2.2 c2
      by_cases c23 : (Term.compare (Term.fuel H2 H3) H2 H3).isLE = true
      · simp only [c23, ↓reduceIte]
        obtain ⟨p', tr⟩ := pushB p a2 (by simpa using c21) (by simpa using c23)
        obtain ⟨R, run, res⟩ := ih2 H1 T1 T2 H3 T3 (H2 :: M) H2
          (by simp at len; omega) p' (above_tail p.sb a2) hd_self
        exact ⟨R, by simpa using run, tr R res⟩
      simp only [c23, Bool.false_eq_true, ↓reduceIte]
      have c32 := not_le_lt c23
      by_cases c3 : Term.compare (Term.fuel H3 HdM) H3 HdM = .eq
      · simp only [c3, ↓reduceIte]
        obtain ⟨p', ac, tr⟩ := dropC p (u3.1 c3)
        obtain ⟨R, run, res⟩ := ih21 H1 T1 H2 T2 T3 M (by simp at len; omega) p'
          (above_all p.sb a2) ac c21
        exact ⟨R, run, tr R res⟩
      simp only [c3, ↓reduceIte]
      have a3 := u3.2 c3
      obtain ⟨p', tr⟩ := pushC p a3 (by simpa using c_lt_trans c32 c21) (by simpa using c32)
      obtain ⟨R, run, res⟩ := ih21 H1 T1 H2 T2 T3 (H3 :: M) (by simp at len; omega) p'
        (above_all p.sb (above_cons a3 c32)) (above_tail p.sc a3) c21
      exact ⟨R, by simpa using run, tr R res⟩
  · -- ukeymerge3_2
    intro H1 T1 T2 H3 T3 M HdM len p ab hd
    have u3 := up_split hd (by simp) (p.uc H3 (by simp))
    have a1 := p.ua H1 (by simp)
    rw [Erlang.lists.«umerge3_2/7».eq_def]
    cases T2 with
    | nil =>
      simp only [le_ok, eq_ok, g_if]
      by_cases c13 : (Term.compare (Term.fuel H1 H3) H1 H3).isLE = true
      · simp only [c13, ↓reduceIte]
        obtain ⟨p', tr⟩ := pushA p (by simp) (by simpa using c13)
        obtain ⟨R, run, res⟩ := m2.1 T1 T3 (H1 :: M) H3 H1 (by simp at len; omega) (pre_AC p') hd_self
        exact ⟨R, by simpa using run, tr R (res_congr (by simp) res)⟩
      simp only [c13, Bool.false_eq_true, ↓reduceIte]
      have c31 := not_le_lt c13
      by_cases c3 : Term.compare (Term.fuel H3 HdM) H3 HdM = .eq
      · simp only [c3, ↓reduceIte]
        obtain ⟨p', ac, tr⟩ := dropC p (u3.1 c3)
        obtain ⟨R, run, res⟩ := m2.2 T1 H1 T3 M (by simp at len; omega) (pre_AC p') ac
        exact ⟨R, run, tr R (res_congr (by simp) res)⟩
      simp only [c3, ↓reduceIte]
      have a3 := u3.2 c3
      obtain ⟨p', tr⟩ := pushC p a3 (by simpa using c31) (by simp)
      obtain ⟨R, run, res⟩ := m2.2 T1 H1 T3 (H3 :: M) (by simp at len; omega) (pre_AC p')
        (above_tail p.sc a3)
      exact ⟨R, by simpa using run, tr R (res_congr (by simp) res)⟩
    | cons H2 T2 =>
      have a2 := ab H2 (by simp)
      simp only [le_ok, eq_ok, g_if]
      by_cases c12 : (Term.compare (Term.fuel H1 H2) H1 H2).isLE = true
      · simp only [c12, ↓reduceIte]
        by_cases c13 : (Term.compare (Term.fuel H1 H3) H1 H3).isLE = true
        · simp only [c13, ↓reduceIte]
          obtain ⟨p', tr⟩ := pushA p (by simpa using c12) (by simpa using c13)
          obtain ⟨R, run, res⟩ := ih1 T1 T2 T3 (H1 :: M) H2 H3 H1
            (by simp at len; omega) p' hd_self
          exact ⟨R, by simpa using run, tr R res⟩
        simp only [c13, Bool.false_eq_true, ↓reduceIte]
        have c31 := not_le_lt c13
        by_cases c3 : Term.compare (Term.fuel H3 HdM) H3 HdM = .eq
        · simp only [c3, ↓reduceIte]
          obtain ⟨p', ac, tr⟩ := dropC p (u3.1 c3)
          obtain ⟨R, run, res⟩ := ih12 H1 T1 H2 T2 T3 M (by simp at len; omega) p' ab ac c12
          exact ⟨R, run, tr R res⟩
        simp only [c3, ↓reduceIte]
        have a3 := u3.2 c3
        obtain ⟨p', tr⟩ := pushC p a3 (by simpa using c31) (by simpa using c_lt_le c31 c12)
        obtain ⟨R, run, res⟩ := ih12 H1 T1 H2 T2 T3 (H3 :: M) (by simp at len; omega) p'
          (above_all p.sb (above_cons a3 (c_lt_le c31 c12))) (above_tail p.sc a3) c12
        exact ⟨R, by simpa using run, tr R res⟩
      simp only [c12, Bool.false_eq_true, ↓reduceIte]
      have c21 := not_le_lt c12
      by_cases c23 : (Term.compare (Term.fuel H2 H3) H2 H3).isLE = true
      · simp only [c23, ↓reduceIte]
        obtain ⟨p', tr⟩ := pushB p a2 (by simpa using c21) (by simpa using c23)
        obtain ⟨R, run, res⟩ := ih2 H1 T1 T2 H3 T3 (H2 :: M) H2 (by simp at len; omega) p'
          (above_tail p.sb a2) hd_self
        exact ⟨R, by simpa using run, tr R res⟩
      simp only [c23, Bool.false_eq_true, ↓reduceIte]
      have c32 := not_le_lt c23
      by_cases c3 : Term.compare (Term.fuel H3 HdM) H3 HdM = .eq
      · simp only [c3, ↓reduceIte]
        obtain ⟨p', ac, tr⟩ := dropC p (u3.1 c3)
        obtain ⟨R, run, res⟩ := ih21 H1 T1 H2 T2 T3 M (by simp at len; omega) p' ab ac c21
        exact ⟨R, run, tr R res⟩
      simp only [c3, ↓reduceIte]
      have a3 := u3.2 c3
      obtain ⟨p', tr⟩ := pushC p a3 (by simpa using c_lt_trans c32 c21) (by simpa using c32)
      obtain ⟨R, run, res⟩ := ih21 H1 T1 H2 T2 T3 (H3 :: M) (by simp at len; omega) p'
        (above_all p.sb (above_cons a3 c32)) (above_tail p.sc a3) c21
      exact ⟨R, by simpa using run, tr R res⟩
  · -- ukeymerge3_12_3
    intro H1 T1 H2 T2 T3 M len p ab ac c12
    rw [Erlang.lists.«umerge3_12_3/6».eq_def]
    cases T3 with
    | nil =>
      simp only []
      obtain ⟨p', tr⟩ := pushA p (by simpa using c12) (by simp)
      obtain ⟨R, run, res⟩ := m2.1 T1 T2 (H1 :: M) H2 H1 (by simp at len; omega) p' hd_self
      exact ⟨R, by simpa using run, tr R res⟩
    | cons H3 T3 =>
      simp only [le_ok, g_if]
      by_cases c13 : (Term.compare (Term.fuel H1 H3) H1 H3).isLE = true
      · simp only [c13, ↓reduceIte]
        obtain ⟨p', tr⟩ := pushA p (by simpa using c12) (by simpa using c13)
        obtain ⟨R, run, res⟩ := ih1 T1 T2 T3 (H1 :: M) H2 H3 H1
          (by simp at len; omega) p' hd_self
        exact ⟨R, by simpa using run, tr R res⟩
      simp only [c13, Bool.false_eq_true, ↓reduceIte]
      have c31 := not_le_lt c13
      have a3 := ac H3 (by simp)
      obtain ⟨p', tr⟩ := pushC p a3 (by simpa using c31) (by simpa using c_lt_le c31 c12)
      obtain ⟨R, run, res⟩ := ih12 H1 T1 H2 T2 T3 (H3 :: M) (by simp at len; omega) p'
        (above_all p.sb (above_cons a3 (c_lt_le c31 c12))) (above_tail p.sc a3) c12
      exact ⟨R, by simpa using run, tr R res⟩
  · -- ukeymerge3_21_3
    intro H1 T1 H2 T2 T3 M len p ab ac c21
    have a2 := ab H2 (by simp)
    rw [Erlang.lists.«umerge3_21_3/6».eq_def]
    cases T3 with
    | nil =>
      simp only []
      obtain ⟨p', tr⟩ := pushB p a2 (by simpa using c21) (by simp)
      obtain ⟨R, run, res⟩ := m2.2 T1 H1 T2 (H2 :: M) (by simp at len; omega) p'
        (above_tail p.sb a2)
      exact ⟨R, by simpa using run, tr R res⟩
    | cons H3 T3 =>
      simp only [le_ok, g_if]
      by_cases c23 : (Term.compare (Term.fuel H2 H3) H2 H3).isLE = true
      · simp only [c23, ↓reduceIte]
        obtain ⟨p', tr⟩ := pushB p a2 (by simpa using c21) (by simpa using c23)
        obtain ⟨R, run, res⟩ := ih2 H1 T1 T2 H3 T3 (H2 :: M) H2
          (by simp at len; omega) p' (above_tail p.sb a2) hd_self
        exact ⟨R, by simpa using run, tr R res⟩
      simp only [c23, Bool.false_eq_true, ↓reduceIte]
      have c32 := not_le_lt c23
      have a3 := ac H3 (by simp)
      obtain ⟨p', tr⟩ := pushC p a3 (by simpa using c_lt_trans c32 c21) (by simpa using c32)
      obtain ⟨R, run, res⟩ := ih21 H1 T1 H2 T2 T3 (H3 :: M) (by simp at len; omega) p'
        (above_all p.sb (above_cons a3 c32)) (above_tail p.sc a3) c21
      exact ⟨R, by simpa using run, tr R res⟩


end Elixir.STTDescrProofsTest.USort

namespace Elixir.STTDescrProofsTest.USort
open Lynx

theorem rm2 (n : Nat) :
    (∀ T1 H2 T2 M, 2 * (List.length T1 + List.length T2 + 1) + 1 ≤ n → (PreD (fun x : Term => x) KdU) M T1 (H2 :: T2) [] →
      ∃ R, Erlang.lists.«rumerge2_1/4» (Term.list T1) (Term.list T2) (Term.list M) H2 =
        .ok (Term.list R) ∧ ResD (fun x : Term => x) M T1 (H2 :: T2) [] R) ∧
    (∀ H1 T1 H2M T2 M, 2 * (List.length T1 + List.length T2 + 2) ≤ n → (PreD (fun x : Term => x) KdU) M (H1 :: T1) (H2M :: T2) [] →
      (Term.compare (Term.fuel H1 H2M) H1 H2M).isLE = true →
      ∃ R, Erlang.lists.«rumerge2_2/5» (Term.list T1) (Term.list T2) (Term.list M) H2M H1 = .ok (Term.list R) ∧ ResD (fun x : Term => x) M (H1 :: T1) (H2M :: T2) [] R) := by
  induction n with
  | zero => refine ⟨?_, ?_⟩ <;> intros <;> omega
  | succ n ih =>
  obtain ⟨ih1, ih2⟩ := ih
  refine ⟨?_, ?_⟩
  · intro T1 H2 T2 M len p
    rw [Erlang.lists.«rumerge2_1/4».eq_def]
    cases T1 with
    | nil =>
      obtain ⟨p', tr⟩ := pushDB p (by simp) (by simp)
      exact ⟨_, by simpa using rev2 T2 (H2 :: M), tr _ (resD_congr (by simp) (resD_fin p'.sm p'.sb p'.ub))⟩
    | cons H1 T1 =>
      simp only [le_ok, g_if]
      by_cases c12 : (Term.compare (Term.fuel H1 H2) H1 H2).isLE = true
      · simp only [c12, ↓reduceIte]
        exact ih2 H1 T1 H2 T2 M (by simp at len; omega) p c12
      simp only [c12, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨p', tr⟩ := pushDA p (by simpa using not_le_lt c12) (by simp)
      obtain ⟨R, run, res⟩ := ih1 T1 H2 T2 (H1 :: M) (by simp at len; omega) p'
      exact ⟨R, by simpa using run, tr R res⟩
  · intro H1 T1 H2M T2 M len p c1
    rw [Erlang.lists.«rumerge2_2/5».eq_def]
    cases T2 with
    | nil =>
      simp only [eq_ok, g_if]
      by_cases e : Term.compare (Term.fuel H1 H2M) H1 H2M = .eq
      · simp only [e, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := dropDB p (a := H1) (by simp) e
        obtain ⟨p2, tr2⟩ := pushDA p1 (by simp) (by simp)
        exact ⟨_, by simpa using rev2 T1 (H1 :: M), tr1 _ (tr2 _ (resD_fin p2.sm p2.sa p2.ua))⟩
      simp only [e, ↓reduceIte]
      obtain ⟨p1, tr1⟩ := pushDB p (by simpa using le_ne_lt c1 e) (by simp)
      obtain ⟨p2, tr2⟩ := pushDA p1 (by simp) (by simp)
      exact ⟨_, by simpa using rev2 T1 (H1 :: H2M :: M),
        tr1 _ (tr2 _ (resD_fin p2.sm p2.sa p2.ua))⟩
    | cons H2 T2 =>
      have s2 := sd_head p.sb
      simp only [le_ok, eq_ok, g_if]
      by_cases c12 : (Term.compare (Term.fuel H1 H2) H1 H2).isLE = true
      · simp only [c12, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := pushDB p (by simpa using c_le_lt c12 s2) (by simp)
        obtain ⟨R, run, res⟩ := ih2 H1 T1 H2 T2 (H2M :: M) (by simp at len; omega) p1 c12
        exact ⟨R, by simpa using run, tr1 R res⟩
      simp only [c12, Bool.false_eq_true, ↓reduceIte]
      have c21 := not_le_lt c12
      by_cases e : Term.compare (Term.fuel H1 H2M) H1 H2M = .eq
      · simp only [e, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := dropDB p (a := H1) (by simp) e
        obtain ⟨p2, tr2⟩ := pushDA p1 (by simpa using c21) (by simp)
        obtain ⟨R, run, res⟩ := ih1 T1 H2 T2 (H1 :: M) (by simp at len; omega) p2
        exact ⟨R, by simpa using run, tr1 R (tr2 R res)⟩
      simp only [e, ↓reduceIte]
      obtain ⟨p1, tr1⟩ := pushDB p (by simpa using le_ne_lt c1 e) (by simp)
      obtain ⟨p2, tr2⟩ := pushDA p1 (by simpa using c21) (by simp)
      obtain ⟨R, run, res⟩ := ih1 T1 H2 T2 (H1 :: H2M :: M) (by simp at len; omega) p2
      exact ⟨R, by simpa using run, tr1 R (tr2 R res)⟩

theorem rm3 (n : Nat) :
    (∀ T1 H2 T2 H3 T3 M, 2 * (List.length T1 + List.length T2 + List.length T3 + 2) + 1 ≤ n →
      (PreD (fun x : Term => x) KdU) M T1 (H2 :: T2) (H3 :: T3) →
      ∃ R, Erlang.lists.«rumerge3_1/6» (Term.list T1) (Term.list T2) H2 (Term.list M)
        (Term.list T3) H3 = .ok (Term.list R) ∧ ResD (fun x : Term => x) M T1 (H2 :: T2) (H3 :: T3) R) ∧
    (∀ H1 T1 H2M T2 H3 T3 M, 2 * (List.length T1 + List.length T2 + List.length T3 + 3) ≤ n →
      (PreD (fun x : Term => x) KdU) M (H1 :: T1) (H2M :: T2) (H3 :: T3) → (Term.compare (Term.fuel H1 H2M) H1 H2M).isLE = true →
      Term.compare (Term.fuel H3 H2M) H3 H2M = .lt →
      ∃ R, Erlang.lists.«rumerge3_2/7» (Term.list T1) (Term.list T2) H2M
        (Term.list M) (Term.list T3) H3 H1 = .ok (Term.list R) ∧
        ResD (fun x : Term => x) M (H1 :: T1) (H2M :: T2) (H3 :: T3) R) ∧
    (∀ H1 T1 H2 T2 H3M T3 M, 2 * (List.length T1 + List.length T2 + List.length T3 + 3) ≤ n →
      (PreD (fun x : Term => x) KdU) M (H1 :: T1) (H2 :: T2) (H3M :: T3) → (Term.compare (Term.fuel H1 H2) H1 H2).isLE = true →
      (Term.compare (Term.fuel H2 H3M) H2 H3M).isLE = true →
      ∃ R, Erlang.lists.«rumerge3_12_3/7» (Term.list T1) (Term.list T2) H2
        (Term.list M) (Term.list T3) H3M H1 = .ok (Term.list R) ∧
        ResD (fun x : Term => x) M (H1 :: T1) (H2 :: T2) (H3M :: T3) R) ∧
    (∀ H1 T1 H2 T2 H3M T3 M, 2 * (List.length T1 + List.length T2 + List.length T3 + 3) ≤ n →
      (PreD (fun x : Term => x) KdU) M (H1 :: T1) (H2 :: T2) (H3M :: T3) → Term.compare (Term.fuel H2 H1) H2 H1 = .lt →
      (Term.compare (Term.fuel H1 H3M) H1 H3M).isLE = true →
      ∃ R, Erlang.lists.«rumerge3_21_3/7» (Term.list T1) (Term.list T2) H2
        (Term.list M) (Term.list T3) H3M H1 = .ok (Term.list R) ∧
        ResD (fun x : Term => x) M (H1 :: T1) (H2 :: T2) (H3M :: T3) R) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  | succ n ih =>
  obtain ⟨ih1, ih2, ih12, ih21⟩ := ih
  have m2 := rm2 n
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- rukeymerge3_1
    intro T1 H2 T2 H3 T3 M len p
    rw [Erlang.lists.«rumerge3_1/6».eq_def]
    cases T1 with
    | nil =>
      simp only [le_ok, g_if]
      by_cases c23 : (Term.compare (Term.fuel H2 H3) H2 H3).isLE = true
      · simp only [c23, ↓reduceIte]
        obtain ⟨R, run, res⟩ := m2.2 H2 T2 H3 T3 M (by simp at len; omega) (preD_BC p) c23
        exact ⟨R, run, resD_congr (by simp) res⟩
      simp only [c23, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨p1, tr1⟩ := pushDB p (by simp) (by simpa using not_le_lt c23)
      obtain ⟨R, run, res⟩ := m2.1 T2 H3 T3 (H2 :: M) (by simp at len; omega) (preD_BC p1)
      exact ⟨R, by simpa using run, tr1 R (resD_congr (by simp) res)⟩
    | cons H1 T1 =>
      simp only [le_ok, g_if]
      by_cases c12 : (Term.compare (Term.fuel H1 H2) H1 H2).isLE = true
      · simp only [c12, ↓reduceIte]
        by_cases c23 : (Term.compare (Term.fuel H2 H3) H2 H3).isLE = true
        · simp only [c23, ↓reduceIte]
          exact ih12 H1 T1 H2 T2 H3 T3 M (by simp at len; omega) p c12 c23
        simp only [c23, Bool.false_eq_true, ↓reduceIte]
        exact ih2 H1 T1 H2 T2 H3 T3 M (by simp at len; omega) p c12 (not_le_lt c23)
      simp only [c12, Bool.false_eq_true, ↓reduceIte]
      by_cases c13 : (Term.compare (Term.fuel H1 H3) H1 H3).isLE = true
      · simp only [c13, ↓reduceIte]
        exact ih21 H1 T1 H2 T2 H3 T3 M (by simp at len; omega) p (not_le_lt c12) c13
      simp only [c13, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨p1, tr1⟩ := pushDA p (by simpa using not_le_lt c12) (by simpa using not_le_lt c13)
      obtain ⟨R, run, res⟩ := ih1 T1 H2 T2 H3 T3 (H1 :: M) (by simp at len; omega) p1
      exact ⟨R, by simpa using run, tr1 R res⟩
  · -- rukeymerge3_2
    intro H1 T1 H2M T2 H3 T3 M len p c1 c3
    rw [Erlang.lists.«rumerge3_2/7».eq_def]
    cases T2 with
    | nil =>
      simp only [le_ok, eq_ok, g_if]
      by_cases e : Term.compare (Term.fuel H1 H2M) H1 H2M = .eq
      · simp only [e, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := dropDB p (a := H1) (by simp) e
        obtain ⟨p2, tr2⟩ := pushDA p1 (by simp) (by simpa using c_lt_eq c3 (c_eq_symm e))
        obtain ⟨R, run, res⟩ := m2.1 T1 H3 T3 (H1 :: M) (by simp at len; omega) (preD_AC p2)
        exact ⟨R, by simpa using run, tr1 R (tr2 R (resD_congr (by simp) res))⟩
      simp only [e, ↓reduceIte]
      have l12 := le_ne_lt c1 e
      obtain ⟨p1, tr1⟩ := pushDB p (by simpa using l12) (by simpa using c3)
      by_cases c13 : (Term.compare (Term.fuel H1 H3) H1 H3).isLE = true
      · simp only [c13, ↓reduceIte]
        obtain ⟨R, run, res⟩ := m2.2 H1 T1 H3 T3 (H2M :: M) (by simp at len; omega) (preD_AC p1) c13
        exact ⟨R, by simpa using run, tr1 R (resD_congr (by simp) res)⟩
      simp only [c13, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨p2, tr2⟩ := pushDA p1 (by simp) (by simpa using not_le_lt c13)
      obtain ⟨R, run, res⟩ := m2.1 T1 H3 T3 (H1 :: H2M :: M) (by simp at len; omega) (preD_AC p2)
      exact ⟨R, by simpa using run, tr1 R (tr2 R (resD_congr (by simp) res))⟩
    | cons H2 T2 =>
      have s2 := sd_head p.sb
      simp only [le_ok, eq_ok, g_if]
      by_cases c12 : (Term.compare (Term.fuel H1 H2) H1 H2).isLE = true
      · simp only [c12, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := pushDB p (by simpa using c_le_lt c12 s2) (by simpa using c3)
        by_cases c23 : (Term.compare (Term.fuel H2 H3) H2 H3).isLE = true
        · simp only [c23, ↓reduceIte]
          obtain ⟨R, run, res⟩ := ih12 H1 T1 H2 T2 H3 T3 (H2M :: M) (by simp at len; omega) p1 c12 c23
          exact ⟨R, by simpa using run, tr1 R res⟩
        simp only [c23, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨R, run, res⟩ := ih2 H1 T1 H2 T2 H3 T3 (H2M :: M) (by simp at len; omega) p1 c12
          (not_le_lt c23)
        exact ⟨R, by simpa using run, tr1 R res⟩
      simp only [c12, Bool.false_eq_true, ↓reduceIte]
      have c21 := not_le_lt c12
      by_cases e : Term.compare (Term.fuel H1 H2M) H1 H2M = .eq
      · simp only [e, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := dropDB p (a := H1) (by simp) e
        obtain ⟨p2, tr2⟩ := pushDA p1 (by simpa using c21) (by simpa using c_lt_eq c3 (c_eq_symm e))
        obtain ⟨R, run, res⟩ := ih1 T1 H2 T2 H3 T3 (H1 :: M) (by simp at len; omega) p2
        exact ⟨R, by simpa using run, tr1 R (tr2 R res)⟩
      simp only [e, ↓reduceIte]
      have l12 := le_ne_lt c1 e
      obtain ⟨p1, tr1⟩ := pushDB p (by simpa using l12) (by simpa using c3)
      by_cases c13 : (Term.compare (Term.fuel H1 H3) H1 H3).isLE = true
      · simp only [c13, ↓reduceIte]
        obtain ⟨R, run, res⟩ := ih21 H1 T1 H2 T2 H3 T3 (H2M :: M) (by simp at len; omega) p1 c21 c13
        exact ⟨R, by simpa using run, tr1 R res⟩
      simp only [c13, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨p2, tr2⟩ := pushDA p1 (by simpa using c21) (by simpa using not_le_lt c13)
      obtain ⟨R, run, res⟩ := ih1 T1 H2 T2 H3 T3 (H1 :: H2M :: M)
        (by simp at len; omega) p2
      exact ⟨R, by simpa using run, tr1 R (tr2 R res)⟩
  · -- rukeymerge3_12_3
    intro H1 T1 H2 T2 H3M T3 M len p c12 c23
    rw [Erlang.lists.«rumerge3_12_3/7».eq_def]
    cases T3 with
    | nil =>
      simp only [eq_ok, g_if]
      by_cases e : Term.compare (Term.fuel H2 H3M) H2 H3M = .eq
      · simp only [e, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := dropDC p (a := H2) (by simp) e
        obtain ⟨R, run, res⟩ := m2.2 H1 T1 H2 T2 M (by simp at len; omega) p1 c12
        exact ⟨R, run, tr1 R res⟩
      simp only [e, ↓reduceIte]
      have l23 := le_ne_lt c23 e
      obtain ⟨p1, tr1⟩ := pushDC p (by simpa using c_le_lt c12 l23) (by simpa using l23)
      obtain ⟨R, run, res⟩ := m2.2 H1 T1 H2 T2 (H3M :: M) (by simp at len; omega) p1 c12
      exact ⟨R, by simpa using run, tr1 R res⟩
    | cons H3 T3 =>
      have s3 := sd_head p.sc
      simp only [le_ok, eq_ok, g_if]
      by_cases c23' : (Term.compare (Term.fuel H2 H3) H2 H3).isLE = true
      · simp only [c23', ↓reduceIte]
        have l23 := c_le_lt c23' s3
        obtain ⟨p1, tr1⟩ := pushDC p (by simpa using c_le_lt c12 l23) (by simpa using l23)
        obtain ⟨R, run, res⟩ := ih12 H1 T1 H2 T2 H3 T3 (H3M :: M) (by simp at len; omega) p1 c12 c23'
        exact ⟨R, by simpa using run, tr1 R res⟩
      simp only [c23', Bool.false_eq_true, ↓reduceIte]
      have c32 := not_le_lt c23'
      by_cases e : Term.compare (Term.fuel H2 H3M) H2 H3M = .eq
      · simp only [e, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := dropDC p (a := H2) (by simp) e
        obtain ⟨R, run, res⟩ := ih2 H1 T1 H2 T2 H3 T3 M (by simp at len; omega) p1 c12 c32
        exact ⟨R, run, tr1 R res⟩
      simp only [e, ↓reduceIte]
      have l23 := le_ne_lt c23 e
      obtain ⟨p1, tr1⟩ := pushDC p (by simpa using c_le_lt c12 l23) (by simpa using l23)
      obtain ⟨R, run, res⟩ := ih2 H1 T1 H2 T2 H3 T3 (H3M :: M) (by simp at len; omega) p1 c12 c32
      exact ⟨R, by simpa using run, tr1 R res⟩
  · -- rukeymerge3_21_3
    intro H1 T1 H2 T2 H3M T3 M len p c21 c13
    rw [Erlang.lists.«rumerge3_21_3/7».eq_def]
    cases T3 with
    | nil =>
      simp only [eq_ok, g_if]
      by_cases e : Term.compare (Term.fuel H1 H3M) H1 H3M = .eq
      · simp only [e, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := dropDC p (a := H1) (by simp) e
        obtain ⟨p2, tr2⟩ := pushDA p1 (by simpa using c21) (by simp)
        obtain ⟨R, run, res⟩ := m2.1 T1 H2 T2 (H1 :: M) (by simp at len; omega) p2
        exact ⟨R, by simpa using run, tr1 R (tr2 R res)⟩
      simp only [e, ↓reduceIte]
      have l13 := le_ne_lt c13 e
      obtain ⟨p1, tr1⟩ := pushDC p (by simpa using l13) (by simpa using c_lt_trans c21 l13)
      obtain ⟨p2, tr2⟩ := pushDA p1 (by simpa using c21) (by simp)
      obtain ⟨R, run, res⟩ := m2.1 T1 H2 T2 (H1 :: H3M :: M) (by simp at len; omega) p2
      exact ⟨R, by simpa using run, tr1 R (tr2 R res)⟩
    | cons H3 T3 =>
      have s3 := sd_head p.sc
      simp only [le_ok, eq_ok, g_if]
      by_cases c13' : (Term.compare (Term.fuel H1 H3) H1 H3).isLE = true
      · simp only [c13', ↓reduceIte]
        have l13 := c_le_lt c13' s3
        obtain ⟨p1, tr1⟩ := pushDC p (by simpa using l13) (by simpa using c_lt_trans c21 l13)
        obtain ⟨R, run, res⟩ := ih21 H1 T1 H2 T2 H3 T3 (H3M :: M) (by simp at len; omega) p1 c21 c13'
        exact ⟨R, by simpa using run, tr1 R res⟩
      simp only [c13', Bool.false_eq_true, ↓reduceIte]
      have c31 := not_le_lt c13'
      by_cases e : Term.compare (Term.fuel H1 H3M) H1 H3M = .eq
      · simp only [e, ↓reduceIte]
        obtain ⟨p1, tr1⟩ := dropDC p (a := H1) (by simp) e
        obtain ⟨p2, tr2⟩ := pushDA p1 (by simpa using c21) (by simpa using c31)
        obtain ⟨R, run, res⟩ := ih1 T1 H2 T2 H3 T3 (H1 :: M) (by simp at len; omega) p2
        exact ⟨R, by simpa using run, tr1 R (tr2 R res)⟩
      simp only [e, ↓reduceIte]
      have l13 := le_ne_lt c13 e
      obtain ⟨p1, tr1⟩ := pushDC p (by simpa using l13) (by simpa using c_lt_trans c21 l13)
      obtain ⟨p2, tr2⟩ := pushDA p1 (by simpa using c21) (by simpa using c31)
      obtain ⟨R, run, res⟩ := ih1 T1 H2 T2 H3 T3 (H1 :: H3M :: M)
        (by simp at len; omega) p2
      exact ⟨R, by simpa using run, tr1 R (tr2 R res)⟩


end Elixir.STTDescrProofsTest.USort

namespace Elixir.STTDescrProofsTest.USort
open Lynx

section
variable {κ : Term → Term} {Kd : Term → Prop}

theorem pre_nil {A B C : List Term} (sa : SA κ A) (sb : SA κ B) (sc : SA κ C) (ka : ∀ x ∈ A, Kd x)
    (kb : ∀ x ∈ B, Kd x) (kc : ∀ x ∈ C, Kd x) : Pre κ Kd [] A B C :=
  ⟨SD_nil, sa, sb, sc, ka, kb, kc, fun _ _ _ h => by simp at h,
    fun _ _ => Or.inl fun _ h => by simp at h, fun _ _ => Or.inl fun _ h => by simp at h⟩

theorem preD_nil {A B C : List Term} (sa : SD κ A) (sb : SD κ B) (sc : SD κ C) (ka : ∀ x ∈ A, Kd x)
    (kb : ∀ x ∈ B, Kd x) (kc : ∀ x ∈ C, Kd x) : PreD κ Kd [] A B C :=
  ⟨SA_nil, sa, sb, sc, ka, kb, kc, fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h,
    fun _ _ _ h => by simp at h⟩

/-- A merge of nonempty keyed sources from an empty accumulator is a descending run. -/
theorem run_of_res {A B C R : List Term} (r : Res κ [] A B C R) (ne : A ++ B ++ C ≠ [])
    (k : ∀ x ∈ A ++ B ++ C, Kd x) : R ≠ [] ∧ SD κ R ∧ ∀ x ∈ R, Kd x :=
  ⟨eqv_ne_nil r.2 (by simpa using ne), r.1, kd_of_eqv r.1.ne r.2 (by simpa using k)⟩

theorem run_of_resD {A B C R : List Term} (r : ResD κ [] A B C R) (ne : A ++ B ++ C ≠ [])
    (k : ∀ x ∈ A ++ B ++ C, Kd x) : R ≠ [] ∧ SA κ R ∧ ∀ x ∈ R, Kd x :=
  ⟨eqv_ne_nil r.2 (by simpa using ne), r.1, kd_of_eqv r.1.ne r.2 (by simpa using k)⟩

theorem runsA_cons {r : List Term} {Rs : List (List Term)} (h : r ≠ [] ∧ SA κ r ∧ ∀ x ∈ r, Kd x)
    (hs : RunsA (κ := κ) Kd Rs) : RunsA (κ := κ) Kd (r :: Rs) := by
  intro r' hr; simp only [List.mem_cons] at hr; rcases hr with rfl | hr; exact h; exact hs r' hr

theorem runsD_cons {r : List Term} {Rs : List (List Term)} (h : r ≠ [] ∧ SD κ r ∧ ∀ x ∈ r, Kd x)
    (hs : RunsD (κ := κ) Kd Rs) : RunsD (κ := κ) Kd (r :: Rs) := by
  intro r' hr; simp only [List.mem_cons] at hr; rcases hr with rfl | hr; exact h; exact hs r' hr

end

/-- The run order of `umergel/3` and `rumergel/3`. -/
def modeT (asc : Bool) : Term := if asc then .atom "asc" else .atom "desc"

/-- Contents of a `umergel/3` state: in ascending mode runs come oldest first and the
accumulator newest first; in descending mode the other way around. -/
def ucontent (asc : Bool) (Rs Acc : List (List Term)) : List Term :=
  if asc then Acc.reverse.flatten ++ Rs.flatten else Rs.reverse.flatten ++ Acc.flatten

def rcontent (asc : Bool) (Rs Acc : List (List Term)) : List Term :=
  if asc then Rs.reverse.flatten ++ Acc.flatten else Acc.reverse.flatten ++ Rs.flatten

theorem kdu_cons {S : List Term} {a b : Term} (k : ∀ x ∈ S, KdU x) :
    ∀ x ∈ S, Term.compare (Term.fuel ((fun x : Term => x) x) (.cons a b)) ((fun x : Term => x) x) (.cons a b) ≠ .eq := fun x hx => k x hx a b

theorem um_mergel (n : Nat) :
    (∀ asc Rs Acc, 4 * (List.length Rs + List.length Acc) + 2 * min (List.length Acc) 1 ≤ n →
      1 ≤ List.length Rs + List.length Acc → RunsA (κ := (fun x : Term => x)) KdU Rs → RunsD (κ := (fun x : Term => x)) KdU Acc →
      ∃ R, Erlang.lists.«umergel/3» (Term.list (Rs.map Term.list)) (Term.list (Acc.map Term.list))
        (modeT asc) = .ok (Term.list R) ∧ SA (fun x : Term => x) R ∧ Eqv (fun x : Term => x) R (ucontent asc Rs Acc)) ∧
    (∀ asc Rs Acc, 4 * (List.length Rs + List.length Acc) + 2 * min (List.length Acc) 1 + 1 ≤ n →
      1 ≤ List.length Rs + List.length Acc → RunsD (κ := (fun x : Term => x)) KdU Rs → RunsA (κ := (fun x : Term => x)) KdU Acc →
      ∃ R, Erlang.lists.«rumergel/3» (Term.list (Rs.map Term.list)) (Term.list (Acc.map Term.list))
        (modeT asc) = .ok (Term.list R) ∧ SA (fun x : Term => x) R ∧ Eqv (fun x : Term => x) R (rcontent asc Rs Acc)) := by
  induction n with
  | zero => refine ⟨?_, ?_⟩ <;> intros <;> omega
  | succ n ih =>
  obtain ⟨ih1, ih2⟩ := ih
  refine ⟨?_, ?_⟩
  · intro asc Rs Acc len one ra rd
    rw [Erlang.lists.«umergel/3».eq_def]
    match Rs with
    | [] =>
      cases Acc with
      | nil => simp at one
      | cons A Acc =>
      obtain ⟨na, _, _⟩ := rd A (by simp)
      obtain ⟨a, A', rfl⟩ := List.exists_cons_of_ne_nil na
      simp only [List.map_nil, List.map_cons]
      obtain ⟨R, run, sr, er⟩ := ih2 asc ((a :: A') :: Acc) [] (by simp at len ⊢; omega) (by simp) rd
        (by simp [RunsA])
      refine ⟨R, by simpa using run, sr, ?_⟩
      cases asc <;> simpa [ucontent, rcontent] using er
    | [L] =>
      obtain ⟨nl, sl, kl⟩ := ra L (by simp)
      obtain ⟨h, t, rfl⟩ := List.exists_cons_of_ne_nil nl
      cases Acc with
      | nil =>
        refine ⟨h :: t, by simp, sl, ?_⟩
        cases asc <;> simpa [ucontent] using Eqv.refl (κ := (fun x : Term => x)) (h :: t)
      | cons A Acc =>
        obtain ⟨na, _, _⟩ := rd A (by simp)
        obtain ⟨a, A', rfl⟩ := List.exists_cons_of_ne_nil na
        have rv := rev2 (h :: t) []
        simp only [List.append_nil] at rv
        simp only [List.map_nil, List.map_cons]
        simp only [← Term.list_cons, rv, Lynx.Except.ok_bind]
        obtain ⟨R, run, sr, er⟩ := ih2 asc ((h :: t).reverse :: (a :: A') :: Acc) []
          (by simp at len ⊢; omega) (by simp)
          (runsD_cons ⟨by simp, SD_reverse.2 sl, fun x hx => kl x (List.mem_reverse.1 hx)⟩ rd)
          (by simp [RunsA])
        refine ⟨R, by simpa using run, sr, er.trans ?_⟩
        have rv' := eqv_reverse (κ := (fun x : Term => x)) sl.ne
        rw [List.reverse_cons] at rv'
        cases asc
        · simp only [rcontent, ucontent, Bool.false_eq_true, ↓reduceIte, List.reverse_nil,
            List.flatten_nil, List.nil_append, List.flatten_cons, List.reverse_cons,
            List.append_nil]
          exact Eqv.append rv' (Eqv.refl _)
        · simp only [rcontent, ucontent, ↓reduceIte, List.reverse_cons, List.flatten_append,
            List.flatten_cons, List.flatten_nil, List.append_nil,
            List.append_assoc]
          exact Eqv.append (Eqv.refl _) (Eqv.append (Eqv.refl _) rv')
    | [r1, r2] =>
      obtain ⟨n1, s1, k1⟩ := ra r1 (by simp)
      obtain ⟨n2, s2, k2⟩ := ra r2 (by simp)
      obtain ⟨h1, t1, rfl⟩ := List.exists_cons_of_ne_nil n1
      obtain ⟨h2, t2, rfl⟩ := List.exists_cons_of_ne_nil n2
      cases asc
      · simp only [modeT, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
        obtain ⟨M, run, res⟩ := (um2 (t2.length + 1 + (h1 :: t1).length)).2 t2 h2 (h1 :: t1) [] (by simp)
          (pre_nil s2 s1 SA_nil k2 k1 (by simp)) (fun _ _ _ h => by simp at h)
        obtain ⟨mn, sm, km⟩ := run_of_res res (by simp) (by
          intro x hx; simp only [List.append_nil, List.mem_append] at hx
          rcases hx with hx | hx; exact k2 x hx; exact k1 x hx)
        simp only [← Term.list_cons, run, Lynx.Except.ok_bind]
        obtain ⟨R, run', sr, er⟩ := ih1 false [] (M :: Acc) (by simp at len ⊢; omega) (by simp)
          (by simp [RunsA]) (runsD_cons ⟨mn, sm, km⟩ rd)
        refine ⟨R, by simpa [modeT] using run', sr, ?_⟩
        have := eqv_acc [] Acc.flatten (by simpa [ucontent] using er) res.2
        simpa [ucontent] using this
      · simp only [modeT, ↓reduceIte, List.map_cons, List.map_nil]
        obtain ⟨M, run, res⟩ := (um2 (t1.length + 1 + (h2 :: t2).length)).2 t1 h1 (h2 :: t2) [] (by simp)
          (pre_nil s1 s2 SA_nil k1 k2 (by simp)) (fun _ _ _ h => by simp at h)
        obtain ⟨mn, sm, km⟩ := run_of_res res (by simp) (by
          intro x hx; simp only [List.append_nil, List.mem_append] at hx
          rcases hx with hx | hx; exact k1 x hx; exact k2 x hx)
        simp only [← Term.list_cons, run, Lynx.Except.ok_bind]
        obtain ⟨R, run', sr, er⟩ := ih1 true [] (M :: Acc) (by simp at len ⊢; omega) (by simp)
          (by simp [RunsA]) (runsD_cons ⟨mn, sm, km⟩ rd)
        refine ⟨R, by simpa [modeT] using run', sr, ?_⟩
        have := eqv_acc Acc.reverse.flatten [] (by simpa [ucontent] using er) res.2
        simpa [ucontent] using this
    | r1 :: r2 :: r3 :: L =>
      obtain ⟨n1, s1, k1⟩ := ra r1 (by simp)
      obtain ⟨n2, s2, k2⟩ := ra r2 (by simp)
      obtain ⟨n3, s3, k3⟩ := ra r3 (by simp)
      have rl : RunsA (κ := (fun x : Term => x)) KdU L := fun r hr => ra r (by simp [hr])
      obtain ⟨h1, t1, rfl⟩ := List.exists_cons_of_ne_nil n1
      obtain ⟨h2, t2, rfl⟩ := List.exists_cons_of_ne_nil n2
      obtain ⟨h3, t3, rfl⟩ := List.exists_cons_of_ne_nil n3
      cases asc
      · simp only [modeT, Bool.false_eq_true, ↓reduceIte, List.map_cons]
        obtain ⟨M, run, res⟩ := (um3 ((h3 :: t3).length + t2.length + t1.length + 2)).1 (h3 :: t3) t2 t1 []
          h2 h1 (.cons h2 h1) (by simp) (pre_nil s3 s2 s1 k3 k2 k1) (by
            intro x hx; simp only [List.cons_append, List.mem_cons, List.mem_append] at hx
            rcases hx with rfl | hx | rfl | hx
            · exact k2 _ (by simp) _ _
            · exact k2 x (by simp [hx]) _ _
            · exact k1 _ (by simp) _ _
            · exact k1 x (by simp [hx]) _ _)
        obtain ⟨mn, sm, km⟩ := run_of_res res (by simp) (by
          intro x hx; simp only [List.mem_append] at hx
          rcases hx with (hx | hx) | hx; exact k3 x hx; exact k2 x hx; exact k1 x hx)
        simp only [← Term.list_cons, run, Lynx.Except.ok_bind]
        obtain ⟨R, run', sr, er⟩ := ih1 false L (M :: Acc) (by simp at len ⊢; omega)
          (by simp only [List.length_cons]; omega) rl (runsD_cons ⟨mn, sm, km⟩ rd)
        refine ⟨R, by simpa [modeT] using run', sr, ?_⟩
        have := eqv_acc L.reverse.flatten Acc.flatten (by simpa [ucontent] using er) res.2
        simpa [ucontent] using this
      · simp only [modeT, ↓reduceIte, List.map_cons]
        obtain ⟨M, run, res⟩ := (um3 ((h1 :: t1).length + t2.length + t3.length + 2)).1 (h1 :: t1) t2 t3 []
          h2 h3 (.cons h2 h3) (by simp) (pre_nil s1 s2 s3 k1 k2 k3) (by
            intro x hx; simp only [List.cons_append, List.mem_cons, List.mem_append] at hx
            rcases hx with rfl | hx | rfl | hx
            · exact k2 _ (by simp) _ _
            · exact k2 x (by simp [hx]) _ _
            · exact k3 _ (by simp) _ _
            · exact k3 x (by simp [hx]) _ _)
        obtain ⟨mn, sm, km⟩ := run_of_res res (by simp) (by
          intro x hx; simp only [List.mem_append] at hx
          rcases hx with (hx | hx) | hx; exact k1 x hx; exact k2 x hx; exact k3 x hx)
        simp only [← Term.list_cons, run, Lynx.Except.ok_bind]
        obtain ⟨R, run', sr, er⟩ := ih1 true L (M :: Acc) (by simp at len ⊢; omega)
          (by simp only [List.length_cons]; omega) rl (runsD_cons ⟨mn, sm, km⟩ rd)
        refine ⟨R, by simpa [modeT] using run', sr, ?_⟩
        have := eqv_acc Acc.reverse.flatten L.flatten (by simpa [ucontent] using er) res.2
        simpa [ucontent] using this
  · intro asc Rs Acc len one rd ra
    rw [Erlang.lists.«rumergel/3».eq_def]
    match Rs with
    | [] =>
      simp only [List.map_nil]
      obtain ⟨R, run, sr, er⟩ := ih1 asc Acc [] (by simp at len one ⊢; omega) (by simpa using one) ra
        (by simp [RunsD])
      refine ⟨R, run, sr, ?_⟩
      cases asc <;> simpa [ucontent, rcontent] using er
    | [L] =>
      obtain ⟨nl, sl, kl⟩ := rd L (by simp)
      obtain ⟨h, t, rfl⟩ := List.exists_cons_of_ne_nil nl
      have rv := rev2 (h :: t) []
      simp only [List.append_nil] at rv
      simp only [List.map_nil, List.map_cons]
      simp only [← Term.list_cons, rv, Lynx.Except.ok_bind]
      obtain ⟨R, run, sr, er⟩ := ih1 asc ((h :: t).reverse :: Acc) [] (by simp at len ⊢; omega) (by simp)
        (runsA_cons ⟨by simp, SA_reverse.2 sl, fun x hx => kl x (List.mem_reverse.1 hx)⟩ ra)
        (by simp [RunsD])
      refine ⟨R, by simpa using run, sr, er.trans ?_⟩
      have rv' := eqv_reverse (κ := (fun x : Term => x)) sl.ne
      rw [List.reverse_cons] at rv'
      cases asc
      · simp only [rcontent, ucontent, Bool.false_eq_true, ↓reduceIte, List.reverse_cons,
          List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
        exact Eqv.append (Eqv.refl _) rv'
      · simp only [rcontent, ucontent, ↓reduceIte, List.reverse_nil, List.flatten_nil, List.nil_append,
          List.flatten_cons, List.reverse_cons,
          List.append_nil]
        exact Eqv.append rv' (Eqv.refl _)
    | [r1, r2] =>
      obtain ⟨n1, s1, k1⟩ := rd r1 (by simp)
      obtain ⟨n2, s2, k2⟩ := rd r2 (by simp)
      obtain ⟨h1, t1, rfl⟩ := List.exists_cons_of_ne_nil n1
      obtain ⟨h2, t2, rfl⟩ := List.exists_cons_of_ne_nil n2
      cases asc
      · simp only [modeT, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
        obtain ⟨M, run, res⟩ := (rm2 (2 * ((h1 :: t1).length + t2.length + 1) + 1)).1 (h1 :: t1) h2 t2 []
          (by simp) (preD_nil s1 s2 SD_nil k1 k2 (by simp))
        obtain ⟨mn, sm, km⟩ := run_of_resD res (by simp) (by
          intro x hx; simp only [List.append_nil, List.mem_append] at hx
          rcases hx with hx | hx; exact k1 x hx; exact k2 x hx)
        simp only [← Term.list_cons, run, Lynx.Except.ok_bind]
        obtain ⟨R, run', sr, er⟩ := ih2 false [] (M :: Acc) (by simp at len ⊢; omega) (by simp)
          (by simp [RunsD]) (runsA_cons ⟨mn, sm, km⟩ ra)
        refine ⟨R, by simpa [modeT] using run', sr, ?_⟩
        have := eqv_acc Acc.reverse.flatten [] (by simpa [rcontent] using er) res.2
        simpa [rcontent] using this
      · simp only [modeT, ↓reduceIte, List.map_cons, List.map_nil]
        obtain ⟨M, run, res⟩ := (rm2 (2 * ((h2 :: t2).length + t1.length + 1) + 1)).1 (h2 :: t2) h1 t1 []
          (by simp) (preD_nil s2 s1 SD_nil k2 k1 (by simp))
        obtain ⟨mn, sm, km⟩ := run_of_resD res (by simp) (by
          intro x hx; simp only [List.append_nil, List.mem_append] at hx
          rcases hx with hx | hx; exact k2 x hx; exact k1 x hx)
        simp only [← Term.list_cons, run, Lynx.Except.ok_bind]
        obtain ⟨R, run', sr, er⟩ := ih2 true [] (M :: Acc) (by simp at len ⊢; omega) (by simp)
          (by simp [RunsD]) (runsA_cons ⟨mn, sm, km⟩ ra)
        refine ⟨R, by simpa [modeT] using run', sr, ?_⟩
        have := eqv_acc [] Acc.flatten (by simpa [rcontent] using er) res.2
        simpa [rcontent] using this
    | r1 :: r2 :: r3 :: L =>
      obtain ⟨n1, s1, k1⟩ := rd r1 (by simp)
      obtain ⟨n2, s2, k2⟩ := rd r2 (by simp)
      obtain ⟨n3, s3, k3⟩ := rd r3 (by simp)
      have rl : RunsD (κ := (fun x : Term => x)) KdU L := fun r hr => rd r (by simp [hr])
      obtain ⟨h1, t1, rfl⟩ := List.exists_cons_of_ne_nil n1
      obtain ⟨h2, t2, rfl⟩ := List.exists_cons_of_ne_nil n2
      obtain ⟨h3, t3, rfl⟩ := List.exists_cons_of_ne_nil n3
      cases asc
      · simp only [modeT, Bool.false_eq_true, ↓reduceIte, List.map_cons]
        obtain ⟨M, run, res⟩ := (rm3 (2 * ((h1 :: t1).length + t2.length + t3.length + 2) + 1)).1
          (h1 :: t1) h2 t2 h3 t3 [] (by simp) (preD_nil s1 s2 s3 k1 k2 k3)
        obtain ⟨mn, sm, km⟩ := run_of_resD res (by simp) (by
          intro x hx; simp only [List.mem_append] at hx
          rcases hx with (hx | hx) | hx; exact k1 x hx; exact k2 x hx; exact k3 x hx)
        simp only [← Term.list_cons, run, Lynx.Except.ok_bind]
        obtain ⟨R, run', sr, er⟩ := ih2 false L (M :: Acc) (by simp at len ⊢; omega)
          (by simp only [List.length_cons]; omega) rl (runsA_cons ⟨mn, sm, km⟩ ra)
        refine ⟨R, by simpa [modeT] using run', sr, ?_⟩
        have := eqv_acc Acc.reverse.flatten L.flatten (by simpa [rcontent] using er) res.2
        simpa [rcontent] using this
      · simp only [modeT, ↓reduceIte, List.map_cons]
        obtain ⟨M, run, res⟩ := (rm3 (2 * ((h3 :: t3).length + t2.length + t1.length + 2) + 1)).1
          (h3 :: t3) h2 t2 h1 t1 [] (by simp) (preD_nil s3 s2 s1 k3 k2 k1)
        obtain ⟨mn, sm, km⟩ := run_of_resD res (by simp) (by
          intro x hx; simp only [List.mem_append] at hx
          rcases hx with (hx | hx) | hx; exact k3 x hx; exact k2 x hx; exact k1 x hx)
        simp only [← Term.list_cons, run, Lynx.Except.ok_bind]
        obtain ⟨R, run', sr, er⟩ := ih2 true L (M :: Acc) (by simp at len ⊢; omega)
          (by simp only [List.length_cons]; omega) rl (runsA_cons ⟨mn, sm, km⟩ ra)
        refine ⟨R, by simpa [modeT] using run', sr, ?_⟩
        have := eqv_acc L.reverse.flatten Acc.flatten (by simpa [rcontent] using er) res.2
        simpa [rcontent] using this

end Elixir.STTDescrProofsTest.USort

namespace Elixir.STTDescrProofsTest.USort
open Lynx

theorem isgt_lt {a b : Term} (h : (Term.compare (Term.fuel a b) a b).isGT = true) : Term.compare (Term.fuel b a) b a = .lt := by
  cases e : Term.compare (Term.fuel a b) a b <;> simp_all [c_lt_of_gt]

theorem not_isgt {a b : Term} (h : ¬(Term.compare (Term.fuel a b) a b).isGT = true) : Term.compare (Term.fuel a b) a b ≠ .gt := by
  intro e; simp [e] at h

theorem lt_of_ne {a b : Term} (g : Term.compare (Term.fuel a b) a b ≠ .gt) (e : ¬Term.compare (Term.fuel a b) a b = .eq) :
    Term.compare (Term.fuel a b) a b = .lt := by
  cases h : Term.compare (Term.fuel a b) a b <;> simp_all

theorem islt_lt {a b : Term} (h : (Term.compare (Term.fuel a b) a b).isLT = true) : Term.compare (Term.fuel a b) a b = .lt := by
  cases e : Term.compare (Term.fuel a b) a b <;> simp_all

theorem not_islt' {a b : Term} (h : ¬(Term.compare (Term.fuel a b) a b).isLT = true) : Term.compare (Term.fuel a b) a b ≠ .lt := by
  intro e; simp [e] at h

theorem gt_of_ne {a b : Term} (l : Term.compare (Term.fuel a b) a b ≠ .lt) (e : ¬Term.compare (Term.fuel a b) a b = .eq) :
    Term.compare (Term.fuel b a) b a = .lt := by
  cases h : Term.compare (Term.fuel a b) a b
  · exact absurd h l
  · exact absurd h e
  · exact c_lt_of_gt h

theorem us1_end (X Y : Term) (R : List Term) (Rs : List (List Term)) (sc : SD (fun x : Term => x) (Y :: X :: R))
    (kc : ∀ x ∈ Y :: X :: R, KdU x) (rs : RunsD (κ := (fun x : Term => x)) KdU Rs) :
    ∃ Res, Erlang.lists.«usplit_1/5» X Y (Term.list []) (Term.list R)
      (Term.list (Rs.map Term.list)) = .ok (Term.list Res) ∧ SA (fun x : Term => x) Res ∧
      Eqv (fun x : Term => x) Res (Rs.reverse.flatten ++ (Y :: X :: R) ++ []) := by
  rw [Erlang.lists.«usplit_1/5».eq_def]
  cases R <;>
  · obtain ⟨Res, run, sr, er⟩ := (um_mergel (4 * (Rs.length + 2) + 1)).2 true
      ((Y :: X :: _) :: Rs) [] (by simp; omega) (by simp) (runsD_cons ⟨by simp, sc, kc⟩ rs)
      (by simp [RunsA])
    exact ⟨Res, by simpa [modeT] using run, sr, by simpa [rcontent] using er⟩

theorem us11_end (X Y S : Term) (R : List Term) (Rs : List (List Term)) (sc : SD (fun x : Term => x) (Y :: X :: R))
    (kc : ∀ x ∈ Y :: X :: R, KdU x) (ks : KdU S) (rs : RunsD (κ := (fun x : Term => x)) KdU Rs) :
    ∃ Res, Erlang.lists.«usplit_1_1/6» X Y (Term.list []) (Term.list R)
      (Term.list (Rs.map Term.list)) S = .ok (Term.list Res) ∧ SA (fun x : Term => x) Res ∧
      Eqv (fun x : Term => x) Res (Rs.reverse.flatten ++ (Y :: X :: R) ++ [S]) := by
  rw [Erlang.lists.«usplit_1_1/6».eq_def]
  obtain ⟨Res, run, sr, er⟩ := (um_mergel (4 * (Rs.length + 3) + 1)).2 true
    ([S] :: (Y :: X :: R) :: Rs) [] (by simp; omega) (by simp)
    (runsD_cons ⟨by simp, by simp [SD], by simpa using ks⟩ (runsD_cons ⟨by simp, sc, kc⟩ rs))
    (by simp [RunsA])
  exact ⟨Res, by simpa [modeT] using run, sr, by simpa [rcontent] using er⟩

theorem us1 (n : Nat) :
    (∀ X Y L R Rs, List.length L ≤ n → SD (fun x : Term => x) (Y :: X :: R) → (∀ x ∈ Y :: X :: R, KdU x) →
      RunsD (κ := (fun x : Term => x)) KdU Rs → (∀ x ∈ L, KdU x) →
      ∃ Res, Erlang.lists.«usplit_1/5» X Y (Term.list L) (Term.list R)
        (Term.list (Rs.map Term.list)) = .ok (Term.list Res) ∧ SA (fun x : Term => x) Res ∧
        Eqv (fun x : Term => x) Res (Rs.reverse.flatten ++ (Y :: X :: R) ++ L)) ∧
    (∀ X Y L R Rs S, List.length L ≤ n → SD (fun x : Term => x) (Y :: X :: R) → (∀ x ∈ Y :: X :: R, KdU x) →
      Term.compare (Term.fuel S X) S X = .lt → KdU S → RunsD (κ := (fun x : Term => x)) KdU Rs → (∀ x ∈ L, KdU x) →
      ∃ Res, Erlang.lists.«usplit_1_1/6» X Y (Term.list L) (Term.list R)
        (Term.list (Rs.map Term.list)) S = .ok (Term.list Res) ∧ SA (fun x : Term => x) Res ∧
        Eqv (fun x : Term => x) Res (Rs.reverse.flatten ++ (Y :: X :: R) ++ S :: L)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro X Y L R Rs len sc kc rs _
      cases L with
      | cons => simp at len
      | nil => exact us1_end X Y R Rs sc kc rs
    · intro X Y L R Rs S len sc kc _ ks rs _
      cases L with
      | cons => simp at len
      | nil => exact us11_end X Y S R Rs sc kc ks rs
  | succ n ih =>
  obtain ⟨ih1, ih2⟩ := ih
  refine ⟨?_, ?_⟩
  · intro X Y L R Rs len sc kc rs kl
    cases L with
    | nil => exact us1_end X Y R Rs sc kc rs
    | cons Z L =>
    have kz := kl Z (by simp)
    have kl' : ∀ x ∈ L, KdU x := fun x hx => kl x (by simp [hx])
    have len' : L.length ≤ n := by simp at len; omega
    have sc' := SD_cons.1 sc
    have yx : Term.compare (Term.fuel X Y) X Y = .lt := c_lt_of_gt (sc'.1 X (by simp))
    rw [Erlang.lists.«usplit_1/5».eq_def]
    simp only [eq_ok, gt_ok, g_if]
    by_cases g1 : (Term.compare (Term.fuel Z Y) Z Y).isGT = true
    · simp only [g1, ↓reduceIte]
      have l1 := isgt_lt g1
      have gz := SD.gt_all (κ := (fun x : Term => x)) sc (c_gt_of_lt l1)
      obtain ⟨Res, run, sr, er⟩ := ih1 Y Z L (X :: R) Rs len' (SD_cons.2 ⟨gz, sc⟩)
        (fun x hx => by simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact kz; exact kc x (by simpa using hx))
        rs kl'
      have := ins_mid (κ := (fun x : Term => x)) (P := Rs.reverse.flatten) (A := []) (B := Y :: X :: R) (L := L) (z := Z)
        (fun y hy => by have := gz y (by simpa using hy); rw [c_swap, this]; simp)
      exact ⟨Res, by simpa using run, sr, er.trans (by simpa using this)⟩
    simp only [g1, Bool.false_eq_true, ↓reduceIte]
    by_cases e1 : Term.compare (Term.fuel Z Y) Z Y = .eq
    · simp only [e1, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih1 X Y L R Rs len' sc kc rs kl'
      have dd := drop_at (κ := (fun x : Term => x)) (P := Rs.reverse.flatten ++ Y :: X :: R) (L := L) (y := Y) (z := Z)
        (by simp) (c_eq_symm e1)
      exact ⟨Res, run, sr, er.trans (by simpa using dd)⟩
    simp only [e1, ↓reduceIte]
    have gzy := lt_of_ne (not_isgt g1) e1
    have zy : Term.compare (Term.fuel Z Y) Z Y ≠ .eq := e1
    by_cases g2 : (Term.compare (Term.fuel Z X) Z X).isGT = true
    · simp only [g2, ↓reduceIte]
      have l2 := isgt_lt g2
      have gzx := SD.gt_all (κ := (fun x : Term => x)) sc'.2 (c_gt_of_lt l2)
      obtain ⟨Res, run, sr, er⟩ := ih1 Z Y L (X :: R) Rs len'
        (SD_cons.2 ⟨fun w hw => by
            simp only [List.mem_cons] at hw
            rcases hw with rfl | hw
            · exact c_gt_of_lt gzy
            · exact sc'.1 w (by simpa using hw), SD_cons.2 ⟨gzx, sc'.2⟩⟩)
        (fun x hx => by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · exact kc x (by simp)
          · exact kz
          · exact kc x (by simp [hx]))
        rs kl'
      have := ins_mid (κ := (fun x : Term => x)) (P := Rs.reverse.flatten) (A := [Y]) (B := X :: R) (L := L) (z := Z)
        (fun y hy => by
          simp only [List.cons_append, List.nil_append, List.mem_cons] at hy
          rcases hy with rfl | hy
          · intro e; exact zy (c_eq_symm e)
          · have := gzx y (by simpa using hy); rw [c_swap, this]; simp)
      exact ⟨Res, by simpa using run, sr, er.trans (by simpa using this)⟩
    simp only [g2, Bool.false_eq_true, ↓reduceIte]
    by_cases e2 : Term.compare (Term.fuel Z X) Z X = .eq
    · simp only [e2, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih1 X Y L R Rs len' sc kc rs kl'
      have dd := drop_at (κ := (fun x : Term => x)) (P := Rs.reverse.flatten ++ Y :: X :: R) (L := L) (y := X) (z := Z)
        (by simp) (c_eq_symm e2)
      exact ⟨Res, run, sr, er.trans (by simpa using dd)⟩
    simp only [e2, ↓reduceIte]
    have gzx := lt_of_ne (not_isgt g2) e2
    cases R with
    | nil =>
      obtain ⟨Res, run, sr, er⟩ := ih1 X Y L [Z] Rs len'
        (by simp [SD]; exact ⟨⟨sc'.1 X (by simp), c_gt_of_lt (c_lt_trans gzx yx)⟩, c_gt_of_lt gzx⟩)
        (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact kc x (by simp)
          · exact kc x (by simp)
          · exact kz)
        rs kl'
      exact ⟨Res, by simpa using run, sr, by simpa using er⟩
    | cons r R =>
      obtain ⟨Res, run, sr, er⟩ := ih2 X Y L (r :: R) Rs Z len' sc kc gzx kz rs kl'
      exact ⟨Res, by simpa using run, sr, by simpa using er⟩
  · intro X Y L R Rs S len sc kc sx ks rs kl
    cases L with
    | nil => exact us11_end X Y S R Rs sc kc ks rs
    | cons Z L =>
    have kz := kl Z (by simp)
    have kl' : ∀ x ∈ L, KdU x := fun x hx => kl x (by simp [hx])
    have len' : L.length ≤ n := by simp at len; omega
    have sc' := SD_cons.1 sc
    have yx : Term.compare (Term.fuel X Y) X Y = .lt := c_lt_of_gt (sc'.1 X (by simp))
    have sy := c_lt_trans sx yx
    rw [Erlang.lists.«usplit_1_1/6».eq_def]
    simp only [eq_ok, gt_ok, g_if]
    by_cases g1 : (Term.compare (Term.fuel Z Y) Z Y).isGT = true
    · simp only [g1, ↓reduceIte]
      have l1 := isgt_lt g1
      have gz := SD.gt_all (κ := (fun x : Term => x)) sc (c_gt_of_lt l1)
      obtain ⟨Res, run, sr, er⟩ := ih2 Y Z L (X :: R) Rs S len' (SD_cons.2 ⟨gz, sc⟩)
        (fun x hx => by simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact kz; exact kc x (by simpa using hx))
        sy ks rs kl'
      have := ins_mid (κ := (fun x : Term => x)) (P := Rs.reverse.flatten) (A := []) (B := Y :: X :: R ++ [S]) (L := L)
        (z := Z) (fun y hy => by
          simp only [List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with hy | rfl
          · have := gz y (by simpa using hy); rw [c_swap, this]; simp
          · rw [c_lt_trans sy l1]; simp)
      exact ⟨Res, by simpa using run, sr, er.trans (by simpa using this)⟩
    simp only [g1, Bool.false_eq_true, ↓reduceIte]
    by_cases e1 : Term.compare (Term.fuel Z Y) Z Y = .eq
    · simp only [e1, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih2 X Y L R Rs S len' sc kc sx ks rs kl'
      have dd := drop_at (κ := (fun x : Term => x)) (P := Rs.reverse.flatten ++ Y :: X :: R ++ [S]) (L := L) (y := Y)
        (z := Z) (by simp) (c_eq_symm e1)
      exact ⟨Res, run, sr, er.trans (by simpa using dd)⟩
    simp only [e1, ↓reduceIte]
    have gzy := lt_of_ne (not_isgt g1) e1
    have zy : Term.compare (Term.fuel Z Y) Z Y ≠ .eq := e1
    by_cases g2 : (Term.compare (Term.fuel Z X) Z X).isGT = true
    · simp only [g2, ↓reduceIte]
      have l2 := isgt_lt g2
      have gzx := SD.gt_all (κ := (fun x : Term => x)) sc'.2 (c_gt_of_lt l2)
      obtain ⟨Res, run, sr, er⟩ := ih2 Z Y L (X :: R) Rs S len'
        (SD_cons.2 ⟨fun w hw => by
            simp only [List.mem_cons] at hw
            rcases hw with rfl | hw
            · exact c_gt_of_lt gzy
            · exact sc'.1 w (by simpa using hw), SD_cons.2 ⟨gzx, sc'.2⟩⟩)
        (fun x hx => by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · exact kc x (by simp)
          · exact kz
          · exact kc x (by simp [hx]))
        (c_lt_trans sx l2) ks rs kl'
      have := ins_mid (κ := (fun x : Term => x)) (P := Rs.reverse.flatten) (A := [Y]) (B := X :: R ++ [S]) (L := L) (z := Z)
        (fun y hy => by
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
            List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | hy | rfl
          · intro e; exact zy (c_eq_symm e)
          · rw [c_swap, gzx _ (by simp)]; simp
          · rw [c_swap, gzx y (by simp [hy])]; simp
          · rw [c_lt_trans sx l2]; simp)
      exact ⟨Res, by simpa using run, sr, er.trans (by simpa using this)⟩
    simp only [g2, Bool.false_eq_true, ↓reduceIte]
    by_cases e2 : Term.compare (Term.fuel Z X) Z X = .eq
    · simp only [e2, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih2 X Y L R Rs S len' sc kc sx ks rs kl'
      have dd := drop_at (κ := (fun x : Term => x)) (P := Rs.reverse.flatten ++ Y :: X :: R ++ [S]) (L := L) (y := X)
        (z := Z) (by simp) (c_eq_symm e2)
      exact ⟨Res, run, sr, er.trans (by simpa using dd)⟩
    simp only [e2, ↓reduceIte]
    have rs' : RunsD (κ := (fun x : Term => x)) KdU ((Y :: X :: R) :: Rs) := runsD_cons ⟨by simp, sc, kc⟩ rs
    by_cases g3 : (Term.compare (Term.fuel Z S) Z S).isGT = true
    · simp only [g3, ↓reduceIte]
      have l3 := isgt_lt g3
      obtain ⟨Res, run, sr, er⟩ := ih1 S Z L [] ((Y :: X :: R) :: Rs) len'
        (by simp [SD]; exact c_gt_of_lt l3)
        (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact kz; exact ks)
        rs' kl'
      have := ins_mid (κ := (fun x : Term => x)) (P := Rs.reverse.flatten ++ Y :: X :: R) (A := []) (B := [S]) (L := L)
        (z := Z) (fun y hy => by
          simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hy
          subst hy; rw [l3]; simp)
      exact ⟨Res, by simpa using run, sr, er.trans (by simpa using this)⟩
    simp only [g3, Bool.false_eq_true, ↓reduceIte]
    by_cases e3 : Term.compare (Term.fuel Z S) Z S = .eq
    · simp only [e3, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih2 X Y L R Rs S len' sc kc sx ks rs kl'
      have dd := drop_at (κ := (fun x : Term => x)) (P := Rs.reverse.flatten ++ Y :: X :: R ++ [S]) (L := L) (y := S)
        (z := Z) (by simp) (c_eq_symm e3)
      exact ⟨Res, run, sr, er.trans (by simpa using dd)⟩
    simp only [e3, ↓reduceIte]
    have gzs := lt_of_ne (not_isgt g3) e3
    obtain ⟨Res, run, sr, er⟩ := ih1 Z S L [] ((Y :: X :: R) :: Rs) len'
      (by simp [SD]; exact c_gt_of_lt gzs)
      (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact ks; exact kz)
      rs' kl'
    exact ⟨Res, by simpa using run, sr, by simpa using er⟩

end Elixir.STTDescrProofsTest.USort

namespace Elixir.STTDescrProofsTest.USort
open Lynx

theorem us2_end (X Y : Term) (R : List Term) (Rs : List (List Term)) (sc : SA (fun x : Term => x) (Y :: X :: R))
    (kc : ∀ x ∈ Y :: X :: R, KdU x) (rs : RunsA (κ := (fun x : Term => x)) KdU Rs) :
    ∃ Res, Erlang.lists.«usplit_2/5» X Y (Term.list []) (Term.list R)
      (Term.list (Rs.map Term.list)) = .ok (Term.list Res) ∧ SA (fun x : Term => x) Res ∧
      Eqv (fun x : Term => x) Res (Rs.reverse.flatten ++ (Y :: X :: R) ++ []) := by
  rw [Erlang.lists.«usplit_2/5».eq_def]
  cases R <;>
  · obtain ⟨Res, run, sr, er⟩ := (um_mergel (4 * (Rs.length + 2))).1 false
      ((Y :: X :: _) :: Rs) [] (by simp; omega) (by simp) (runsA_cons ⟨by simp, sc, kc⟩ rs)
      (by simp [RunsD])
    exact ⟨Res, by simpa [modeT] using run, sr, by simpa [ucontent] using er⟩

theorem us21_end (X Y S : Term) (R : List Term) (Rs : List (List Term)) (sc : SA (fun x : Term => x) (Y :: X :: R))
    (kc : ∀ x ∈ Y :: X :: R, KdU x) (ks : KdU S) (rs : RunsA (κ := (fun x : Term => x)) KdU Rs) :
    ∃ Res, Erlang.lists.«usplit_2_1/6» X Y (Term.list []) (Term.list R)
      (Term.list (Rs.map Term.list)) S = .ok (Term.list Res) ∧ SA (fun x : Term => x) Res ∧
      Eqv (fun x : Term => x) Res (Rs.reverse.flatten ++ (Y :: X :: R) ++ [S]) := by
  rw [Erlang.lists.«usplit_2_1/6».eq_def]
  obtain ⟨Res, run, sr, er⟩ := (um_mergel (4 * (Rs.length + 3))).1 false
    ([S] :: (Y :: X :: R) :: Rs) [] (by simp; omega) (by simp)
    (runsA_cons ⟨by simp, by simp [SA], by simpa using ks⟩ (runsA_cons ⟨by simp, sc, kc⟩ rs))
    (by simp [RunsD])
  exact ⟨Res, by simpa [modeT] using run, sr, by simpa [ucontent] using er⟩

theorem us2 (n : Nat) :
    (∀ X Y L R Rs, List.length L ≤ n → SA (fun x : Term => x) (Y :: X :: R) → (∀ x ∈ Y :: X :: R, KdU x) →
      RunsA (κ := (fun x : Term => x)) KdU Rs → (∀ x ∈ L, KdU x) →
      ∃ Res, Erlang.lists.«usplit_2/5» X Y (Term.list L) (Term.list R)
        (Term.list (Rs.map Term.list)) = .ok (Term.list Res) ∧ SA (fun x : Term => x) Res ∧
        Eqv (fun x : Term => x) Res (Rs.reverse.flatten ++ (Y :: X :: R) ++ L)) ∧
    (∀ X Y L R Rs S, List.length L ≤ n → SA (fun x : Term => x) (Y :: X :: R) → (∀ x ∈ Y :: X :: R, KdU x) →
      Term.compare (Term.fuel X S) X S = .lt → KdU S → RunsA (κ := (fun x : Term => x)) KdU Rs → (∀ x ∈ L, KdU x) →
      ∃ Res, Erlang.lists.«usplit_2_1/6» X Y (Term.list L) (Term.list R)
        (Term.list (Rs.map Term.list)) S = .ok (Term.list Res) ∧ SA (fun x : Term => x) Res ∧
        Eqv (fun x : Term => x) Res (Rs.reverse.flatten ++ (Y :: X :: R) ++ S :: L)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro X Y L R Rs len sc kc rs _
      cases L with
      | cons => simp at len
      | nil => exact us2_end X Y R Rs sc kc rs
    · intro X Y L R Rs S len sc kc _ ks rs _
      cases L with
      | cons => simp at len
      | nil => exact us21_end X Y S R Rs sc kc ks rs
  | succ n ih =>
  obtain ⟨ih1, ih2⟩ := ih
  refine ⟨?_, ?_⟩
  · intro X Y L R Rs len sc kc rs kl
    cases L with
    | nil => exact us2_end X Y R Rs sc kc rs
    | cons Z L =>
    have kz := kl Z (by simp)
    have kl' : ∀ x ∈ L, KdU x := fun x hx => kl x (by simp [hx])
    have len' : L.length ≤ n := by simp at len; omega
    have sc' := SA_cons.1 sc
    have yx : Term.compare (Term.fuel Y X) Y X = .lt := sc'.1 X (by simp)
    rw [Erlang.lists.«usplit_2/5».eq_def]
    simp only [eq_ok, lt_ok, g_if]
    by_cases g1 : (Term.compare (Term.fuel Z Y) Z Y).isLT = true
    · simp only [g1, ↓reduceIte]
      have l1 := islt_lt g1
      have lz := SA.lt_all (κ := (fun x : Term => x)) sc l1
      obtain ⟨Res, run, sr, er⟩ := ih1 Y Z L (X :: R) Rs len' (SA_cons.2 ⟨lz, sc⟩)
        (fun x hx => by simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact kz; exact kc x (by simpa using hx))
        rs kl'
      have := ins_mid (κ := (fun x : Term => x)) (P := Rs.reverse.flatten) (A := []) (B := Y :: X :: R) (L := L) (z := Z)
        (fun y hy => by have := lz y (by simpa using hy); rw [c_swap, this]; simp)
      exact ⟨Res, by simpa using run, sr, er.trans (by simpa using this)⟩
    simp only [g1, Bool.false_eq_true, ↓reduceIte]
    by_cases e1 : Term.compare (Term.fuel Z Y) Z Y = .eq
    · simp only [e1, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih1 X Y L R Rs len' sc kc rs kl'
      have dd := drop_at (κ := (fun x : Term => x)) (P := Rs.reverse.flatten ++ Y :: X :: R) (L := L) (y := Y) (z := Z)
        (by simp) (c_eq_symm e1)
      exact ⟨Res, run, sr, er.trans (by simpa using dd)⟩
    simp only [e1, ↓reduceIte]
    have yz := gt_of_ne (not_islt' g1) e1
    have zy : Term.compare (Term.fuel Z Y) Z Y ≠ .eq := e1
    by_cases g2 : (Term.compare (Term.fuel Z X) Z X).isLT = true
    · simp only [g2, ↓reduceIte]
      have l2 := islt_lt g2
      have lzx := SA.lt_all (κ := (fun x : Term => x)) sc'.2 l2
      obtain ⟨Res, run, sr, er⟩ := ih1 Z Y L (X :: R) Rs len'
        (SA_cons.2 ⟨fun w hw => by
            simp only [List.mem_cons] at hw
            rcases hw with rfl | hw
            · exact yz
            · exact sc'.1 w (by simpa using hw), SA_cons.2 ⟨lzx, sc'.2⟩⟩)
        (fun x hx => by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · exact kc x (by simp)
          · exact kz
          · exact kc x (by simp [hx]))
        rs kl'
      have := ins_mid (κ := (fun x : Term => x)) (P := Rs.reverse.flatten) (A := [Y]) (B := X :: R) (L := L) (z := Z)
        (fun y hy => by
          simp only [List.cons_append, List.nil_append, List.mem_cons] at hy
          rcases hy with rfl | hy
          · intro e; exact zy (c_eq_symm e)
          · have := lzx y (by simpa using hy); rw [c_swap, this]; simp)
      exact ⟨Res, by simpa using run, sr, er.trans (by simpa using this)⟩
    simp only [g2, Bool.false_eq_true, ↓reduceIte]
    by_cases e2 : Term.compare (Term.fuel Z X) Z X = .eq
    · simp only [e2, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih1 X Y L R Rs len' sc kc rs kl'
      have dd := drop_at (κ := (fun x : Term => x)) (P := Rs.reverse.flatten ++ Y :: X :: R) (L := L) (y := X) (z := Z)
        (by simp) (c_eq_symm e2)
      exact ⟨Res, run, sr, er.trans (by simpa using dd)⟩
    simp only [e2, ↓reduceIte]
    have xz := gt_of_ne (not_islt' g2) e2
    cases R with
    | nil =>
      obtain ⟨Res, run, sr, er⟩ := ih1 X Y L [Z] Rs len'
        (by simp [SA]; exact ⟨⟨yx, c_lt_trans yx xz⟩, xz⟩)
        (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact kc x (by simp)
          · exact kc x (by simp)
          · exact kz)
        rs kl'
      exact ⟨Res, by simpa using run, sr, by simpa using er⟩
    | cons r R =>
      obtain ⟨Res, run, sr, er⟩ := ih2 X Y L (r :: R) Rs Z len' sc kc xz kz rs kl'
      exact ⟨Res, by simpa using run, sr, by simpa using er⟩
  · intro X Y L R Rs S len sc kc xs ks rs kl
    cases L with
    | nil => exact us21_end X Y S R Rs sc kc ks rs
    | cons Z L =>
    have kz := kl Z (by simp)
    have kl' : ∀ x ∈ L, KdU x := fun x hx => kl x (by simp [hx])
    have len' : L.length ≤ n := by simp at len; omega
    have sc' := SA_cons.1 sc
    have yx : Term.compare (Term.fuel Y X) Y X = .lt := sc'.1 X (by simp)
    have ys := c_lt_trans yx xs
    rw [Erlang.lists.«usplit_2_1/6».eq_def]
    simp only [eq_ok, lt_ok, g_if]
    by_cases g1 : (Term.compare (Term.fuel Z Y) Z Y).isLT = true
    · simp only [g1, ↓reduceIte]
      have l1 := islt_lt g1
      have lz := SA.lt_all (κ := (fun x : Term => x)) sc l1
      obtain ⟨Res, run, sr, er⟩ := ih2 Y Z L (X :: R) Rs S len' (SA_cons.2 ⟨lz, sc⟩)
        (fun x hx => by simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact kz; exact kc x (by simpa using hx))
        ys ks rs kl'
      have := ins_mid (κ := (fun x : Term => x)) (P := Rs.reverse.flatten) (A := []) (B := Y :: X :: R ++ [S]) (L := L)
        (z := Z) (fun y hy => by
          simp only [List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with hy | rfl
          · have := lz y (by simpa using hy); rw [c_swap, this]; simp
          · rw [c_swap, c_lt_trans l1 ys]; simp)
      exact ⟨Res, by simpa using run, sr, er.trans (by simpa using this)⟩
    simp only [g1, Bool.false_eq_true, ↓reduceIte]
    by_cases e1 : Term.compare (Term.fuel Z Y) Z Y = .eq
    · simp only [e1, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih2 X Y L R Rs S len' sc kc xs ks rs kl'
      have dd := drop_at (κ := (fun x : Term => x)) (P := Rs.reverse.flatten ++ Y :: X :: R ++ [S]) (L := L) (y := Y)
        (z := Z) (by simp) (c_eq_symm e1)
      exact ⟨Res, run, sr, er.trans (by simpa using dd)⟩
    simp only [e1, ↓reduceIte]
    have yz := gt_of_ne (not_islt' g1) e1
    have zy : Term.compare (Term.fuel Z Y) Z Y ≠ .eq := e1
    by_cases g2 : (Term.compare (Term.fuel Z X) Z X).isLT = true
    · simp only [g2, ↓reduceIte]
      have l2 := islt_lt g2
      have lzx := SA.lt_all (κ := (fun x : Term => x)) sc'.2 l2
      obtain ⟨Res, run, sr, er⟩ := ih2 Z Y L (X :: R) Rs S len'
        (SA_cons.2 ⟨fun w hw => by
            simp only [List.mem_cons] at hw
            rcases hw with rfl | hw
            · exact yz
            · exact sc'.1 w (by simpa using hw), SA_cons.2 ⟨lzx, sc'.2⟩⟩)
        (fun x hx => by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · exact kc x (by simp)
          · exact kz
          · exact kc x (by simp [hx]))
        (c_lt_trans l2 xs) ks rs kl'
      have := ins_mid (κ := (fun x : Term => x)) (P := Rs.reverse.flatten) (A := [Y]) (B := X :: R ++ [S]) (L := L) (z := Z)
        (fun y hy => by
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
            List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | hy | rfl
          · intro e; exact zy (c_eq_symm e)
          · rw [c_swap, lzx _ (by simp)]; simp
          · rw [c_swap, lzx y (by simp [hy])]; simp
          · rw [c_swap, c_lt_trans l2 xs]; simp)
      exact ⟨Res, by simpa using run, sr, er.trans (by simpa using this)⟩
    simp only [g2, Bool.false_eq_true, ↓reduceIte]
    by_cases e2 : Term.compare (Term.fuel Z X) Z X = .eq
    · simp only [e2, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih2 X Y L R Rs S len' sc kc xs ks rs kl'
      have dd := drop_at (κ := (fun x : Term => x)) (P := Rs.reverse.flatten ++ Y :: X :: R ++ [S]) (L := L) (y := X)
        (z := Z) (by simp) (c_eq_symm e2)
      exact ⟨Res, run, sr, er.trans (by simpa using dd)⟩
    simp only [e2, ↓reduceIte]
    have rs' : RunsA (κ := (fun x : Term => x)) KdU ((Y :: X :: R) :: Rs) := runsA_cons ⟨by simp, sc, kc⟩ rs
    by_cases g3 : (Term.compare (Term.fuel Z S) Z S).isLT = true
    · simp only [g3, ↓reduceIte]
      have l3 := islt_lt g3
      obtain ⟨Res, run, sr, er⟩ := ih1 S Z L [] ((Y :: X :: R) :: Rs) len'
        (by simp [SA]; exact l3)
        (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact kz; exact ks)
        rs' kl'
      have := ins_mid (κ := (fun x : Term => x)) (P := Rs.reverse.flatten ++ Y :: X :: R) (A := []) (B := [S]) (L := L)
        (z := Z) (fun y hy => by
          simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hy
          subst hy; rw [c_swap, l3]; simp)
      exact ⟨Res, by simpa using run, sr, er.trans (by simpa using this)⟩
    simp only [g3, Bool.false_eq_true, ↓reduceIte]
    by_cases e3 : Term.compare (Term.fuel Z S) Z S = .eq
    · simp only [e3, ↓reduceIte]
      obtain ⟨Res, run, sr, er⟩ := ih2 X Y L R Rs S len' sc kc xs ks rs kl'
      have dd := drop_at (κ := (fun x : Term => x)) (P := Rs.reverse.flatten ++ Y :: X :: R ++ [S]) (L := L) (y := S)
        (z := Z) (by simp) (c_eq_symm e3)
      exact ⟨Res, run, sr, er.trans (by simpa using dd)⟩
    simp only [e3, ↓reduceIte]
    have sz := gt_of_ne (not_islt' g3) e3
    obtain ⟨Res, run, sr, er⟩ := ih1 Z S L [] ((Y :: X :: R) :: Rs) len'
      (by simp [SA]; exact sz)
      (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact ks; exact kz)
      rs' kl'
    exact ⟨Res, by simpa using run, sr, by simpa using er⟩

end Elixir.STTDescrProofsTest.USort

namespace Elixir.STTDescrProofsTest.USort
open Lynx

theorem usort1 (n : Nat) : ∀ X L, List.length L ≤ n → KdU X → (∀ x ∈ L, KdU x) →
    ∃ Res, Erlang.lists.«usort_1/2» X (Term.list L) = .ok (Term.list Res) ∧
      SA (fun x : Term => x) Res ∧ Eqv (fun x : Term => x) Res (X :: L) := by
  induction n with
  | zero =>
    intro X L len _ _
    cases L with
    | cons => simp at len
    | nil =>
      rw [Erlang.lists.«usort_1/2».eq_def]
      exact ⟨[X], by simp, by simp [SA], Eqv.refl _⟩
  | succ n ih =>
  intro X L len kx kl
  cases L with
  | nil =>
    rw [Erlang.lists.«usort_1/2».eq_def]
    exact ⟨[X], by simp, by simp [SA], Eqv.refl _⟩
  | cons Z L =>
  have kz := kl Z (by simp)
  have kl' : ∀ x ∈ L, KdU x := fun x hx => kl x (by simp [hx])
  rw [Erlang.lists.«usort_1/2».eq_def]
  simp only [eq_ok, lt_ok, g_if]
  by_cases e1 : Term.compare (Term.fuel X Z) X Z = .eq
  · simp only [e1, ↓reduceIte]
    obtain ⟨Res, run, s, er⟩ := ih X L (by simp at len; omega) kx kl'
    exact ⟨Res, run, s, er.trans (drop_at (κ := (fun x : Term => x)) (P := [X]) (y := X) (by simp) e1)⟩
  simp only [e1, ↓reduceIte]
  have swap : Eqv (fun x : Term => x) ([Z, X] ++ L) (X :: Z :: L) := by
    have := eqv_move (κ := (fun x : Term => x)) (A := [X]) (B := L) (x := Z) (fun y hy => by
      simp at hy; subst hy; exact e1)
    simpa using this.symm
  by_cases l1 : (Term.compare (Term.fuel X Z) X Z).isLT = true
  · simp only [l1, ↓reduceIte]
    obtain ⟨Res, run, s, er⟩ := (us1 L.length).1 X Z L [] [] (by omega)
      (by simp [SD]; exact c_gt_of_lt (islt_lt l1))
      (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact kz; exact kx)
      (by simp [RunsD]) kl'
    exact ⟨Res, by simpa using run, s, er.trans (by simpa using swap)⟩
  simp only [l1, Bool.false_eq_true, ↓reduceIte]
  have zx := gt_of_ne (not_islt' l1) e1
  obtain ⟨Res, run, s, er⟩ := (us2 L.length).1 X Z L [] [] (by omega)
    (by simp [SA]; exact zx)
    (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact kz; exact kx)
    (by simp [RunsA]) kl'
  exact ⟨Res, by simpa using run, s, er.trans (by simpa using swap)⟩

/-- `lists:usort/1` returns the strictly sorted list of the first element of each class of equal
terms, for terms that never compare equal to a cons cell. -/
theorem usort_spec (L : List Term) (kl : ∀ x ∈ L, KdU x) :
    ∃ R, Erlang.lists.«usort/1» (Term.list L) = .ok (Term.list R) ∧ SA (fun x : Term => x) R ∧ Eqv (fun x : Term => x) R L := by
  rw [Erlang.lists.«usort/1».eq_def]
  match L with
  | [] => exact ⟨[], by simp, by simp, Eqv.refl _⟩
  | [x] => exact ⟨[x], by simp, by simp [SA], Eqv.refl _⟩
  | X :: Y :: T =>
  have kx := kl X (by simp)
  have ky := kl Y (by simp)
  have kt : ∀ x ∈ T, KdU x := fun x hx => kl x (by simp [hx])
  simp only [lt_ok, gt_ok, eq_ok, g_if]
  by_cases l : (Term.compare (Term.fuel X Y) X Y).isLT = true
  · simp only [l, ↓reduceIte]
    have xy := islt_lt l
    have xy' : Term.compare (Term.fuel X Y) X Y ≠ .eq := by simp [xy]
    have swap : ∀ T, Eqv (fun x : Term => x) (Y :: X :: T) (X :: Y :: T) := fun T => by
      have := eqv_move (κ := (fun x : Term => x)) (A := [Y]) (B := T) (x := X)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact fun h => xy' (c_eq_symm h))
      simpa using this
    match T with
    | [] => exact ⟨[X, Y], by simp, small2 (κ := (fun x : Term => x)) xy, Eqv.refl _⟩
    | [Z] =>
      simp only []
      by_cases l2 : (Term.compare (Term.fuel Y Z) Y Z).isLT = true
      · simp only [l2, ↓reduceIte]
        exact ⟨[X, Y, Z], by simp, small3 xy (islt_lt l2), Eqv.refl _⟩
      simp only [l2, Bool.false_eq_true, ↓reduceIte]
      by_cases e2 : Term.compare (Term.fuel Y Z) Y Z = .eq
      · simp only [e2, ↓reduceIte]
        exact ⟨[X, Y], by simp, small2 (κ := (fun x : Term => x)) xy, drop_at (κ := (fun x : Term => x)) (P := [X, Y]) (L := []) (y := Y) (by simp) e2⟩
      simp only [e2, ↓reduceIte]
      have zy := gt_of_ne (not_islt' l2) e2
      by_cases l3 : (Term.compare (Term.fuel Z X) Z X).isLT = true
      · simp only [l3, ↓reduceIte]
        have s := small3 (κ := (fun x : Term => x)) (islt_lt l3) xy
        exact ⟨[Z, X, Y], by simp, s, eqv_perm (List.perm_append_singleton Z [X, Y]).symm s.ne⟩
      simp only [l3, Bool.false_eq_true, ↓reduceIte]
      by_cases e3 : Term.compare (Term.fuel Z X) Z X = .eq
      · simp only [e3, ↓reduceIte]
        exact ⟨[X, Y], by simp, small2 (κ := (fun x : Term => x)) xy,
          drop_at (κ := (fun x : Term => x)) (P := [X, Y]) (L := []) (y := X) (by simp) (c_eq_symm e3)⟩
      simp only [e3, ↓reduceIte]
      have s := small3 (κ := (fun x : Term => x)) (gt_of_ne (not_islt' l3) e3) zy
      exact ⟨[X, Z, Y], by simp, s, eqv_perm (.cons X (.swap Y Z [])) s.ne⟩
    | Z :: W :: T' =>
      simp only []
      obtain ⟨R, run, s, er⟩ := (us1 (T'.length + 2)).1 X Y (Z :: W :: T') [] [] (by simp)
        (by simp [SD]; exact c_gt_of_lt xy)
        (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact ky; exact kx)
        (by simp [RunsD]) kt
      exact ⟨R, by simpa using run, s, er.trans (by simpa using swap (Z :: W :: T'))⟩
  simp only [l, Bool.false_eq_true, ↓reduceIte]
  by_cases g : (Term.compare (Term.fuel X Y) X Y).isGT = true
  · simp only [g, ↓reduceIte]
    have yx := isgt_lt g
    have xy' : Term.compare (Term.fuel X Y) X Y ≠ .eq := by intro e; simp [e] at g
    have swap : ∀ T, Eqv (fun x : Term => x) (Y :: X :: T) (X :: Y :: T) := fun T => by
      have := eqv_move (κ := (fun x : Term => x)) (A := [Y]) (B := T) (x := X)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact fun h => xy' (c_eq_symm h))
      simpa using this
    match T with
    | [] => exact ⟨[Y, X], by simp, small2 (κ := (fun x : Term => x)) yx, swap []⟩
    | [Z] =>
      simp only []
      by_cases l2 : (Term.compare (Term.fuel X Z) X Z).isLT = true
      · simp only [l2, ↓reduceIte]
        exact ⟨[Y, X, Z], by simp, small3 yx (islt_lt l2), swap [Z]⟩
      simp only [l2, Bool.false_eq_true, ↓reduceIte]
      by_cases e2 : Term.compare (Term.fuel X Z) X Z = .eq
      · simp only [e2, ↓reduceIte]
        exact ⟨[Y, X], by simp, small2 (κ := (fun x : Term => x)) yx,
          (swap []).trans (drop_at (κ := (fun x : Term => x)) (P := [X, Y]) (L := []) (y := X) (by simp) e2)⟩
      simp only [e2, ↓reduceIte]
      have zx := gt_of_ne (not_islt' l2) e2
      by_cases l3 : (Term.compare (Term.fuel Z Y) Z Y).isLT = true
      · simp only [l3, ↓reduceIte]
        have s := small3 (κ := (fun x : Term => x)) (islt_lt l3) yx
        exact ⟨[Z, Y, X], by simp, s, eqv_perm (List.reverse_perm [X, Y, Z]) s.ne⟩
      simp only [l3, Bool.false_eq_true, ↓reduceIte]
      by_cases e3 : Term.compare (Term.fuel Z Y) Z Y = .eq
      · simp only [e3, ↓reduceIte]
        exact ⟨[Y, X], by simp, small2 (κ := (fun x : Term => x)) yx,
          (swap []).trans (drop_at (κ := (fun x : Term => x)) (P := [X, Y]) (L := []) (y := Y) (by simp) (c_eq_symm e3))⟩
      simp only [e3, ↓reduceIte]
      have s := small3 (κ := (fun x : Term => x)) (gt_of_ne (not_islt' l3) e3) zx
      exact ⟨[Y, Z, X], by simp, s, eqv_perm (List.perm_append_singleton X [Y, Z]) s.ne⟩
    | Z :: W :: T' =>
      simp only []
      obtain ⟨R, run, s, er⟩ := (us2 (T'.length + 2)).1 X Y (Z :: W :: T') [] [] (by simp)
        (by simp [SA]; exact yx)
        (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact ky; exact kx)
        (by simp [RunsA]) kt
      exact ⟨R, by simpa using run, s, er.trans (by simpa using swap (Z :: W :: T'))⟩
  simp only [g, Bool.false_eq_true, ↓reduceIte]
  have e : Term.compare (Term.fuel X Y) X Y = .eq := by
    cases h : Term.compare (Term.fuel X Y) X Y <;> simp_all
  obtain ⟨R, run, s, er⟩ := usort1 T.length X T (by omega) kx kt
  exact ⟨R, run, s, er.trans (drop_at (κ := (fun x : Term => x)) (P := [X]) (y := X) (by simp) e)⟩

end Elixir.STTDescrProofsTest.USort

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-- `tuple/1` of static elements is the closed literal of them. -/
theorem tuple_run (l : List Term) (hl : ∀ e ∈ l, Static e) : ∃ k : Int,
    Elixir.Module.Types.Descr.«tuple/1» (Term.list l) =
      .ok (.map [(.atom "tuple", .tuple #[.integer k, .atom "closed", Term.list l])]) ∧
    KeyOk (.tuple #[.integer k, .atom "closed", Term.list l]) := by
  obtain ⟨se, run⟩ := descr_fields l hl [] [] Bool.false
  obtain ⟨k, leaf, key⟩ := leaf_new_key "closed" (Or.inr rfl) l
  refine ⟨k, ?_, key⟩
  have rev : Erlang.lists.«reverse/1» (Term.list l.reverse) = .ok (Term.list l) := by
    simpa using reverse1_list l.reverse
  simp only [Term.list, List.append_nil, boolAtom_false] at run
  cases l <;> simp_all [Elixir.Module.Types.Descr.«tuple/1»,
    Elixir.Module.Types.Descr.«tuple_descr/2», Elixir.Module.Types.Descr.«tuple_descr_static/2»,
    Elixir.Module.Types.Descr.«tuple_new/2», Term.list]


/-- The empty list type. -/
def nilT : Term := .map [(.atom "bitmap", .integer 4)]

theorem leaf_map_new {tag : Term} (ht : tag ≠ .atom "closed") (Y : List (Term × Term)) : ∃ k : Int,
    Elixir.Module.Types.Descr.«bdd_leaf_new/2» tag (.map Y) = .ok (.tuple #[.integer k, tag, .map Y]) := by
  obtain ⟨hash, hrun, -⟩ := Erlang.erlang.phash2_range (.cons tag (.map Y))
  refine ⟨hash, ?_⟩
  unfold Elixir.Module.Types.Descr.«bdd_leaf_new/2»
  split
  · exact absurd rfl ht
  · simp [hrun, Elixir.Module.Types.Descr.«bdd_leaf_key/2», Erlang.erlang.«is_list/1»]

/-- `list/1` and `non_empty_list/1` of a static element type: the literal of lists of its values ending in the empty
list, with the empty list for `list/1`. -/
theorem list_run {e : Term} (he : Static e) (m : Nat) : ∃ k : Int,
    Elixir.Module.Types.Descr.«list/1» (D m) e =
      .ok (.map [(.atom "list", .tuple #[.integer k, e, nilT]), (.atom "bitmap", .integer 4)]) ∧
    Elixir.Module.Types.Descr.«non_empty_list/1» (D m) e = .ok (.map [(.atom "list", .tuple #[.integer k, e, nilT])]) := by
  have ne : e ≠ .atom "closed" := by rcases he with rfl | ⟨X, rfl, -⟩ | ⟨r, -, -, rfl⟩ <;> simp
  obtain ⟨k, leaf⟩ := leaf_map_new ne [(.atom "bitmap", .integer 4)]
  have sn : Static (.map [(.atom "bitmap", .integer 4)]) := Or.inr (Or.inl ⟨_, rfl, by simp [mapLookup]⟩)
  refine ⟨k, ?_, ?_⟩
  · simp [Elixir.Module.Types.Descr.«list/1», Elixir.Module.Types.Descr.«list_descr/3», split_static he,
      split_static sn, Elixir.Module.Types.Descr.«list_descr_static/3», Erlang.maps.«take/2», mapLookup,
      Elixir.Module.Types.Descr.«list_new/2», nilT, leaf, Lynx.Except.orElse, Erlang.erlang.«==/2»]
    by_cases h : Term.compare (Term.fuel e (.map [])) e (.map []) = .eq <;> simp [h]
  · simp [Elixir.Module.Types.Descr.«non_empty_list/1», Elixir.Module.Types.Descr.«non_empty_list/2»,
      Elixir.Module.Types.Descr.«list_descr/3», split_static he,
      split_static sn, Elixir.Module.Types.Descr.«list_descr_static/3», Erlang.maps.«take/2», mapLookup,
      Elixir.Module.Types.Descr.«list_new/2», nilT, leaf, Lynx.Except.orElse, Erlang.erlang.«==/2»]
    by_cases h : Term.compare (Term.fuel e (.map [])) e (.map []) = .eq <;> simp [h]

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The values of the elements of tuple types, as `tuple_values/1` computes them. -/

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- The values a literal without negations holds at its positions: none when an element is empty, any for open
literals, and those of its elements for closed ones. -/
def PieceVal (den : Term → V → Prop) (p : Term) (y : V) : Prop :=
  ∃ (tag : String) (l : List Term), p = .tuple #[.atom tag, Term.list l] ∧ (∀ e ∈ l, ∃ y', den e y') ∧
    (tag = "open" ∨ ∃ e ∈ l, den e y)

theorem inT_get_closed : ∀ {l : List Term} {v : List V}, InT den Bool.true l v → ∀ (j : Nat) (y : V), v[j]? = some y → ∃ e ∈ l, den e y
  | [], [], _, j, y, hy => by simp at hy
  | [], _ :: _, h, _, _, _ => by simp [InT] at h
  | _ :: _, [], h, _, _, _ => by simp [InT] at h
  | x :: l, z :: v, h, j, y, hy => by
    simp only [InT] at h
    cases j with
    | zero => simp at hy; subst hy; exact ⟨x, List.mem_cons_self, h.1⟩
    | succ j =>
      obtain ⟨e, me, he⟩ := inT_get_closed h.2 j y (by simpa using hy)
      exact ⟨e, List.mem_cons_of_mem _ me, he⟩

/-- The elements of the tuples of a literal without negations are values of its positions. -/
theorem pieceIn_val {p : Term} (tp : Piece E p) {w : List V} (h : PieceIn den p w) {j : Nat} {y : V}
    (hy : w[j]? = some y) : PieceVal den p y := by
  obtain ⟨tag, l, rfl, g, -⟩ := tp
  have h := pieceIn_iff.mp h
  refine ⟨tag, l, rfl, inT_nonempty h, ?_⟩
  rcases g with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (inT_get_closed h j y hy)

theorem inT_exists_closed : ∀ {l : List Term}, (∀ e ∈ l, ∃ y', den e y') → ∃ w : List V, InT den Bool.true l w
  | [], _ => ⟨[], by simp [InT]⟩
  | x :: l, ne => by
    obtain ⟨yx, hx⟩ := ne x List.mem_cons_self
    obtain ⟨w, hw⟩ := inT_exists_closed (fun e me => ne e (List.mem_cons_of_mem _ me))
    exact ⟨yx :: w, by simp [InT, hx, hw]⟩

/-- Closed literals with values in every element hold a tuple with a value of any element. -/
theorem inT_witness_closed : ∀ {l : List Term}, (∀ e ∈ l, ∃ y', den e y') → ∀ {e : Term} {y : V}, e ∈ l → den e y →
    ∃ w, InT den Bool.true l w ∧ ∃ j : Nat, w[j]? = some y
  | [], _, _, _, me, _ => by simp at me
  | x :: l, ne, e, y, me, hy => by
    obtain ⟨y₀, hy₀⟩ := ne x List.mem_cons_self
    have ne' : ∀ e ∈ l, ∃ y', den e y' := fun e me => ne e (List.mem_cons_of_mem _ me)
    rcases List.mem_cons.mp me with rfl | me
    · obtain ⟨w, hw⟩ := inT_exists_closed ne'
      exact ⟨y :: w, by simp [InT, hy, hw], 0, by simp⟩
    · obtain ⟨w, hw, j, hj⟩ := inT_witness_closed ne' me hy
      exact ⟨y₀ :: w, by simp [InT, hy₀, hw], j + 1, by simpa using hj⟩

/-- Open literals with values in every element hold tuples of any length from theirs. -/
theorem inT_witness_open (y₀ : V) : ∀ {l : List Term}, (∀ e ∈ l, ∃ y', den e y') → ∀ N,
    ∃ w, InT den Bool.false l w ∧ N ≤ List.length w
  | [], _, N => ⟨List.replicate N y₀, InT.open_nil _, by simp⟩
  | x :: l, ne, N => by
    obtain ⟨yx, hx⟩ := ne x List.mem_cons_self
    obtain ⟨w, hw, lw⟩ := inT_witness_open y₀ (fun e me => ne e (List.mem_cons_of_mem _ me)) N
    exact ⟨yx :: w, by simp [InT, hx, hw], by simp; omega⟩

theorem inT_replicate {e : Term} : ∀ (s : Nat) (w : List V),
    InT den Bool.true (List.replicate s e) w ↔ w.length = s ∧ ∀ y ∈ w, den e y
  | 0, [] => by simp [InT]
  | 0, _ :: _ => by simp [InT]
  | _ + 1, [] => by simp [List.replicate_succ, InT]
  | s + 1, y :: w => by
    simp only [List.replicate_succ, InT, inT_replicate s w, List.length_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨h, rfl, h'⟩; exact ⟨rfl, h, h'⟩
    · rintro ⟨e, h, h'⟩; exact ⟨h, by omega, h'⟩

end

section
variable {t : Term} {n : Nat}

theorem dnf_top (k : Int) (m : Nat) : Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_no_negations/1» (D (m + 10))
    (.tuple #[.integer k, .atom "open", .nil]) = .ok (Term.list [.tuple #[.atom "open", .nil]]) := by
  rw [Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_no_negations/1»]
  rw [Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6».eq_def]
  simp [line_inter_tuple, Elixir.Module.Types.Descr.«tuple_line_intersection/3», Erlang.erlang.«length/1»,
    Elixir.Module.Types.Descr.«tuple_sizes_strategy/4», Elixir.Module.Types.Descr.«zip_intersection/4»,
    Erlang.lists.«flatmap/2», Erlang.lists.«flatmap_1/2»,
    Elixir.Module.Types.Descr.«-tuple_bdd_to_dnf_no_negations/1-fun-0-/1»,
    Elixir.Module.Types.Descr.«tuple_line_elements_empty?/2», Elixir.Module.Types.Descr.«tuple_eliminate_negations/3»,
    Elixir.Module.Types.Descr.«dedup_contiguous/1», Erlang.lists.«reverse/2», Erlang.erlang.«is_function/2»,
    Erlang.lists.«any/2», Erlang.lists.«foldl/3»]

/-- `sizes?/1` holds of lists of natural numbers. -/
theorem sizes_nat : ∀ {s : Term}, «sizes?/1» s = .ok (.atom "true") → ∃ ns : List Nat, s = Term.list (ns.map fun k : Nat => Term.integer (k : Int))
  | .cons a rest, h => by
    simp only [«sizes?/1», Lynx.Except.andAlso_eq_true] at h
    obtain ⟨⟨ha, hn⟩, hr⟩ := h
    obtain ⟨z, rfl⟩ : ∃ z : Int, a = .integer z := by
      cases a <;> simp [Erlang.erlang.«is_integer/1»] at ha
      exact ⟨_, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k : Nat, z = k := by
      refine ⟨z.toNat, ?_⟩
      by_cases neg : z < 0
      · simp [Erlang.erlang.«>=/2», Int.isGE_compare, neg] at hn
      · omega
    obtain ⟨ns, rfl⟩ := sizes_nat hr
    exact ⟨k :: ns, rfl⟩
  | .nil, _ => ⟨[], rfl⟩
  | .atom _, h | .integer _, h | .float _, h | .tuple _, h | .map _, h | .bitstring _ _ _, h
  | .function _ _ _ _ _, h | .pid _, h | .reference _, h => by
    simp [«sizes?/1», Erlang.erlang.«==/2»] at h

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {t : Term} {n : Nat}

theorem den_succ {a : Term} (ha : DE (level t n).E a) (v : PN t n) : (level t (n + 1)).den a v ↔ denD a v :=
  denN_of (DEG.notT ha)

/-- The list types of element types: lists of them ending in the empty list, and the empty list when `nil` holds. -/
def lTy (nil : Bool) (k : Int) (inner : Term) : Term :=
  if nil then .map [(.atom "list", .tuple #[.integer k, inner, nilT]), (.atom "bitmap", .integer 4)]
  else .map [(.atom "list", .tuple #[.integer k, inner, nilT])]

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs


section
variable {t : Term} {n : Nat}

theorem bitKind_inj {i j : Nat} (hi : i < 8) (hj : j < 8) (h : bitKind i = bitKind j) : i = j := by
  match i, hi, j, hj with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ | 5, _, 5, _ | 6, _, 6, _ | 7, _, 7, _ => rfl
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _ | 0, _, 6, _ | 0, _, 7, _
  | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _ | 1, _, 6, _ | 1, _, 7, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _ | 2, _, 6, _ | 2, _, 7, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 4, _ | 3, _, 5, _ | 3, _, 6, _ | 3, _, 7, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 5, _ | 4, _, 6, _ | 4, _, 7, _
  | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 6, _ | 5, _, 7, _
  | 6, _, 0, _ | 6, _, 1, _ | 6, _, 2, _ | 6, _, 3, _ | 6, _, 4, _ | 6, _, 5, _ | 6, _, 7, _
  | 7, _, 0, _ | 7, _, 1, _ | 7, _, 2, _ | 7, _, 3, _ | 7, _, 4, _ | 7, _, 5, _ | 7, _, 6, _ => simp [bitKind] at h

/-- Types of the keys of a kind, as `domain_key_to_descr/1` gives them: all points of that kind. -/
structure DomT (t : Term) (n : Nat) (d : String) (T : Term) : Prop where
  de : DE (level t n).E T
  static : Static T
  atoms : d = "atom" → ∀ v : PN t n, v.1.1 = "atom" → denD T v
  kinds : d ≠ "atom" → ∀ v : PN t n, ptKind v = d → denD T v

theorem domT_bit (i : Nat) (hi : i < 8) (ni : i ≠ 2) :
    DomT t n (bitKind i) (.map [(.atom "bitmap", .integer ((2 ^ i : Nat) : Int))]) := by
  have kb := kind_bit (t := t) (n := n) i hi
  refine ⟨kb.de, Or.inr (Or.inl ⟨_, rfl, by simp [mapLookup]⟩), fun h => absurd h ?_, fun _ v hv => ?_⟩
  · match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [bitKind]
  rw [denD_single]
  by_cases hb : v.1.1 = "bitmap"
  · have hp : v.1.2.1 < 8 := v.2.2.2.1 hb
    have := bitKind_inj hp hi (by simpa [ptKind, hb] using hv)
    refine ⟨hb, ?_⟩
    simp only [dn_bitmap, bitOf, Int.toNat_natCast, this, Nat.testBit_two_pow_self]
  · exfalso
    have hn := v.2.1
    simp only [ptKind, hb, ite_false] at hv
    rw [hv] at hn
    match i, hi, ni with
    | 0, _, _ | 1, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ => simp [bitKind, names] at hn

end

section
variable {t : Term} {n : Nat}

theorem bitKind_mem (i : Nat) : bitKind i ∈ ["binary", "bitstring_no_binary", "list", "integer", "float", "pid", "port",
    "reference"] := by
  unfold bitKind; split <;> simp

/-- Points of a kind outside the bitmap kinds are of that field. -/
theorem ptKind_field {v : PN t n} {d : String} (h : ptKind v = d) (hd : d = "atom" ∨ d = "fun" ∨ d = "map" ∨ d = "tuple") :
    v.1.1 = d := by
  unfold ptKind at h
  split at h
  · have := bitKind_mem v.1.2.1
    rw [h] at this
    rcases hd with rfl | rfl | rfl | rfl <;> simp at this
  · exact h

theorem domT_list : DomT t n "list"
    (.map [(.atom "list", .tuple #[.integer 46675407, .atom "term", .atom "term"]), (.atom "bitmap", .integer 4)]) := by
  have fl : FieldC (FunA (level t n).E) (TField (level t n).E) (LF (level t n).E) (MField (level t n).E) "list"
      (.tuple #[.integer 46675407, .atom "term", .atom "term"]) :=
    Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Bdd.leaf_iff.mpr ⟨_, _, _, rfl, (level t n).lef.term, (level t n).lef.term⟩⟩)))
  refine ⟨Or.inr ⟨_, rfl, fun q h => ?_, fun name w h => ?_⟩, Or.inr (Or.inl ⟨_, rfl, by simp [mapLookup]⟩),
    fun h => by simp at h, fun _ v hv => ?_⟩
  · simp only [mapLookup, List.find?_cons, List.find?_nil, equalExact_eq_decide] at h
    by_cases e : compareExact (fuel q (.atom "bitmap")) q (.atom "bitmap") = .eq
    · exact ⟨"bitmap", by simp [names], (compareExact_eq_atom _ _).mp e⟩
    · by_cases e' : compareExact (fuel q (.atom "list")) q (.atom "list") = .eq
      · exact ⟨"list", by simp [names], (compareExact_eq_atom _ _).mp e'⟩
      · simp [e, e'] at h
  · rw [lookup_cons_atom, lookup_cons_atom] at h
    by_cases e : "bitmap" = name
    · subst e; simp at h; subst h; exact Or.inl ⟨rfl, 4, rfl, by omega, by omega⟩
    · by_cases e' : "list" = name
      · subst e'; simp at h; subst h; exact fl
      · simp [e, e', mapLookup] at h
  · rw [denD_map]
    unfold ptKind at hv
    split at hv
    · rename_i hb
      have hp : v.1.2.1 < 8 := v.2.2.2.1 hb
      have : v.1.2.1 = 2 := bitKind_inj hp (by omega) hv
      rw [hb]
      simp [mapLookup, dn_bitmap, bitOf, this]
      decide
    · rw [hv]
      simp [mapLookup, dn_list, denL, isListTop]

/-- `domain_key_to_descr/1` gives every point of a kind. -/
theorem dkd_run {d : String} (hd : d ∈ domainKinds) :
    ∃ T, Elixir.Module.Types.Descr.«domain_key_to_descr/1» (.atom d) = .ok T ∧ DomT t n d T := by
  simp only [domainKinds, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨_, rfl, kind_atom.de, Or.inr (Or.inl ⟨_, rfl, by simp [mapLookup]⟩), fun _ v hv => ?_,
      fun h => absurd rfl h⟩
    rw [denD_single]; exact ⟨hv, by simp [dn_atom, amemV, mapLookup]⟩
  · exact ⟨_, rfl, by simpa [bitKind] using domT_bit (t := t) (n := n) 0 (by omega) (by omega)⟩
  · exact ⟨_, rfl, by simpa [bitKind] using domT_bit (t := t) (n := n) 1 (by omega) (by omega)⟩
  · exact ⟨_, rfl, by simpa [bitKind] using domT_bit (t := t) (n := n) 4 (by omega) (by omega)⟩
  · refine ⟨_, rfl, kind_fun.de, Or.inr (Or.inl ⟨_, rfl, by simp [mapLookup]⟩), fun h => by simp at h,
      fun _ v hv => ?_⟩
    rw [denD_single]; exact ⟨ptKind_field hv (by simp), dn_funTop _⟩
  · exact ⟨_, rfl, by simpa [bitKind] using domT_bit (t := t) (n := n) 3 (by omega) (by omega)⟩
  · exact ⟨_, rfl, domT_list⟩
  · refine ⟨_, rfl, mapTop_de, Or.inr (Or.inl ⟨_, rfl, by simp [mapLookup]⟩), fun h => by simp at h,
      fun _ v hv => (mapTop_den v).mpr (ptKind_field hv (by simp))⟩
  · exact ⟨_, rfl, by simpa [bitKind] using domT_bit (t := t) (n := n) 5 (by omega) (by omega)⟩
  · exact ⟨_, rfl, by simpa [bitKind] using domT_bit (t := t) (n := n) 6 (by omega) (by omega)⟩
  · exact ⟨_, rfl, by simpa [bitKind] using domT_bit (t := t) (n := n) 7 (by omega) (by omega)⟩
  · refine ⟨_, rfl, tupleTop_de, Or.inr (Or.inl ⟨_, rfl, by simp [mapLookup]⟩), fun h => by simp at h,
      fun _ v hv => (tupleTop_den v).mpr (ptKind_field hv (by simp))⟩

end

/-- The pair function `map_to_list/1` passes. -/
def mtlF : Term := .function false "Elixir.Module.Types.Descr" "-map_to_list/1-fun-0-" 2 #[]

/-- The type `domain_key_to_descr/1` gives a kind. -/
def dkdT (d : String) : Term :=
  match Elixir.Module.Types.Descr.«domain_key_to_descr/1» (.atom d) with
  | .ok T => T
  | .error _ => .map []

section
variable {t : Term} {n : Nat}

theorem dkdT_run {d : String} (hd : d ∈ domainKinds) :
    Elixir.Module.Types.Descr.«domain_key_to_descr/1» (.atom d) = .ok (dkdT d) ∧ DomT t n d (dkdT d) := by
  obtain ⟨T, run, hT⟩ := dkd_run (t := t) (n := n) hd
  have e : dkdT d = T := by simp [dkdT, run]
  rw [e]
  exact ⟨run, hT⟩

end

section
variable {t : Term} {n : Nat}

/-- Lines with an open tag. -/
def OpenLine (L : Term) : Prop := ∃ (l : Term) (negs : Term), L = .tuple #[.atom "open", l, negs]

end


end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-- The type of a single atom, as `atom/1` builds it. -/
def atomT (s : String) : Term := .map [(.atom "atom", .tuple #[.atom "union", .map [(.atom s, .nil)]])]

theorem atom_one (s : String) : Elixir.Module.Types.Descr.«atom/1» (Term.list [.atom s]) = .ok (atomT s) := by
  have pl : Term.properList? (Term.cons (.atom s) .nil) = some [.atom s] := Term.properList?_list [.atom s]
  simp [Elixir.Module.Types.Descr.«atom/1», Elixir.Module.Types.Descr.«atom_new/1», Erlang.erlang.«is_list/1»,
    Erlang.sets.«from_list/2», Erlang.sets.«from_list/1», atomT, Term.list, pl]


section
variable {t : Term} {n : Nat}

/-- Seen keys: atoms mapped to `[]`. -/
def SeenOk (S : List (Term × Term)) : Prop := ∀ e ∈ S, ∃ s, e = (.atom s, .nil)

theorem seen_lookup {S : List (Term × Term)} (hS : SeenOk S) (s : String) :
    (mapLookup S (.atom s)).isSome = Bool.true ↔ (Term.atom s, Term.nil) ∈ S := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    rw [mapLookup] at hv
    simp only [equalExact_eq_decide] at hv
    cases e : S.find? (fun entry => decide (compareExact (fuel (.atom s) entry.1) (.atom s) entry.1 = .eq)) with
    | none => rw [e] at hv; cases hv
    | some r =>
      have mr := List.mem_of_find?_eq_some e
      have := List.find?_some e
      simp only [decide_eq_true_eq] at this
      obtain ⟨s', rfl⟩ := hS r mr
      have : s = s' := by simpa using this
      subst this
      exact mr
  · intro h
    rw [mapLookup]
    simp only [equalExact_eq_decide]
    cases e : S.find? (fun entry => decide (compareExact (fuel (.atom s) entry.1) (.atom s) entry.1 = .eq)) with
    | none => exact absurd (List.find?_eq_none.mp e _ h) (by simp)
    | some r => simp

end

section
variable {t : Term} {n : Nat}

/-- Literals whose field keys are all seen. -/
def SeenNamed (S : List (Term × Term)) (t : Term) : Prop :=
  ∀ (k : Int) (tag : Term) (l : List (Term × Term)), t = .tuple #[.integer k, tag, fieldsTerm l] →
    ∀ s ∈ keyStrs l, (Term.atom s, Term.nil) ∈ S

theorem seenNamed_mono {a b : List (Term × Term)} (h : ∀ e ∈ a, e ∈ b) {t : Term} (ht : SeenNamed a t) :
    SeenNamed b t :=
  fun k tag l e s ms => h _ (ht k tag l e s ms)

end

end Elixir.STTDescrProofsTest.Nest

-- Putting a key into map types pops the key from the lines of their maps, unites the remaining maps, and stores
-- the key into every literal of the result, and into the open map that ends the paths without a positive literal.
namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- Map literals without a field at an atom key. -/
def Lacks (a : String) (t : Term) : Prop :=
  ∀ (k : Int) (tag : Term) (l : List (Term × Term)), t = .tuple #[.integer k, tag, fieldsTerm l] →
    mapLookup l (.atom a) = none

/-- A literal without a field at a key holds a map with the key removed exactly when it allows the map at its other
keys. -/
theorem msemExcept_erase {tag : Term} {l : List (Term × Term)} {a : String} (la : mapLookup l (.atom a) = none)
    (w : MW V) : MSemExcept den tag l a w ↔ MSem den tag l (eraseK a w) := by
  constructor
  · rintro ⟨h, hd⟩
    refine ⟨fun s => ?_, fun k i => by simpa [eraseK] using hd k i⟩
    by_cases e : s = a
    · subst e
      simp only [FSem, la, eraseK, ite_true]
      exact tagSem_none tag "atom"
    · have : (MKey.atom s) ≠ .atom a := fun h => e (MKey.atom.inj h)
      simpa [eraseK, this] using h s e
  · intro h
    refine ⟨fun s e => ?_, fun k i => by simpa [eraseK] using h.doms k i⟩
    have : (MKey.atom s) ≠ .atom a := fun h => e (MKey.atom.inj h)
    simpa [eraseK, this] using h s

/-- The field a put stores: a required value of a type. -/
theorem putField_sem {v : Term} (o : Option V) :
    FieldSem den (.tuple #[v, .atom "false"]) o ↔ ∃ x, o = some x ∧ den v x := by
  constructor
  · rintro ⟨t, opt, e, ⟨-, rfl⟩ | ⟨x, rfl, hx⟩⟩
    · simp [boolAtom] at e
    · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
      obtain ⟨rfl, -⟩ := e
      exact ⟨x, rfl, hx⟩
  · rintro ⟨x, rfl, hx⟩
    exact ⟨v, Bool.false, rfl, Or.inr ⟨x, rfl, hx⟩⟩

/-- What a put stores at its key: some value of the type. -/
def PutAt (den : Term → V → Prop) (v : Term) (a : String) (w : MW V) : Prop := ∃ x, w (.atom a) = some x ∧ den v x

theorem putFieldV {v : Term} (hv : E v) : FieldValue E (.tuple #[v, .atom "false"]) := ⟨v, Bool.false, rfl, hv⟩

/-- `map_put_key_leaf/4` stores a required field into a literal without the key: its maps are those of the literal
with the key set to a value of the type. -/
theorem put_leaf (ob : OptBase E V den K) (a : String) {v : Term} (hv : E v) {lit : Term} (hl : MLit E lit)
    (la : Lacks a lit) :
    ∃ lit', Elixir.Module.Types.Descr.«map_put_key_leaf/4» lit (.atom a) v (.atom "false") = .ok lit' ∧
      MLit E lit' ∧ IsLeaf lit' ∧
      ∀ w, valM E den w lit' = (valM E den (eraseK a w) lit && bp (PutAt den v a w)) := by
  obtain ⟨⟨k, tag, l, rfl, g, sl⟩, -, -⟩ := hl
  have lka := la k tag l rfl
  obtain ⟨k', l', runS, leaf, ml', sem⟩ := store_leaf (den := den) ob id g sl a (putFieldV hv)
  refine ⟨_, ?_, ml', ⟨k', tag, fieldsTerm l', rfl⟩, fun w => ?_⟩
  · unfold Elixir.Module.Types.Descr.«map_put_key_leaf/4»
    simp [runS, leaf]
  · apply Bool.eq_iff_iff.mpr
    rw [sem w, Bool.and_eq_true, valM_leaf ob sl g, bp_true, putField_sem, ← msemExcept_erase lka]
    rfl

/-- `map_put_key_leaf/4` stores a required field into the top literal: its maps are those with the key set to a value
of the type. -/
theorem put_top (ob : OptBase E V den K) (a : String) {v : Term} (hv : E v) (k : Int := 61102469) :
    ∃ lit', Elixir.Module.Types.Descr.«map_put_key_leaf/4» (.tuple #[.integer k, .atom "open", .nil]) (.atom a)
        v (.atom "false") = .ok lit' ∧ MLit E lit' ∧ IsLeaf lit' ∧ ∀ w, valM E den w lit' = bp (PutAt den v a w) := by
  have sl : FieldsV E [] := ⟨by simp, by simp⟩
  obtain ⟨k', l', runS, leaf, ml', sem⟩ := store_leaf (den := den) ob id (Or.inl rfl) sl a (putFieldV hv)
  refine ⟨_, ?_, ml', ⟨k', .atom "open", fieldsTerm l', rfl⟩, fun w => ?_⟩
  · unfold Elixir.Module.Types.Descr.«map_put_key_leaf/4»
    have e : fieldsTerm ([] : List (Term × Term)) = .nil := rfl
    rw [e] at runS
    simp [runS, leaf]
  · apply Bool.eq_iff_iff.mpr
    rw [sem w, bp_true, putField_sem]
    exact ⟨fun h => h.2, fun h => ⟨⟨fun s _ => Or.inl rfl, fun k i => Or.inl rfl⟩, h⟩⟩

/-- What `map_put_key_leaf/4` does with a value and an optional flag: on literals without the key, the new literal
holds the maps of the literal with the key removed and that `P` accepts; on the top literal, the maps `P` accepts. -/
structure LeafPut (E : Term → Prop) (den : Term → V → Prop) (a : String) (v ov : Term) (P : MW V → Prop) : Prop where
  leaf : ∀ {lit}, MLit E lit → Lacks a lit → ∃ lit', Elixir.Module.Types.Descr.«map_put_key_leaf/4» lit (.atom a) v ov =
    .ok lit' ∧ MLit E lit' ∧ IsLeaf lit' ∧ ∀ w, valM E den w lit' = (valM E den (eraseK a w) lit && bp (P w))
  top : ∀ k : Int, ∃ lit', Elixir.Module.Types.Descr.«map_put_key_leaf/4» (.tuple #[.integer k, .atom "open", .nil])
    (.atom a) v ov = .ok lit' ∧ MLit E lit' ∧ IsLeaf lit' ∧ ∀ w, valM E den w lit' = bp (P w)

/-- Puts store a required field of a type. -/
theorem leafPut_put (ob : OptBase E V den K) (a : String) {v : Term} (hv : E v) :
    LeafPut E den a v (.atom "false") (PutAt den v a) :=
  ⟨fun hl la => put_leaf ob a hv hl la, fun k => put_top ob a hv k⟩

/-- The field a deletion stores: an absent key. -/
theorem delField_sem (ob : OptBase E V den K) (o : Option V) :
    FieldSem den (.tuple #[.map [], .atom "true"]) o ↔ o = none := by
  rw [show (Term.atom "true") = boolAtom Bool.true from rfl, fieldSem_mk]
  constructor
  · rintro (⟨h, -⟩ | ⟨x, rfl, hx⟩)
    · exact h
    · exact absurd (by rw [show (Term.atom "false") = boolAtom Bool.false from rfl, fieldSem_mk]; exact Or.inr ⟨x, rfl, hx⟩)
        ((none_field (den := den) ob).2 (some x))
  · intro h; exact Or.inl ⟨h, rfl⟩

/-- Deletions remove the key: closed literals already lack it, others store an absent field. -/
theorem leafPut_del (ob : OptBase E V den K) (a : String) :
    LeafPut E den a (.map []) (.atom "true") (fun w => w (.atom a) = none) where
  leaf := by
    intro lit hl la
    obtain ⟨⟨k, tag, l, rfl, g, sl⟩, ntop, key⟩ := hl
    have lka := la k tag l rfl
    have hd : FieldValue E (.tuple #[.map [], .atom "true"]) := ⟨.map [], Bool.true, rfl, ob.none⟩
    by_cases closed : tag = .atom "closed"
    · subst closed
      refine ⟨_, ?_, ⟨⟨k, _, l, rfl, g, sl⟩, ntop, key⟩, ⟨k, _, _, rfl⟩, fun w => ?_⟩
      · unfold Elixir.Module.Types.Descr.«map_put_key_leaf/4»
        simp [Erlang.erlang.«==/2»]
      · apply Bool.eq_iff_iff.mpr
        rw [Bool.and_eq_true, valM_leaf ob sl g, valM_leaf ob sl g, bp_true, msem_split_absent ob g lka,
          fieldSem_tagV ob.mopsE ob.mdopsE ob.semR.sound g, tagSem_atom, ← msemExcept_erase lka]
        simp
    · obtain ⟨k', l', runS, leaf, ml', sem⟩ := store_leaf (den := den) ob id g sl a hd
      refine ⟨_, ?_, ml', ⟨k', tag, fieldsTerm l', rfl⟩, fun w => ?_⟩
      · unfold Elixir.Module.Types.Descr.«map_put_key_leaf/4»
        rcases g with rfl | rfl | ⟨dl, rfl, -⟩
        · simp [runS, leaf]
        · exact absurd rfl closed
        · have ne := fieldsTerm_ne_atom dl "closed"
          generalize fieldsTerm dl = T at ne runS leaf ⊢
          split
          · rename_i h₁ _; exact absurd (tuple3_inj h₁).2.1 ne
          · simp [runS, leaf]
      · apply Bool.eq_iff_iff.mpr
        rw [sem w, Bool.and_eq_true, valM_leaf ob sl g, bp_true, delField_sem ob, ← msemExcept_erase lka]
  top := by
    intro k
    have sl : FieldsV E [] := ⟨by simp, by simp⟩
    have hd : FieldValue E (.tuple #[.map [], .atom "true"]) := ⟨.map [], Bool.true, rfl, ob.none⟩
    obtain ⟨k', l', runS, leaf, ml', sem⟩ := store_leaf (den := den) ob id (Or.inl rfl) sl a hd
    refine ⟨_, ?_, ml', ⟨k', .atom "open", fieldsTerm l', rfl⟩, fun w => ?_⟩
    · unfold Elixir.Module.Types.Descr.«map_put_key_leaf/4»
      have e : fieldsTerm ([] : List (Term × Term)) = .nil := rfl
      rw [e] at runS
      simp [runS, leaf]
    · apply Bool.eq_iff_iff.mpr
      rw [sem w, bp_true, delField_sem ob]
      exact ⟨fun h => h.2, fun h => ⟨⟨fun s _ => Or.inl rfl, fun k i => Or.inl rfl⟩, h⟩⟩

/-- `map_put_key_before?/2` checks that a literal comes before every literal of a BDD, by its head. -/
theorem put_before {ok : Term → Prop} {b : Term} (wb : Bdd ok b) (lit : Term) :
    Elixir.Module.Types.Descr.«map_put_key_before?/2» lit b =
      .ok (boolAtom (bp (∀ l, head b = some l → compare (fuel lit l) lit l = .lt))) := by
  unfold Elixir.Module.Types.Descr.«map_put_key_before?/2»
  rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h, l, c, u, d, rfl⟩
  · simp [Lynx.Term.isMember, head, boolAtom]
  · simp [Lynx.Term.isMember, head, boolAtom]
  · by_cases e : compare (fuel lit (.tuple #[.integer k, x, y])) lit (.tuple #[.integer k, x, y]) = .lt
    · simp [Lynx.Term.isMember, head, boolAtom, Erlang.erlang.«</2», e, Term.true]
    · simp [Lynx.Term.isMember, head, boolAtom, Erlang.erlang.«</2», e, Term.false,
        Ordering.isLT_iff_eq_lt]
  · by_cases e : compare (fuel lit l) lit l = .lt
    · simp [Lynx.Term.isMember, head, boolAtom, Erlang.erlang.«</2», e, Term.true]
    · simp [Lynx.Term.isMember, head, boolAtom, Erlang.erlang.«</2», e, Term.false,
        Ordering.isLT_iff_eq_lt]

/-- What `map_put_key_bdd/5` guarantees on a BDD: the result is an ordered BDD of literals whose maps, among those
whose key holds a value of the type, are the maps of the BDD with the key removed. Without a positive literal on the
path, it holds no other maps. -/
def PutBdd (E : Term → Prop) (den : Term → V → Prop) (a : String) (v ov : Term) (P : MW V → Prop) (r : Term)
    (p : Bool) : Prop :=
  ∃ r', Elixir.Module.Types.Descr.«map_put_key_bdd/5» r (.atom a) v ov (boolAtom p) = .ok r' ∧
    Bdd (MLit E) r' ∧ ∀ w : MW V,
      (P w → eval (valM E den w) r' = eval (valM E den (eraseK a w)) r) ∧
      (p = Bool.false → ¬P w → eval (valM E den w) r' = Bool.false)

/-- The node `map_put_key_bdd/5` builds from a stored literal and the stored children, either as is or with BDD
operations, holds the propositional node of its parts. -/
theorem put_node {lit c u d : Term} (ml : MLit E lit) (il : IsLeaf lit) (wc : Bdd (MLit E) c) (wu : Bdd (MLit E) u)
    (wd : Bdd (MLit E) d) (B : Term) (hB : B = boolAtom (bp ((∀ l, head c = some l → compare (fuel lit l) lit l = .lt) ∧
      (∀ l, head u = some l → compare (fuel lit l) lit l = .lt) ∧ (∀ l, head d = some l → compare (fuel lit l) lit l = .lt)))) :
    ∃ r, ((fun {lynxValue : Type}
            (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
            (lynxNext : Unit → Except Lynx.Exception lynxValue) => lynxBody lynxNext)
          (fun lynxMatchNext =>
            match B with
            | _v_3 =>
              Lynx.Except.guard (Except.ok (Lynx.Term.isMember B [Lynx.Term.atom "false", Lynx.Term.atom "nil"]))
                (fun _ => do
                  let _17 ← Elixir.Module.Types.Descr.«bdd_intersection/2» lit c
                  let _18 ← Elixir.Module.Types.Descr.«bdd_union/2» _17 u
                  let _16 ← Elixir.Module.Types.Descr.«bdd_difference/2» d lit
                  Elixir.Module.Types.Descr.«bdd_union/2» _18 _16)
                lynxMatchNext)
          (fun (_ : Unit) => match B with | _29 => Elixir.Module.Types.Descr.«bdd_node_new/4» lit c u d)) = .ok r ∧
      Bdd (MLit E) r ∧ ∀ w : MW V, eval (valM E den w) r =
        ((valM E den w lit && eval (valM E den w) c) || eval (valM E den w) u || (!valM E den w lit && eval (valM E den w) d)) := by
  have wl : Bdd (MLit E) lit := by obtain ⟨k, x, y, rfl⟩ := il; exact Bdd.leaf_iff.mpr ml
  by_cases ord : (∀ l, head c = some l → compare (fuel lit l) lit l = .lt) ∧
      (∀ l, head u = some l → compare (fuel lit l) lit l = .lt) ∧ (∀ l, head d = some l → compare (fuel lit l) lit l = .lt)
  · rw [bp_true.mpr ord] at hB
    subst hB
    obtain ⟨h, run⟩ := node_new lit c u d il wc wu wd
    refine ⟨.tuple #[.integer h, lit, c, u, d], ?_, ?_, fun w => by simp⟩
    · simp [Lynx.Term.isMember, boolAtom, run]
    · obtain ⟨k, x, y, rfl⟩ := il
      exact Bdd.node_iff.mpr ⟨⟨k, x, y, rfl⟩, ml, wc.raise ord.1, wu.raise ord.2.1, wd.raise ord.2.2⟩
  · rw [bp_false.mpr ord] at hB
    subst hB
    obtain ⟨i, ri, oi, si⟩ := inter_ok wl wc
    obtain ⟨j, rj, oj, sj⟩ := union_ok (oi _ wl wc) wu
    obtain ⟨e, re, oe, se⟩ := diff_ok wd wl
    obtain ⟨r, rr, or_, sr⟩ := union_ok (oj _ (oi _ wl wc) wu) (oe _ wd wl)
    refine ⟨r, ?_, or_ _ (oj _ (oi _ wl wc) wu) (oe _ wd wl), fun w => ?_⟩
    · simp [Lynx.Term.isMember, boolAtom, ri, rj, re, rr]
    · have resp := valM_resp (E := E) (den := den) w
      obtain ⟨k, x, y, rfl⟩ := il
      rw [sr _ resp, sj _ resp, si _ resp, se _ resp]
      simp only [eval_leaf]
      cases valM E den w (.tuple #[.integer k, x, y]) <;> simp

/-- `map_put_key_bdd/5` on ordered BDDs of literals without the key. -/
theorem put_bdd (a : String) {v ov : Term} {P : MW V → Prop} (lp : LeafPut E den a v ov P) :
    ∀ (ok : Term → Prop) (r : Term), Bdd ok r → (∀ t, ok t → MLit E t ∧ Lacks a t) → ∀ p,
      PutBdd E den a v ov P r p := by
  refine Bdd.induction (P := fun ok r => (∀ t, ok t → MLit E t ∧ Lacks a t) → ∀ p, PutBdd E den a v ov P r p)
    ?_ ?_ ?_ ?_
  · intro ok _ p
    cases p
    · obtain ⟨lit', run, ml', il', sem⟩ := lp.top 61102469
      refine ⟨lit', ?_, by obtain ⟨k, x, y, rfl⟩ := il'; exact Bdd.leaf_iff.mpr ml', fun w => ⟨fun h => ?_, fun _ h => ?_⟩⟩
      · simp [Elixir.Module.Types.Descr.«map_put_key_bdd/5», boolAtom, run]
      · obtain ⟨k, x, y, rfl⟩ := il'; simp [sem, h]
      · obtain ⟨k, x, y, rfl⟩ := il'; simp [sem, h]
    · refine ⟨.atom "bdd_top", ?_, Bdd.top, fun w => ⟨fun _ => by simp, fun h => by cases h⟩⟩
      simp [Elixir.Module.Types.Descr.«map_put_key_bdd/5», boolAtom]
  · intro ok _ p
    refine ⟨.atom "bdd_bot", ?_, Bdd.bot, fun w => ⟨fun _ => by simp, fun _ _ => by simp⟩⟩
    simp [Elixir.Module.Types.Descr.«map_put_key_bdd/5»]
  · intro ok k x y okl hok p
    obtain ⟨ml, la⟩ := hok _ okl
    obtain ⟨lit', run, ml', il', sem⟩ := lp.leaf ml la
    refine ⟨lit', ?_, by obtain ⟨k, x, y, rfl⟩ := il'; exact Bdd.leaf_iff.mpr ml', fun w => ⟨fun h => ?_, fun _ h => ?_⟩⟩
    · simp [Elixir.Module.Types.Descr.«map_put_key_bdd/5», run]
    · obtain ⟨k, x, y, rfl⟩ := il'; simp [sem, h]
    · obtain ⟨k, x, y, rfl⟩ := il'; simp [sem, h]
  · intro ok h lit c u d il okl _ _ _ ic iu id hok p
    obtain ⟨ml, la⟩ := hok _ okl
    have hok' : ∀ t, Above ok lit t → MLit E t ∧ Lacks a t := fun t ht => hok t ht.1
    obtain ⟨lit', rl, ml', il', sl⟩ := lp.leaf ml la
    obtain ⟨c', rc, wc, sc⟩ := ic hok' Bool.true
    obtain ⟨u', ru, wu, su⟩ := iu hok' p
    obtain ⟨d', rd, wd, sd⟩ := id hok' p
    have bc := put_before wc lit'
    have bu := put_before wu lit'
    have bd := put_before wd lit'
    obtain ⟨r, rr, wr, sr⟩ := put_node (den := den) ml' il' wc wu wd _ rfl
    refine ⟨r, ?_, wr, fun w => ⟨fun hw => ?_, fun hp hw => ?_⟩⟩
    · have rc' : Elixir.Module.Types.Descr.«map_put_key_bdd/5» c (.atom a) v ov (.atom "true") = .ok c' := rc
      rw [Elixir.Module.Types.Descr.«map_put_key_bdd/5».eq_def]
      simp only [rl, rc', ru, rd, bu, bd, bc, Lynx.Except.ok_bind]
      rw [← rr]
      rw [← bp_and, ← bp_and]
      generalize bp (∀ l, head c' = some l → compare (fuel lit' l) lit' l = .lt) = x
      generalize bp (∀ l, head u' = some l → compare (fuel lit' l) lit' l = .lt) = y
      generalize bp (∀ l, head d' = some l → compare (fuel lit' l) lit' l = .lt) = z
      cases x <;> cases y <;> cases z <;> simp [boolAtom]
    · rw [sr w, sl w, (sc w).1 hw, (su w).1 hw, (sd w).1 hw, eval_node]
      simp [bp_true.mpr hw]
    · rw [sr w, sl w, (su w).2 hp hw, (sd w).2 hp hw]
      simp [bp_false.mpr hw]

section
variable {E Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

/-- `map_put_key_leaf/4` keeps the literals of a class holding the value. -/
theorem put_leafM (ob : OptBase Ty V den K) (inc : ∀ {a}, E a → Ty a) (a : String) {v : Term} (hv : E v) {ov : Term}
    (hov : ov = .atom "false" ∨ (ov = .atom "true" ∧ v = .map [])) {lit : Term} (hl : MLit E lit) :
    ∃ lit', Elixir.Module.Types.Descr.«map_put_key_leaf/4» lit (.atom a) v ov = .ok lit' ∧
      MLit E lit' ∧ IsLeaf lit' := by
  have hl₀ := hl
  obtain ⟨⟨k, tag, l, rfl, g, sl⟩, -, -⟩ := hl
  have fv : FieldValue E (.tuple #[v, ov]) := by
    rcases hov with rfl | ⟨rfl, -⟩
    · exact ⟨v, Bool.false, rfl, hv⟩
    · exact ⟨v, Bool.true, rfl, hv⟩
  obtain ⟨k', l', runS, leaf, ml', -⟩ := store_leaf (den := den) ob inc g sl a fv
  rcases hov with rfl | ⟨rfl, rfl⟩
  · refine ⟨_, ?_, ml', ⟨k', tag, fieldsTerm l', rfl⟩⟩
    unfold Elixir.Module.Types.Descr.«map_put_key_leaf/4»
    simp [runS, leaf]
  · by_cases hc : tag = .atom "closed"
    · subst hc
      refine ⟨_, ?_, hl₀, ⟨k, .atom "closed", fieldsTerm l, rfl⟩⟩
      unfold Elixir.Module.Types.Descr.«map_put_key_leaf/4»
      simp
    · refine ⟨_, ?_, ml', ⟨k', tag, fieldsTerm l', rfl⟩⟩
      unfold Elixir.Module.Types.Descr.«map_put_key_leaf/4»
      split <;> simp_all

theorem put_topM (ob : OptBase Ty V den K) (inc : ∀ {a}, E a → Ty a) (a : String) {v : Term} (hv : E v) {ov : Term}
    (hov : ov = .atom "false" ∨ (ov = .atom "true" ∧ v = .map [])) (k : Int) :
    ∃ lit', Elixir.Module.Types.Descr.«map_put_key_leaf/4» (.tuple #[.integer k, .atom "open", .nil]) (.atom a)
        v ov = .ok lit' ∧ MLit E lit' ∧ IsLeaf lit' := by
  have sl : FieldsV E [] := ⟨by simp, by simp⟩
  have fv : FieldValue E (.tuple #[v, ov]) := by
    rcases hov with rfl | ⟨rfl, -⟩
    · exact ⟨v, Bool.false, rfl, hv⟩
    · exact ⟨v, Bool.true, rfl, hv⟩
  obtain ⟨k', l', runS, leaf, ml', -⟩ := store_leaf (den := den) ob inc (Or.inl rfl) sl a fv
  refine ⟨_, ?_, ml', ⟨k', .atom "open", fieldsTerm l', rfl⟩⟩
  unfold Elixir.Module.Types.Descr.«map_put_key_leaf/4»
  have e : fieldsTerm ([] : List (Term × Term)) = .nil := rfl
  rw [e] at runS
  rcases hov with rfl | ⟨rfl, rfl⟩ <;> simp [runS, leaf]

end

section
variable {C : Term → Prop}

/-- `map_put_key_bdd/5` keeps a class of literals whose leaf puts keep it. -/
theorem put_bdd_cls (a : String) {v ov : Term}
    (leafC : ∀ {lit}, MLit C lit → Lacks a lit → ∃ lit',
      Elixir.Module.Types.Descr.«map_put_key_leaf/4» lit (.atom a) v ov = .ok lit' ∧ MLit C lit' ∧ IsLeaf lit')
    (topC : ∀ k : Int, ∃ lit', Elixir.Module.Types.Descr.«map_put_key_leaf/4» (.tuple #[.integer k, .atom "open", .nil])
      (.atom a) v ov = .ok lit' ∧ MLit C lit' ∧ IsLeaf lit') :
    ∀ (ok : Term → Prop) (r : Term), Bdd ok r → (∀ t, ok t → MLit C t ∧ Lacks a t) → ∀ p,
      ∃ r', Elixir.Module.Types.Descr.«map_put_key_bdd/5» r (.atom a) v ov (boolAtom p) = .ok r' ∧
        Bdd (MLit C) r' := by
  refine Bdd.induction (P := fun ok r => (∀ t, ok t → MLit C t ∧ Lacks a t) → ∀ p,
    ∃ r', Elixir.Module.Types.Descr.«map_put_key_bdd/5» r (.atom a) v ov (boolAtom p) = .ok r' ∧ Bdd (MLit C) r')
    ?_ ?_ ?_ ?_
  · intro ok _ p
    cases p
    · obtain ⟨lit', run, ml', il'⟩ := topC 61102469
      refine ⟨lit', ?_, by obtain ⟨k, x, y, rfl⟩ := il'; exact Bdd.leaf_iff.mpr ml'⟩
      simp [Elixir.Module.Types.Descr.«map_put_key_bdd/5», boolAtom, run]
    · refine ⟨.atom "bdd_top", ?_, Bdd.top⟩
      simp [Elixir.Module.Types.Descr.«map_put_key_bdd/5», boolAtom]
  · intro ok _ p
    refine ⟨.atom "bdd_bot", ?_, Bdd.bot⟩
    simp [Elixir.Module.Types.Descr.«map_put_key_bdd/5»]
  · intro ok k x y okl hok p
    obtain ⟨ml, la⟩ := hok _ okl
    obtain ⟨lit', run, ml', il'⟩ := leafC ml la
    refine ⟨lit', ?_, by obtain ⟨k, x, y, rfl⟩ := il'; exact Bdd.leaf_iff.mpr ml'⟩
    simp [Elixir.Module.Types.Descr.«map_put_key_bdd/5», run]
  · intro ok h lit c u d il okl _ _ _ ic iu id hok p
    obtain ⟨ml, la⟩ := hok _ okl
    have hok' : ∀ t, Above ok lit t → MLit C t ∧ Lacks a t := fun t ht => hok t ht.1
    obtain ⟨lit', rl, ml', il'⟩ := leafC ml la
    obtain ⟨c', rc, wc⟩ := ic hok' Bool.true
    obtain ⟨u', ru, wu⟩ := iu hok' p
    obtain ⟨d', rd, wd⟩ := id hok' p
    have bc := put_before wc lit'
    have bu := put_before wu lit'
    have bd := put_before wd lit'
    obtain ⟨r, rr, wr, -⟩ := put_node (V := Unit) (den := fun _ _ => True) ml' il' wc wu wd _ rfl
    refine ⟨r, ?_, wr⟩
    have rc' : Elixir.Module.Types.Descr.«map_put_key_bdd/5» c (.atom a) v ov (.atom "true") = .ok c' := rc
    rw [Elixir.Module.Types.Descr.«map_put_key_bdd/5».eq_def]
    simp only [rl, rc', ru, rd, bu, bd, bc, Lynx.Except.ok_bind]
    rw [← rr]
    rw [← bp_and, ← bp_and]
    generalize bp (∀ l, head c' = some l → compare (fuel lit' l) lit' l = .lt) = x
    generalize bp (∀ l, head u' = some l → compare (fuel lit' l) lit' l = .lt) = y
    generalize bp (∀ l, head d' = some l → compare (fuel lit' l) lit' l = .lt) = z
    cases x <;> cases y <;> cases z <;> simp [boolAtom]

end

theorem field_union_val (ob : OptBase E V den K) {f g : Term} (hf : FieldValue E f)
    (hg : FieldValue E g) : ∃ h, FieldValue E h ∧
      (∀ m, K ≤ m → Elixir.Module.Types.Descr.«field_union/2» (D m) f g = .ok h) ∧
      ∀ o, FieldSem den h o ↔ FieldSem den f o ∨ FieldSem den g o := by
  obtain ⟨t₁, o₁, rfl, h₁⟩ := hf
  obtain ⟨t₂, o₂, rfl, h₂⟩ := hg
  obtain ⟨c, hc, run, sem⟩ := ob.union h₁ h₂
  refine ⟨.tuple #[c, boolAtom (o₁ || o₂)], ⟨c, _, rfl, hc⟩, fun m hm => ?_, fun o => ?_⟩
  · simp only [Elixir.Module.Types.Descr.«field_union/2», run m hm]
    cases o₁ <;> cases o₂ <;> simp [boolAtom, Lynx.Except.orElse]
  · rw [fieldSem_mk, fieldSem_mk, fieldSem_mk]
    cases o with
    | none => cases o₁ <;> cases o₂ <;> simp
    | some x =>
      simp only [reduceCtorEq, false_and, Option.some.injEq, exists_eq_left', false_or, sem x]

/-- `map_pair_projection_keeps_full_snd?/2` checks for a value at the key outside every negated pair. -/
theorem mkeeps_snd (ob : OptBase E V den K) (P : List Term) (hP : ∀ p ∈ P, MPairOk E p)
    {field : Term} (hf : FieldValue E field) : ∃ s : Bool,
      (∀ m, K + 5 ≤ m → Elixir.Module.Types.Descr.«map_pair_projection_keeps_full_snd?/2» (D m) (Term.list P) field =
        .ok (boolAtom s)) ∧
      (s = Bool.true ↔ ∃ o, FieldSem den field o ∧ ∀ p ∈ P, ∀ f nb, p = .tuple #[f, nb] → ¬FieldSem den f o) := by
  obtain ⟨u, ⟨tu, su⟩, run⟩ := foldl_rel_atU (K := K + 5) "Elixir.Module.Types.Descr"
    "-map_pair_projection_keeps_full_snd?/2-fun-0-" #[]
    (fun pre a => FieldValue E a ∧ ∀ o, FieldSem den a o ↔ ∃ p ∈ pre, ∃ f b, p = .tuple #[f, b] ∧ FieldSem den f o) P
    (fun pre x a mx ⟨ta, sa⟩ => by
      obtain ⟨f, b, rfl, hf', -⟩ := hP x mx
      obtain ⟨r, tr, run, sr⟩ := field_union_val (den := den) ob hf' ta
      refine ⟨r, ⟨tr, fun o => ?_⟩, fun m hm => ?_⟩
      · rw [sr, sa]
        constructor
        · rintro (h | ⟨p, mp, h⟩)
          · exact ⟨_, by simp, f, b, rfl, h⟩
          · exact ⟨p, by simp [mp], h⟩
        · rintro ⟨p, mp, f', b', e, h⟩
          simp only [List.mem_append, List.mem_singleton] at mp
          rcases mp with mp | rfl
          · exact Or.inr ⟨p, mp, f', b', e, h⟩
          · simp only [Term.tuple.injEq] at e
            obtain ⟨rfl, rfl, -⟩ := e
            exact Or.inl h
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [Erlang.program.«Elixir.Module.Types.Descr:-map_pair_projection_keeps_full_snd?/2-fun-0-/2».pure]
        simpa [Elixir.Module.Types.Descr.«-map_pair_projection_keeps_full_snd?/2-fun-0-/2»] using run k (by omega))
    (.tuple #[.map [], .atom "false"]) ⟨(none_field ob).1, fun o => by simp [(none_field (den := den) ob).2 o]⟩
  obtain ⟨d, td, rd, sd⟩ := field_diff_val (den := den) ob hf tu
  obtain ⟨e, re, se⟩ := field_empty_val (den := den) ob td
  refine ⟨!e, fun m hm => ?_, ?_⟩
  · cases e <;> simp [Elixir.Module.Types.Descr.«map_pair_projection_keeps_full_snd?/2», run m hm, rd m (by omega),
      re m (by omega), Erlang.erlang.«not/1», boolAtom]
  · cases e
    · simp only [Bool.not_false, true_iff]
      obtain ⟨o, ho⟩ := Classical.not_forall.mp (mt se.mpr (by simp))
      rw [Classical.not_not, sd, su] at ho
      exact ⟨o, ho.1, fun p mp f nb e hfo => ho.2 ⟨p, mp, f, nb, e, hfo⟩⟩
    · simp only [Bool.not_true, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro o ho none
      refine (se.mp rfl) o ((sd o).mpr ⟨ho, fun h => ?_⟩)
      obtain ⟨p, mp, f, b, e, hfo⟩ := (su o).mp h
      exact none p mp f b e hfo

/-- Map literals without a key. -/
def LitA (E : Term → Prop) (a : String) (t : Term) : Prop := MLit E t ∧ Lacks a t

theorem lacks_lit {k : Int} {tag : Term} {l : List (Term × Term)} {a : String} (la : mapLookup l (.atom a) = none) :
    Lacks a (.tuple #[.integer k, tag, fieldsTerm l]) := by
  intro k' tag' l' e
  obtain ⟨-, -, e₃⟩ := tuple3_inj e
  rw [← fieldsTerm_inj e₃]
  exact la

/-- Map types of one literal without a key. -/
theorem oField_litA {k : Int} {tag : Term} {l : List (Term × Term)} {a : String}
    (h : MField E (.tuple #[.integer k, tag, fieldsTerm l])) (la : mapLookup l (.atom a) = none) :
    OField (LitA E a) (.tuple #[.integer k, tag, fieldsTerm l]) := by
  rcases h with top | wb
  · exact Or.inl top
  · exact Or.inr (Bdd.leaf_iff.mpr ⟨Bdd.leaf_iff.mp wb, lacks_lit la⟩)

/-- The rest of a pair. -/
def pairSnd : Term → Term
  | .tuple ⟨[_, b]⟩ => b
  | _ => .nil

/-- One step of `map_dnf_pop_key/2`: the map types of the maps of a non-empty line without a key, as maps whose key
may hold anything. -/
theorem mline_pop (ob : OptBase E V den K) (mz : MapEx E V den (K + 4)) (a : String)
    {L : Term} (hL : MLine E L) (ne : ∃ w, InMLine den L w) :
    ∃ Bs : List Term, (∀ m, K + 7 ≤ m →
        (D m).pure (.function false "Elixir.Module.Types.Descr" "-map_dnf_pop_key/2-fun-1-" 1 #[.atom a])
        #[L] = .ok (Term.list Bs)) ∧ (∀ b ∈ Bs, MField E b ∧ OField (LitA E a) b) ∧ Bs.length ≤ lineCost L ∧
      ∀ w, (∃ b ∈ Bs, denMF E den b (eraseK a w) = Bool.true) ↔ ∃ o, InMLine den L (setK a o w) := by
  obtain ⟨tag, l, negs, rfl, g, sl, lits⟩ := hL
  obtain ⟨w₀, hw₀⟩ := ne
  obtain ⟨hm₀, -⟩ := inMLine_iff.mp hw₀
  obtain ⟨k, run, ⟨f, b, ef', hf, hb⟩, rest, -⟩ := pop_pair (den := den) ob g sl a
  simp only [Term.tuple.injEq] at ef'
  obtain ⟨rfl, rfl, -⟩ := ef'
  have split₀ := (msem_at ob g l a w₀).mp hm₀
  have orest := oField_litA hb (a := a) (by simp [lookup_eraseKey])
  have key : ∀ w o, MSem den tag l (setK a o w) ↔
      FieldSem den (fieldAt tag l a) o ∧ denMF E den (.tuple #[.integer k, tag, fieldsTerm (eraseKey a l)]) (eraseK a w) =
        Bool.true := by
    intro w o
    rw [msem_at ob g l a, rest, eraseK_setK]
    simp [setK]
  have cost : lineCost (.tuple #[tag, fieldsTerm l, Term.list negs]) = negs.length + 2 ^ negs.length + 1 :=
    lineCost_eq _ _ _
  have pureE : ∀ m, (D (m + 1)).pure (.function false "Elixir.Module.Types.Descr" "-map_dnf_pop_key/2-fun-1-" 1
      #[.atom a]) #[.tuple #[tag, fieldsTerm l, Term.list negs]] =
      Elixir.Module.Types.Descr.«-map_dnf_pop_key/2-fun-1-/2» (D m) (.atom a) (.tuple #[tag, fieldsTerm l, Term.list negs]) :=
    fun m => by rw [Erlang.program.«Elixir.Module.Types.Descr:-map_dnf_pop_key/2-fun-1-/1».pure]
  by_cases nn : negs = []
  · subst nn
    refine ⟨[.tuple #[.integer k, tag, fieldsTerm (eraseKey a l)]], fun m hm => ?_, by simpa using ⟨hb, orest⟩,
      by rw [cost]; simp, fun w => ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [pureE]
      simp [Elixir.Module.Types.Descr.«-map_dnf_pop_key/2-fun-1-/2», run, Term.list]
    · constructor
      · rintro ⟨b', mb, hb'⟩
        rw [List.mem_singleton] at mb; subst mb
        exact ⟨w₀ (.atom a), inMLine_iff.mpr ⟨(key w _).mpr ⟨split₀.1, hb'⟩, by simp⟩⟩
      · rintro ⟨o, ho⟩
        exact ⟨_, List.mem_singleton_self _, ((key w o).mp (inMLine_iff.mp ho).1).2⟩
  obtain ⟨N₀, negs₀, rfl⟩ : ∃ N₀ negs₀, negs = N₀ :: negs₀ := by
    cases negs with
    | nil => exact absurd rfl nn
    | cons x xs => exact ⟨x, xs, rfl⟩
  obtain ⟨r, rr, ⟨rfl, N, mN, hN⟩ | ⟨P, rfl, hP, lP, sP⟩⟩ := msplit_negs (den := den) ob a (N₀ :: negs₀) lits []
  all_goals have rr' := rr; simp only [Term.list] at rr'
  · refine ⟨[], fun m hm => ?_, by simp, by simp, fun w => ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [pureE]
      simp [Elixir.Module.Types.Descr.«-map_dnf_pop_key/2-fun-1-/2», run,
        Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr', Term.list]
    · simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_exists]
      intro o hw
      exact (inMLine_iff.mp hw).2 N mN (hN _)
  simp only [List.append_nil] at rr
  have restNe : ∃ w, denMF E den (.tuple #[.integer k, tag, fieldsTerm (eraseKey a l)]) w = Bool.true :=
    ⟨_, (rest _).mpr split₀.2⟩
  have hP' : ∀ p ∈ P, MPairOk E p := fun p mp => (hP p mp).1
  have kP : KeepsQ (LitA E a) P := fun p mp => by
    obtain ⟨⟨f, b, e, -, fb⟩, f', k', ntag, nl, e', -, -, na, -⟩ := hP p mp
    subst e'
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨_, _, rfl, oField_litA fb na⟩
  have line : ∀ w o, InMLine den (.tuple #[tag, fieldsTerm l, Term.list (N₀ :: negs₀)]) (setK a o w) ↔
      FieldSem den (fieldAt tag l a) o ∧
        denMF E den (.tuple #[.integer k, tag, fieldsTerm (eraseKey a l)]) (eraseK a w) = Bool.true ∧
        ∀ p ∈ P, ¬MPairIn E den p o (eraseK a w) := by
    intro w o
    rw [inMLine_iff, key, and_assoc]
    refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h p mp hp => ?_, fun h N mN hN' => ?_⟩)
    · obtain ⟨N, mN, hN'⟩ := (sP (setK a o w)).mpr ⟨p, mp, by simpa [setK, eraseK_setK] using hp⟩
      exact h N mN hN'
    · obtain ⟨p, mp, hp⟩ := (sP (setK a o w)).mp ⟨N, mN, hN'⟩
      exact h p mp (by simpa [setK, eraseK_setK] using hp)
  obtain ⟨s, rs, ss⟩ := mkeeps_snd (den := den) ob P hP' hf
  cases s
  · obtain ⟨Q, rQ, qQ, kQ, fQ, lQ, sQ⟩ := mproject_pairs ob mz P hP' hf hb restNe
    have fQ := fQ ⟨_, split₀.1⟩
    refine ⟨Q.map pairSnd, fun m hm => ?_, fun b' mb => ?_, ?_, fun w => ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [pureE]
      have rm := map_list (Dispatcher.ofTable Erlang.program.fun_table n) "Elixir.Module.Types.Descr"
        "-map_dnf_pop_key/2-fun-0-" #[] pairSnd Q fun q mq => by
          obtain ⟨f', b', rfl, -⟩ := qQ q mq
          obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          rw [Erlang.program.«Elixir.Module.Types.Descr:-map_dnf_pop_key/2-fun-0-/1».pure]
          simp [Elixir.Module.Types.Descr.«-map_dnf_pop_key/2-fun-0-/1», Erlang.erlang.«element/2», pairSnd]
      have rs := rs n (by omega)
      have rQ := rQ n (by omega)
      cases P with
      | nil => simp [Elixir.Module.Types.Descr.«-map_dnf_pop_key/2-fun-1-/2», run,
          Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr', rs, rQ, rm, Lynx.Term.isMember, boolAtom,
          Term.list]
      | cons p P => simp [Elixir.Module.Types.Descr.«-map_dnf_pop_key/2-fun-1-/2», run,
          Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr', rs, rQ, rm, Lynx.Term.isMember, boolAtom,
          Term.list]
    · obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mb
      obtain ⟨f', b'', rfl, -, fb, -⟩ := qQ q mq
      obtain ⟨f₂, b₂, e, ob'⟩ := kQ (LitA E a) orest kP _ mq
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
      obtain ⟨-, rfl⟩ := e
      exact ⟨fb, ob'⟩
    · rw [cost, List.length_map, ← lP]; omega
    · constructor
      · rintro ⟨b', mb, hb'⟩
        obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mb
        obtain ⟨f', b'', rfl, o, ho⟩ := fQ q mq
        obtain ⟨hy, hr, hout⟩ := (sQ o (eraseK a w)).mp ⟨_, mq, mpairIn_iff.mpr ⟨ho, hb'⟩⟩
        exact ⟨o, (line w o).mpr ⟨hy, hr, hout⟩⟩
      · rintro ⟨o, ho⟩
        obtain ⟨q, mq, hq⟩ := (sQ o (eraseK a w)).mpr ((line w o).mp ho)
        obtain ⟨f', b'', rfl, -, hb'⟩ := hq
        exact ⟨b'', List.mem_map.mpr ⟨_, mq, rfl⟩, hb'⟩
  · obtain ⟨o₀, ho₀, out₀⟩ := ss.mp rfl
    refine ⟨[.tuple #[.integer k, tag, fieldsTerm (eraseKey a l)]], fun m hm => ?_, by simpa using ⟨hb, orest⟩,
      by rw [cost]; simp, fun w => ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [pureE]
      have rs := rs n (by omega)
      cases P with
      | nil => simp [Elixir.Module.Types.Descr.«-map_dnf_pop_key/2-fun-1-/2», run,
          Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr', rs, Lynx.Term.isMember, boolAtom, Term.list]
      | cons p P => simp [Elixir.Module.Types.Descr.«-map_dnf_pop_key/2-fun-1-/2», run,
          Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr', rs, Lynx.Term.isMember, boolAtom, Term.list]
    · constructor
      · rintro ⟨b', mb, hb'⟩
        rw [List.mem_singleton] at mb; subst mb
        refine ⟨o₀, (line w o₀).mpr ⟨ho₀, hb', fun p mp hp => ?_⟩⟩
        obtain ⟨f', nb, e, hf', -⟩ := hp
        exact out₀ p mp f' nb e hf'
      · rintro ⟨o, ho⟩
        exact ⟨_, List.mem_singleton_self _, ((line w o).mp ho).2.1⟩

/-- Merging literals at one of their keys keeps literals without another key. -/
theorem mergeOk_litA (a : String) : MergeOk E (LitA E a) := by
  intro k₁ k tag l₁ l s ⟨_, la⟩ hs look ml
  refine ⟨ml, lacks_lit ?_⟩
  have la₁ := la k₁ tag l₁ rfl
  have ne : s ≠ a := fun e => hs (e ▸ la₁)
  rw [look a ne, la₁]

/-! `map_union_all/1` over leveled classes, with the semantics of a class above them, at every call depth from a
bound on. -/


section
variable {Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K S)
include obT mono sub ops

omit obT sub ops in
theorem mfield_lvl {i j : Nat} (le : i ≤ j) {x : Term} (h : MField (F i) x) : MField (F j) x :=
  OField.mono (ok := MLit (F i)) (fun _ h => MLit.mono (E := F i) (E' := F j) (fun _ h => lvl_le mono le h) h) h

omit obT mono ops in
theorem mfield_ty {i : Nat} {x : Term} (h : MField (F i) x) : MField Ty x :=
  OField.mono (ok := MLit (F i)) (fun _ h => MLit.mono (E := F i) (E' := Ty) (fun _ h => sub h) h) h

theorem munion_pair {ok : Term → Prop} (mok : MergeOk Ty ok) {j : Nat} (hj : j < M)
    {x y : Term} (fx : MField (F j) x) (fy : MField (F j) y) (ox : OField ok x) (oy : OField ok y) :
    ∃ r, (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«opt_map_union/3» (D m) x y (.map []) = .ok r) ∧
      MField (F (j + 1)) r ∧ OField ok r ∧ ∀ w, denMF Ty den r w = (denMF Ty den x w || denMF Ty den y w) := by
  have oeT : OptSeen (OptUAt (F j) (F j) Ty V den K) [] "map_union" (MLit (F j)) (MLit (F j)) :=
    fun _ _ S' _ _ _ => ⟨fun ha hb => let ⟨c, hc, run, sem⟩ := (ops S' j hj).opt_unionU ha hb; ⟨c, sub hc, run, sem⟩⟩
  have oeF : OptSeen (OptUAt (F j) (F j) (F (j + 1)) V den K) [] "map_union" (MLit (F j)) (MLit (F j)) :=
    fun _ _ S' _ _ _ => ops S' j hj
  obtain ⟨r, run, -, keep, sem⟩ := opt_map_union_semU obT sub fx fy [] oeT
  obtain ⟨r', run', fr'⟩ := opt_map_union_semC obT mono sub (m := K + 2) (Nat.le_refl _) fx fy [] oeF
  rw [run (K + 2) (Nat.le_refl _)] at run'
  cases run'
  exact ⟨r, run, fr', keep ok mok ox oy, sem⟩

theorem munion_list {ok : Term → Prop} (mok : MergeOk Ty ok) {j : Nat} (hj : j < M) :
    ∀ Bs : List Term, (∀ b ∈ Bs, MField (F j) b ∧ OField ok b) →
      ∃ Cs : List Term, (∀ m, K + 2 ≤ m →
        Elixir.Module.Types.Descr.«map_union_pairs/1» (D m) (Term.list Bs) = .ok (Term.list Cs)) ∧
        Cs.length ≤ Bs.length ∧ (2 ≤ Bs.length → Cs.length < Bs.length) ∧
        (∀ c ∈ Cs, MField (F (j + 1)) c ∧ OField ok c) ∧
        ∀ w : MW V, (∃ c ∈ Cs, denMF Ty den c w = Bool.true) ↔ ∃ b ∈ Bs, denMF Ty den b w = Bool.true
  | [] , _ => ⟨[], fun m _ => by simp [Elixir.Module.Types.Descr.«map_union_pairs/1», Term.list], by simp, by simp,
      by simp, fun w => by simp⟩
  | [b], hb => ⟨[b], fun m _ => by simp [Elixir.Module.Types.Descr.«map_union_pairs/1», Term.list], by simp, by simp,
      fun c mc => by
        rw [List.mem_singleton] at mc; subst mc
        exact ⟨mfield_lvl mono (Nat.le_succ j) (hb c (by simp)).1, (hb c (by simp)).2⟩,
      fun w => Iff.rfl⟩
  | b₁ :: b₂ :: Bs, hB => by
    obtain ⟨f₁, o₁⟩ := hB b₁ (by simp)
    obtain ⟨f₂, o₂⟩ := hB b₂ (by simp)
    obtain ⟨c, rc, fc, kc, sc⟩ := munion_pair obT mono sub ops mok hj f₁ f₂ o₁ o₂
    obtain ⟨Cs, rCs, len, -, hCs, sCs⟩ := munion_list mok hj Bs fun b mb => hB b (by simp [mb])
    refine ⟨c :: Cs, fun m hm => ?_, by simp; omega, fun _ => by simp; omega, fun c' mc => ?_, fun w => ?_⟩
    · rw [Elixir.Module.Types.Descr.«map_union_pairs/1».eq_def]
      simp [Term.list, rc m hm, rCs m hm]
    · rcases List.mem_cons.mp mc with rfl | mc
      · exact ⟨fc, kc⟩
      · exact hCs c' mc
    · simp only [List.mem_cons, exists_eq_or_imp] at sCs ⊢
      rw [sc, Bool.or_eq_true, sCs]
      exact or_assoc

theorem munion_all {ok : Term → Prop} (mok : MergeOk Ty ok) :
    ∀ (n j : Nat) (Bs : List Term), Bs.length ≤ n → j + n ≤ M → (∀ b ∈ Bs, MField (F j) b ∧ OField ok b) →
      ∃ r, (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«map_union_all/1» (D m) (Term.list Bs) = .ok r) ∧
        MField (F (j + n)) r ∧ OField ok r ∧
        ∀ w : MW V, denMF Ty den r w = Bool.true ↔ ∃ b ∈ Bs, denMF Ty den b w = Bool.true
  | n, j, [], _, _, _ => ⟨.atom "bdd_bot", fun m _ => by rw [Elixir.Module.Types.Descr.«map_union_all/1».eq_def]; rfl,
      Or.inr Bdd.bot, Or.inr Bdd.bot, fun w => by simp [denMF_bot]⟩
  | n, j, [b], _, _, hb => by
    obtain ⟨fb, ob⟩ := hb b (by simp)
    exact ⟨b, fun m _ => by rw [Elixir.Module.Types.Descr.«map_union_all/1».eq_def]; rfl,
      mfield_lvl mono (Nat.le_add_right j n) fb, ob, fun w => by simp⟩
  | n + 1, j, b₁ :: b₂ :: Bs, len, hj, hB => by
    obtain ⟨Cs, rCs, -, shorter, hCs, sCs⟩ := munion_list obT mono sub ops mok (j := j) (by omega)
      (b₁ :: b₂ :: Bs) hB
    have := shorter (by simp)
    obtain ⟨r, rr, fr, kr, sr⟩ := munion_all mok n (j + 1) Cs (by simp at len this; omega) (by omega) hCs
    refine ⟨r, fun m hm => ?_, by rw [show j + (n + 1) = j + 1 + n by omega]; exact fr, kr,
      fun w => (sr w).trans (sCs w)⟩
    have rCs := rCs m hm
    rw [Elixir.Module.Types.Descr.«map_union_all/1».eq_def]
    simp only [Term.list] at rCs ⊢
    simp [rCs, rr m hm]
  | 0, _, _ :: _ :: _, len, _, _ => by simp at len

end

/-- `map_union_all/1` of at most one map field is that field, or the empty BDD, at every call depth. -/
theorem munion_le1 {E : Term → Prop} {V : Type} {den : Term → V → Prop} : ∀ (Bs : List Term), Bs.length ≤ 1 →
    (∀ b ∈ Bs, MField E b) →
    ∃ r, (∀ m, Elixir.Module.Types.Descr.«map_union_all/1» (D m) (Term.list Bs) = .ok r) ∧ MField E r ∧
      ∀ w : MW V, denMF E den r w = Bool.true ↔ ∃ b ∈ Bs, denMF E den b w = Bool.true
  | [], _, _ => ⟨.atom "bdd_bot", fun m => by rw [Elixir.Module.Types.Descr.«map_union_all/1».eq_def]; rfl,
      Or.inr Bdd.bot, fun w => by simp [denMF_bot]⟩
  | [b], _, hb => ⟨b, fun m => by rw [Elixir.Module.Types.Descr.«map_union_all/1».eq_def]; rfl, hb b (by simp),
      fun w => by simp⟩
  | _ :: _ :: _, h, _ => by simp at h

theorem flatMap_cost (h : Term → List Term) : ∀ lines : List Term, (∀ L ∈ lines, (h L).length ≤ lineCost L) →
    (lines.flatMap h).length ≤ fcost lines
  | [], _ => by simp
  | L :: rest, hl => by
    rw [List.flatMap_cons, List.length_append, fcost_cons]
    have := hl L List.mem_cons_self
    have := flatMap_cost h rest fun L' m => hl L' (List.mem_cons_of_mem _ m)
    omega

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4)) (obT : OptBase Ty V den K)
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a) (subB : ∀ {a}, B a → Ty a)
  (sub : ∀ {i a}, F i a → Ty a) (ops : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K S)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
include ob mz obT mono inB subB sub ops cv

/-- `map_dnf_pop_key/2` on non-empty lines over `B`: a map type over the levels without the key whose maps, with the
key removed, are the maps of the lines with the key changed to anything. -/
theorem mdnf_pop (a : String) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : fcost lines ≤ M) :
    ∃ r, (∀ m, K + 7 ≤ m → Elixir.Module.Types.Descr.«map_dnf_pop_key/2» (D m) (Term.list lines) (.atom a) = .ok r) ∧
      MField (F (fcost lines)) r ∧ OField (LitA Ty a) r ∧
      ∀ w, denMF Ty den r (eraseK a w) = Bool.true ↔ ∃ L ∈ lines, ∃ o, InMLine den L (setK a o w) := by
  classical
  have each : ∀ L ∈ lines, ∃ Bs : List Term, (∀ m, K + 7 ≤ m →
      (D m).pure (.function false "Elixir.Module.Types.Descr" "-map_dnf_pop_key/2-fun-1-" 1 #[.atom a]) #[L] =
        .ok (Term.list Bs)) ∧ (∀ b ∈ Bs, MField B b ∧ OField (LitA B a) b) ∧ Bs.length ≤ lineCost L ∧
      ∀ w, (∃ b ∈ Bs, denMF B den b (eraseK a w) = Bool.true) ↔ ∃ o, InMLine den L (setK a o w) :=
    fun L mL => mline_pop ob mz a (hl L mL).1 (hl L mL).2
  let h : Term → List Term := fun L => if hL : L ∈ lines then Classical.choose (each L hL) else []
  have hh : ∀ L ∈ lines, (∀ m, K + 7 ≤ m →
      (D m).pure (.function false "Elixir.Module.Types.Descr" "-map_dnf_pop_key/2-fun-1-" 1 #[.atom a]) #[L] =
        .ok (Term.list (h L))) ∧ (∀ b ∈ h L, MField B b ∧ OField (LitA B a) b) ∧ (h L).length ≤ lineCost L ∧
      ∀ w, (∃ b ∈ h L, denMF B den b (eraseK a w) = Bool.true) ↔ ∃ o, InMLine den L (setK a o w) := fun L mL => by
    simp only [h, dite_eq_left mL]
    exact Classical.choose_spec (each L mL)
  have len := flatMap_cost h lines fun L mL => (hh L mL).2.2.1
  obtain ⟨r, rr, fr, kr, sr⟩ := munion_all obT mono sub ops (mergeOk_litA a) (fcost lines) 0
    (lines.flatMap h) len (by omega) fun b mb => by
      obtain ⟨L, mL, mb⟩ := List.mem_flatMap.mp mb
      obtain ⟨fb, ob'⟩ := (hh L mL).2.1 b mb
      exact ⟨OField.mono (ok := MLit B) (fun _ h => MLit.mono (E := B) (E' := F 0) (fun _ h => inB h) h) fb,
        OField.mono (ok := LitA B a) (fun _ h => ⟨MLit.mono (E := B) (E' := Ty) (fun _ h => subB h) h.1, h.2⟩) ob'⟩
  refine ⟨r, fun m hm => ?_, by simpa using fr, kr, fun w => ?_⟩
  · have fm := flatmap_lists (m := m) "Elixir.Module.Types.Descr" "-map_dnf_pop_key/2-fun-1-" #[.atom a] h lines
      fun L mL => (hh L mL).1 m hm
    simp [Elixir.Module.Types.Descr.«map_dnf_pop_key/2», fm, rr m (by omega)]
  · rw [sr]
    constructor
    · rintro ⟨b, mb, hb⟩
      obtain ⟨L, mL, mb⟩ := List.mem_flatMap.mp mb
      rw [← cv ((hh L mL).2.1 b mb).1] at hb
      exact ⟨L, mL, ((hh L mL).2.2.2 w).mp ⟨b, mb, hb⟩⟩
    · rintro ⟨L, mL, hL⟩
      obtain ⟨b, mb, hb⟩ := ((hh L mL).2.2.2 w).mpr hL
      rw [cv ((hh L mL).2.1 b mb).1] at hb
      exact ⟨b, List.mem_flatMap.mpr ⟨L, mL, mb⟩, hb⟩

end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4)) (obT : OptBase Ty V den K)
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a) (subB : ∀ {a}, B a → Ty a)
  (sub : ∀ {i a}, F i a → Ty a) (ops : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K S)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
include ob mz obT mono inB subB sub ops cv


/-- The force clause of `map_update_named_key/5` for a constant on lines over `B`: the maps of the lines with the key
set to a value of the type, over `Ty`. -/
theorem put_lines (a : String) {v ov : Term} {P : MW V → Prop}
    (lp : LeafPut Ty den a v ov P) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (hc : fcost lines ≤ M) :
    ∃ bdds : List Term, (∀ n, K + 4 ≤ n → ∀ (ow : Bool) (Fo : Term),
        (ow = Bool.true → Elixir.Module.Types.Descr.«map_dnf_fetch_static/2» (D (n + 3)) (Term.list lines) (.atom a) =
          .ok Fo) →
        Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines) (.atom a)
          (.tuple #[.tuple #[.atom "constant", .tuple #[v, ov]], .atom "force"]) (.atom "true")
          (boolAtom ow) = .ok (.tuple #[Term.list bdds, if ow then Fo else .atom "nil"])) ∧ bdds.length ≤ 1 ∧
      (∀ b ∈ bdds, MField Ty b) ∧
      ∀ w, (∃ b ∈ bdds, denMF Ty den b w = Bool.true) ↔
        P w ∧ ∃ L ∈ lines, ∃ o, InMLine den L (setK a o w) := by
  obtain ⟨r, rr, -, kr, sr⟩ := mdnf_pop ob mz obT mono inB subB sub ops cv a lines hl hc
  rcases kr with ⟨k, rfl⟩ | wr
  · obtain ⟨lit', run, ml', il', sem⟩ := lp.top k
    refine ⟨[lit'], fun n hn ow Fo hF => ?_, by simp, fun b mb => by
      rw [List.mem_singleton] at mb; subst mb; obtain ⟨k', x, y, rfl⟩ := il'; exact Or.inr (Bdd.leaf_iff.mpr ml'),
      fun w => ?_⟩
    · cases ow
      · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr (n + 3) (by omega), Elixir.Module.Types.Descr.«map_put_key_bdd/5»,
          run, Lynx.Term.isMember, Term.list, boolAtom]
      · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr (n + 3) (by omega), Elixir.Module.Types.Descr.«map_put_key_bdd/5»,
          run, Lynx.Term.isMember, Term.list, boolAtom, hF rfl]
    · obtain ⟨k', x, y, rfl⟩ := il'
      have top := (sr w).mp (by simp [denMF_top])
      simp only [List.mem_singleton, exists_eq_left]
      rw [denMF_bdd (Bdd.leaf_iff.mpr ml'), eval_leaf, sem, bp_true]
      exact ⟨fun h => ⟨h, top⟩, fun h => h.1⟩
  obtain ⟨r', run, wr', sem⟩ := put_bdd a lp _ r wr (fun _ h => h) Bool.false
  have wr₀ : Bdd (MLit Ty) r := wr.mono fun _ h => h.1
  by_cases bot : r = .atom "bdd_bot"
  · subst bot
    refine ⟨[], fun n hn ow Fo hF => ?_, by simp, by simp, fun w => ?_⟩
    · cases ow
      · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr (n + 3) (by omega), Lynx.Term.isMember, Term.list, boolAtom]
      · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr (n + 3) (by omega), Lynx.Term.isMember, Term.list, boolAtom, hF rfl]
    · simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and]
      intro _ h
      have := (sr w).mpr h
      simp [denMF_bot] at this
  refine ⟨[r'], fun n hn ow Fo hF => ?_, by simp, fun b mb => by rw [List.mem_singleton] at mb; subst mb; exact Or.inr wr',
    fun w => ?_⟩
  · have run' : Elixir.Module.Types.Descr.«map_put_key_bdd/5» r (.atom a) v ov (.atom "false") = .ok r' := run
    rcases wr₀.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h, lit, c, u, d, rfl⟩
    · cases ow
      · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr (n + 3) (by omega), run', Lynx.Term.isMember, Term.list, boolAtom]
      · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr (n + 3) (by omega), run', Lynx.Term.isMember, Term.list, boolAtom,
          hF rfl]
    · exact absurd rfl bot
    all_goals
      cases ow
      · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr (n + 3) (by omega), run', Lynx.Term.isMember, Term.list, boolAtom]
      · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr (n + 3) (by omega), run', Lynx.Term.isMember, Term.list, boolAtom,
          hF rfl]
  · simp only [List.mem_singleton, exists_eq_left]
    rw [denMF_bdd wr', ← sr, denMF_bdd wr₀]
    by_cases hp : P w
    · rw [(sem w).1 hp]; simp [hp]
    · rw [(sem w).2 rfl hp]; simp [hp]

end

/-- What a put of a constant gives: a map type of the maps of the lines with the key set to a value of the type, or the
empty type. -/
def PutMaps (E : Term → Prop) (den : Term → V → Prop) (a : String) (P : MW V → Prop) (lines : List Term) (Y : Term) :
    Prop :=
  ∃ r, MField E r ∧ (Y = .map [(.atom "map", r)] ∨ (Y = .map [] ∧ ∀ w, denMF E den r w = Bool.false)) ∧
    ∀ w, denMF E den r w = Bool.true ↔ P w ∧ ∃ L ∈ lines, ∃ o, InMLine den L (setK a o w)

/-- What a put of a constant gives on a map field: the maps of the field with the key set to a value of the type. -/
def PutField (E : Term → Prop) (den : Term → V → Prop) (a : String) (P : MW V → Prop) (b Y : Term) : Prop :=
  ∃ r, MField E r ∧ (Y = .map [(.atom "map", r)] ∨ (Y = .map [] ∧ ∀ w, denMF E den r w = Bool.false)) ∧
    ∀ w, denMF E den r w = Bool.true ↔ P w ∧ ∃ o, denMF E den b (setK a o w) = Bool.true

theorem putMaps_field {a : String} {P : MW V → Prop} {b Y : Term} {lines : List Term}
    (inB : ∀ w, denMF E den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) (h : PutMaps E den a P lines Y) :
    PutField E den a P b Y := by
  obtain ⟨r, fr, hY, sr⟩ := h
  refine ⟨r, fr, hY, fun w => (sr w).trans (and_congr Iff.rfl ⟨?_, ?_⟩)⟩
  · rintro ⟨L, mL, o, hL⟩; exact ⟨o, (inB _).mpr ⟨L, mL, hL⟩⟩
  · rintro ⟨o, ho⟩; obtain ⟨L, mL, hL⟩ := (inB _).mp ho; exact ⟨L, mL, o, hL⟩

/-- `map_split_keys_and_domains/1` on a single atom requires it. -/
theorem split_one (s : String) (m : Nat) :
    Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) (atomT s) =
      .ok (.tuple #[Term.list [.atom s], .nil, .atom "nil", .nil, .nil]) := by
  rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
  simp [atomT, getMapKeys_single, mapLookup, Erlang.sets.«to_list/1», Erlang.maps.«keys/1», Term.list,
    Elixir.Module.Types.Descr.«to_domain_keys/1», Erlang.maps.«fold/3»,
    Erlang.program.«Elixir.Module.Types.Descr:-to_domain_keys/1-fun-0-/3».pure,
    Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2»]

theorem descrC_map {Fn TF LF MF : Term → Prop} {r : Term} (mr : MF r) : DescrC Fn TF LF MF [(.atom "map", r)] where
  keys q h := by
    by_cases e : compareExact (fuel q (.atom "map")) q (.atom "map") = .eq
    · exact ⟨"map", by simp [names], (compareExact_eq_atom _ _).mp e⟩
    · simp [mapLookup, e] at h
  fields name x h := by
    by_cases e : name = "map"
    · subst e
      simp [mapLookup] at h; subst h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, mr⟩))))
    · simp [mapLookup, e] at h


end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}


section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4)) (obT : OptBase Ty V den K)
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a) (subB : ∀ {a}, B a → Ty a)
  (sub : ∀ {i a}, F i a → Ty a) (ops : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K S)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
  (resp : ∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → den e' v → den e v)
include ob mz obT mono inB subB sub ops cv resp


omit obT subB sub cv in
/-- `map_split_key_line/5` on a non-empty line: the field of the key, the rest of the literal without the key, the
negated literals split at the key, and the accumulated field united with the values at the key of the line's maps. -/
theorem split_line {n : Nat} (hn : K + 4 ≤ n) (a : String) {tag : Term}
    {l : List (Term × Term)} {negs : List Term} (g : TagV B tag) (sl : FieldsV B l) (lits : ∀ N ∈ negs, MapLitV B N)
    (ne : ∃ w, InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) w) {acc : Term} {j : Nat}
    (ha : FieldValue (F j) acc) (hj : j + lineCost (.tuple #[tag, fieldsTerm l, Term.list negs]) ≤ M) :
    ∃ (k : Int) (P : List Term) (acc' : Term),
      Elixir.Module.Types.Descr.«map_split_key_line/5» (D (n + 2)) tag (fieldsTerm l) (Term.list negs) (.atom a) acc =
        .ok (.tuple #[acc', fieldAt tag l a, .tuple #[.integer k, tag, fieldsTerm (eraseKey a l)], Term.list P]) ∧
      FieldValue (F (j + lineCost (.tuple #[tag, fieldsTerm l, Term.list negs]))) acc' ∧ P.length = negs.length ∧
      (∀ o, FieldSem den acc' o ↔ FieldSem den acc o ∨ LongM den (.tuple #[tag, fieldsTerm l, Term.list negs]) a o) ∧
      FieldValue B (fieldAt tag l a) ∧ MField B (.tuple #[.integer k, tag, fieldsTerm (eraseKey a l)]) ∧
      (∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm (eraseKey a l)]) w = Bool.true ↔
        MSem den tag (eraseKey a l) w) ∧
      (∀ p ∈ P, MPairOk B p ∧ RestOk B den a p) ∧
      ∀ w, (∃ N ∈ negs, NSem den N w) ↔ ∃ p ∈ P, MPairIn B den p (w (.atom a)) (eraseK a w) := by
  obtain ⟨w₀, hw₀⟩ := ne
  obtain ⟨hm₀, hn₀⟩ := inMLine_iff.mp hw₀
  obtain ⟨k, run, ⟨f, b, ef', hf, hb⟩, rest, -⟩ := pop_pair (den := den) ob g sl a
  simp only [Term.tuple.injEq] at ef'
  obtain ⟨rfl, rfl, -⟩ := ef'
  have split₀ := (msem_at ob g l a w₀).mp hm₀
  rw [lineCost_eq] at hj ⊢
  by_cases nn : negs = []
  · subst nn
    obtain ⟨t₁, o₁, e₁, h₁⟩ := hf
    obtain ⟨t₂, o₂, e₂, h₂⟩ := ha
    obtain ⟨c, hc, rc, sc⟩ := field_opt_union_valU (den := den) (m := n + 2) (by omega) e₁ e₂
      (lvl_le mono (Nat.zero_le j) (inB h₁)) h₂ [] (ops [] j (by simp at hj; omega))
    refine ⟨k, [], .tuple #[c, boolAtom (o₁ || o₂)], ?_, ⟨c, _, rfl, lvl_le mono (by simp) hc⟩, rfl, fun o => ?_,
      ⟨t₁, o₁, e₁, h₁⟩, hb, rest, by simp, fun w => by simp⟩
    · simp [Elixir.Module.Types.Descr.«map_split_key_line/5», run, rc, Term.list]
    · rw [sc, or_comm]
      refine or_congr Iff.rfl ⟨fun ho => long_of_rest ob a g (P := []) (by simp) (fun w => by simp) ho split₀.2
        (by simp), ?_⟩
      rintro ⟨w, hw, rfl⟩
      exact ((msem_at ob g l a w).mp (inMLine_iff.mp hw).1).1
  obtain ⟨N₀, negs₀, rfl⟩ : ∃ N₀ negs₀, negs = N₀ :: negs₀ := by
    cases negs with
    | nil => exact absurd rfl nn
    | cons x xs => exact ⟨x, xs, rfl⟩
  obtain ⟨r, rr, ⟨rfl, N, mN, hN⟩ | ⟨P, rfl, hP, lP, sP⟩⟩ := msplit_negs (den := den) ob a (N₀ :: negs₀) lits []
  · exact absurd (hN w₀) (hn₀ N mN)
  simp only [List.append_nil] at rr
  have rr' := rr; simp only [Term.list] at rr'
  have hPr : ∀ p ∈ P, MRestLit B den p := fun p mp => by
    obtain ⟨-, f, k, ntag, nl, rfl, -, snl, -, rest⟩ := hP p mp
    exact ⟨f, k, ntag, nl, rfl, snl, rest⟩
  obtain ⟨full, acc', rfull, hrun, hacc, sacc⟩ := mproj_value ob mz mono inB (fun i hi => ops [] i hi) resp P
    (fun p mp => (hP p mp).1) hPr (fieldsV_eraseKey (a := a) sl) hb rest ⟨_, split₀.2⟩ hf ha (j := j)
    (by rw [lP]; omega)
  refine ⟨k, P, acc', ?_, fv_lvl mono (by rw [lP]; omega) hacc, lP, fun o => ?_, hf, hb, rest, hP, sP⟩
  · rcases hrun with ⟨eq, rfl⟩ | ⟨ne, s, rk, ⟨rfl, rfl⟩ | ⟨rfl, Q, rQ, rf⟩⟩
    · cases P with
      | nil => simp [Elixir.Module.Types.Descr.«map_split_key_line/5», run,
          Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr', rfull n hn, Erlang.erlang.«==/2», eq, Term.list]
      | cons p P => simp [Elixir.Module.Types.Descr.«map_split_key_line/5», run,
          Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr', rfull n hn, Erlang.erlang.«==/2», eq, Term.list]
    · cases P with
      | nil => simp [Elixir.Module.Types.Descr.«map_split_key_line/5», run,
          Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr', rfull n hn, Erlang.erlang.«==/2», ne, rk n hn,
          boolAtom, Term.list, Erlang.erlang.«/=/2», Lynx.Except.andAlso]
      | cons p P => simp [Elixir.Module.Types.Descr.«map_split_key_line/5», run,
          Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr', rfull n hn, Erlang.erlang.«==/2», ne, rk n hn,
          boolAtom, Term.list, Erlang.erlang.«/=/2», Lynx.Except.andAlso]
    · cases P with
      | nil => simp [Elixir.Module.Types.Descr.«map_split_key_line/5», run,
          Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr', rfull n hn, Erlang.erlang.«==/2», ne, rk n hn, rQ n hn, rf n hn,
          boolAtom, Term.list, Erlang.erlang.«/=/2», Lynx.Except.andAlso]
      | cons p P => simp [Elixir.Module.Types.Descr.«map_split_key_line/5», run,
          Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr', rfull n hn, Erlang.erlang.«==/2», ne, rk n hn, rQ n hn, rf n hn,
          boolAtom, Term.list, Erlang.erlang.«/=/2», Lynx.Except.andAlso]
  · rw [sacc]
    refine or_congr Iff.rfl ⟨fun ⟨w', hf', hr', out⟩ => long_of_rest ob a g hP sP hf' ((rest w').mp hr') out, ?_⟩
    rintro ⟨w, hw, rfl⟩
    obtain ⟨hmw, hnw⟩ := inMLine_iff.mp hw
    obtain ⟨hfw, hrw⟩ := (msem_at ob g l a w).mp hmw
    exact ⟨eraseK a w, hfw, (rest _).mpr hrw, fun p mp hp => by
      obtain ⟨N, mN, hN⟩ := (sP w).mpr ⟨p, mp, hp⟩
      exact hnw N mN hN⟩

end

/-- The field of an absent key. -/
def absF : Term := .tuple #[.map [], .atom "true"]

/-- Maps of rests paired with a field. -/
def WithF (E : Term → Prop) (den : Term → V → Prop) (f : Term) (Q : List Term) (u : MW V) : Prop :=
  ∃ b, Term.tuple #[f, b] ∈ Q ∧ denMF E den b u = Bool.true

/-- Pairs of a new field or the absent field, whose rests have literals without a key. -/
def UpdQ (E : Term → Prop) (a : String) (new : Term) (keep : Bool) (Q : List Term) : Prop :=
  ∀ q ∈ Q, ∃ f b, q = .tuple #[f, b] ∧ (f = new ∨ (keep = Bool.true ∧ f = absF)) ∧ MField E b ∧ OField (LitA E a) b

theorem withF_cons {f g b : Term} {Q : List Term} {u : MW V} :
    WithF E den f (.tuple #[g, b] :: Q) u ↔ (f = g ∧ denMF E den b u = Bool.true) ∨ WithF E den f Q u := by
  constructor
  · rintro ⟨b', mb, hb⟩
    rcases List.mem_cons.mp mb with e | mb
    · obtain ⟨rfl, rfl⟩ : f = g ∧ b' = b := by simpa using e
      exact Or.inl ⟨rfl, hb⟩
    · exact Or.inr ⟨b', mb, hb⟩
  · rintro (⟨rfl, hb⟩ | ⟨b', mb, hb⟩)
    · exact ⟨b, List.mem_cons_self, hb⟩
    · exact ⟨b', List.mem_cons_of_mem _ mb, hb⟩

theorem withF_nil {f : Term} {u : MW V} : ¬WithF E den f [] u := fun ⟨_, m, _⟩ => by simp at m

theorem new_ne_absF {v : Term} : Term.tuple #[v, .atom "false"] ≠ absF := by
  intro h; simp [absF] at h

theorem withF_append {f : Term} {A B : List Term} {u : MW V} :
    WithF E den f (A ++ B) u ↔ WithF E den f A u ∨ WithF E den f B u := by
  constructor
  · rintro ⟨b, mb, hb⟩
    rcases List.mem_append.mp mb with mb | mb
    · exact Or.inl ⟨b, mb, hb⟩
    · exact Or.inr ⟨b, mb, hb⟩
  · rintro (⟨b, mb, hb⟩ | ⟨b, mb, hb⟩)
    · exact ⟨b, List.mem_append_left _ mb, hb⟩
    · exact ⟨b, List.mem_append_right _ mb, hb⟩

theorem withF_single {f g b : Term} {u : MW V} :
    WithF E den f [.tuple #[g, b]] u ↔ f = g ∧ denMF E den b u = Bool.true := by
  rw [withF_cons]; simp [withF_nil]

theorem mInPairs_append {A B : List Term} {y : Option V} {u : MW V} :
    MInPairs E den (A ++ B) y u ↔ MInPairs E den A y u ∨ MInPairs E den B y u := by
  simp only [MInPairs, List.mem_append]
  constructor
  · rintro ⟨p, mp | mp, hp⟩
    · exact Or.inl ⟨p, mp, hp⟩
    · exact Or.inr ⟨p, mp, hp⟩
  · rintro (⟨p, mp, hp⟩ | ⟨p, mp, hp⟩)
    · exact ⟨p, Or.inl mp, hp⟩
    · exact ⟨p, Or.inr mp, hp⟩

theorem tuple2_exact {a₀ a₁ b : Term} (e : compareExact (fuel (.tuple #[a₀, a₁]) b) (.tuple #[a₀, a₁]) b = .eq) :
    ∃ b₀ b₁, b = .tuple #[b₀, b₁] ∧ compareExact (fuel a₀ b₀) a₀ b₀ = .eq ∧ compareExact (fuel a₁ b₁) a₁ b₁ = .eq := by
  rw [compareExact_step] at e
  cases b <;> simp [Compare.compareStep] at e
  rename_i ys
  obtain ⟨ys⟩ := ys
  rcases ys with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, rest⟩⟩⟩ <;>
    simp [List.compareLex_cons_cons, List.compareLex_nil_nil, List.compareLex_cons_nil,
      List.compareLex_nil_cons] at e
  · exact ⟨b₀, b₁, rfl, e.1, e.2⟩

/-- The new field and the absent field are distinct keys. -/
theorem new_absF_apart (v : Term) :
    compareExact (fuel (.tuple #[v, .atom "false"]) absF) (.tuple #[v, .atom "false"]) absF ≠ .eq := by
  intro e
  obtain ⟨b₀, b₁, eb, -, e₁⟩ := tuple2_exact e
  simp only [absF, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at eb
  obtain ⟨-, rfl⟩ := eb
  simp at e₁

theorem absF_new_apart (v : Term) :
    compareExact (fuel absF (.tuple #[v, .atom "false"])) absF (.tuple #[v, .atom "false"]) ≠ .eq := by
  intro e
  obtain ⟨b₀, b₁, eb, -, e₁⟩ := tuple2_exact e
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at eb
  obtain ⟨-, rfl⟩ := eb
  simp at e₁

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4)) (obT : OptBase Ty V den K)
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a) (subB : ∀ {a}, B a → Ty a)
  (sub : ∀ {i a}, F i a → Ty a) (ops : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K S)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
  (resp : ∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → den e' v → den e v)
include ob mz obT mono inB subB sub ops cv resp


omit ob mz resp in
/-- Uniting rests over `B` without a key over the levels and putting a field there: the maps the field accepts whose
other keys are those of one of the rests, a map field of the level of the number of rests when the leaf puts keep it. -/
theorem put_rests {m : Nat} (hm : K + 2 ≤ m) (a : String) {v ov : Term} {P : MW V → Prop}
    (lp : LeafPut Ty den a v ov P) {J : Nat}
    (leafC : ∀ {lit}, MLit (F J) lit → Lacks a lit → ∃ lit',
      Elixir.Module.Types.Descr.«map_put_key_leaf/4» lit (.atom a) v ov = .ok lit' ∧ MLit (F J) lit' ∧ IsLeaf lit')
    (topC : ∀ k : Int, ∃ lit', Elixir.Module.Types.Descr.«map_put_key_leaf/4» (.tuple #[.integer k, .atom "open", .nil])
      (.atom a) v ov = .ok lit' ∧ MLit (F J) lit' ∧ IsLeaf lit')
    (rs : List Term) (hrs : ∀ b ∈ rs, MField B b ∧ OField (LitA B a) b) (hJ : rs.length ≤ J) (hJM : J ≤ M) :
    ∃ r', (do
        let u ← Elixir.Module.Types.Descr.«map_union_all/1» (D m) (Term.list rs)
        Elixir.Module.Types.Descr.«map_put_key_bdd/5» u (.atom a) v ov (.atom "false")) = .ok r' ∧
      MField (F J) r' ∧ MField Ty r' ∧
      ∀ w, denMF Ty den r' w = Bool.true ↔ P w ∧ ∃ b ∈ rs, denMF B den b (eraseK a w) = Bool.true := by
  obtain ⟨r, rrU, fr, kr, sr⟩ := munion_all obT mono sub ops (mergeOk_litA a) rs.length 0 rs
    (Nat.le_refl _) (by omega) fun b mb => by
      obtain ⟨fb, ob'⟩ := hrs b mb
      exact ⟨OField.mono (ok := MLit B) (fun _ h => MLit.mono (E := B) (E' := F 0) (fun _ h => inB h) h) fb,
        OField.mono (ok := LitA B a) (fun _ h => ⟨MLit.mono (E := B) (E' := Ty) (fun _ h => subB h) h.1, h.2⟩) ob'⟩
  have rr := rrU (m) hm
  have sr' : ∀ w, denMF Ty den r w = Bool.true ↔ ∃ b ∈ rs, denMF B den b w = Bool.true := fun w => by
    rw [sr]
    exact ⟨fun ⟨b, mb, h⟩ => ⟨b, mb, by rw [cv (hrs b mb).1]; exact h⟩,
      fun ⟨b, mb, h⟩ => ⟨b, mb, by rw [← cv (hrs b mb).1]; exact h⟩⟩
  rcases kr with ⟨k, rfl⟩ | wr
  · obtain ⟨lit', run, ml', il', sem⟩ := lp.top k
    obtain ⟨lit'', run', ml'', -⟩ := topC k
    rw [run] at run'
    cases run'
    obtain ⟨k', x, y, rfl⟩ := il'
    refine ⟨_, ?_, Or.inr (Bdd.leaf_iff.mpr ml''), Or.inr (Bdd.leaf_iff.mpr ml'), fun w => ?_⟩
    · simp [rr, Elixir.Module.Types.Descr.«map_put_key_bdd/5», run]
    · have top := (sr' (eraseK a w)).mp (by simp [denMF_top])
      rw [denMF_bdd (Bdd.leaf_iff.mpr ml'), eval_leaf, sem, bp_true]
      exact ⟨fun h => ⟨h, top⟩, fun h => h.1⟩
  obtain ⟨r', run, wr', sem⟩ := put_bdd a lp _ r wr (fun _ h => h) Bool.false
  have wF : Bdd (MLit (F rs.length)) r := by
    rcases fr with ⟨k, rfl⟩ | wf
    · exact absurd ⟨_, rfl⟩ (Bdd.leaf_iff.mp wr).1.2.1
    · simpa using wf
  obtain ⟨r'', run', wr''⟩ := put_bdd_cls a leafC topC _ r (Bdd.and wF wr)
    (fun t ⟨h₁, h₂⟩ => ⟨MLit.mono (fun _ h => lvl_le mono hJ h) h₁, h₂.2⟩) Bool.false
  rw [run] at run'
  cases run'
  have wr₀ : Bdd (MLit Ty) r := wr.mono fun _ h => h.1
  refine ⟨r', ?_, Or.inr wr'', Or.inr wr', fun w => ?_⟩
  · simpa [rr] using run
  · rw [denMF_bdd wr', ← sr', denMF_bdd wr₀]
    by_cases hp : P w
    · rw [(sem w).1 hp]; simp [hp]
    · rw [(sem w).2 rfl hp]; simp [hp]

end

/-- The fields of updates: the new field or the absent one. -/
def UKey (v f : Term) : Prop := f = .tuple #[v, .atom "false"] ∨ f = absF

theorem keyed_apart {v f g : Term} (hf : UKey v f) (hg : UKey v g) (ne : f ≠ g) :
    compareExact (fuel g f) g f ≠ .eq := by
  rcases hf with rfl | rfl <;> rcases hg with rfl | rfl
  · exact absurd rfl ne
  · exact absF_new_apart v
  · exact new_absF_apart v
  · exact absurd rfl ne

theorem lookup_same {f val : Term} {es : List (Term × Term)} : mapLookup (mapPut f val es) f = some val := by
  simp

theorem lookup_other {v f g val : Term} {es : List (Term × Term)} (hf : UKey v f) (hg : UKey v g) (ne : f ≠ g) :
    mapLookup (mapPut f val es) g = mapLookup es g := by
  simp [keyed_apart hf hg ne]

/-- Groups of rests by field: every binding names a field of updates and rests of pairs with that field, and every
pair is found by its field. -/
def GInv (v : Term) (pre : List Term) (entries : List (Term × Term)) : Prop :=
  (∀ e ∈ entries, UKey v e.1 ∧ ∃ rs, e.2 = Term.list rs ∧ ∀ b ∈ rs, Term.tuple #[e.1, b] ∈ pre) ∧
  ∀ f b, Term.tuple #[f, b] ∈ pre → ∃ rs, mapLookup entries f = some (Term.list rs) ∧ b ∈ rs

/-- The grouping fold of `map_update_named_key/5`. -/
theorem group_fold {v : Term} (m : Nat) (pairs : List Term)
    (hp : ∀ q ∈ pairs, ∃ f b, q = .tuple #[f, b] ∧ UKey v f) :
    ∃ entries, Erlang.lists.«foldl/3» (D m) (.function false "Elixir.Module.Types.Descr" "-map_update_named_key/5-fun-1-" 2 #[])
        (.map []) (Term.list pairs) = .ok (.map entries) ∧ GInv v pairs entries ∧
      ∀ e ∈ entries, ∀ rs, e.2 = Term.list rs → rs.length ≤ pairs.length := by
  obtain ⟨r, ⟨-, entries, rfl, inv, len⟩, run⟩ := foldl_rel_at (m := m) "Elixir.Module.Types.Descr"
    "-map_update_named_key/5-fun-1-" #[]
    (fun pre r => (∀ q ∈ pre, ∃ f b, q = .tuple #[f, b] ∧ UKey v f) ∧ ∃ entries, r = .map entries ∧ GInv v pre entries ∧
      ∀ e ∈ entries, ∀ rs, e.2 = Term.list rs → rs.length ≤ pre.length)
    pairs
    (fun pre q r mq ⟨kp, entries, er, ⟨h₁, h₂⟩, h₃⟩ => by
      subst er
      obtain ⟨f, b, rfl, kf⟩ := hp q mq
      rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_key/5-fun-1-/2».pure]
      -- The rests already grouped under the field, if any.
      obtain ⟨rs, hl, hrs, lrs⟩ : ∃ rs : List Term, (mapLookup entries f = some (Term.list rs) ∨
          (mapLookup entries f = none ∧ rs = [])) ∧ (∀ b' ∈ rs, Term.tuple #[f, b'] ∈ pre) ∧ rs.length ≤ pre.length := by
        cases hlk : mapLookup entries f with
        | none => exact ⟨[], Or.inr ⟨rfl, rfl⟩, by simp, by simp⟩
        | some val =>
          obtain ⟨e, me, ee, rfl⟩ : ∃ e ∈ entries, compareExact (fuel f e.1) f e.1 = .eq ∧ e.2 = val := by
            simp only [mapLookup, Option.map_eq_some_iff, equalExact_eq_decide] at hlk
            obtain ⟨e, he, rfl⟩ := hlk
            exact ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he, rfl⟩
          obtain ⟨ke, rs, hv, hb⟩ := h₁ e me
          have : e.1 = f := Classical.byContradiction fun ne => keyed_apart ke kf ne ee
          rw [this] at hb
          exact ⟨rs, Or.inl (by rw [hv]), hb, h₃ e me rs hv⟩
      refine ⟨Term.map (mapPut f (Term.list (b :: rs)) entries), ⟨fun q' mq' => ?_, _, rfl, ⟨fun e me => ?_,
        fun g b' mb => ?_⟩, fun e me rs' he => ?_⟩, ?_⟩
      rotate_left 3
      · have unl : ∀ {xs ys : List Term}, Term.list xs = Term.list ys → xs = ys := fun h => by
          have := congrArg Term.properList? h
          simpa [Term.properList?_list] using this
        simp only [List.length_append, List.length_singleton]
        rcases mem_mapPut_cases me with rfl | me | ⟨-, -, e2⟩
        · obtain rfl := unl he; simp; omega
        · have := h₃ e me rs' he; omega
        · rw [e2] at he; obtain rfl := unl he; simp; omega
      rotate_left 1
      · rcases List.mem_append.mp mq' with mq' | mq'
        · exact kp q' mq'
        · rw [List.mem_singleton] at mq'; exact ⟨f, b, mq', kf⟩
      · rcases mem_mapPut_cases me with rfl | me | ⟨⟨w, mw⟩, qe, e2⟩
        · refine ⟨kf, b :: rs, rfl, fun b'' mb'' => ?_⟩
          rcases List.mem_cons.mp mb'' with rfl | mb''
          · exact List.mem_append_right _ (List.mem_singleton_self _)
          · exact List.mem_append_left _ (hrs b'' mb'')
        · obtain ⟨ke, rs', hv, hb⟩ := h₁ e me
          exact ⟨ke, rs', hv, fun b'' mb'' => List.mem_append_left _ (hb b'' mb'')⟩
        · obtain ⟨ke, -, -, -⟩ := h₁ _ mw
          have same : e.1 = f := Classical.byContradiction fun ne => keyed_apart ke kf ne qe
          refine ⟨ke, b :: rs, e2, fun b'' mb'' => ?_⟩
          rw [same]
          rcases List.mem_cons.mp mb'' with rfl | mb''
          · exact List.mem_append_right _ (List.mem_singleton_self _)
          · exact List.mem_append_left _ (hrs b'' mb'')
      · rcases List.mem_append.mp mb with mb | mb
        · obtain ⟨f', b'', e', kg⟩ := kp _ mb
          simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e'
          obtain ⟨rfl, rfl⟩ := e'
          obtain ⟨rs₀, hl₀, mb₀⟩ := h₂ g b' mb
          by_cases e : f = g
          · subst e
            rcases hl with hl | ⟨hl, -⟩
            · rw [hl₀] at hl
              have e₁ := congrArg Term.properList? (Option.some.inj hl)
              simp only [Term.properList?_list, Option.some.injEq] at e₁
              exact ⟨b :: rs, lookup_same, List.mem_cons_of_mem _ (e₁ ▸ mb₀)⟩
            · rw [hl₀] at hl; cases hl
          · exact ⟨rs₀, by rw [lookup_other kf kg e, hl₀], mb₀⟩
        · rw [List.mem_singleton] at mb
          simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at mb
          rw [mb.1, mb.2]
          exact ⟨b :: rs, lookup_same, List.mem_cons_self⟩
      · rcases hl with hl | ⟨hl, rfl⟩
        · have found : (entries.find? fun entry => decide (compareExact (fuel f entry.1) f entry.1 = .eq)).isSome := by
            simp only [mapLookup, Option.map_eq_some_iff, equalExact_eq_decide] at hl
            obtain ⟨e, he, -⟩ := hl
            simp [he]
          simp [Elixir.Module.Types.Descr.«-map_update_named_key/5-fun-1-/2», getMapKeys_single, hl,
            Erlang.erlang.«is_map/1», Erlang.maps.«update/3», found, Term.list]
        · simp [Elixir.Module.Types.Descr.«-map_update_named_key/5-fun-1-/2», getMapKeys_single, hl,
            Erlang.maps.«put/3», Term.list])
    (.map []) ⟨by simp, [], rfl, ⟨by simp, by simp⟩, by simp⟩
  exact ⟨entries, run, inv, len⟩

/-- Distinct enumerated bindings of the update fields: at most two. -/
theorem ukeys_le_two {v : Term} {entries : List (Term × Term)} (h : ∀ e ∈ entries, UKey v e.1) :
    (mapEntries entries).length ≤ 2 := by
  have dist := mapEntries_distinct entries
  have hk : ∀ e ∈ mapEntries entries, UKey v e.1 := fun e me => h e (mem_of_mem_mapEntries me)
  generalize mapEntries entries = es at dist hk
  match es, dist, hk with
  | [], _, _ => simp
  | [_], _, _ => simp
  | [_, _], _, _ => simp
  | e₁ :: e₂ :: e₃ :: rest, dist, hk =>
    exfalso
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at dist
    have k₁ := hk e₁ (by simp)
    have k₂ := hk e₂ (by simp)
    have k₃ := hk e₃ (by simp)
    rcases k₁ with h₁ | h₁ <;> rcases k₂ with h₂ | h₂ <;> rcases k₃ with h₃ | h₃
    all_goals first
      | exact dist.1.1 (by rw [h₁, h₂]; exact compareExact_self _)
      | exact dist.1.2.1 (by rw [h₁, h₃]; exact compareExact_self _)
      | exact dist.2.1.1 (by rw [h₂, h₃]; exact compareExact_self _)

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4)) (obT : OptBase Ty V den K)
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a) (subB : ∀ {a}, B a → Ty a)
  (sub : ∀ {i a}, F i a → Ty a) (ops : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K S)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
  (resp : ∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → den e' v → den e v)
include ob mz obT mono inB subB sub ops cv resp


omit mz resp in
/-- The puts of `map_update_named_key/5` over groups of rests: the new field into the rests of present keys, and the
absent field into the rests of absent ones, map fields of the level of the number of pairs. -/
theorem group_bdds {m : Nat} (hm : K + 2 ≤ m) (a : String) {v : Term} (hv : B v)
    {keep : Bool} (pairs : List Term) (hp : UpdQ B a (.tuple #[v, .atom "false"]) keep pairs)
    (entries : List (Term × Term)) (inv : GInv v pairs entries)
    (len : ∀ e ∈ entries, ∀ rs, e.2 = Term.list rs → rs.length ≤ pairs.length) {J : Nat} (hJ : pairs.length ≤ J)
    (hJM : J ≤ M) :
    ∃ bdds, Erlang.lists.«map/2» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" "-map_update_named_key/5-fun-2-" 1
        #[.atom a]) (Term.list ((mapEntries entries).map fun e => .tuple #[e.1, e.2])) = .ok (Term.list bdds) ∧
      bdds.length = (mapEntries entries).length ∧
      (∀ b ∈ bdds, MField (F J) b ∧ MField Ty b) ∧
      ∀ w, (∃ b ∈ bdds, denMF Ty den b w = Bool.true) ↔
        (PutAt den v a w ∧ WithF B den (.tuple #[v, .atom "false"]) pairs (eraseK a w)) ∨
        (w (.atom a) = none ∧ WithF B den absF pairs (eraseK a w)) := by
  classical
  have hN : F J (.map []) := lvl_le mono (Nat.zero_le _) (inB ob.none)
  have hvJ : F J v := lvl_le mono (Nat.zero_le _) (inB hv)
  have each : ∀ x ∈ (mapEntries entries).map (fun e => Term.tuple #[e.1, e.2]), ∃ r,
      (D (m + 1)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_named_key/5-fun-2-" 1 #[.atom a]) #[x] =
        .ok r ∧ (MField (F J) r ∧ MField Ty r) ∧ ∃ e ∈ mapEntries entries, x = .tuple #[e.1, e.2] ∧ ∃ rs,
          e.2 = Term.list rs ∧
          ∀ w, denMF Ty den r w = Bool.true ↔
            ((e.1 = .tuple #[v, .atom "false"] ∧ PutAt den v a w) ∨ (e.1 = absF ∧ w (.atom a) = none)) ∧
            ∃ b ∈ rs, denMF B den b (eraseK a w) = Bool.true := by
    intro x mx
    obtain ⟨e, me, rfl⟩ := List.mem_map.mp mx
    obtain ⟨ke, rs, hv', hb⟩ := (inv.1 e (mem_of_mem_mapEntries me))
    have lrs := len e (mem_of_mem_mapEntries me) rs hv'
    have hrs : ∀ b ∈ rs, MField B b ∧ OField (LitA B a) b := fun b mb => by
      obtain ⟨f, b', eq, -, fb, ob'⟩ := hp _ (hb b mb)
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at eq
      obtain ⟨-, rfl⟩ := eq
      exact ⟨fb, ob'⟩
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_key/5-fun-2-/1».pure]
    rcases ke with ke | ke
    · obtain ⟨r, rr, fr, fr', sr⟩ := put_rests obT mono inB subB sub ops cv hm a
        (leafPut_put obT a (subB hv)) (J := J) (fun hl la => (let ⟨l, r, m, i⟩ := put_leafM (den := den) obT sub a hvJ (Or.inl rfl) hl; ⟨l, r, m, i⟩))
        (fun k => put_topM (den := den) obT sub a hvJ (Or.inl rfl) k) rs hrs (by omega) hJM
      refine ⟨r, ?_, ⟨fr, fr'⟩, e, me, rfl, rs, hv', fun w => ?_⟩
      · rw [ke, hv']; simpa [Elixir.Module.Types.Descr.«-map_update_named_key/5-fun-2-/2»] using rr
      · rw [sr]
        exact ⟨fun ⟨h₁, h₂⟩ => ⟨Or.inl ⟨ke, h₁⟩, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨h₁.elim (·.2) fun ⟨h, _⟩ =>
          absurd (ke.symm.trans h) new_ne_absF, h₂⟩⟩
    · obtain ⟨r, rr, fr, fr', sr⟩ := put_rests obT mono inB subB sub ops cv hm a
        (leafPut_del obT a) (J := J) (fun hl la => (let ⟨l, r, m, i⟩ := put_leafM (den := den) obT sub a hN (Or.inr ⟨rfl, rfl⟩) hl; ⟨l, r, m, i⟩))
        (fun k => put_topM (den := den) obT sub a hN (Or.inr ⟨rfl, rfl⟩) k) rs hrs (by omega) hJM
      refine ⟨r, ?_, ⟨fr, fr'⟩, e, me, rfl, rs, hv', fun w => ?_⟩
      · rw [ke, hv']; simpa [Elixir.Module.Types.Descr.«-map_update_named_key/5-fun-2-/2», absF] using rr
      · rw [sr]
        exact ⟨fun ⟨h₁, h₂⟩ => ⟨Or.inr ⟨ke, h₁⟩, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨h₁.elim (fun ⟨h, _⟩ =>
          absurd (h.symm.trans ke) new_ne_absF) (·.2), h₂⟩⟩
  let g : Term → Term := fun x => if hx : x ∈ (mapEntries entries).map (fun e => Term.tuple #[e.1, e.2]) then
    Classical.choose (each x hx) else .nil
  have hg : ∀ x ∈ (mapEntries entries).map (fun e => Term.tuple #[e.1, e.2]),
      (D (m + 1)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_named_key/5-fun-2-" 1 #[.atom a]) #[x] =
        .ok (g x) ∧ (MField (F J) (g x) ∧ MField Ty (g x)) ∧ ∃ e ∈ mapEntries entries, x = .tuple #[e.1, e.2] ∧ ∃ rs,
          e.2 = Term.list rs ∧
          ∀ w, denMF Ty den (g x) w = Bool.true ↔
            ((e.1 = .tuple #[v, .atom "false"] ∧ PutAt den v a w) ∨ (e.1 = absF ∧ w (.atom a) = none)) ∧
            ∃ b ∈ rs, denMF B den b (eraseK a w) = Bool.true := fun x hx => by
    simp only [g, dite_eq_left hx]
    exact Classical.choose_spec (each x hx)
  refine ⟨((mapEntries entries).map fun e => Term.tuple #[e.1, e.2]).map g,
    map_list _ _ _ _ g _ fun x hx => (hg x hx).1, by simp, fun b mb => ?_, fun w => ?_⟩
  · obtain ⟨x, mx, rfl⟩ := List.mem_map.mp mb
    exact (hg x mx).2.1
  -- The rests of a field, found among the enumerated bindings.
  have find : ∀ f b', UKey v f → Term.tuple #[f, b'] ∈ pairs → ∃ x ∈ (mapEntries entries).map
      (fun e => Term.tuple #[e.1, e.2]), ∃ rs, x = .tuple #[f, Term.list rs] ∧ b' ∈ rs := by
    intro f b' kf mb
    obtain ⟨rs, hl, mr⟩ := inv.2 f b' mb
    rw [← mapLookup_mapEntries] at hl
    simp only [mapLookup, Option.map_eq_some_iff, equalExact_eq_decide] at hl
    obtain ⟨e, he, ee⟩ := hl
    have me := List.mem_of_find?_eq_some he
    have ce : compareExact (fuel f e.1) f e.1 = .eq := by simpa using List.find?_some he
    have : e.1 = f := Classical.byContradiction fun ne =>
      keyed_apart (inv.1 e (mem_of_mem_mapEntries me)).1 kf ne ce
    exact ⟨_, List.mem_map.mpr ⟨e, me, rfl⟩, rs, by rw [this, ee], mr⟩
  have unlist : ∀ {xs ys : List Term}, Term.list xs = Term.list ys → xs = ys := fun h => by
    have := congrArg Term.properList? h
    simpa [Term.properList?_list] using this
  constructor
  · rintro ⟨b, mb, hb⟩
    obtain ⟨x, mx, rfl⟩ := List.mem_map.mp mb
    obtain ⟨-, -, e, me, rfl, rs, hrs, sem⟩ := hg x mx
    obtain ⟨⟨h₁, h₁'⟩ | ⟨h₁, h₁'⟩, b', mb', hb'⟩ := (sem w).mp hb
    all_goals
      obtain ⟨-, rs', hrs', inp⟩ := inv.1 e (mem_of_mem_mapEntries me)
      rw [hrs] at hrs'
      obtain rfl := unlist hrs'
    · exact Or.inl ⟨h₁', b', by rw [← h₁]; exact inp b' mb', hb'⟩
    · exact Or.inr ⟨h₁', b', by rw [← h₁]; exact inp b' mb', hb'⟩
  · have back : ∀ f b', UKey v f → Term.tuple #[f, b'] ∈ pairs → denMF B den b' (eraseK a w) = Bool.true →
        ((f = .tuple #[v, .atom "false"] ∧ PutAt den v a w) ∨ (f = absF ∧ w (.atom a) = none)) →
        ∃ b ∈ ((mapEntries entries).map fun e => Term.tuple #[e.1, e.2]).map g, denMF Ty den b w = Bool.true := by
      intro f b' kf mb' hb' hf
      obtain ⟨x, mx, rs, rfl, mr⟩ := find f b' kf mb'
      obtain ⟨-, -, e, me, ex, rs', hrs, sem⟩ := hg _ mx
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at ex
      obtain ⟨e₁, e₂⟩ := ex
      rw [← e₂] at hrs
      obtain rfl := unlist hrs
      refine ⟨_, List.mem_map.mpr ⟨_, mx, rfl⟩, (sem w).mpr ⟨?_, b', mr, hb'⟩⟩
      rw [← e₁]; exact hf
    rintro (⟨hp', b', mb', hb'⟩ | ⟨hn, b', mb', hb'⟩)
    · exact back _ b' (Or.inl rfl) mb' hb' (Or.inl ⟨rfl, hp'⟩)
    · exact back _ b' (Or.inr rfl) mb' hb' (Or.inr ⟨rfl, hn⟩)

end


/-- The mode atom of `:keep` and `:reject`. -/
def modeT (keep : Bool) : Term := .atom (if keep then "keep" else "reject")




theorem longM_iff {b : Term} {lines : List Term}
    (inB : ∀ w, denMF E den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) (a : String) (o : Option V) :
    (∃ L ∈ lines, LongM den L a o) ↔ ∃ w, denMF E den b w = Bool.true ∧ w (.atom a) = o :=
  ⟨fun ⟨L, mL, w, hw, wa⟩ => ⟨w, (inB w).mpr ⟨L, mL, hw⟩, wa⟩,
    fun ⟨w, hw, wa⟩ => by obtain ⟨L, mL, hL⟩ := (inB w).mp hw; exact ⟨L, mL, w, hL, wa⟩⟩



end Elixir.STTDescrProofsTest.Nest
