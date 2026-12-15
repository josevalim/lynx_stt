import STT.Sets

/-!
# The rules for sets

Each ZFC principle, as an inclusion about `el` and the type `V` of pure sets, proven in the
model by exhibiting the set.
-/

namespace STT

open Ty

/-- The class of empty pure sets. -/
def Ty.empties : Ty := .big .V (.and (.sing 0) (.le (.el 0) .empty))

/-- In the scope of `x` (variable `0`): the pure sets `y` with `el y ≡ el x ∪ {x}`. -/
def Ty.succs : Ty := .big .V (.and (.sing 0) (.eqSet (.el 0) (.or (.el 1) (.sing 1))))

/-- There is a pure set containing an empty set and closed under `x ↦ x ∪ {x}`. -/
def Ty.infTy : Ty := .big .V (.and (.ne (.and (.el 0) .empties)) (.all (.el 0) (.ne (.and (.el 1) .succs))))

section
variable (ρ : Env) (η : TEnv)

theorem den_eqSet (A B : Ty) (v : D) :
    den (.eqSet A B) ρ η v ↔ (∀ u, den A ρ η u → den B ρ η u) ∧ (∀ u, den B ρ η u → den A ρ η u) := by
  simp only [Ty.eqSet, den_and, den_le]

end

/-- To show `∃ s ∈ V. el s ≡ T`, exhibit the set. -/
theorem bigV_eqSet {T : Ty} {ρ : Env} {v : D} (s : D) (hs : Pure s)
    (h : ∀ u, Mem u s ↔ den T (s ⊳ ρ) η₀ u) : den (.big .V (.eqSet (.el 0) T)) ρ η₀ v :=
  ⟨s, (den_V _ _ _).2 hs, (den_eqSet _ _ _ _ _).2 ⟨fun u hu => (h u).1 hu, fun u hu => (h u).2 hu⟩⟩

namespace Sub
variable {Γ : Ctx}

theorem pureOf {x : Nat} (h : Sub Γ (.sing x) .V) {ρ : Env} (hρ : Good Γ ρ) : Pure (ρ x) :=
  (den_V _ _ _).1 (h ρ hρ _ (Ext.refl _))

theorem extS {x y : Nat} (hx : Sub Γ (.sing x) .sets) (hy : Sub Γ (.sing y) .sets)
    (h₁ : Sub Γ (.el x) (.el y)) (h₂ : Sub Γ (.el y) (.el x)) : Sub Γ (.sing x) (.sing y) := by
  intro ρ hρ v e
  refine e.trans (ext_of_mem ((den_sets _ _ _).1 (hx ρ hρ _ (Ext.refl _)))
    ((den_sets _ _ _).1 (hy ρ hρ _ (Ext.refl _))) fun m => ?_)
  exact ⟨h₁ ρ hρ m, h₂ ρ hρ m⟩

theorem elV {x : Nat} (h : Sub Γ (.sing x) .V) : Sub Γ (.el x) .V :=
  fun _ hρ _ hm => (den_V _ _ _).2 ((pureOf h hρ).mem hm)

theorem sep {x : Nat} (T : Ty) (h : Sub Γ (.sing x) .V) :
    Sub Γ .any (.big .V (.eqSet (.el 0) (.and (.el (x + 1)) T.shift))) := by
  intro ρ hρ v _
  have hx := pureOf h hρ
  refine bigV_eqSet (.set {i : (ρ x).idx // den T ρ η₀ ((ρ x).memb i)} fun i => (ρ x).memb i.1)
    (fun i => hx.mem ((mem_iff_memb hx.isSet).2 ⟨i.1, Ext.refl _⟩)) fun u => ?_
  simp only [den_and, den_shift, den]
  constructor
  · rintro ⟨⟨i, hi⟩, e⟩
    exact ⟨(mem_iff_memb hx.isSet).2 ⟨i, e⟩, den_closed T ρ η₀ η₀_closed _ _ hi e.symm⟩
  · rintro ⟨hm, hT⟩
    obtain ⟨i, e⟩ := (mem_iff_memb hx.isSet).1 hm
    exact ⟨⟨i, den_closed T ρ η₀ η₀_closed _ _ hT e⟩, e⟩

theorem pairS {x y : Nat} (hx : Sub Γ (.sing x) .V) (hy : Sub Γ (.sing y) .V) :
    Sub Γ .any (.big .V (.eqSet (.el 0) (.or (.sing (x + 1)) (.sing (y + 1))))) := by
  intro ρ hρ v _
  refine bigV_eqSet (.set Bool fun b => if b then ρ x else ρ y) ?_ fun u => ?_
  · intro b; cases b
    · exact pureOf hy hρ
    · exact pureOf hx hρ
  · simp only [den, cons_succ]
    constructor
    · rintro ⟨b, e⟩; cases b
      · exact .inr e
      · exact .inl e
    · rintro (e | e)
      · exact ⟨true, e⟩
      · exact ⟨false, e⟩

theorem unionS {x : Nat} (hx : Sub Γ (.sing x) .V) :
    Sub Γ .any (.big .V (.eqSet (.el 0) (.big (.el (x + 1)) (.el 0)))) := by
  intro ρ hρ v _
  have px := pureOf hx hρ
  have pm : ∀ i, Pure ((ρ x).memb i) := fun i => px.mem ((mem_iff_memb px.isSet).2 ⟨i, Ext.refl _⟩)
  refine bigV_eqSet (.set ((i : (ρ x).idx) × ((ρ x).memb i).idx) fun p => ((ρ x).memb p.1).memb p.2)
    (fun p => (pm p.1).mem ((mem_iff_memb (pm p.1).isSet).2 ⟨p.2, Ext.refl _⟩)) fun u => ?_
  simp only [den, cons_succ, cons_zero]
  constructor
  · rintro ⟨⟨i, j⟩, e⟩
    exact ⟨(ρ x).memb i, (mem_iff_memb px.isSet).2 ⟨i, Ext.refl _⟩,
      (mem_iff_memb (pm i).isSet).2 ⟨j, e⟩⟩
  · rintro ⟨w, hw, hu⟩
    obtain ⟨i, e⟩ := (mem_iff_memb px.isSet).1 hw
    obtain ⟨j, e'⟩ := (mem_iff_memb (pm i).isSet).1 (hu.right e)
    exact ⟨⟨i, j⟩, e'⟩

theorem powerS {x : Nat} (hx : Sub Γ (.sing x) .V) :
    Sub Γ .any (.big .V (.eqSet (.el 0) (.big .V (.and (.sing 0) (.le (.el 0) (.el (x + 2))))))) := by
  intro ρ hρ v _
  have px := pureOf hx hρ
  have pm : ∀ i, Pure ((ρ x).memb i) := fun i => px.mem ((mem_iff_memb px.isSet).2 ⟨i, Ext.refl _⟩)
  let sub (P : (ρ x).idx → Prop) : D := .set {i // P i} fun i => (ρ x).memb i.1
  refine bigV_eqSet (.set ((ρ x).idx → Prop) sub) (fun P i => pm i.1) fun u => ?_
  simp only [den, den_and, den_le, den_V, cons_succ, cons_zero]
  constructor
  · rintro ⟨P, e⟩
    refine ⟨sub P, (fun i => pm i.1 : Pure (sub P)), e, fun m hm => ?_⟩
    obtain ⟨i, e'⟩ := (show Mem m (sub P) from hm)
    exact (mem_iff_memb px.isSet).2 ⟨i.1, e'⟩
  · rintro ⟨w, hw, e, hsub⟩
    have pu : Pure u := hw.ext (show Ext u w from e).symm
    refine ⟨fun i => Mem ((ρ x).memb i) u, ?_⟩
    cases u with
    | set β g =>
      refine Ext.set (fun b => ?_) (fun i => ?_)
      · have hb : Mem (g b) (.set β g) := ⟨b, Ext.refl _⟩
        have : Mem (g b) w := hb.right e
        obtain ⟨i, ei⟩ := (mem_iff_memb px.isSet).1 (hsub _ this)
        exact ⟨⟨i, ⟨b, ei.symm⟩⟩, ei⟩
      · obtain ⟨b, eb⟩ := i.2
        exact ⟨b, eb.symm⟩
    | _ => exact pu.elim

theorem replS {x : Nat} {B : Ty} (hx : Sub Γ (.sing x) .V) (hB : Sub (.el x :: Γ) B .V)
    (hU : Sub (B :: .el x :: Γ) B.shift (.sing 0)) :
    Sub Γ .any (.big .V (.eqSet (.el 0) (.big (.el (x + 1)) (B.rename (Ty.up Nat.succ))))) := by
  intro ρ hρ v _
  have px := pureOf hx hρ
  have good : ∀ i, Good (.el x :: Γ) ((ρ x).memb i ⊳ ρ) := fun i =>
    ⟨(mem_iff_memb px.isSet).2 ⟨i, Ext.refl _⟩, hρ⟩
  let Y (i : (ρ x).idx) : D → Prop := den B ((ρ x).memb i ⊳ ρ) η₀
  let c (i : {i // ∃ y, Y i y}) : D := Classical.choose i.2
  have hc : ∀ i, Y i.1 (c i) := fun i => Classical.choose_spec i.2
  have uniq : ∀ i w, Y i w → ∀ y, Y i y → Ext w y := by
    intro i w hw y hy
    exact hU (y ⊳ _ ⊳ ρ) ⟨hy, good i⟩ w ((den_shift _ _ _ _ _).2 hw)
  refine bigV_eqSet (.set {i // ∃ y, Y i y} c)
    (fun i => (den_V _ _ _).1 (hB _ (good i.1) _ (hc i))) fun u => ?_
  simp only [den, den_rename]
  have e₀ : ∀ w : D, (w ⊳ (D.set {i // ∃ y, Y i y} c) ⊳ ρ) ∘ Ty.up Nat.succ = w ⊳ ρ := by
    intro w; funext i; cases i <;> rfl
  simp only [e₀, cons_succ]
  constructor
  · rintro ⟨i, e⟩
    exact ⟨_, (mem_iff_memb px.isSet).2 ⟨i.1, Ext.refl _⟩, den_closed B _ η₀ η₀_closed _ _ (hc i) e.symm⟩
  · rintro ⟨w, hw, hu⟩
    obtain ⟨i, e⟩ := (mem_iff_memb px.isSet).1 hw
    have hu' : Y i u := (den_env B _ _ η₀ (fun j => by
      cases j with
      | zero => exact e
      | succ => exact Ext.refl _) u).1 hu
    exact ⟨⟨i, u, hu'⟩, uniq i u hu' _ (hc ⟨i, u, hu'⟩)⟩

theorem vn_mem {u : D} {n : Nat} : Mem u (vn n) ↔ ∃ i, i < n ∧ Ext u (vn i) := by
  rw [vn]
  exact ⟨fun ⟨i, e⟩ => ⟨i.1, i.2, e⟩, fun ⟨i, h, e⟩ => ⟨⟨i, h⟩, e⟩⟩

theorem infS : Sub Γ .any Ty.infTy := by
  intro ρ _ v _
  refine ⟨omegaSet, (den_V _ _ _).2 (fun n => vn_pure n), ?_⟩
  rw [den_and]
  refine ⟨⟨vn 0, ?_, fun h => h⟩, ?_⟩
  · rw [den_and]
    refine ⟨(show Mem (vn 0) omegaSet from ⟨0, Ext.refl _⟩), vn 0, (den_V _ _ _).2 (vn_pure 0), ?_⟩
    rw [den_and, den_le]
    exact ⟨Ext.refl _, fun u hu => by obtain ⟨i, h, _⟩ := vn_mem.1 hu; omega⟩
  · rw [den_all]
    intro x hx
    obtain ⟨n, en⟩ := (show Mem x omegaSet from hx)
    refine ⟨vn (n + 1), ?_, fun h => h⟩
    rw [den_and]
    refine ⟨⟨n + 1, Ext.refl _⟩, vn (n + 1), (den_V _ _ _).2 (vn_pure _), ?_⟩
    rw [den_and, den_eqSet]
    refine ⟨Ext.refl _, fun u hu => ?_, fun u hu => ?_⟩
    · obtain ⟨i, hi, e⟩ := vn_mem.1 (show Mem u (vn (n + 1)) from hu)
      show Mem u x ∨ Ext u x
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact .inl ((vn_mem.2 ⟨i, hi, e⟩).right en.symm)
      · exact .inr (e.trans en.symm)
    · show Mem u (vn (n + 1))
      rcases (show Mem u x ∨ Ext u x from hu) with h | e
      · obtain ⟨i, hi, e⟩ := vn_mem.1 (h.right en)
        exact vn_mem.2 ⟨i, by omega, e⟩
      · exact vn_mem.2 ⟨n, by omega, e.trans en⟩

/-- Foundation: in a class with an element, some element has no member in the class. -/
theorem minimal (C : D → Prop) (hC : Closed C) (h : ∃ y, C y) : ∃ y, C y ∧ ∀ z, Mem z y → ¬C z := by
  apply Classical.byContradiction
  intro hno
  have key : ∀ v, ¬C v := by
    intro v
    induction v with
    | set α f ih =>
      intro hv
      apply hno
      refine ⟨_, hv, fun z hz hz' => ?_⟩
      obtain ⟨a, e⟩ := hz
      exact ih a (hC _ _ hz' e)
    | _ =>
      intro hv
      exact hno ⟨_, hv, fun z hz => by simp [Mem] at hz⟩
  obtain ⟨y, hy⟩ := h
  exact key y hy

theorem foundS {x : Nat} (hx : Sub Γ (.sing x) .V) :
    Sub Γ .any (.or (.le (.el x) .empty)
      (.ne (.and (.el x) (.big .V (.and (.sing 0) (.le (.and (.el 0) (.el (x + 1))) .empty)))))) := by
  intro ρ hρ v _
  have px := pureOf hx hρ
  by_cases he : ∃ y, Mem y (ρ x)
  · obtain ⟨y, hy, hmin⟩ := minimal (fun y => Mem y (ρ x)) (fun _ _ h e => h.left e) he
    refine .inr ⟨y, ?_, fun h => h⟩
    rw [den_and]
    refine ⟨hy, y, (den_V _ _ _).2 (px.mem hy), ?_⟩
    rw [den_and, den_le]
    refine ⟨Ext.refl _, fun z hz => ?_⟩
    rw [den_and] at hz
    exact hmin z hz.1 hz.2
  · exact .inl ((den_le _ _ _ _ _).2 fun u hu => he ⟨u, hu⟩)

theorem choiceS {x : Nat} (hx : Sub Γ (.sing x) .V) (hne : Sub (.el x :: Γ) .any (Ty.el 0).ne)
    (hdisj : Sub (.el (x + 1) :: .el x :: Γ) (Ty.ne (.and (.el 0) (.el 1))) (.ne (.and (.sing 0) (.sing 1)))) :
    Sub Γ .any (.big .V (.all (.el (x + 1)) (.and (.ne (.and (.el 0) (.el 1)))
      (.all (.and (.el 0) (.el 1)) (.le (.and (.el 1) (.el 2)) (.sing 0)))))) := by
  intro ρ hρ v _
  have px := pureOf hx hρ
  have hmem : ∀ i, Mem ((ρ x).memb i) (ρ x) := fun i => (mem_iff_memb px.isSet).2 ⟨i, Ext.refl _⟩
  have nonempty : ∀ y, Mem y (ρ x) → ∃ m, Mem m y := by
    intro y hy
    obtain ⟨m, hm, -⟩ := hne (y ⊳ ρ) ⟨hy, hρ⟩ v (fun h => h)
    exact ⟨m, hm⟩
  have disj : ∀ y y', Mem y (ρ x) → Mem y' (ρ x) → ∀ m, Mem m y → Mem m y' → Ext y y' := by
    intro y y' hy hy' m hm hm'
    obtain ⟨w, hw, -⟩ := hdisj (y' ⊳ y ⊳ ρ) ⟨hy', hy, hρ⟩ v ⟨m, (den_and _ _ _ _ _).2 ⟨hm', hm⟩, fun h => h⟩
    rw [den_and] at hw
    exact (show Ext w y from hw.2).symm.trans hw.1
  let c := D.set (ρ x).idx fun i => pick ((ρ x).memb i)
  have hpick : ∀ i, Mem (pick ((ρ x).memb i)) ((ρ x).memb i) := fun i => pick_mem (nonempty _ (hmem i))
  refine ⟨c, (den_V _ _ _).2 (fun i => (px.mem (hmem i)).mem (hpick i)), ?_⟩
  rw [den_all]
  intro y hy
  obtain ⟨i, ey⟩ := (mem_iff_memb px.isSet).1 (show Mem y (ρ x) from hy)
  rw [den_and]
  have hpy : Mem (pick ((ρ x).memb i)) y := (hpick i).right ey.symm
  refine ⟨⟨pick ((ρ x).memb i), (den_and _ _ _ _ _).2 ⟨hpy, ⟨i, Ext.refl _⟩⟩, fun h => h⟩, ?_⟩
  rw [den_all]
  -- Every element of `y ∩ c` is the pick of `y`.
  have only : ∀ z, Mem z y → Mem z c → Ext z (pick ((ρ x).memb i)) := by
    intro z hz ⟨j, ej⟩
    have hzj : Mem z ((ρ x).memb j) := (hpick j).left ej.symm
    have eyj : Ext y ((ρ x).memb j) := disj _ _ hy (hmem j) z hz hzj
    rw [pick_ext (ey.symm.trans eyj)]
    exact ej
  intro z hz
  rw [den_and] at hz
  rw [den_le]
  intro u hu
  rw [den_and] at hu
  exact (only u hu.1 hu.2).trans (only z hz.1 hz.2).symm

end Sub

end STT
