module

public import Erlang.program
public import MapUpdateKeep
public import MapUpdateDelete
public import MapPutGradualKeys

@[expose] public section


namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {V : Type} {den : Term → V → Prop}

/-! Monotonicity of the maps of `map_update/5` for `:keep` and `:reject` of a value. -/

theorem old_mono {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {κ : MKey} {o : Option V} (h : Old M₁ κ o) :
    Old M₂ κ o :=
  let ⟨u, hu, e⟩ := h; ⟨u, hM u hu, e⟩

theorem newF_mono {nt₁ nt₂ : Term} (hv : ∀ x, den nt₁ x → den nt₂ x) {nopt : Bool} {md : String}
    {O₁ O₂ : Option V → Prop} (hO : ∀ o, O₁ o → O₂ o) {o : Option V} (h : NewF den nt₁ nopt md O₁ o) :
    NewF den nt₂ nopt md O₂ o := by
  unfold NewF at *
  rcases h with ⟨⟨x, hx⟩, h⟩ | ⟨h0, h⟩
  · refine Or.inl ⟨⟨x, hO _ hx⟩, ?_⟩
    rcases h with h | ⟨y, e, hy⟩
    · exact Or.inl h
    · exact Or.inr ⟨y, e, hv y hy⟩
  · refine Or.inr ⟨hO _ h0, ?_⟩
    rcases h with ⟨hf, h | ⟨y, e, hy⟩⟩ | hk
    · exact Or.inl ⟨hf, Or.inl h⟩
    · exact Or.inl ⟨hf, Or.inr ⟨y, e, hv y hy⟩⟩
    · exact Or.inr hk

theorem kindHeld_mono {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {d : String} (h : KindHeld M₁ d) :
    KindHeld M₂ d :=
  ⟨fun e F => let ⟨u, hu, s, ns, hs⟩ := h.1 e F; ⟨u, hM u hu, s, ns, hs⟩,
    fun e => let ⟨u, hu, hk⟩ := h.2 e; ⟨u, hM u hu, hk⟩⟩

theorem kindVal_mono {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {d : String} {x : V} (h : KindVal M₁ d x) :
    KindVal M₂ d x :=
  let ⟨u, k, j, hu, e, hx⟩ := h; ⟨u, k, j, hM u hu, e, hx⟩

theorem newDomS_mono {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {nt₁ nt₂ : Term} (hv : ∀ x, den nt₁ x → den nt₂ x)
    {md d : String} {x : V} (h : NewDomS den M₁ nt₁ md d x) : NewDomS den M₂ nt₂ md d x :=
  ⟨hv x h.1, h.2.imp id (kindHeld_mono hM)⟩

theorem domNES_mono {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {nt₁ nt₂ : Term} (hv : ∀ x, den nt₁ x → den nt₂ x)
    {nopt : Bool} {md d : String} (h : DomNES den M₁ nt₁ nopt md d) : DomNES den M₂ nt₂ nopt md d :=
  h.imp id fun ⟨hf, hn⟩ => ⟨hf.imp id (kindHeld_mono hM), hn.imp id fun ⟨x, hx⟩ => ⟨x, hv x hx⟩⟩

theorem keyNES_mono {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {S₁ S₂ : List String} (hS : ∀ s, s ∈ S₂ → s ∈ S₁)
    {nt₁ nt₂ : Term} (hv : ∀ x, den nt₁ x → den nt₂ x) {nopt : Bool} {md s : String}
    (h : KeyNES den M₁ S₁ nt₁ nopt md s) : KeyNES den M₂ S₂ nt₂ nopt md s :=
  ⟨fun m => h.1 (hS s m), let ⟨o, ho⟩ := h.2; ⟨o, newF_mono hv (fun _ => old_mono hM) ho⟩⟩

theorem updHasS_mono {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {S₁ S₂ : List String} (hS : ∀ s, s ∈ S₂ → s ∈ S₁)
    {nt₁ nt₂ : Term} (hv : ∀ x, den nt₁ x → den nt₂ x) {nopt : Bool} {md : String} {Ds₁ Ds₂ : List String}
    (hD : ∀ d ∈ Ds₁, d ∈ Ds₂) {A₁ A₂ : Prop → Prop → Prop}
    (hA : ∀ (o₁ n₁ o₂ n₂ : Prop), (o₁ → o₂) → (n₁ → n₂) → A₁ o₁ n₁ → A₂ o₂ n₂)
    (h : UpdHasS den M₁ S₁ nt₁ nopt md Ds₁ A₁) : UpdHasS den M₂ S₂ nt₂ nopt md Ds₂ A₂ := by
  rcases h with ⟨s, hk, h⟩ | ⟨d, md', da, hne, h⟩
  · exact Or.inl ⟨s, keyNES_mono hM hS hv hk, hA _ _ _ _ (fun ⟨x, hx⟩ => ⟨x, old_mono hM hx⟩)
      (fun ⟨x, hx⟩ => ⟨x, newF_mono hv (fun _ => old_mono hM) hx⟩) h⟩
  · exact Or.inr ⟨d, hD d md', da, domNES_mono hM hv hne, hA _ _ _ _ (fun ⟨x, hx⟩ => ⟨x, kindVal_mono hM hx⟩)
      (fun ⟨x, hx⟩ => ⟨x, newDomS_mono hM hv hx⟩) h⟩

/-- Not keeping, with a value: some update gives a value as soon as some update is not empty. -/
theorem upd_present {M : MW V → Prop} {S : List String} {nt : Term} {md : String} {Ds : List String}
    (hmd : md = "force" ∨ md = "reject") (vne : ∃ x, den nt x)
    (h : UpdHasS den M S nt Bool.false md Ds (fun _ _ => True)) :
    UpdHasS den M S nt Bool.false md Ds (fun _ n => n) := by
  obtain ⟨x, hx⟩ := vne
  rcases h with ⟨s, hk, -⟩ | ⟨d, md', da, hne, -⟩
  · refine Or.inl ⟨s, hk, x, ?_⟩
    obtain ⟨o, ho⟩ := hk.2
    unfold NewF at ho ⊢
    rcases ho with ⟨ho, -⟩ | ⟨h0, h⟩
    · exact Or.inl ⟨ho, Or.inr ⟨x, rfl, hx⟩⟩
    · rcases h with ⟨hf, -⟩ | ⟨hk', -⟩
      · exact Or.inr ⟨h0, Or.inl ⟨hf, Or.inr ⟨x, rfl, hx⟩⟩⟩
      · rcases hmd with rfl | rfl <;> simp at hk'
  · refine Or.inr ⟨d, md', da, hne, x, hx, ?_⟩
    rcases hne with hk | ⟨hf, -⟩
    · rcases hmd with rfl | rfl <;> simp at hk
    · exact hf

/-- Keeping a value, no update removes the values of a key or a kind. -/
theorem keep_noLoss {M : MW V → Prop} {S : List String} {nt : Term} {Ds : List String} (vne : ∃ x, den nt x) :
    ¬UpdHasS den M S nt Bool.false "keep" Ds (fun o n => o ∧ ¬n) := by
  obtain ⟨x, hx⟩ := vne
  rintro (⟨s, -, ho, hn⟩ | ⟨d, -, da, -, ⟨y, u, k, j, hu, e, hy⟩, hn⟩)
  · obtain ⟨y, hy⟩ := ho
    exact hn ⟨x, Or.inl ⟨⟨y, hy⟩, Or.inr ⟨x, rfl, hx⟩⟩⟩
  · exact hn ⟨x, hx, Or.inr ⟨fun h => absurd h da, fun _ => ⟨u, hu, k, j, e, by rw [hy]; simp⟩⟩⟩

theorem outV_mono {nt₁ nt₂ : Term} (hv : ∀ x, den nt₁ x → den nt₂ x) {o : Option V} (h : OutV den nt₂ o) :
    OutV den nt₁ o :=
  h.imp id fun ⟨x, e, hx⟩ => ⟨x, e, fun h' => hx (hv x h')⟩

/-- The box is monotone in the type, the atoms of the key type, the kinds and the value. -/
theorem boxSem_mono {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {S₁ S₂ : List String}
    (hS : ∀ s, s ∈ S₂ → s ∈ S₁) {nt₁ nt₂ : Term} (hv : ∀ x, den nt₁ x → den nt₂ x) (vne : ∃ x, den nt₁ x)
    {md : String} (hmd : Mode md) {Ds₁ Ds₂ : List String} (hD : ∀ d ∈ Ds₁, d ∈ Ds₂) {w : MW V}
    (h : BoxSem den M₁ S₁ nt₁ Bool.false md Ds₁ w) : BoxSem den M₂ S₂ nt₂ Bool.false md Ds₂ w := by
  obtain ⟨pre₁, hs₁, hn₁⟩ := h
  have pre₂ := updHasS_mono hM hS hv hD (A₁ := fun _ _ => True) (A₂ := fun _ _ => True) (fun _ _ _ _ _ _ h => h) pre₁
  have rs : ∀ s, RS den M₂ S₂ nt₂ Bool.false md Ds₂ s → RS den M₁ S₁ nt₁ Bool.false md Ds₁ s := by
    rintro s ⟨hr, nd, hk, uq⟩
    have nd₁ : ∀ d ∈ Ds₁, d ≠ "atom" → ¬DomNES den M₁ nt₁ Bool.false md d := fun d md' da h' =>
      nd d (hD d md') da (domNES_mono hM hv h')
    rcases pre₁ with ⟨s', hk', -⟩ | ⟨d, md', da, hne, -⟩
    · have := uq s' (keyNES_mono hM hS hv hk')
      subst this
      exact ⟨hr, nd₁, hk', fun s'' h'' => uq s'' (keyNES_mono hM hS hv h'')⟩
    · exact absurd hne (nd₁ d md' da)
  have fullD : (∀ d ∈ domainKinds, d ∈ Ds₁) → ∀ d ∈ domainKinds, d ∈ Ds₂ := fun h d m => hD d (h d m)
  have pres : md ≠ "keep" → PresentS den M₁ S₁ nt₁ Bool.false md Ds₁ := fun nk =>
    ⟨fun hk => absurd hk nk, fun _ => upd_present (by rcases hmd with h | h | h <;> simp_all) vne pre₁⟩
  refine ⟨pre₂, fun hs₂ => ?_, fun ns₂ => ?_⟩
  · have hs₁' : SameS den M₁ S₁ nt₁ Bool.false md Ds₁ := ⟨hs₂.1, fun h' => hs₂.2 (updHasS_mono hM hS hv hD
      (A₁ := fun o n => o ∨ n) (A₂ := fun o n => o ∨ n) (fun _ _ _ _ ho hn h => h.imp ho hn) h')⟩
    exact hM w (hs₁ hs₁')
  by_cases sm₁ : SameS den M₁ S₁ nt₁ Bool.false md Ds₁
  · have wM := hM w (hs₁ sm₁)
    have hk : md = "keep" := sm₁.1
    refine ⟨⟨fun s => ?_, fun k i => ?_⟩, fun hp => ⟨fun hc => absurd hk hc.2.1, fun _ => ?_⟩⟩
    · by_cases sS : s ∈ S₂
      · exact Or.inl ⟨sS, w, wM, rfl⟩
      · refine Or.inr ⟨sS, Or.inl ⟨fun r => ?_, w, wM, rfl⟩⟩
        have := r.1; rw [hk] at this; simp at this
    · cases e : w (.dom k i) with
      | none => exact Or.inl rfl
      | some x => exact Or.inr ⟨x, rfl, Or.inl ⟨w, k, i, wM, rfl, e⟩⟩
    · rintro rfl; exact (hp.1 hk).2 wM
  obtain ⟨⟨ha, hd⟩, hq⟩ := hn₁ sm₁
  refine ⟨⟨fun s => ?_, fun k i => ?_⟩, fun hp => ⟨fun hc => ?_, fun nc => ?_⟩⟩
  · rcases ha s with ⟨sS1, h⟩ | ⟨nS1, ⟨nr, h⟩ | h⟩
    · by_cases sS : s ∈ S₂
      · exact Or.inl ⟨sS, old_mono hM h⟩
      · exact Or.inr ⟨sS, Or.inl ⟨fun r => (rs s r).2.2.1.1 sS1, old_mono hM h⟩⟩
    · exact Or.inr ⟨fun m => nS1 (hS s m), Or.inl ⟨fun r => nr (rs s r), old_mono hM h⟩⟩
    · exact Or.inr ⟨fun m => nS1 (hS s m), Or.inr (newF_mono hv (fun _ => old_mono hM) h)⟩
  · rcases hd k i with h | ⟨x, h, hx | ⟨dk, hx⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, h, Or.inl (kindVal_mono hM hx)⟩
    · exact Or.inr ⟨x, h, Or.inr ⟨hD _ dk, newDomS_mono hM hv hx⟩⟩
  · have hc₁ : Bool.false = Bool.false ∧ md ≠ "keep" ∧ ¬∀ d ∈ domainKinds, d ∈ Ds₁ :=
      ⟨rfl, hc.2.1, fun f => hc.2.2 (fullD f)⟩
    intro hu
    exact (hq (pres hc.2.1)).1 hc₁ ⟨fun s nS1 => outV_mono hv (hu.1 s fun m => nS1 (hS s m)),
      fun k i dk => outV_mono hv (hu.2 k i (hD _ dk))⟩
  · by_cases hk : md = "keep"
    · subst hk
      have p₁ : PresentS den M₁ S₁ nt₁ Bool.false "keep" Ds₁ :=
        ⟨fun _ => ⟨keep_noLoss vne, fun h0 => (hp.1 rfl).2 (hM _ h0)⟩, fun h => absurd rfl h⟩
      exact (hq p₁).2 fun c => c.2.1 rfl
    · by_cases c₁ : Bool.false = Bool.false ∧ md ≠ "keep" ∧ ¬∀ d ∈ domainKinds, d ∈ Ds₁
      · rintro rfl
        exact (hq (pres hk)).1 c₁ ⟨fun s _ => Or.inl rfl, fun k i _ => Or.inl rfl⟩
      · exact (hq (pres hk)).2 c₁

theorem keepSemM_mono {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {v₁ v₂ : Term} (hv : ∀ x, den v₁ x → den v₂ x)
    {keep : Bool} {a : String} {w : MW V} (h : KeepSemM den M₁ v₁ keep a w) : KeepSemM den M₂ v₂ keep a w := by
  rcases h with ⟨⟨x, e, hx⟩, y, hy⟩ | ⟨hk, hn, hw⟩
  · exact Or.inl ⟨⟨x, e, hv x hx⟩, y, hM _ hy⟩
  · exact Or.inr ⟨hk, hn, hM _ hw⟩

theorem agreeP_mono {Ds₁ Ds₂ : List String} (hD : ∀ d ∈ Ds₁, d ∈ Ds₂) {P₁ P₂ : String → V → Prop}
    (hP : ∀ d x, P₁ d x → P₂ d x) {F : List MKey} {w u : MW V} (h : AgreeP Ds₁ P₁ F w u) : AgreeP Ds₂ P₂ F w u := by
  refine ⟨h.1, fun k i nk => h.2.1 k i fun m => nk (hD _ m), fun k i mF dk => ?_⟩
  by_cases d₁ : domKind k ∈ Ds₁
  · rcases h.2.2 k i mF d₁ with e | e | ⟨x, e, hx⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨x, e, hP _ x hx⟩)
  · exact Or.inr (Or.inl (h.2.1 k i d₁))

theorem wres_mono {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {v₁ v₂ : Term} (hv : ∀ x, den v₁ x → den v₂ x)
    (vne : ∃ x, den v₁ x) {md : String} {Ds₁ Ds₂ : List String} (hD : ∀ d ∈ Ds₁, d ∈ Ds₂) {w : MW V} (h : WRes den M₁ v₁ md Ds₁ w) :
    WRes den M₂ v₂ md Ds₂ w := by
  obtain ⟨hs, he⟩ := h
  refine ⟨fun F => ?_, fun _ => ⟨fun hk h0 => hM _ ((he vne).1 hk h0), (he vne).2⟩⟩
  obtain ⟨u, hu, hr, a⟩ := hs F
  exact ⟨u, hM u hu, fun r => let ⟨d, md', hk⟩ := hr r; ⟨d, hD d md', hk⟩,
    agreeP_mono hD (fun d x h => ⟨hv x h.1, h.2⟩) a⟩

/-- An update at a named atom of the key type gives maps of the box. -/
theorem keep_box {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {v₁ v₂ : Term} (hv : ∀ x, den v₁ x → den v₂ x)
    {keep : Bool} {S : List String} {Ds : List String} {a : String} (ha : a ∉ S) {w : MW V}
    (h : KeepSemM den M₁ v₁ keep a w) : BoxSem den M₂ S v₂ Bool.false (modeS keep) Ds w := by
  -- The key's old field and its update.
  have keyA : KeyNES den M₂ S v₂ Bool.false (modeS keep) a := by
    refine ⟨ha, ?_⟩
    rcases h with ⟨⟨x, e, hx⟩, y, hy⟩ | ⟨rfl, hn, hw⟩
    · exact ⟨some x, Or.inl ⟨⟨y, _, hM _ hy, by simp [setK]⟩, Or.inr ⟨x, rfl, hv x hx⟩⟩⟩
    · exact ⟨none, Or.inr ⟨⟨w, hM _ hw, hn⟩, Or.inr ⟨rfl, rfl⟩⟩⟩
  have notR : ∀ s, s ≠ a → ¬RS den M₂ S v₂ Bool.false (modeS keep) Ds s := fun s ne r => ne (r.2.2.2 a keyA).symm
  refine ⟨Or.inl ⟨a, keyA, trivial⟩, fun hs => ?_, fun ns => ?_⟩
  · rcases h with ⟨⟨x, e, hx⟩, y, hy⟩ | ⟨-, -, hw⟩
    · exact absurd (Or.inl ⟨a, keyA, Or.inl ⟨y, _, hM _ hy, by simp [setK]⟩⟩) hs.2
    · exact hM _ hw
  rcases h with ⟨⟨x, e, hx⟩, y, hy⟩ | ⟨hk, hn, hw⟩
  · -- The key holds a value of the type.
    have u₀ := hM _ hy
    refine ⟨⟨fun s => ?_, fun k i => ?_⟩, fun _ => ⟨fun _ hu => ?_, fun _ => ?_⟩⟩
    · by_cases sa : s = a
      · subst sa
        refine Or.inr ⟨ha, Or.inr ?_⟩
        rw [e]
        exact Or.inl ⟨⟨y, _, u₀, by simp [setK]⟩, Or.inr ⟨x, rfl, hv x hx⟩⟩
      · have ew : w (.atom s) = setK a (some y) w (.atom s) := by simp [setK, sa]
        by_cases sS : s ∈ S
        · exact Or.inl ⟨sS, _, u₀, ew.symm⟩
        · exact Or.inr ⟨sS, Or.inl ⟨notR s sa, _, u₀, ew.symm⟩⟩
    · cases e' : w (.dom k i) with
      | none => exact Or.inl rfl
      | some z => exact Or.inr ⟨z, rfl, Or.inl ⟨_, k, i, u₀, rfl, by simp [setK, e']⟩⟩
    · rcases hu.1 a ha with h' | ⟨z, h', hz⟩
      · rw [e] at h'; cases h'
      · rw [e] at h'; cases h'; exact hz (hv x hx)
    · intro e0; rw [e0] at e; simp [wNone] at e
  · -- Keeping a map lacking the key.
    have wM := hM _ hw
    refine ⟨⟨fun s => ?_, fun k i => ?_⟩, fun hp => ⟨fun hc => ?_, fun _ => ?_⟩⟩
    · by_cases sS : s ∈ S
      · exact Or.inl ⟨sS, w, wM, rfl⟩
      · refine Or.inr ⟨sS, Or.inl ⟨fun r => ?_, w, wM, rfl⟩⟩
        have := r.1; rw [hk] at this; simp [modeS] at this
    · cases e' : w (.dom k i) with
      | none => exact Or.inl rfl
      | some z => exact Or.inr ⟨z, rfl, Or.inl ⟨w, k, i, wM, rfl, e'⟩⟩
    · exact absurd (by rw [hk]; rfl) hc.2.1
    · rintro rfl
      exact (hp.1 (by rw [hk]; rfl)).2 wM

/-- Rejecting with every kind in the box: the widened kinds give maps of the box. -/
theorem widen_box {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {v₁ v₂ : Term} (hv : ∀ x, den v₁ x → den v₂ x)
    (vne : ∃ x, den v₁ x) {S Ws Ds : List String} (hA : "atom" ∉ Ws) (hD : ∀ d ∈ Ws, d ∈ Ds)
    (hfull : ∀ d ∈ domainKinds, d ∈ Ds) {w : MW V}
    (h : WRes den M₁ v₁ "reject" Ws w) : BoxSem den M₂ S v₂ Bool.false "reject" Ds w := by
  obtain ⟨hs, he⟩ := h
  obtain ⟨u₀, hu₀, hr₀, a₀⟩ := hs []
  obtain ⟨d₀, md₀, hk₀⟩ := hr₀ rfl
  have da : d₀ ≠ "atom" := fun e => hA (e ▸ md₀)
  obtain ⟨x₀, hx₀⟩ := vne
  have dne : DomNES den M₂ v₂ Bool.false "reject" d₀ :=
    Or.inr ⟨Or.inr ⟨fun e => absurd e da, fun _ => ⟨u₀, hM _ hu₀, hk₀⟩⟩, Or.inr ⟨x₀, hv x₀ hx₀⟩⟩
  refine ⟨Or.inr ⟨d₀, hD d₀ md₀, da, dne, trivial⟩, fun hs' => absurd hs'.1 (by simp), fun _ => ?_⟩
  refine ⟨⟨fun s => ?_, fun k i => ?_⟩, fun _ => ⟨fun hc _ => hc.2.2 hfull, fun _ => (he ⟨x₀, hx₀⟩).2 (by simp)⟩⟩
  · by_cases sS : s ∈ S
    · exact Or.inl ⟨sS, u₀, hM _ hu₀, (a₀.1 s).symm⟩
    · exact Or.inr ⟨sS, Or.inl ⟨fun r => r.2.1 d₀ (hD d₀ md₀) da dne, u₀, hM _ hu₀, (a₀.1 s).symm⟩⟩
  · obtain ⟨u, hu, -, a⟩ := hs [.dom k i]
    by_cases dk : domKind k ∈ Ws
    · rcases a.2.2 k i (List.mem_singleton_self _) dk with e | e | ⟨x, e, hx, hK⟩
      · exact Or.inl e
      · cases e' : u (.dom k i) with
        | none => exact Or.inl (e.trans e')
        | some z => exact Or.inr ⟨z, e.trans e', Or.inl ⟨u, k, i, hM _ hu, rfl, e'⟩⟩
      · have hK' : HasKind u (domKind k) := hK.resolve_left (by simp)
        exact Or.inr ⟨x, e, Or.inr ⟨hD _ dk, hv x hx, Or.inr ⟨fun e => absurd e (domKind_ne_atom k), fun _ =>
          ⟨u, hM _ hu, hK'⟩⟩⟩⟩
    · rw [a.2.1 k i dk]
      cases e' : u (.dom k i) with
      | none => exact Or.inl rfl
      | some z => exact Or.inr ⟨z, rfl, Or.inl ⟨u, k, i, hM _ hu, rfl, e'⟩⟩

/-- `map_update/5` for `:keep` and `:reject` of a value is monotone in the type, the keys and the value. -/
theorem upd_mono {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {v₁ v₂ : Term} (hv : ∀ x, den v₁ x → den v₂ x)
    (vne : ∃ x, den v₁ x) {keep : Bool} {rs₁ rs₂ Ds₁ Ds₂ Dm₁ Dm₂ : List String} {neg₁ neg₂ : Term}
    (ok₁ : SplitOk (rs₁.map Term.atom) neg₁ (Ds₁.map Term.atom)) (ok₂ : SplitOk (rs₂.map Term.atom) neg₂ (Ds₂.map Term.atom))
    (nr₂ : ∀ N, neg₂ = .map N → rs₂ = [])
    (hK : ∀ κ, SplitKey (rs₁.map Term.atom) neg₁ (Ds₁.map Term.atom) κ →
      SplitKey (rs₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    (hDm₁ : ∀ d, d ∈ Dm₁ ↔ d ∈ Ds₁ ∧ (keep = Bool.true ∨ KindHeld M₁ d))
    (hDm₂ : ∀ d, d ∈ Dm₂ ↔ d ∈ Ds₂ ∧ (keep = Bool.true ∨ KindHeld M₂ d)) {w : MW V}
    (h : UpdSemKR den M₁ rs₁ neg₁ Dm₁ v₁ keep w) : UpdSemKR den M₂ rs₂ neg₂ Dm₂ v₂ keep w := by
  classical
  have hD₁ : ∀ s ∈ Ds₁, s ∈ domainKinds := fun s ms => by
    obtain ⟨s', ms', e⟩ := ok₁.hds _ (List.mem_map_of_mem ms); cases e; exact ms'
  -- The kinds of the small split are kinds of the large one.
  have dsub : ∀ d ∈ Ds₁, d ∈ Ds₂ := by
    intro d md
    by_cases da : d = "atom"
    · subst da
      obtain ⟨N₁, e₁⟩ := ok₁.hatom.mp (List.mem_map_of_mem md)
      subst e₁
      obtain ⟨c, hc⟩ := fresh_str (keyStrs N₁ ++ rs₂)
      have k₂ := hK (.atom c) (Or.inr ⟨N₁, rfl, lookup_fresh' fun m => hc (List.mem_append_left _ m)⟩)
      rcases k₂ with m | ⟨N₂, e₂, -⟩
      · obtain ⟨c', mc', e⟩ := List.mem_map.mp m
        cases e; exact absurd (List.mem_append_right _ mc') hc
      · have := ok₂.hatom.mpr ⟨N₂, e₂⟩
        obtain ⟨s, ms, e⟩ := List.mem_map.mp this; cases e; exact ms
    · obtain ⟨k, rfl⟩ := domKind_of (hD₁ _ md) da
      have := hK (.dom k 0) (List.mem_map_of_mem md)
      obtain ⟨s, ms, e⟩ := List.mem_map.mp this; cases e; exact ms
  have dmsub : ∀ d ∈ Dm₁, d ∈ Dm₂ := fun d m => by
    obtain ⟨md, h'⟩ := (hDm₁ d).mp m
    exact (hDm₂ d).mpr ⟨dsub d md, h'.imp id (kindHeld_mono hM)⟩
  have fullM : FullK Dm₁ → FullK Dm₂ := fun f d m => dmsub d (f d m)
  have filt : ∀ (p : String → Bool) d, d ∈ Dm₁.filter p → d ∈ Dm₂.filter p := fun p d m => by
    rw [List.mem_filter] at m ⊢; exact ⟨dmsub d m.1, m.2⟩
  have rmode : keep = Bool.false → modeS keep = "reject" := fun e => by subst e; rfl
  -- The atoms of the small split are atoms of the large one.
  have named : ∀ a ∈ rs₁, (neg₂ = .atom "nil" → a ∈ rs₂) ∧ ∀ N₂, neg₂ = .map N₂ → a ∉ setStrs N₂ := by
    intro a ma
    have k₂ := hK (.atom a) (Or.inl (List.mem_map_of_mem ma))
    refine ⟨fun e => ?_, fun N₂ e => ?_⟩
    · rcases k₂ with m | ⟨N, e', -⟩
      · obtain ⟨a', ma', e⟩ := List.mem_map.mp m; cases e; exact ma'
      · rw [e] at e'; cases e'
    · rcases k₂ with m | ⟨N, e', hN⟩
      · rw [nr₂ N₂ e] at m; simp at m
      · rw [e] at e'; cases e'; exact fun m => setStrs_mem.mp m hN
  rcases h with ⟨rfl, hn | ⟨dne, hw⟩⟩ | ⟨N₁, rfl, h⟩
  · -- An atom of the small split.
    obtain ⟨a, ma, ha⟩ := hn
    rcases ok₂.hneg with rfl | ⟨N₂, rfl⟩
    · exact Or.inl ⟨rfl, Or.inl ⟨a, (named a ma).1 rfl, keepSemM_mono hM hv ha⟩⟩
    · have hb := fun Ds => keep_box (Ds := Ds) hM hv ((named a ma).2 N₂ rfl) ha
      by_cases f : keep = Bool.false ∧ FullK Dm₂
      · exact Or.inr ⟨N₂, rfl, Or.inl ⟨f.1, f.2, hb Dm₂⟩⟩
      · exact Or.inr ⟨N₂, rfl, Or.inr ⟨f, Or.inl (hb _)⟩⟩
  · -- The widened kinds of the small split.
    have nA : "atom" ∉ Dm₁ := fun m => by
      obtain ⟨N, e⟩ := ok₁.hatom.mp (List.mem_map_of_mem ((hDm₁ _).mp m).1); cases e
    rcases ok₂.hneg with rfl | ⟨N₂, rfl⟩
    · refine Or.inl ⟨rfl, Or.inr ⟨fun e => dne ?_, wres_mono hM hv vne dmsub hw⟩⟩
      cases Dm₁ with
      | nil => rfl
      | cons d _ => have := dmsub d List.mem_cons_self; rw [e] at this; cases this
    · by_cases f : keep = Bool.false ∧ FullK Dm₂
      · obtain ⟨kf, full⟩ := f
        rw [rmode kf] at hw
        refine Or.inr ⟨N₂, rfl, Or.inl ⟨kf, full, ?_⟩⟩
        rw [rmode kf]
        exact widen_box hM hv vne nA dmsub full hw
      · refine Or.inr ⟨N₂, rfl, Or.inr ⟨f, Or.inr ⟨fun e => dne ?_, wres_mono hM hv vne (fun d m => ?_) hw⟩⟩⟩
        · cases Dm₁ with
          | nil => rfl
          | cons d _ =>
            have := filt (fun x => decide (x ≠ "atom")) d (by
              simp only [List.mem_filter, List.mem_cons_self, true_and, decide_eq_true_eq]
              exact fun e' => nA (e' ▸ List.mem_cons_self))
            rw [e] at this; cases this
        · exact filt (fun x => decide (x ≠ "atom")) d (List.mem_filter.mpr ⟨m, by
            simp only [decide_eq_true_eq]; exact fun e' => nA (e' ▸ m)⟩)
  · -- The box and the widened kinds of a negated set.
    have at₁ : "atom" ∈ Ds₁ := by
      have := ok₁.hatom.mpr ⟨N₁, rfl⟩
      obtain ⟨s, ms, e⟩ := List.mem_map.mp this; cases e; exact ms
    obtain ⟨N₂, e₂⟩ : ∃ N₂, neg₂ = .map N₂ := ok₂.hatom.mp (List.mem_map_of_mem (dsub _ at₁))
    subst e₂
    have hS : ∀ s, s ∈ setStrs N₂ → s ∈ setStrs N₁ := fun s m => Classical.byContradiction fun nm => by
      have hN₁ : mapLookup N₁ (.atom s) = none := by
        cases e : mapLookup N₁ (.atom s) with
        | none => rfl
        | some _ => exact absurd (setStrs_mem.mpr (by rw [e]; simp)) nm
      have k₂ := hK (.atom s) (Or.inr ⟨N₁, rfl, hN₁⟩)
      rcases k₂ with m' | ⟨N, e, hN⟩
      · rw [nr₂ N₂ rfl] at m'; simp at m'
      · cases e; exact setStrs_mem.mp m hN
    have bm := fun {Ds₁' Ds₂' : List String} (hD : ∀ d ∈ Ds₁', d ∈ Ds₂') {w : MW V}
      (h : BoxSem den M₁ (setStrs N₁) v₁ Bool.false (modeS keep) Ds₁' w) =>
      boxSem_mono hM hS hv vne (mode_modeS keep) hD h
    rcases h with ⟨kf, full, hb⟩ | ⟨nf, hb | ⟨wne, hw⟩⟩
    · exact Or.inr ⟨N₂, rfl, Or.inl ⟨kf, fullM full, bm dmsub hb⟩⟩
    · by_cases f : keep = Bool.false ∧ FullK Dm₂
      · exact Or.inr ⟨N₂, rfl, Or.inl ⟨f.1, f.2, bm (fun d m => dmsub d (List.mem_filter.mp m).1) hb⟩⟩
      · exact Or.inr ⟨N₂, rfl, Or.inr ⟨f, Or.inl (bm (filt _) hb)⟩⟩
    · have nA : "atom" ∉ Dm₁.filter (· ≠ "atom") := fun m => by simpa using (List.mem_filter.mp m).2
      by_cases f : keep = Bool.false ∧ FullK Dm₂
      · obtain ⟨kf, full⟩ := f
        rw [rmode kf] at hw
        refine Or.inr ⟨N₂, rfl, Or.inl ⟨kf, full, ?_⟩⟩
        rw [rmode kf]
        exact widen_box hM hv vne nA (fun d m => dmsub d (List.mem_filter.mp m).1) full hw
      · refine Or.inr ⟨N₂, rfl, Or.inr ⟨f, Or.inr ⟨fun e => wne ?_, wres_mono hM hv vne (filt _) hw⟩⟩⟩
        cases h' : Dm₁.filter (· ≠ "atom") with
        | nil => rfl
        | cons d _ =>
          have := filt _ d (by rw [h']; exact List.mem_cons_self)
          rw [e] at this; cases this

end

end Elixir.STTDescrProofsTest.Nest


namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-! The named keys of `map_update/5` deleting a key: every pair gets the absent field. -/

/-- The final fold of `map_update_project_pair/5` for a deletion: pairs whose old type has values and optional ones
both give the absent field. -/
theorem del_fold (ob : OptBase E V den K) {n : Nat} (hn : K ≤ n) (a : String)
    (Q' : List Term) (hQ : MQOk E den Q') (kQ : KeepsQ (LitA E a) Q')
    (acc : List Term) (ha : UpdQ E a absF Bool.true acc) :
    ∃ Qf, Erlang.lists.«foldl/3» (D (n + 1))
        (.function false "Elixir.Module.Types.Descr" "-map_update_project_pair/5-fun-0-" 2 #[absF])
        (Term.list acc) (Term.list Q') = .ok (Term.list Qf) ∧ UpdQ E a absF Bool.true Qf ∧
      (∀ u, WithF E den absF Qf u ↔
        WithF E den absF acc u ∨ (∃ x, MInPairs E den Q' (some x) u) ∨ MInPairs E den Q' none u) ∧
      Qf.length ≤ acc.length + 2 * Q'.length := by
  obtain ⟨r, ⟨Qf, rfl, uQ, sA, lQ⟩, run⟩ := foldl_rel_at (m := n + 1) "Elixir.Module.Types.Descr"
    "-map_update_project_pair/5-fun-0-" #[absF]
    (fun pre r => ∃ Qf, r = Term.list Qf ∧ UpdQ E a absF Bool.true Qf ∧
      (∀ u, WithF E den absF Qf u ↔
        WithF E den absF acc u ∨ (∃ x, MInPairs E den pre (some x) u) ∨ MInPairs E den pre none u) ∧
      Qf.length ≤ acc.length + 2 * pre.length) Q'
    (fun pre q r mq ⟨Qf, er, uQ, sA, lQ⟩ => by
      subst er
      obtain ⟨f, b, rfl, ⟨t, o, rfl, ht⟩, fb, nb⟩ := hQ q mq
      obtain ⟨f', b', e', ob'⟩ := kQ _ mq
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e'
      obtain ⟨-, rfl⟩ := e'
      obtain ⟨eb, re, se⟩ := ob.empty1 (m := n) hn ht
      let Q₁ := (if o then [Term.tuple #[absF, b]] else []) ++
        ((if eb then [] else [Term.tuple #[absF, b]]) ++ Qf)
      refine ⟨Term.list Q₁, ⟨Q₁, rfl, fun q' mq' => ?_, fun u => ?_, by
        simp only [Q₁, List.length_append, List.length_singleton]; cases o <;> cases eb <;> simp <;> omega⟩, ?_⟩
      · simp only [Q₁, List.mem_append] at mq'
        rcases mq' with mq' | mq' | mq'
        · cases o
          · simp at mq'
          · simp at mq'; subst mq'; exact ⟨absF, b, rfl, Or.inl rfl, fb, ob'⟩
        · cases eb
          · simp at mq'; subst mq'; exact ⟨_, b, rfl, Or.inl rfl, fb, ob'⟩
          · simp at mq'
        · exact uQ q' mq'
      · have pinS : ∀ x, MInPairs E den [.tuple #[.tuple #[t, boolAtom o], b]] (some x) u ↔
            den t x ∧ denMF E den b u = Bool.true := fun x => by
          simp only [MInPairs, List.mem_singleton, exists_eq_left, mpairIn_iff, fieldSem_mk]; simp
        have pinN : MInPairs E den [.tuple #[.tuple #[t, boolAtom o], b]] none u ↔
            o = Bool.true ∧ denMF E den b u = Bool.true := by
          simp only [MInPairs, List.mem_singleton, exists_eq_left, mpairIn_iff, fieldSem_mk]; simp
        have mid : WithF E den absF (if eb then [] else [Term.tuple #[absF, b]]) u ↔
            ∃ x, den t x ∧ denMF E den b u = Bool.true := by
          cases eb
          · simp only [Bool.false_eq_true, ↓reduceIte, withF_single]
            obtain ⟨x, hx⟩ : ∃ x, den t x := Classical.byContradiction fun h => by
              have := se.mpr fun v hv => h ⟨v, hv⟩
              cases this
            exact ⟨fun ⟨_, h⟩ => ⟨x, hx, h⟩, fun ⟨_, _, h⟩ => ⟨trivial, h⟩⟩
          · simp only [↓reduceIte]
            exact ⟨fun h => absurd h withF_nil, fun ⟨x, hx, _⟩ => absurd hx (se.mp rfl x)⟩
        have first : WithF E den absF (if o then [Term.tuple #[absF, b]] else []) u ↔
            o = Bool.true ∧ denMF E den b u = Bool.true := by
          cases o
          · simp [withF_nil]
          · simp only [↓reduceIte, withF_single, true_and]
        simp only [Q₁, withF_append, sA, mInPairs_append, pinS, pinN, first, mid]
        constructor
        · rintro (h | ⟨x, h⟩ | h | ⟨x, h⟩ | h)
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inl ⟨x, Or.inr h⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨x, Or.inl h⟩)
          · exact Or.inr (Or.inr (Or.inl h))
        · rintro (h | ⟨x, h | h⟩ | h | h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, h⟩)))
          · exact Or.inr (Or.inl ⟨x, h⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          · exact Or.inl h
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_project_pair/5-fun-0-/2».pure]
        cases o <;> cases eb <;>
          simp [Elixir.Module.Types.Descr.«-map_update_project_pair/5-fun-0-/3», re, Lynx.Term.isMember, boolAtom, Q₁, absF,
            Term.list])
    (Term.list acc) ⟨acc, rfl, ha, fun u => by simp [MInPairs], by simp⟩
  exact ⟨Qf, run, uQ, sA, lQ⟩

/-- `map_update_project_pair/5` for a deletion removes the key from the maps of a pair minus negated pairs whose key
holds a value, and with `keep_absent?`, from those without the key. -/
theorem project_del (ob : OptBase E V den K) (mz : MapEx E V den (K + 4)) {n : Nat} (hn : K + 4 ≤ n) (a : String)
    (P : List Term) (hP : ∀ p ∈ P, MPairOk E p ∧ RestOk E den a p) {t : Term} {o : Bool} {rest : Term} (ht : E t)
    (hr : MField E rest) (orest : OField (LitA E a) rest) (nr : ∃ w, denMF E den rest w = Bool.true) (keep : Bool) :
    ∃ Q, Elixir.Module.Types.Descr.«map_update_project_pair/5» (D (n + 2)) (Term.list P) (.tuple #[t, boolAtom o]) rest
        absF (boolAtom keep) = .ok (Term.list Q) ∧ UpdQ E a absF Bool.true Q ∧
      (∀ u, WithF E den absF Q u ↔
        (∃ x, den t x ∧ denMF E den rest u = Bool.true ∧ ∀ p ∈ P, ¬MPairIn E den p (some x) u) ∨
        (keep = Bool.true ∧ o = Bool.true ∧ denMF E den rest u = Bool.true ∧ ∀ p ∈ P, ¬MPairIn E den p none u)) ∧
      Q.length ≤ 2 + 2 * 2 ^ P.length := by
  have hP' : ∀ p ∈ P, MPairOk E p := fun p mp => (hP p mp).1
  have kP : KeepsQ (LitA E a) P := fun p mp => by
    obtain ⟨⟨f, b, e, -, fb⟩, f', k', ntag, nl, e', -, -, na, -⟩ := hP p mp
    subst e'
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨_, _, rfl, oField_litA fb na⟩
  have hA : FieldValue E absF := ⟨.map [], Bool.true, rfl, ob.none⟩
  obtain ⟨b₀, rb₀, sb₀⟩ := field_empty_val (den := den) ob hA
  have rb₀ := rb₀ (n + 2) (by omega)
  have b₀f : b₀ = Bool.false := by
    cases b₀
    · rfl
    · exact absurd ((delField_sem ob none).mpr rfl) (sb₀.mp rfl none)
  subst b₀f
  obtain ⟨e, re, se⟩ := ob.empty1 (m := n + 2) (by omega) ht
  obtain ⟨s₁, rs₁, ss₁⟩ := mkeeps_snd (den := den) ob P hP' (field := .tuple #[t, .atom "false"])
    ⟨t, Bool.false, rfl, ht⟩
  have rs₁ := rs₁ (n + 2) (by omega)
  obtain ⟨s₂, rs₂, ss₂⟩ := mkeeps_snd (den := den) ob P hP' hA
  have rs₂ := rs₂ (n + 2) (by omega)
  -- The shortcuts: the full rest from a present key, and from an absent one.
  let s₁₇ := !e && s₁
  let s₂₇ := keep && o && s₂
  let t₂ := if s₁₇ then Term.map [] else t
  let o₂ := if s₂₇ then Bool.false else (keep && o)
  let pairs₁ := (if s₂₇ then [Term.tuple #[absF, rest]] else []) ++
    (if s₁₇ then [Term.tuple #[absF, rest]] else [])
  have ht₂ : E t₂ := by simp only [t₂]; split; exact ob.none; exact ht
  obtain ⟨fe, rfe, sfe⟩ := field_empty_val (den := den) ob (⟨t₂, o₂, rfl, ht₂⟩ : FieldValue E _)
  have rfe := rfe (n + 2) (by omega)
  obtain ⟨Q', rQ', qQ', kQ', fQ', lQ', sQ'⟩ := mproject_pairs ob mz P hP' ⟨t₂, o₂, rfl, ht₂⟩ hr nr
  have rQ' := rQ' (n + 2) (by omega)
  have up₁ : UpdQ E a absF Bool.true pairs₁ := by
    intro q mq
    simp only [pairs₁, List.mem_append] at mq
    rcases mq with mq | mq
    · by_cases h : s₂₇
      · rw [ite_eq_left h] at mq; rw [List.mem_singleton] at mq; subst mq
        exact ⟨absF, rest, rfl, Or.inl rfl, hr, orest⟩
      · rw [ite_eq_right h] at mq; simp at mq
    · by_cases h : s₁₇
      · rw [ite_eq_left h] at mq; rw [List.mem_singleton] at mq; subst mq
        exact ⟨_, rest, rfl, Or.inl rfl, hr, orest⟩
      · rw [ite_eq_right h] at mq; simp at mq
  obtain ⟨Qf, rQf, uQf, sAf, lQf⟩ := del_fold ob (n := n + 1) (by omega) a Q' qQ' (kQ' _ orest kP) pairs₁ up₁
  have nonx : ∀ x, ¬den (.map []) x := fun x h => (none_field (den := den) ob).2 (some x)
    (by rw [show (Term.atom "false") = boolAtom Bool.false from rfl, fieldSem_mk]; exact Or.inr ⟨x, rfl, h⟩)
  have sem₁ : ∀ u, WithF E den absF pairs₁ u ↔ (s₂₇ = Bool.true ∨ s₁₇ = Bool.true) ∧
      denMF E den rest u = Bool.true := fun u => by
    simp only [pairs₁, withF_append]
    by_cases h₂ : s₂₇ <;> by_cases h₁ : s₁₇ <;> simp [h₁, h₂, withF_single, withF_nil]
  have f₂ : ∀ y, FieldSem den (.tuple #[t₂, boolAtom o₂]) y ↔
      (∃ x, y = some x ∧ s₁₇ = Bool.false ∧ den t x) ∨ (y = none ∧ o₂ = Bool.true) := fun y => by
    rw [fieldSem_mk]
    by_cases h : s₁₇
    · simp only [t₂, h, ↓reduceIte]
      constructor
      · rintro (⟨rfl, h'⟩ | ⟨x, rfl, hx⟩)
        · exact Or.inr ⟨rfl, h'⟩
        · exact absurd hx (nonx x)
      · rintro (⟨x, -, e, -⟩ | ⟨rfl, h'⟩)
        · cases e
        · exact Or.inl ⟨rfl, h'⟩
    · simp only [t₂, h, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (⟨rfl, h'⟩ | ⟨x, rfl, hx⟩)
        · exact Or.inr ⟨rfl, h'⟩
        · exact Or.inl ⟨x, rfl, by simp, hx⟩
      · rintro (⟨x, rfl, -, hx⟩ | ⟨rfl, h'⟩)
        · exact Or.inr ⟨x, rfl, hx⟩
        · exact Or.inl ⟨rfl, h'⟩
  have short₁ : s₁₇ = Bool.true → ∃ x, den t x ∧ ∀ u, ∀ p ∈ P, ¬MPairIn E den p (some x) u := fun h => by
    simp only [s₁₇, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨o₀, h₀, out⟩ := ss₁.mp h.2
    obtain ⟨x, rfl, hx⟩ := (putField_sem o₀).mp h₀
    exact ⟨x, hx, fun u p mp ⟨f, nb, e, hf, _⟩ => out p mp f nb e hf⟩
  have short₂ : s₂₇ = Bool.true → keep = Bool.true ∧ o = Bool.true ∧ ∀ u, ∀ p ∈ P, ¬MPairIn E den p none u := by
    intro h
    simp only [s₂₇, Bool.and_eq_true] at h
    obtain ⟨o₀, h₀, out⟩ := ss₂.mp h.2
    rw [absF, delField_sem ob] at h₀
    subst h₀
    exact ⟨h.1.1, h.1.2, fun u p mp ⟨f, nb, e, hf, _⟩ => out p mp f nb e hf⟩
  have o₂e : o₂ = Bool.true ↔ s₂₇ = Bool.false ∧ keep = Bool.true ∧ o = Bool.true := by
    simp only [o₂]
    by_cases h : s₂₇
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, true_and]; try simpa using h
  -- The semantics, from the shortcuts and the pairs of the rest of the fields.
  have toR : ∀ u, ((s₂₇ = Bool.true ∨ s₁₇ = Bool.true) ∧ denMF E den rest u = Bool.true) ∨
      (∃ x, MInPairs E den Q' (some x) u) ∨ MInPairs E den Q' none u →
      (∃ x, den t x ∧ denMF E den rest u = Bool.true ∧ ∀ p ∈ P, ¬MPairIn E den p (some x) u) ∨
      (keep = Bool.true ∧ o = Bool.true ∧ denMF E den rest u = Bool.true ∧ ∀ p ∈ P, ¬MPairIn E den p none u) := by
    rintro u (⟨h | h, hr⟩ | ⟨x, hx⟩ | hx)
    · obtain ⟨hk, ho, out⟩ := short₂ h
      exact Or.inr ⟨hk, ho, hr, fun p mp => out u p mp⟩
    · obtain ⟨x, hx, out⟩ := short₁ h
      exact Or.inl ⟨x, hx, hr, fun p mp => out u p mp⟩
    · obtain ⟨hf, hr, out⟩ := (sQ' _ u).mp hx
      obtain ⟨x', e, -, hx'⟩ | ⟨e, -⟩ := (f₂ _).mp hf
      · obtain rfl : x = x' := Option.some.inj e
        exact Or.inl ⟨x, hx', hr, out⟩
      · cases e
    · obtain ⟨hf, hr, out⟩ := (sQ' _ u).mp hx
      obtain ⟨x, e, -⟩ | ⟨-, h⟩ := (f₂ _).mp hf
      · cases e
      · obtain ⟨-, hk, ho⟩ := o₂e.mp h
        exact Or.inr ⟨hk, ho, hr, out⟩
  have ofR : ∀ u, ((∃ x, den t x ∧ denMF E den rest u = Bool.true ∧ ∀ p ∈ P, ¬MPairIn E den p (some x) u) ∨
      (keep = Bool.true ∧ o = Bool.true ∧ denMF E den rest u = Bool.true ∧ ∀ p ∈ P, ¬MPairIn E den p none u)) →
      ((s₂₇ = Bool.true ∨ s₁₇ = Bool.true) ∧ denMF E den rest u = Bool.true) ∨
      (fe = Bool.false ∧ ((∃ x, MInPairs E den Q' (some x) u) ∨ MInPairs E den Q' none u)) := by
    rintro u (⟨x, hx, hr, out⟩ | ⟨hk, ho, hr, out⟩)
    · by_cases h : s₁₇
      · exact Or.inl ⟨Or.inr h, hr⟩
      · have hf := (f₂ _).mpr (Or.inl ⟨x, rfl, by simpa using h, hx⟩)
        refine Or.inr ⟨?_, Or.inl ⟨x, (sQ' _ u).mpr ⟨hf, hr, out⟩⟩⟩
        cases fe
        · rfl
        · exact absurd hf (sfe.mp rfl (some x))
    · by_cases h : s₂₇
      · exact Or.inl ⟨Or.inl h, hr⟩
      · have hf := (f₂ _).mpr (Or.inr ⟨rfl, o₂e.mpr ⟨by simpa using h, hk, ho⟩⟩)
        refine Or.inr ⟨?_, Or.inr ((sQ' _ u).mpr ⟨hf, hr, out⟩)⟩
        cases fe
        · rfl
        · exact absurd hf (sfe.mp rfl none)
  have lp₁ : pairs₁.length ≤ 2 := by
    simp only [pairs₁, List.length_append]; split <;> split <;> simp
  refine ⟨if fe then pairs₁ else Qf, ?_, ?_, fun u => ?_, ?_⟩
  · unfold Elixir.Module.Types.Descr.«map_update_project_pair/5»
    have rs₁ : Elixir.Module.Types.Descr.«map_pair_projection_keeps_full_snd?/2» (D (n + 2)) (Term.list P)
        (.tuple #[t, .atom "false"]) = .ok (boolAtom s₁) := rs₁
    have rs₂ : Elixir.Module.Types.Descr.«map_pair_projection_keeps_full_snd?/2» (D (n + 2)) (Term.list P)
        absF = .ok (boolAtom s₂) := rs₂
    simp only [s₁₇, s₂₇, t₂, o₂, pairs₁, absF] at rfe rQ' rQf rs₂ rb₀
    clear ss₁ ss₂ sQ' sAf se sfe sb₀ uQf up₁ qQ' kQ' fQ' lQ' lQf hP hP' kP sem₁ f₂ short₁ short₂ o₂e toR ofR lp₁
    cases fe <;> cases e <;> cases s₁ <;> cases keep <;> cases o <;> cases s₂ <;>
      simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, boolAtom, s₁₇, s₂₇, pairs₁,
        List.cons_append, Term.list] at rfe rQ' rQf rs₁ rs₂ ⊢ <;>
      simp [rb₀, re, rs₁, rs₂, rfe, rQ', rQf, Lynx.Term.isMember, boolAtom, Lynx.Except.andAlso, absF] <;>
      (rw [rb₀] at rfe; simp [boolAtom] at rfe)
  · cases fe
    · exact uQf
    · exact up₁
  · cases fe
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sAf, sem₁]
      refine ⟨toR u, fun h => ?_⟩
      rcases ofR u h with h | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr h
    · simp only [↓reduceIte]
      rw [sem₁]
      refine ⟨fun h => toR u (Or.inl h), fun h => ?_⟩
      rcases ofR u h with h | ⟨e, -⟩
      · exact h
      · cases e
  · cases fe
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have := Nat.mul_le_mul_left 2 lQ'
      omega
    · simp only [↓reduceIte]; omega

/-- The operation deleting a key with `:keep` or `:reject`. -/
abbrev delOpK (keep : Bool) : Term := .tuple #[.tuple #[.atom "constant", absF], modeT keep]

/-- The maps of a deletion at a key, from the maps of a type: those whose key held a value, without the key, and
unless rejecting, those without the key. -/
def DelAt (M : MW V → Prop) (md : String) (a : String) (w : MW V) : Prop :=
  w (.atom a) = none ∧ ((∃ x, M (setK a (some x) w)) ∨ (md ≠ "reject" ∧ M w))

theorem setK_none_self {a : String} {w : MW V} (hn : w (.atom a) = none) : setK a none w = w := by
  funext κ; by_cases h' : κ = .atom a <;> simp [setK, h', hn]

end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4)) (obT : OptBase Ty V den K)
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a) (subB : ∀ {a}, B a → Ty a)
  (sub : ∀ {i a}, F i a → Ty a) (ops : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K S)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
  (resp : ∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → den e' v → den e v)
include ob mz obT mono inB subB sub ops cv resp


omit obT subB sub cv in
/-- One line of the general clause of `map_update_named_key/5` deleting a key: the pairs of the line's maps whose key
holds a value, as maps with the key removed, and with `:keep`, of those without the key; the old field climbs the cost
of the line. -/
theorem line_pairs_del {n : Nat} (hn : K + 4 ≤ n) (a : String) (keep : Bool) {tag : Term}
    {l : List (Term × Term)} {negs : List Term} (g : TagV B tag) (sl : FieldsV B l) (lits : ∀ N ∈ negs, MapLitV B N)
    (ne : ∃ w, InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) w) {acc : Term} {j : Nat}
    (ha : FieldValue (F j) acc) (hj : j + lineCost (.tuple #[tag, fieldsTerm l, Term.list negs]) ≤ M) :
    ∃ (k : Int) (P : List Term) (acc' : Term) (Q : List Term),
      Elixir.Module.Types.Descr.«map_split_key_line/5» (D (n + 2)) tag (fieldsTerm l) (Term.list negs) (.atom a) acc =
        .ok (.tuple #[acc', fieldAt tag l a, .tuple #[.integer k, tag, fieldsTerm (eraseKey a l)], Term.list P]) ∧
      Elixir.Module.Types.Descr.«map_update_prepare_pairs/4» (D (n + 2)) (Term.list P) (fieldAt tag l a)
        (.tuple #[.integer k, tag, fieldsTerm (eraseKey a l)]) (delOpK keep) = .ok (Term.list Q) ∧
      FieldValue (F (j + lineCost (.tuple #[tag, fieldsTerm l, Term.list negs]))) acc' ∧
      (∀ o, FieldSem den acc' o ↔ FieldSem den acc o ∨ LongM den (.tuple #[tag, fieldsTerm l, Term.list negs]) a o) ∧
      UpdQ B a absF Bool.true Q ∧
      (∀ w, WithF B den absF Q (eraseK a w) ↔
        (∃ x, InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) (setK a (some x) w)) ∨
        (keep = Bool.true ∧ InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) (setK a none w))) ∧
      Q.length ≤ 2 * lineCost (.tuple #[tag, fieldsTerm l, Term.list negs]) := by
  obtain ⟨k, P, acc', run, hacc, lP, sacc, hf, hb, rest, hP, sP⟩ := split_line ob mz mono inB ops
    resp hn a g sl lits ne ha hj
  obtain ⟨w₀, hw₀⟩ := ne
  have nr : ∃ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm (eraseKey a l)]) w = Bool.true :=
    ⟨_, (rest _).mpr ((msem_at ob g l a w₀).mp (inMLine_iff.mp hw₀).1).2⟩
  have orest := oField_litA hb (a := a) (by simp [lookup_eraseKey])
  obtain ⟨t, o, ef', ht⟩ := hf
  obtain ⟨Q, rQ, uQ, sA, lQ⟩ := project_del ob mz hn a P hP ht hb orest nr keep
  have line : ∀ w o', InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) (setK a o' w) ↔
      FieldSem den (.tuple #[t, boolAtom o]) o' ∧
        denMF B den (.tuple #[.integer k, tag, fieldsTerm (eraseKey a l)]) (eraseK a w) = Bool.true ∧
        ∀ p ∈ P, ¬MPairIn B den p o' (eraseK a w) := by
    intro w o'
    rw [inMLine_iff, msem_at ob g l a, ← ef', rest, eraseK_setK, and_assoc]
    simp only [setK, ite_true]
    refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h p mp hp => ?_, fun h N mN hN => ?_⟩)
    · obtain ⟨N, mN, hN⟩ := (sP (setK a o' w)).mpr ⟨p, mp, by simpa [setK, eraseK_setK] using hp⟩
      exact h N mN (by simpa [setK] using hN)
    · obtain ⟨p, mp, hp⟩ := (sP (setK a o' w)).mp (by simpa [setK] using ⟨N, mN, hN⟩)
      exact h p mp (by simpa [setK, eraseK_setK] using hp)
  refine ⟨k, P, acc', Q, run, ?_, hacc, sacc, uQ, fun w => ?_, ?_⟩
  · rw [ef']
    cases keep
    · simpa [Elixir.Module.Types.Descr.«map_update_prepare_pairs/4», modeT, boolAtom, absF] using rQ
    · simpa [Elixir.Module.Types.Descr.«map_update_prepare_pairs/4», modeT, boolAtom, absF] using rQ
  · rw [sA]
    refine or_congr ⟨fun ⟨x, hx, hr, out⟩ => ⟨x, (line w (some x)).mpr ⟨?_, hr, out⟩⟩, fun ⟨x, hx⟩ => ?_⟩ ?_
    · rw [fieldSem_mk]; exact Or.inr ⟨x, rfl, hx⟩
    · obtain ⟨hf', hr, out⟩ := (line w (some x)).mp hx
      rw [fieldSem_mk] at hf'
      rcases hf' with ⟨h, -⟩ | ⟨x', e, hx'⟩
      · cases h
      · cases e; exact ⟨x, hx', hr, out⟩
    · rw [line, fieldSem_mk]
      constructor
      · rintro ⟨hk, ho, hr, out⟩; exact ⟨hk, Or.inl ⟨rfl, ho⟩, hr, out⟩
      · rintro ⟨hk, ⟨-, ho⟩ | ⟨x, e, -⟩, hr, out⟩
        · exact ⟨hk, ho, hr, out⟩
        · cases e
  · rw [lineCost_eq, ← lP]; omega

omit obT subB sub cv in
/-- The line fold of the general clause of `map_update_named_key/5` deleting a key: the old field climbs `fcost`
levels, and the pairs are at most twice as many. -/
theorem del_fold_lines {n : Nat} (hn : K + 4 ≤ n) (a : String) (keep : Bool)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : fcost lines ≤ M) :
    ∃ (pr : List Term) (Fo : Term), Erlang.lists.«foldl/3» (D (n + 3))
        (.function false "Elixir.Module.Types.Descr" "-map_update_named_key/5-fun-0-" 2 #[.atom a, delOpK keep])
        (.tuple #[.nil, .tuple #[.map [], .atom "false"]]) (Term.list lines) = .ok (.tuple #[Term.list pr, Fo]) ∧
      FieldValue (F (fcost lines)) Fo ∧ (∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o) ∧
      UpdQ B a absF Bool.true pr ∧
      (∀ w, WithF B den absF pr (eraseK a w) ↔
        (∃ L ∈ lines, ∃ x, InMLine den L (setK a (some x) w)) ∨
        (keep = Bool.true ∧ ∃ L ∈ lines, InMLine den L (setK a none w))) ∧
      pr.length ≤ 2 * fcost lines := by
  obtain ⟨r, ⟨pr, Fo, rfl, hF, sF, uQ, sA, lpr⟩, run⟩ := foldl_rel_atB (m := n + 3) "Elixir.Module.Types.Descr"
    "-map_update_named_key/5-fun-0-" #[.atom a, delOpK keep]
    (fun pre r => ∃ (pr : List Term) (Fo : Term), r = .tuple #[Term.list pr, Fo] ∧
      FieldValue (F (fcost pre)) Fo ∧ (∀ o, FieldSem den Fo o ↔ ∃ L ∈ pre, LongM den L a o) ∧
      UpdQ B a absF Bool.true pr ∧
      (∀ w, WithF B den absF pr (eraseK a w) ↔
        (∃ L ∈ pre, ∃ x, InMLine den L (setK a (some x) w)) ∨
        (keep = Bool.true ∧ ∃ L ∈ pre, InMLine den L (setK a none w))) ∧
      pr.length ≤ 2 * fcost pre) lines
    (fun pre L r ⟨rst, ex⟩ ⟨pr, Fo, er, hF, sF, uQ, sA, lpr⟩ => by
      subst er
      have mL : L ∈ lines := by rw [← ex]; simp
      have cost : fcost pre + lineCost L + fcost rst = fcost lines := by
        rw [← ex, fcost_append, fcost_cons]; omega
      have cpre : fcost (pre ++ [L]) = fcost pre + lineCost L := by
        rw [fcost_append, fcost_cons, show fcost [] = 0 from rfl, Nat.add_zero]
      obtain ⟨⟨tag, l, negs, rfl, g, sl, lits⟩, ne⟩ := hl _ mL
      obtain ⟨k, P, acc', Q, rs, rp, hacc, sacc, uQ', sA', lQ⟩ := line_pairs_del ob mz mono inB ops
        resp hn a keep g sl lits ne hF (by omega)
      refine ⟨_, ⟨Q.reverse ++ pr, acc', rfl, by rw [cpre]; exact hacc, fun o => ?_, fun q mq => ?_, fun w => ?_,
        by simp only [List.length_append, List.length_reverse, cpre]; omega⟩, ?_⟩
      · rw [sacc, sF]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (⟨L', mL', h⟩ | h)
          · exact ⟨L', Or.inl mL', h⟩
          · exact ⟨_, Or.inr rfl, h⟩
        · rintro ⟨L', mL' | rfl, h⟩
          · exact Or.inl ⟨L', mL', h⟩
          · exact Or.inr h
      · rcases List.mem_append.mp mq with mq | mq
        · exact uQ' q (List.mem_reverse.mp mq)
        · exact uQ q mq
      · have : WithF B den absF (Q.reverse ++ pr) (eraseK a w) ↔
            WithF B den absF Q (eraseK a w) ∨ WithF B den absF pr (eraseK a w) := by
          rw [withF_append]; simp [WithF]
        rw [this, sA', sA]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ((⟨x, h⟩ | ⟨hk, h⟩) | (⟨L', mL', h⟩ | ⟨hk, L', mL', h⟩))
          · exact Or.inl ⟨_, Or.inr rfl, x, h⟩
          · exact Or.inr ⟨hk, _, Or.inr rfl, h⟩
          · exact Or.inl ⟨L', Or.inl mL', h⟩
          · exact Or.inr ⟨hk, L', Or.inl mL', h⟩
        · rintro (⟨L', mL' | rfl, h⟩ | ⟨hk, L', mL' | rfl, h⟩)
          · exact Or.inr (Or.inl ⟨L', mL', h⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inr ⟨hk, L', mL', h⟩)
          · exact Or.inl (Or.inr ⟨hk, h⟩)
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_key/5-fun-0-/2».pure]
        simp [Elixir.Module.Types.Descr.«-map_update_named_key/5-fun-0-/4», rs, rp, USort.rev2])
    (.tuple #[.nil, .tuple #[.map [], .atom "false"]])
    ⟨[], _, rfl, (let ⟨t, o, e, ht⟩ := (none_field (den := den) ob).1; ⟨t, o, e, inB ht⟩ : FieldValue (F 0) _),
      fun o => by simp [(none_field (den := den) ob).2 o], by simp [UpdQ],
      fun w => by simp [withF_nil], by simp⟩
  exact ⟨pr, Fo, run, hF, sF, uQ, sA, lpr⟩

omit mz resp in
/-- The end of the general clause of `map_update_named_key/5` deleting a key: the single group of rests gets the
absent field. -/
theorem del_tail {m : Nat} (hm : K + 2 ≤ m) (a : String) (keep : Bool)
    (pairs : List Term) (hp : UpdQ B a absF Bool.true pairs) {J : Nat} (hJ : pairs.length ≤ J) (hJM : J ≤ M) :
    ∃ bdds, (∀ κ : Term → Except Exception Term, (do
        let p ← Elixir.Module.Types.Descr.«map_update_maybe_apply_callback/2» (D (m + 1)) (Term.list pairs)
          (delOpK keep)
        let groups ← Erlang.lists.«foldl/3» (D (m + 1))
          (.function false "Elixir.Module.Types.Descr" "-map_update_named_key/5-fun-1-" 2 #[]) (.map []) p
        let l ← Erlang.maps.«to_list/1» groups
        let b ← Erlang.lists.«map/2» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" "-map_update_named_key/5-fun-2-" 1
          #[.atom a]) l
        κ b) = κ (Term.list bdds)) ∧ bdds.length ≤ 2 ∧
      (∀ b ∈ bdds, MField (F J) b ∧ MField Ty b) ∧
      ∀ w, (∃ b ∈ bdds, denMF Ty den b w = Bool.true) ↔
        w (.atom a) = none ∧ WithF B den absF pairs (eraseK a w) := by
  have hp' : UpdQ B a (.tuple #[.map [], .atom "false"]) Bool.true pairs := fun q mq => by
    obtain ⟨f, b, rfl, hf, fb, ob'⟩ := hp q mq
    exact ⟨f, b, rfl, Or.inr ⟨rfl, hf.elim id (·.2)⟩, fb, ob'⟩
  have hk : ∀ q ∈ pairs, ∃ f b, q = .tuple #[f, b] ∧ UKey (.map []) f := fun q mq => by
    obtain ⟨f, b, rfl, hf, -⟩ := hp' q mq
    exact ⟨f, b, rfl, hf.elim Or.inl fun h => Or.inr h.2⟩
  obtain ⟨entries, rg, inv, len⟩ := group_fold (m + 1) pairs hk
  obtain ⟨bdds, rb, lb, fb, sb⟩ := group_bdds ob obT mono inB subB sub ops cv hm a ob.none pairs hp'
    entries inv len hJ hJM
  refine ⟨bdds, fun κ => ?_, by rw [lb]; exact ukeys_le_two fun e me => (inv.1 e me).1, fb, fun w => (sb w).trans ⟨fun h => h.elim (fun h' => absurd h'.1
    (fun ⟨x, _, hx⟩ => ob.den_none x hx)) id, Or.inr⟩⟩
  simp [Elixir.Module.Types.Descr.«map_update_maybe_apply_callback/2», rg, Erlang.maps.«to_list/1», rb]

/-- The general clause of `map_update_named_key/5` deleting a key, for `:keep` and `:reject`: the maps of the lines
whose key holds a value, without the key, and with `:keep`, those without the key; map fields of the level twice the
cost of the lines, and the old field `fcost` levels up. -/
theorem del_lines {n : Nat} (hn : K + 4 ≤ n) (a : String) (keep : Bool)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (ow : Term) (hc : 2 * fcost lines ≤ M) :
    ∃ (bdds : List Term) (Fo : Term), Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines)
        (.atom a) (delOpK keep) (.atom "true") ow = .ok (.tuple #[Term.list bdds, Fo]) ∧ bdds.length ≤ 2 ∧
      (∀ b ∈ bdds, MField (F (2 * fcost lines)) b ∧ MField Ty b) ∧
      FieldValue (F (fcost lines)) Fo ∧ (∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o) ∧
      ∀ w, (∃ b ∈ bdds, denMF Ty den b w = Bool.true) ↔
        w (.atom a) = none ∧ ((∃ L ∈ lines, ∃ x, InMLine den L (setK a (some x) w)) ∨
          (keep = Bool.true ∧ ∃ L ∈ lines, InMLine den L w)) := by
  have fvB : ∀ {f} (j : Nat), FieldValue B f → FieldValue (F j) f := fun j h =>
    let ⟨t, o, e, ht⟩ := h; ⟨t, o, e, lvl_le mono (Nat.zero_le _) (inB ht)⟩
  unfold Elixir.Module.Types.Descr.«map_update_named_key/5»
  split
  · rename_i h; simp at h
  · rename_i h _; cases keep <;> simp [modeT, absF] at h
  rotate_left
  · rename_i h₁ h₂ _; exact absurd rfl h₂
  -- Both paths give the pairs of the lines and their old field.
  have tail : ∀ (pairs : List Term), UpdQ B a absF Bool.true pairs → pairs.length ≤ 2 * fcost lines →
      (∀ w, WithF B den absF pairs (eraseK a w) ↔ (∃ L ∈ lines, ∃ x, InMLine den L (setK a (some x) w)) ∨
        (keep = Bool.true ∧ ∃ L ∈ lines, InMLine den L (setK a none w))) →
      ∃ bdds, (∀ κ : Term → Except Exception Term, (do
        let p ← Elixir.Module.Types.Descr.«map_update_maybe_apply_callback/2» (D (n + 3)) (Term.list pairs)
          (delOpK keep)
        let groups ← Erlang.lists.«foldl/3» (D (n + 3))
          (.function false "Elixir.Module.Types.Descr" "-map_update_named_key/5-fun-1-" 2 #[]) (.map []) p
        let l ← Erlang.maps.«to_list/1» groups
        let b ← Erlang.lists.«map/2» (D (n + 3)) (.function false "Elixir.Module.Types.Descr" "-map_update_named_key/5-fun-2-" 1
          #[.atom a]) l
        κ b) = κ (Term.list bdds)) ∧ bdds.length ≤ 2 ∧ (∀ b ∈ bdds, MField (F (2 * fcost lines)) b ∧ MField Ty b) ∧
      ∀ w, (∃ b ∈ bdds, denMF Ty den b w = Bool.true) ↔
        w (.atom a) = none ∧ ((∃ L ∈ lines, ∃ x, InMLine den L (setK a (some x) w)) ∨
          (keep = Bool.true ∧ ∃ L ∈ lines, InMLine den L w)) := by
    intro pairs hp lp sA
    obtain ⟨bdds, rb, lb, fb, sb⟩ := del_tail ob obT mono inB subB sub ops cv (m := n + 2) (by omega) a
      keep pairs hp lp hc
    refine ⟨bdds, rb, lb, fb, fun w => (sb w).trans ?_⟩
    rw [sA]
    refine ⟨fun ⟨hn, h⟩ => ⟨hn, ?_⟩, fun ⟨hn, h⟩ => ⟨hn, ?_⟩⟩
    all_goals
      have e : setK a none w = w := by funext κ; by_cases h' : κ = .atom a <;> simp [setK, h', hn]
      first | (rw [e] at h; exact h) | (rw [e]; exact h)
  split
  · rename_i _ _ f heq
    -- One open line without negations: the shortcut.
    obtain ⟨L, rest, rfl⟩ : ∃ L rest, lines = L :: rest := by
      cases lines with
      | nil => simp [Term.list] at heq
      | cons L rest => exact ⟨L, rest, rfl⟩
    simp only [Term.list, Term.cons.injEq] at heq
    obtain ⟨rfl, hr⟩ := heq
    obtain rfl : rest = [] := by cases rest <;> simp_all [Term.list]
    obtain ⟨⟨tag, l, negs, eL, g, sl, lits⟩, ne⟩ := hl _ List.mem_cons_self
    obtain ⟨rfl, rfl, en⟩ := tuple3_inj eL
    obtain rfl : negs = [] := by
      cases negs with
      | nil => rfl
      | cons x xs => simp [Term.list] at en
    have ne : ∃ w, InMLine den (.tuple #[.atom "open", fieldsTerm l, Term.list []]) w := ne
    obtain ⟨k, rpop, -, rest', -⟩ := pop_pair (den := den) ob g sl a
    obtain ⟨k', P, acc', Q, rs, rp, -, -, uQ, sA, lQ⟩ := line_pairs_del ob mz mono inB ops resp
      (n := n + 1) (by omega) a keep g sl (by simp) ne (j := 0) (fvB 0 (none_field (den := den) ob).1)
      (by rw [lineCost_eq]; simp [fcost, lineCost, tlen] at hc ⊢; omega)
    have hP : k' = k ∧ P = [] := by
      simp only [Elixir.Module.Types.Descr.«map_split_key_line/5», rpop, Lynx.Except.ok_bind] at rs
      cases hfo : Elixir.Module.Types.Descr.«field_opt_union/3» (D (n + 1 + 2)) (fieldAt (.atom "open") l a)
          (.tuple #[.map [], .atom "false"]) (.map []) with
      | error err => rw [hfo] at rs; cases rs
      | ok c =>
        rw [hfo] at rs
        simp only [Lynx.Except.ok_bind, pure, Except.pure, Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq,
          List.cons.injEq, and_true] at rs
        obtain ⟨-, -, e₁, e₂⟩ := rs
        refine ⟨by simpa using e₁.symm, ?_⟩
        cases P with
        | nil => rfl
        | cons x xs => simp [Term.list] at e₂
    obtain ⟨rfl, rfl⟩ := hP
    obtain ⟨w₀, hw₀⟩ := ne
    have h₀ := (inMLine_iff (negs := []) .. |>.mp hw₀).1
    obtain ⟨bdds, rb, lb, fb, sb⟩ := tail Q uQ (by rw [lineCost_eq] at lQ; simp [fcost, lineCost, tlen] at lQ ⊢; omega)
      (fun w => by simpa using sA w)
    refine ⟨bdds, _, ?_, lb, fb, fvB _ (fieldAt_ok ob g sl a), fun o => ?_, sb⟩
    · simp only [rpop, rp, Lynx.Except.ok_bind]
      exact rb fun b => pure (.tuple #[b, fieldAt (.atom "open") l a])
    · rw [lit_values ob g a h₀ o]
      simp only [List.mem_singleton, exists_eq_left, LongM]
      exact ⟨fun ⟨w, hw, wa⟩ => ⟨w, (inMLine_iff (negs := [])).mpr ⟨hw, by simp⟩, wa⟩,
        fun ⟨w, hw, wa⟩ => ⟨w, ((inMLine_iff (negs := [])).mp hw).1, wa⟩⟩
  · -- Otherwise, the fold over the lines.
    obtain ⟨pr, Fo, runF, hF, sF, uQ, sA, lpr⟩ := del_fold_lines ob mz mono inB ops resp hn a keep
      lines hl (by omega)
    have revW : ∀ f u, WithF B den f pr.reverse u ↔ WithF B den f pr u := fun f u => by
      simp [WithF]
    obtain ⟨bdds, rb, lb, fb, sb⟩ := tail pr.reverse (fun q mq => uQ q (List.mem_reverse.mp mq)) (by simpa using lpr)
      (fun w => (revW _ _).trans (sA w))
    refine ⟨bdds, Fo, ?_, lb, fb, hF, sF, sb⟩
    simp only [pure_bind, runF, reverse1_list, Lynx.Except.ok_bind]
    exact rb fun b => pure (.tuple #[b, Fo])

/-- `map_update_named_key/5` deleting a key, asking for the old field: the maps `DelAt` gives, when building, over the
semantic class. -/
theorem del_key_sem {n : Nat} (hn : K + 4 ≤ n) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : 2 * fcost lines ≤ M) {md : String} (hmd : Mode md)
    (a : String) (bd : Bool) :
    ∃ (ba : List Term) (Fo : Term), Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines)
        (.atom a) (cOp (.map []) Bool.true md) (boolAtom bd) (.atom "true") = .ok (.tuple #[Term.list ba, Fo]) ∧
      FieldValue (F (fcost lines)) Fo ∧ (bd = Bool.false → ba = []) ∧
      (bd = Bool.true → (∀ b ∈ ba, MField (F (2 * fcost lines)) b ∧ MField Ty b) ∧ ba.length ≤ 2 ∧
        ∀ w, (∃ b ∈ ba, denMF Ty den b w = Bool.true) ↔ DelAt (fun u => ∃ L ∈ lines, InMLine den L u) md a w) := by
  obtain ⟨Fo, rF, hF, -⟩ := mdnf_fetch ob mz mono inB (fun i hi => ops [] i hi) resp a lines hl (by omega)
  have rF := rF n hn
  cases bd
  · exact ⟨[], Fo, by simp [Elixir.Module.Types.Descr.«map_update_named_key/5», boolAtom, Lynx.Term.isMember,
      Term.list, rF], hF, fun _ => rfl, fun h => (by cases h)⟩
  rcases hmd with rfl | rfl | rfl
  · obtain ⟨ba, rba, lba, fba, sba⟩ := put_linesLm ob mz obT mono inB subB sub ops cv a ob.none
      (Or.inr ⟨rfl, rfl⟩) (leafPut_del obT a) lines hl (by omega)
    refine ⟨ba, Fo, by simpa [boolAtom, cOp] using rba n hn Bool.true Fo fun _ => rF, hF, fun h => (by cases h), fun _ =>
      ⟨fun b mb => ⟨mfield_lvl mono (by omega) (fba b mb), OField.mono (fun _ h => MLit.mono (fun _ h => sub h) h)
        (fba b mb)⟩, by omega, fun w => (sba w).trans ⟨fun ⟨hn, L, mL, o, hL⟩ => ⟨hn, ?_⟩, fun ⟨hn, h⟩ => ⟨hn, ?_⟩⟩⟩⟩
    · cases o with
      | none => rw [setK_none_self hn] at hL; exact Or.inr ⟨by simp, L, mL, hL⟩
      | some x => exact Or.inl ⟨x, L, mL, hL⟩
    · rcases h with ⟨x, L, mL, hL⟩ | ⟨-, L, mL, hL⟩
      · exact ⟨L, mL, some x, hL⟩
      · exact ⟨L, mL, none, by rw [setK_none_self hn]; exact hL⟩
  · rw [show cOp (.map []) Bool.true "keep" = delOpK Bool.true from rfl]
    obtain ⟨ba, F', rb, lba, fba, hF', -, sba⟩ := del_lines ob mz obT mono inB subB sub ops cv resp hn a Bool.true
      lines hl (.atom "true") hc
    refine ⟨ba, F', by simpa [boolAtom] using rb, hF', fun h => (by cases h), fun _ =>
      ⟨fba, lba, fun w => (sba w).trans ?_⟩⟩
    unfold DelAt
    constructor
    · rintro ⟨hn, ⟨L, mL, x, h⟩ | ⟨hk, L, mL, h⟩⟩
      · exact ⟨hn, Or.inl ⟨x, L, mL, h⟩⟩
      · exact ⟨hn, Or.inr ⟨(by first | (cases hk; done) | simp), L, mL, h⟩⟩
    · rintro ⟨hn, ⟨x, L, mL, h⟩ | ⟨hk, L, mL, h⟩⟩
      · exact ⟨hn, Or.inl ⟨L, mL, x, h⟩⟩
      · exact ⟨hn, Or.inr ⟨(by first | rfl | exact absurd rfl hk), L, mL, h⟩⟩
  · rw [show cOp (.map []) Bool.true "reject" = delOpK Bool.false from rfl]
    obtain ⟨ba, F', rb, lba, fba, hF', -, sba⟩ := del_lines ob mz obT mono inB subB sub ops cv resp hn a Bool.false
      lines hl (.atom "true") hc
    refine ⟨ba, F', by simpa [boolAtom] using rb, hF', fun h => (by cases h), fun _ =>
      ⟨fba, lba, fun w => (sba w).trans ?_⟩⟩
    unfold DelAt
    constructor
    · rintro ⟨hn, ⟨L, mL, x, h⟩ | ⟨hk, L, mL, h⟩⟩
      · exact ⟨hn, Or.inl ⟨x, L, mL, h⟩⟩
      · exact ⟨hn, Or.inr ⟨(by first | (cases hk; done) | simp), L, mL, h⟩⟩
    · rintro ⟨hn, ⟨x, L, mL, h⟩ | ⟨hk, L, mL, h⟩⟩
      · exact ⟨hn, Or.inl ⟨L, mL, x, h⟩⟩
      · exact ⟨hn, Or.inr ⟨(by first | rfl | exact absurd rfl hk), L, mL, h⟩⟩

/-- `map_update_named_key/5` deleting a key gives the maps and the old field. -/
theorem hk_del {n : Nat} (hn : K + 4 ≤ n) {md : String} (hmd : Mode md)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : 2 * fcost lines ≤ M) (bd : Bool)
    (a : String) :
    ∃ (ba : List Term) (Fo : Term), Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3))
      (Term.list lines) (.atom a) (.tuple #[.tuple #[.atom "constant", .tuple #[.map [], .atom "true"]], .atom md])
        (boolAtom bd) (.atom "true") = .ok (.tuple #[Term.list ba, Fo]) ∧ FieldValue (F (fcost lines)) Fo ∧
      ∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o := by
  obtain ⟨ba, Fo, rb, -, -, -⟩ := del_key_sem ob mz obT mono inB subB sub ops cv resp hn lines hl hc hmd a bd
  obtain ⟨bdds, F', e, hF, sF⟩ := del_key ob mz obT mono inB subB sub ops cv resp hn lines hl (by omega) md hmd bd a _
    rb
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
  obtain ⟨-, rfl⟩ := e
  exact ⟨ba, Fo, rb, hF, sF⟩

/-- `map_update_named_keys/8` deleting the keys, asking for the old values, on a static type: the maps `DelAt` gives at
the keys, when building, and the old values one level per key above the fields fetched. -/
theorem named_del {n : Nat} (hn : K + 4 ≤ n) {md : String} (hmd : Mode md)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : 2 * fcost lines ≤ M)
    (req bd : Bool) (st : Bool) (jB : Nat) (hjB : 2 * fcost lines ≤ jB) :
    ∀ (ks : List String) (Bs : List Term) (f : Bool) (T Er : Term) (j : Nat), F j T → fcost lines ≤ j →
      j + ks.length ≤ M →
      ∃ (B' : List Term) (f' : Bool) (T' Er' : Term),
        Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 4)) (.tuple #[T, Term.list Bs, Er, boolAtom f])
          (Term.list lines) (Term.list (ks.map Term.atom)) (cOp (.map []) Bool.true md) (boolAtom req) (boolAtom st)
          (.atom "true") (boolAtom bd) = .ok (.tuple #[T', Term.list B', Er', boolAtom f']) ∧ F (j + ks.length) T' ∧
        (bd = Bool.false → B' = Bs) ∧
        (bd = Bool.true → (∀ b ∈ Bs, MField (F jB) b) → (∀ b ∈ B', MField (F jB) b) ∧
          B'.length ≤ Bs.length + 2 * ks.length ∧
          ∀ w, (∃ b ∈ B', denMF Ty den b w = Bool.true) ↔ (∃ b ∈ Bs, denMF Ty den b w = Bool.true) ∨
            ∃ a ∈ ks, DelAt (fun u => ∃ L ∈ lines, InMLine den L u) md a w) := by
  have loop : ∀ (ks : List String) (Bs : List Term) (f : Bool) (T Er : Term) (j : Nat), F j T → fcost lines ≤ j →
      j + ks.length ≤ M →
      ∃ (B' : List Term) (f' : Bool) (T' Er' : Term),
        Erlang.lists.«foldl_1/3» (D (n + 4))
          (.function false "Elixir.Module.Types.Descr" "-map_update_named_keys/8-fun-0-" 2
            #[Term.list lines, cOp (.map []) Bool.true md, boolAtom req, boolAtom st, boolAtom bd, .atom "true",
              boolAtom (decide (md = "force"))])
          (.tuple #[T, Term.list Bs, Er, boolAtom f]) (Term.list (ks.map Term.atom)) =
          .ok (.tuple #[T', Term.list B', Er', boolAtom f']) ∧ F (j + ks.length) T' ∧
        (bd = Bool.false → B' = Bs) ∧
        (bd = Bool.true → (∀ b ∈ Bs, MField (F jB) b) → (∀ b ∈ B', MField (F jB) b) ∧
          B'.length ≤ Bs.length + 2 * ks.length ∧
          ∀ w, (∃ b ∈ B', denMF Ty den b w = Bool.true) ↔ (∃ b ∈ Bs, denMF Ty den b w = Bool.true) ∨
            ∃ a ∈ ks, DelAt (fun u => ∃ L ∈ lines, InMLine den L u) md a w) := by
    intro ks
    induction ks with
    | nil =>
      intro Bs f T Er j hT _ _
      exact ⟨Bs, f, T, Er, by simp [Erlang.lists.«foldl_1/3», Term.list], by simpa using hT, fun _ => rfl,
        fun _ fB => ⟨fB, by simp, fun w => by simp⟩⟩
    | cons a rest ih =>
      intro Bs f T Er j hT hcj hj
      simp only [List.length_cons] at hj
      obtain ⟨ba, Fo, rb, hF, bF, bT⟩ := del_key_sem ob mz obT mono inB subB sub ops cv resp (n := n) hn lines hl hc
        hmd a bd
      obtain ⟨t, o, rfl, ht⟩ := hF
      obtain ⟨e, re, se⟩ := obT.empty1 (m := n + 3) (by omega) (sub ht)
      obtain ⟨u, hu, ru, su⟩ := (ops [] j (by omega)).opt_unionU (lvl_le mono hcj ht) hT
      have ru := ru (n + 3) (by omega)
      have hT1 : F (j + 1) T := mono hT
      -- One step of the fold: the maps of the key are added, and the old values stay a type.
      obtain ⟨f₁, T₁, Er₁, step, hT₁⟩ : ∃ (f₁ : Bool) (T₁ Er₁ : Term),
          (D (n + 4)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_named_keys/8-fun-0-" 2
            #[Term.list lines, cOp (.map []) Bool.true md, boolAtom req, boolAtom st, boolAtom bd, .atom "true",
              boolAtom (decide (md = "force"))]) #[.atom a, .tuple #[T, Term.list Bs, Er, boolAtom f]] =
            .ok (.tuple #[T₁, Term.list (ba ++ Bs), Er₁, boolAtom f₁]) ∧ F (j + 1) T₁ := by
        have rb' : Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines) (.atom a)
            (cOp (.map []) Bool.true md) (boolAtom bd) (.atom "true") = .ok (.tuple #[Term.list ba, .tuple #[t, boolAtom o]]) := rb
        simp only [Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_keys/8-fun-0-/2».pure,
          Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9»]
        rw [rb']
        rcases hmd with rfl | rfl | rfl <;> cases e <;> cases o <;> cases req <;> cases f <;> cases st <;>
          simp [re, Lynx.Term.isMember, Elixir.Module.Types.Descr.«opt_union/2», ru, boolAtom, Lynx.Except.andAlso,
            Lynx.Except.orElse, Erlang.erlang.«not/1», append_list] <;>
          first
          | exact ⟨_, _, _, ⟨rfl, rfl, rfl, rfl⟩, hu⟩
          | exact ⟨_, _, _, ⟨rfl, rfl, rfl, rfl⟩, hT1⟩
          | exact ⟨_, _, _, rfl, hu⟩
          | exact ⟨_, _, _, rfl, hT1⟩
          | exact hu
          | exact hT1
      obtain ⟨B', f', T', Er', r₁, hT', bF', bT'⟩ := ih (ba ++ Bs) f₁ T₁ Er₁ (j + 1) hT₁ (by omega) (by omega)
      refine ⟨B', f', T', Er', ?_, by simpa [Nat.add_assoc, Nat.add_comm 1] using hT', fun hb => ?_, fun hb fB => ?_⟩
      · rw [Erlang.lists.«foldl_1/3».eq_def]
        simp only [Term.list, List.map] at r₁ ⊢
        simp at step
        simp [step, r₁]
      · rw [bF' hb, bF hb]; rfl
      · obtain ⟨fba, lba, sba⟩ := bT hb
        obtain ⟨fB', lB', sB'⟩ := bT' hb fun b mb => by
          rcases List.mem_append.mp mb with mb | mb
          · exact mfield_lvl mono hjB (fba b mb).1
          · exact fB b mb
        refine ⟨fB', by simp at lB' ⊢; omega, fun w => ?_⟩
        rw [sB']
        simp only [List.mem_append, List.mem_cons]
        constructor
        · rintro (⟨b, mb | mb, hb'⟩ | ⟨a', ma, h⟩)
          · exact Or.inr ⟨a, Or.inl rfl, (sba w).mp ⟨b, mb, hb'⟩⟩
          · exact Or.inl ⟨b, mb, hb'⟩
          · exact Or.inr ⟨a', Or.inr ma, h⟩
        · rintro (⟨b, mb, hb'⟩ | ⟨a', rfl | ma, h⟩)
          · exact Or.inl ⟨b, Or.inr mb, hb'⟩
          · obtain ⟨b, mb, hb'⟩ := (sba w).mpr h; exact Or.inl ⟨b, Or.inl mb, hb'⟩
          · exact Or.inr ⟨a', ma, h⟩
  intro ks Bs f T Er j hT hcj hj
  obtain ⟨B', f', T', Er', r₁, hT', bF', bT'⟩ := loop ks Bs f T Er j hT hcj hj
  refine ⟨B', f', T', Er', ?_, hT', bF', bT'⟩
  rcases hmd with rfl | rfl | rfl
  all_goals
    simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
      Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Lynx.Except.orElse, boolAtom]
    rcases ks with _ | ⟨k, t⟩
    · simp [Term.list, Erlang.lists.«foldl_1/3»] at r₁ ⊢
      simpa [boolAtom] using r₁
    · simp only [Term.list, List.map] at r₁ ⊢; rw [Erlang.lists.«foldl_1/3».eq_def] at r₁; simpa [boolAtom] using r₁

end


end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- The maps of `map_update_static_dnf/6` deleting a key, from the maps of a type: the deletions at the atoms of the
split, or the box and the widened kinds, at the kinds `Dm` updated. -/
def UpdSemD (den : Term → V → Prop) (M : MW V → Prop) (rs : List String) (neg : Term) (Dm : List String) (md : String)
    (w : MW V) : Prop :=
  (neg = .atom "nil" ∧ ((∃ a ∈ rs, DelAt M md a w) ∨ (Dm ≠ [] ∧ WRes den M (.map []) md Dm w))) ∨
  ∃ N, neg = .map N ∧
    ((md ≠ "keep" ∧ FullK Dm ∧ BoxSem den M (setStrs N) (.map []) Bool.true md Dm w) ∨
     (¬(md ≠ "keep" ∧ FullK Dm) ∧
       (BoxSem den M (setStrs N) (.map []) Bool.true md (Dm.filter (· = "atom")) w ∨
        (Dm.filter (· ≠ "atom") ≠ [] ∧ WRes den M (.map []) md (Dm.filter (· ≠ "atom")) w))))

end

/-- The level of the map fields `map_update_static_dnf/6` unites: the box, the widened kinds, their union and the maps
of the named keys. -/
noncomputable def updMapsLvlBW (lines : List Term) : Nat := boxGLvl lines + wlev lines + 1 + 2 * fcost lines

/-- The levels of `map_update_static_dnf/6` for a constant update, with `a` named keys, `d` kinds and `k` keys outside
a negated set. -/
noncomputable def updLvlBW (lines : List Term) (a d k : Nat) : Nat := updMapsLvlBW lines + 2 * a + 2 + d + k

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
  (subcB : ∀ {a b}, B a → B b → (∀ v, den a v → den b v) → ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true"))
include ob mz obT mono sub fT fN ops inB cv subcB


omit ob mz inB cv subcB fT fN in
/-- The union of the maps of `map_update_static_dnf/6`, over the levels, at the top level. -/
theorem union_Y2BW {j : Nat} {m : Nat} (hm : K + 2 ≤ m) (Bs : List Term)
    (fB : (∀ b ∈ Bs, MField (F j) b) ∧ j + Bs.length ≤ M) {S : MW V → Prop}
    (sB : ∀ w, (∃ b ∈ Bs, denMF Ty den b w = Bool.true) ↔ S w) :
    ∃ r, Elixir.Module.Types.Descr.«map_union_all/1» (D m) (Term.list Bs) = .ok r ∧
      ((r = .atom "bdd_bot" ∧ ∀ w, ¬S w) ∨
        (r ≠ .atom "bdd_bot" ∧ MField (F M) r ∧ ∀ w, denMF Ty den r w = Bool.true ↔ S w)) := by
  obtain ⟨r, rr, fr, -, sr⟩ := munion_all obT mono sub (fun S i hi => (ops S i hi).toU) (ok := fun _ => True)
    mergeOk_true Bs.length j Bs (Nat.le_refl _) fB.2
    (fun b mb => ⟨fB.1 b mb, OField.mono (fun _ _ => trivial) (fB.1 b mb)⟩)
  refine ⟨r, rr m hm, ?_⟩
  by_cases bot : r = .atom "bdd_bot"
  · subst bot
    exact Or.inl ⟨rfl, fun w h => by have := (sr w).mpr ((sB w).mpr h); simp [denMF_bot] at this⟩
  · exact Or.inr ⟨bot, mfield_lvl mono fB.2 fr, fun w => (sr w).trans (sB w)⟩

omit subcB fT fN in
/-- The named keys of `map_update_static_dnf/6` deleting a key, asking for the old values, over the levels: the required
atoms are deleted, and no optional ones. -/
theorem named_tail_del {n : Nat} (hn : K + 4 ≤ n) {md : String} (hmd : Mode md) (st : Bool)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (A : List String) (Bl : List Term) (fBl : ∀ b ∈ Bl, MField (F (updMapsLvlBW lines)) b) (fl : Bool) {T₁ : Term}
    {c : Nat} (hT₁ : F c T₁)
    (hlv : fcost lines ≤ c ∧ c + A.length ≤ M ∧ updMapsLvlBW lines + Bl.length + 2 * A.length ≤ M)
    (errs : Term) (bd : Term) (hbd : bd = .atom "true" ∨ bd = .atom "false") :
    ∃ (T' Er' : Term) (f' : Bool) (B' : List Term),
      Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[T₁, Term.list Bl, errs, boolAtom fl])
        (Term.list lines) (Term.list (A.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st)
        (.atom "true") (.atom "true") = .ok (.tuple #[T', Term.list B', Er', boolAtom f']) ∧
      Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[T', Term.list B', Er', boolAtom f'])
        (Term.list lines) .nil (cOp (.map []) Bool.true md) (.atom "false") (boolAtom st) (.atom "true") bd =
        .ok (.tuple #[T', Term.list B', Er', boolAtom f']) ∧
      ((∀ b ∈ B', MField (F (updMapsLvlBW lines)) b) ∧ updMapsLvlBW lines + B'.length ≤ M) ∧
      ∀ w, (∃ b ∈ B', denMF Ty den b w = Bool.true) ↔ (∃ b ∈ Bl, denMF Ty den b w = Bool.true) ∨
        ∃ a ∈ A, DelAt (fun u => ∃ L ∈ lines, InMLine den L u) md a w := by
  obtain ⟨hcl, hcM, hBM⟩ := hlv
  have hc : 2 * fcost lines ≤ M := by unfold updMapsLvlBW at hBM; omega
  obtain ⟨B', f', T', Er', e0, -, -, bT'⟩ := named_del ob mz obT mono inB (fun h => sub (inB h)) sub
    (fun S i hi => (ops S i hi).toU) cv (fun hi hj c d => obT.resp (sub hi) (sub hj) c d) (n := n + 2) (by omega) hmd
    lines hl hc Bool.true Bool.true st (updMapsLvlBW lines) (by unfold updMapsLvlBW; omega) A Bl fl T₁ errs c hT₁ hcl hcM
  obtain ⟨fB', lB', sB'⟩ := bT' rfl fBl
  refine ⟨T', Er', f', B', by simpa using e0, ?_, ⟨fB', by omega⟩, sB'⟩
  rcases hbd with rfl | rfl <;> rcases hmd with rfl | rfl | rfl <;> cases st <;>
    simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
      Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Lynx.Except.orElse]

omit subcB fT fN in
/-- The named keys of `map_update_static_dnf/6` deleting a key at required atoms inside a negated set, over the
levels: the required atoms deleted, and the keys outside the set read. -/
theorem named_tail_negA_del {n : Nat} (hn : K + 4 ≤ n) {md : String} (hmd : Mode md) (st : Bool)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (A ks : List String) (Bl : List Term) (fBl : ∀ b ∈ Bl, MField (F (updMapsLvlBW lines)) b) (fl : Bool) {T₁ : Term}
    {c : Nat} (hT₁ : F c T₁)
    (hlv : fcost lines ≤ c ∧ c + A.length + ks.length ≤ M ∧ updMapsLvlBW lines + Bl.length + 2 * A.length ≤ M)
    (errs : Term) :
    ∃ (T₂ Er₂ T' Er' : Term) (f₂ f' : Bool) (B₂ : List Term),
      Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[T₁, Term.list Bl, errs, boolAtom fl])
        (Term.list lines) (Term.list (A.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st)
        (.atom "true") (.atom "true") = .ok (.tuple #[T₂, Term.list B₂, Er₂, boolAtom f₂]) ∧
      Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[T₂, Term.list B₂, Er₂, boolAtom f₂])
        (Term.list lines) (Term.list (ks.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "false") (boolAtom st)
        (.atom "true") (.atom "false") = .ok (.tuple #[T', Term.list B₂, Er', boolAtom f']) ∧
      ((∀ b ∈ B₂, MField (F (updMapsLvlBW lines)) b) ∧ updMapsLvlBW lines + B₂.length ≤ M) ∧
      ∀ w, (∃ b ∈ B₂, denMF Ty den b w = Bool.true) ↔ (∃ b ∈ Bl, denMF Ty den b w = Bool.true) ∨
        ∃ a ∈ A, DelAt (fun u => ∃ L ∈ lines, InMLine den L u) md a w := by
  obtain ⟨hcl, hcM, hBM⟩ := hlv
  have hc : 2 * fcost lines ≤ M := by unfold updMapsLvlBW at hBM; omega
  obtain ⟨B₂, f₂, T₂, Er₂, e0, hT₂, -, bT₂⟩ := named_del ob mz obT mono inB (fun h => sub (inB h)) sub
    (fun S i hi => (ops S i hi).toU) cv (fun hi hj c d => obT.resp (sub hi) (sub hj) c d) (n := n + 2) (by omega) hmd
    lines hl hc Bool.true Bool.true st (updMapsLvlBW lines) (by unfold updMapsLvlBW; omega) A Bl fl T₁ errs c hT₁ hcl
    (by omega)
  obtain ⟨fB₂, lB₂, sB₂⟩ := bT₂ rfl fBl
  obtain ⟨B', f', T', Er', e1, -, bF', -⟩ := named_del ob mz obT mono inB (fun h => sub (inB h)) sub
    (fun S i hi => (ops S i hi).toU) cv (fun hi hj c d => obT.resp (sub hi) (sub hj) c d) (n := n + 2) (by omega) hmd
    lines hl hc Bool.false Bool.false st (updMapsLvlBW lines) (by unfold updMapsLvlBW; omega) ks B₂ f₂ T₂ Er₂
    (c + A.length) hT₂ (by omega) (by omega)
  obtain rfl := bF' rfl
  exact ⟨T₂, Er₂, T', Er', f₂, f', B', by simpa using e0, by simpa using e1, ⟨fB₂, by omega⟩, sB₂⟩

omit subcB fT fN in
/-- The named keys of `map_update_static_dnf/6` deleting a key at the atoms outside a negated set, asking for the old
values, over the levels: nothing is built. -/
theorem named_tail_neg_del {n : Nat} (hn : K + 4 ≤ n) {md : String} (hmd : Mode md) (st : Bool)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (ks : List String) (Bl : List Term) (fBl : ∀ b ∈ Bl, MField (F (updMapsLvlBW lines)) b) (fl : Bool) {T₁ : Term}
    {c : Nat} (hT₁ : F c T₁) (hlv : fcost lines ≤ c ∧ c + ks.length ≤ M ∧ updMapsLvlBW lines + Bl.length ≤ M)
    (errs : Term) :
    ∃ (T₂ Er₂ T' Er' : Term) (f₂ f' : Bool) (B₂ : List Term),
      Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[T₁, Term.list Bl, errs, boolAtom fl])
        (Term.list lines) (Term.list []) (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st) (.atom "true")
        (.atom "true") = .ok (.tuple #[T₂, Term.list B₂, Er₂, boolAtom f₂]) ∧
      Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[T₂, Term.list B₂, Er₂, boolAtom f₂])
        (Term.list lines) (Term.list (ks.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "false") (boolAtom st)
        (.atom "true") (.atom "false") = .ok (.tuple #[T', Term.list B₂, Er', boolAtom f']) ∧
      ((∀ b ∈ B₂, MField (F (updMapsLvlBW lines)) b) ∧ updMapsLvlBW lines + B₂.length ≤ M) ∧
      ∀ w, (∃ b ∈ B₂, denMF Ty den b w = Bool.true) ↔ ∃ b ∈ Bl, denMF Ty den b w = Bool.true := by
  obtain ⟨T₂, Er₂, T', Er', f₂, f', B₂, e0, e1, fB, sB⟩ := named_tail_negA_del ob mz obT mono sub ops inB cv hn
    hmd st lines hl [] ks Bl fBl fl hT₁ (by simpa using hlv) errs
  exact ⟨T₂, Er₂, T', Er', f₂, f', B₂, e0, e1, fB, fun w => by rw [sB]; simp⟩

/-- `map_update_static_dnf/6` deleting a key at a finite set of atoms and some kinds, asking for the old values. -/
theorem upd_dnf_nil_del {n : Nat} (hn : K + 4 ≤ n) {md : String} (hmd : Mode md) (st : Bool)
    (bdd : Term) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (_hne : lines ≠ []) (A : List String)
    (Ds : List String) (hDs : ∀ s ∈ Ds, s ∈ domainKinds) (hna : "atom" ∉ Ds)
    (hM : updLvlBW lines A.length Ds.length 0 ≤ M) :
    ∃ T Y er f, Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT (A.map Term.atom) (.atom "nil") (Ds.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true")
        (boolAtom st) = .ok (.tuple #[T, Y, er, f]) ∧
      ∃ Dm : List String, (∀ d, d ∈ Dm ↔ d ∈ Ds ∧ (md ≠ "reject" ∨
          KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d)) ∧
        MapsYL (F M) Ty den Y (UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") Dm md) := by
  classical
  have hmd₀ := hmd
  have m₂ : Erlang.erlang.«++/2» (Term.list (A.map Term.atom)) .nil = .ok (Term.list (A.map Term.atom)) := by
    simpa using append_list (A.map Term.atom) []
  have m₃ : Erlang.erlang.«++/2» (Term.list (Ds.map Term.atom)) .nil = .ok (Term.list (Ds.map Term.atom)) := by
    simpa using append_list (Ds.map Term.atom) []
  have e00 : ∀ L : List Term, List.foldl (fun acc y => List.eraseP (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc)
      ([] : List Term) L = [] := fun L => by induction L <;> simp_all
  have mm : Erlang.erlang.«--/2» .nil (Term.list (A.map Term.atom)) = .ok .nil := by
    simp [Erlang.erlang.«--/2», Term.properList?, e00, Term.list]
  obtain ⟨c, hc⟩ := any_named_ok ob mz obT mono inB sub (fun S i hi => (ops S i hi).toU) (fun hi hj c d => obT.resp (sub hi) (sub hj) c d) (n := n) (by omega) lines hl (by unfold updLvlBW updMapsLvlBW at hM; omega) (A ++ [])
  have hcb : (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
      #[Term.list lines, .nil, Term.list (A.map Term.atom)]) #[] = .ok (boolAtom c) := by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-0-/0».pure]
    simp only [Elixir.Module.Types.Descr.«-map_update_static_dnf/6-fun-0-/3», m₂, Lynx.Except.ok_bind]
    simpa using hc
  obtain ⟨f₁, val₁, mis₁, T₁, r₁, hT₁, sT₁, -, mD₁, vD₁, vf₁⟩ := upd_domains2 obT mono sub fT fN ops inB (n := n + 2) (by omega) lines
    (fun L mL => (hl L mL).1) _ ⟨c, hcb⟩ Ds (fN (fcost lines)) (len_le_fcost (fun L mL => (hl L mL).1)) (by unfold updLvlBW updMapsLvlBW at hM; omega)
  obtain ⟨errs, rE⟩ := domain_errors_ok (n + 5) mis₁ fun d md => by
    obtain ⟨s, ms, rfl⟩ := mD₁ d md; exact ⟨s, hDs s ms, rfl⟩
  have r₁' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines)
      (Term.list (Ds.map Term.atom)) (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr"
        "-map_update_static_dnf/6-fun-0-" 0 #[Term.list lines, .nil, Term.list (A.map Term.atom)]) =
      .ok (.tuple #[boolAtom f₁, Term.list val₁, Term.list mis₁, T₁]) := r₁
  have r₂' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines) .nil T₁ (.atom "true")
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[Term.list lines, .nil, Term.list (A.map Term.atom)]) =
      .ok (.tuple #[.atom "false", .nil, .nil, T₁]) := by
    simp [Elixir.Module.Types.Descr.«map_update_get_domains/5», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  have rE' : Erlang.lists.«map/2» (D (n + 6))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list mis₁) =
      .ok (Term.list errs) := rE
  have mv : Erlang.erlang.«++/2» (Term.list val₁) .nil = .ok (Term.list val₁) := by
    simpa using append_list val₁ []
  have a0 : Erlang.erlang.«++/2» (Term.list ([] : List Term)) .nil = .ok .nil := by
    simp [Erlang.erlang.«++/2»]
  have hl' : ∀ L ∈ lines, MLine B L := fun L mL => (hl L mL).1
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
  by_cases hrej : md = "reject"
  · subst hrej
    simp [splitT, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«not/1»,
      mv, r₁', r₂', rE', Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Erlang.erlang.«--/2»,
      Term.properList?, e00, a0]
    have hA1 : ∀ d ∈ val₁, ∃ s ∈ domainKinds, d = .atom s := fun d md => by
      obtain ⟨s, ms, rfl, -⟩ := (vD₁ d).mp md; exact ⟨s, hDs s ms, rfl⟩
    obtain ⟨Ks, rKs, mKs, ndKs, subKs, -⟩ := kinds_usort val₁ hA1
    have memKs : ∀ d, d ∈ Ks ↔ d ∈ Ds ∧ ("reject" ≠ "reject" ∨
        KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d) := fun d => by
      rw [mKs, vD₁]
      constructor
      · rintro ⟨s, ms, e, h⟩
        cases e
        exact ⟨ms, Or.inr ((kind_held_ne ob hl (hDs d ms) (fun e => hna (e ▸ ms))).mpr h)⟩
      · rintro ⟨ms, (h | h)⟩
        · exact absurd rfl h
        · exact ⟨d, ms, rfl, (kind_held_ne ob hl (hDs d ms) (fun e => hna (e ▸ ms))).mp h⟩
    by_cases v0 : val₁ = []
    · subst v0
      have Ks0 : Ks = [] := by
        cases Ks with
        | nil => rfl
        | cons k _ => exact absurd ((mKs k).mp List.mem_cons_self) (by simp)
      subst Ks0
      simp [Term.list, boolAtom, Lynx.Except.orElse, Lynx.Term.compare_self]
      obtain ⟨T', Er', f', B', rN1, rN2, fB', sB'⟩ := named_tail_del (st := st) ob mz obT mono sub ops inB cv hn hmd lines hl A [] (by simp) f₁
        hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs) (.atom "true") (Or.inl rfl)
      have sem : ∀ w, ((∃ b ∈ ([] : List Term), denMF Ty den b w = Bool.true) ∨
          ∃ a ∈ A, DelAt (fun u => ∃ L ∈ lines, InMLine den L u) "reject" a w) ↔
          UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") [] "reject" w := by
        intro w; simp [UpdSemD]
      obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (fun w => (sB' w).trans (sem w))
      simp only [Term.list] at rN1
      rcases hr with ⟨rfl, emp⟩ | ⟨bot, fr, sr⟩
      · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simpa using memKs d, Or.inl ⟨rfl, emp⟩⟩
        cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
      · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simpa using memKs d, Or.inr ⟨r, rfl, fr, sr⟩⟩
        cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr] <;> split <;> simp_all
    · have f1 : f₁ = Bool.true := vf₁ v0
      subst f1
      obtain ⟨d0, md0⟩ := List.exists_mem_of_ne_nil val₁ v0
      obtain ⟨s0, -, rfl⟩ := hA1 d0 md0
      have KsNe : Ks ≠ [] := fun e => by have := (mKs s0).mpr md0; rw [e] at this; cases this
      have hA' : "atom" ∉ Ks := fun m => hna ((memKs _).mp m).1
      obtain ⟨R, rW, mR⟩ := widen_run_gen obT mono sub fT fN ops inB ob subcB (n := n + 1) (by omega) ob.none Bool.true hmd Ks hA' subKs lines hl' (by unfold updLvlBW updMapsLvlBW at hM; omega)
      have sW := wlg_sem ob hl' (nt := .map []) Bool.true (Or.inl rfl) hmd hA' subKs KsNe
      have vne' : Term.list val₁ ≠ .nil := by
        cases val₁ with
        | nil => exact absurd rfl v0
        | cons _ _ => simp [Term.list]
      simp [vne', boolAtom, Lynx.Except.orElse, rKs, rW]
      have memKs' : ∀ d, d ∈ Ks ↔ d ∈ Ds ∧ KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d := fun d => by
        simpa using memKs d
      rcases mapsD_cases mR with ⟨rfl, emp⟩ | ⟨c, neR, lc, fc, sc⟩
      · simp only [↓reduceIte]
        obtain ⟨T', Er', f', B', rN1, rN2, fB', sB'⟩ := named_tail_del (st := st) ob mz obT mono sub ops inB cv hn hmd lines hl A [] (by simp)
          Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs) (.atom "true") (Or.inl rfl)
        have sem : ∀ w, ((∃ b ∈ ([] : List Term), denMF Ty den b w = Bool.true) ∨
            ∃ a ∈ A, DelAt (fun u => ∃ L ∈ lines, InMLine den L u) "reject" a w) ↔
            UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") Ks "reject" w := by
          intro w
          simp only [UpdSemD, List.not_mem_nil, false_and, exists_false, false_or, true_and, reduceCtorEq,
            or_false, ← sW]
          exact ⟨Or.inl, fun h => h.elim id fun ⟨_, h'⟩ => absurd h' (emp w)⟩
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (fun w => (sB' w).trans (sem w))
        simp only [Term.list] at rN1
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs', Or.inl ⟨rfl, emp'⟩⟩
          simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs', Or.inr ⟨r, rfl, fr, sr⟩⟩
          simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
      · simp only [neR, ↓reduceIte, getMapKeys_single, lc, Option.toList]
        obtain ⟨T', Er', f', B', rN1, rN2, fB', sB'⟩ := named_tail_del (st := st) ob mz obT mono sub ops inB cv hn hmd lines hl A [c]
          (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs) (.atom "true") (Or.inl rfl)
        have sem : ∀ w, ((∃ b ∈ [c], denMF Ty den b w = Bool.true) ∨
            ∃ a ∈ A, DelAt (fun u => ∃ L ∈ lines, InMLine den L u) "reject" a w) ↔
            UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") Ks "reject" w := by
          intro w
          simp only [UpdSemD, List.mem_singleton, exists_eq_left, sc, sW, reduceCtorEq, false_and, exists_false,
            or_false, true_and, KsNe, ne_eq, not_false_eq_true]
          exact or_comm
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (fun w => (sB' w).trans (sem w))
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs', Or.inl ⟨rfl, emp'⟩⟩
          simp [boolAtom] at rN1 rN2 ⊢; simp [Term.list] at rN1; simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs', Or.inr ⟨r, rfl, fr, sr⟩⟩
          simp [boolAtom] at rN1 rN2 ⊢; simp [Term.list] at rN1; simp [rN1, rN2, rr]
  · have hacc : md = "force" ∨ md = "keep" := by rcases hmd with h | h | h <;> simp_all
    obtain ⟨Ks, rKs, mKs, ndKs, subKs, -⟩ := kinds_usort (Ds.map Term.atom) fun d md => by
      obtain ⟨s, ms, rfl⟩ := List.mem_map.mp md; exact ⟨s, hDs s ms, rfl⟩
    have memKs : ∀ d, d ∈ Ks ↔ d ∈ Ds := fun d => by rw [mKs]; simp
    have memKs' : ∀ d, d ∈ Ks ↔ d ∈ Ds ∧ (md ≠ "reject" ∨
        KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d) := fun d => by simpa [hrej] using memKs d
    rcases hacc with rfl | rfl
    · simp [splitT, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«not/1», m₃,
        r₁', r₂', rE', Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Erlang.erlang.«--/2»,
        Term.properList?, e00, a0, Lynx.Except.andAlso]
      by_cases d0 : Ds = []
      · subst d0
        have Ks0 : Ks = [] := by
          cases Ks with
          | nil => rfl
          | cons k _ => exact absurd ((memKs k).mp List.mem_cons_self) (by simp)
        subst Ks0
        obtain ⟨T', Er', f', B', rN1, rN2, fB', sB'⟩ := named_tail_del (st := st) ob mz obT mono sub ops inB cv hn hmd lines hl A [] (by simp) f₁
          hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs) (.atom "true") (Or.inl rfl)
        have sem : ∀ w, ((∃ b ∈ ([] : List Term), denMF Ty den b w = Bool.true) ∨
            ∃ a ∈ A, DelAt (fun u => ∃ L ∈ lines, InMLine den L u) "force" a w) ↔
            UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") [] "force" w := by
          intro w; simp [UpdSemD]
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (fun w => (sB' w).trans (sem w))
        simp only [Term.list] at rN1
        rcases hr with ⟨rfl, emp⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simp, Or.inl ⟨rfl, emp⟩⟩
          cases f₁ <;> simp [Term.list, boolAtom, Lynx.Except.orElse, Lynx.Term.compare_self] at rN1 rN2 ⊢ <;>
            simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simp,
            Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [Term.list, boolAtom, Lynx.Except.orElse, Lynx.Term.compare_self] at rN1 rN2 ⊢ <;>
            simp [rN1, rN2, rr]
      · have KsNe : Ks ≠ [] := fun e => by
          obtain ⟨d, md⟩ := List.exists_mem_of_ne_nil Ds d0
          have := (memKs d).mpr md; rw [e] at this; cases this
        have hA' : "atom" ∉ Ks := fun m => hna ((memKs _).mp m)
        obtain ⟨R, rW, mR⟩ := widen_run_gen obT mono sub fT fN ops inB ob subcB (n := n + 1) (by omega) ob.none Bool.true hmd Ks hA' subKs lines hl' (by unfold updLvlBW updMapsLvlBW at hM; omega)
        have sW := wlg_sem ob hl' (nt := .map []) Bool.true (Or.inl rfl) hmd hA' subKs KsNe
        have dne' : Term.list (Ds.map Term.atom) ≠ .nil := by
          cases Ds with
          | nil => exact absurd rfl d0
          | cons _ _ => simp [Term.list]
        rcases mapsD_cases mR with ⟨rfl, emp⟩ | ⟨c, neR, lc, fc, sc⟩
        · obtain ⟨T', Er', f', B', rN1, rN2, fB', sB'⟩ := named_tail_del (st := st) ob mz obT mono sub ops inB cv hn hmd lines hl A [] (by simp)
            Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs) (.atom "true") (Or.inl rfl)
          have sem : ∀ w, ((∃ b ∈ ([] : List Term), denMF Ty den b w = Bool.true) ∨
              ∃ a ∈ A, DelAt (fun u => ∃ L ∈ lines, InMLine den L u) "force" a w) ↔
              UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") Ks "force" w := by
            intro w
            simp only [UpdSemD, List.not_mem_nil, false_and, exists_false, false_or, true_and, reduceCtorEq,
              or_false, ← sW]
            exact ⟨Or.inl, fun h => h.elim id fun ⟨_, h'⟩ => absurd h' (emp w)⟩
          obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (fun w => (sB' w).trans (sem w))
          simp only [Term.list] at rN1
          rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
          · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
            cases f₁ <;> simp [dne', boolAtom, Lynx.Except.orElse, rKs, rW] at rN1 rN2 ⊢ <;>
              simp [rN1, rN2, rr]
          · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
            cases f₁ <;> simp [dne', boolAtom, Lynx.Except.orElse, rKs, rW] at rN1 rN2 ⊢ <;>
              simp [rN1, rN2, rr]
        · obtain ⟨T', Er', f', B', rN1, rN2, fB', sB'⟩ := named_tail_del (st := st) ob mz obT mono sub ops inB cv hn hmd lines hl A [c]
            (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs) (.atom "true") (Or.inl rfl)
          have sem : ∀ w, ((∃ b ∈ [c], denMF Ty den b w = Bool.true) ∨
              ∃ a ∈ A, DelAt (fun u => ∃ L ∈ lines, InMLine den L u) "force" a w) ↔
              UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") Ks "force" w := by
            intro w
            simp only [UpdSemD, List.mem_singleton, exists_eq_left, sc, sW, reduceCtorEq, false_and, exists_false,
              or_false, true_and, KsNe, ne_eq, not_false_eq_true]
            exact or_comm
          obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (fun w => (sB' w).trans (sem w))
          rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
          · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
            cases f₁ <;> simp [dne', boolAtom, Lynx.Except.orElse, rKs, rW, neR,
              getMapKeys_single, lc, Option.toList] at rN1 rN2 ⊢ <;> simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]
          · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
            cases f₁ <;> simp [dne', boolAtom, Lynx.Except.orElse, rKs, rW, neR,
              getMapKeys_single, lc, Option.toList] at rN1 rN2 ⊢ <;> simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]

    · simp [splitT, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, m₃,
        r₁', r₂', rE', Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Erlang.erlang.«--/2»,
        Term.properList?, e00, a0, Lynx.Except.andAlso]
      by_cases d0 : Ds = []
      · subst d0
        have Ks0 : Ks = [] := by
          cases Ks with
          | nil => rfl
          | cons k _ => exact absurd ((memKs k).mp List.mem_cons_self) (by simp)
        subst Ks0
        obtain ⟨T', Er', f', B', rN1, rN2, fB', sB'⟩ := named_tail_del (st := st) ob mz obT mono sub ops inB cv hn hmd lines hl A [] (by simp) f₁
          hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs) (.atom "true") (Or.inl rfl)
        have sem : ∀ w, ((∃ b ∈ ([] : List Term), denMF Ty den b w = Bool.true) ∨
            ∃ a ∈ A, DelAt (fun u => ∃ L ∈ lines, InMLine den L u) "keep" a w) ↔
            UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") [] "keep" w := by
          intro w; simp [UpdSemD]
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (fun w => (sB' w).trans (sem w))
        simp only [Term.list] at rN1
        rcases hr with ⟨rfl, emp⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simp, Or.inl ⟨rfl, emp⟩⟩
          cases f₁ <;> simp [Term.list, boolAtom, Lynx.Except.orElse, Lynx.Term.compare_self] at rN1 rN2 ⊢ <;>
            simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simp,
            Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [Term.list, boolAtom, Lynx.Except.orElse, Lynx.Term.compare_self] at rN1 rN2 ⊢ <;>
            simp [rN1, rN2, rr]
      · have KsNe : Ks ≠ [] := fun e => by
          obtain ⟨d, md⟩ := List.exists_mem_of_ne_nil Ds d0
          have := (memKs d).mpr md; rw [e] at this; cases this
        have hA' : "atom" ∉ Ks := fun m => hna ((memKs _).mp m)
        obtain ⟨R, rW, mR⟩ := widen_run_gen obT mono sub fT fN ops inB ob subcB (n := n + 1) (by omega) ob.none Bool.true hmd Ks hA' subKs lines hl' (by unfold updLvlBW updMapsLvlBW at hM; omega)
        have sW := wlg_sem ob hl' (nt := .map []) Bool.true (Or.inl rfl) hmd hA' subKs KsNe
        have dne' : Term.list (Ds.map Term.atom) ≠ .nil := by
          cases Ds with
          | nil => exact absurd rfl d0
          | cons _ _ => simp [Term.list]
        rcases mapsD_cases mR with ⟨rfl, emp⟩ | ⟨c, neR, lc, fc, sc⟩
        · obtain ⟨T', Er', f', B', rN1, rN2, fB', sB'⟩ := named_tail_del (st := st) ob mz obT mono sub ops inB cv hn hmd lines hl A [] (by simp)
            f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs) (.atom "true") (Or.inl rfl)
          have sem : ∀ w, ((∃ b ∈ ([] : List Term), denMF Ty den b w = Bool.true) ∨
              ∃ a ∈ A, DelAt (fun u => ∃ L ∈ lines, InMLine den L u) "keep" a w) ↔
              UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") Ks "keep" w := by
            intro w
            simp only [UpdSemD, List.not_mem_nil, false_and, exists_false, false_or, true_and, reduceCtorEq,
              or_false, ← sW]
            exact ⟨Or.inl, fun h => h.elim id fun ⟨_, h'⟩ => absurd h' (emp w)⟩
          obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (fun w => (sB' w).trans (sem w))
          simp only [Term.list] at rN1
          rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
          · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
            cases f₁ <;> simp [dne', boolAtom, Lynx.Except.orElse, rKs, rW] at rN1 rN2 ⊢ <;>
              simp [rN1, rN2, rr]
          · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
            cases f₁ <;> simp [dne', boolAtom, Lynx.Except.orElse, rKs, rW] at rN1 rN2 ⊢ <;>
              simp [rN1, rN2, rr]
        · obtain ⟨T', Er', f', B', rN1, rN2, fB', sB'⟩ := named_tail_del (st := st) ob mz obT mono sub ops inB cv hn hmd lines hl A [c]
            (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs) (.atom "true") (Or.inl rfl)
          have sem : ∀ w, ((∃ b ∈ [c], denMF Ty den b w = Bool.true) ∨
              ∃ a ∈ A, DelAt (fun u => ∃ L ∈ lines, InMLine den L u) "keep" a w) ↔
              UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) A (.atom "nil") Ks "keep" w := by
            intro w
            simp only [UpdSemD, List.mem_singleton, exists_eq_left, sc, sW, reduceCtorEq, false_and, exists_false,
              or_false, true_and, KsNe, ne_eq, not_false_eq_true]
            exact or_comm
          obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (fun w => (sB' w).trans (sem w))
          rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
          · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
            cases f₁ <;> simp [dne', boolAtom, Lynx.Except.orElse, rKs, rW, neR,
              getMapKeys_single, lc, Option.toList] at rN1 rN2 ⊢ <;> simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]
          · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
            cases f₁ <;> simp [dne', boolAtom, Lynx.Except.orElse, rKs, rW, neR,
              getMapKeys_single, lc, Option.toList] at rN1 rN2 ⊢ <;> simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]

/-- `map_update_static_dnf/6` deleting a key at the atoms outside a negated set and some kinds, asking for the old
values. -/
theorem upd_dnf_neg_del {n : Nat} (hn : K + 4 ≤ n) {md : String} (hmd : Mode md) (st : Bool)
    (bdd : Term) (fbd : MField B bdd)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hne : lines ≠ [])
    (sbd : ∀ w, denMF Ty den bdd w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) (N : List (Term × Term))
    (hNa : ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) (ks : List String)
    (hR : Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) bdd =
      .ok (Term.list (ks.map Term.atom)))
    (hks : ∀ s ∈ ks, mapLookup N (.atom s) = none)
    (lnKS : ∀ L ∈ lines, ∀ s, LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks)
    (Ds : List String) (hDs : ∀ s ∈ Ds, s ∈ domainKinds) (hat : "atom" ∈ Ds)
    (hM : updLvlBW lines 0 Ds.length ks.length ≤ M) :
    ∃ T Y er f, Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT [] (.map N) (Ds.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st) =
        .ok (.tuple #[T, Y, er, f]) ∧
      ∃ Dm : List String, (∀ d, d ∈ Dm ↔ d ∈ Ds ∧ (md ≠ "reject" ∨
          KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d)) ∧
        MapsYL (F M) Ty den Y (UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Dm md) := by
  classical
  have keysN := setStrs_keys hNa
  obtain ⟨R', rR', -, mR'⟩ := usort_atoms (ks.map Term.atom ++ (setStrs N).map Term.atom) (fun k mk => by
    rcases List.mem_append.mp mk with mk | mk <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp mk <;> exact ⟨s, rfl⟩)
  obtain ⟨AK, rfl⟩ : ∃ AK : List String, R' = AK.map Term.atom := by
    have aR : ∀ r ∈ R', ∃ s, r = .atom s := fun r mr => by
      rcases List.mem_append.mp ((mR' r).mp mr) with mk | mk <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp mk <;>
        exact ⟨s, rfl⟩
    clear rR' mR'
    induction R' with
    | nil => exact ⟨[], rfl⟩
    | cons r rs ih =>
      obtain ⟨s, rfl⟩ := aR r List.mem_cons_self
      obtain ⟨B, rfl⟩ := ih fun x mx => aR x (List.mem_cons_of_mem _ mx)
      exact ⟨s :: B, rfl⟩
  have hAK : ∀ s, s ∈ AK ↔ s ∈ ks ∨ s ∈ setStrs N := fun s => by
    have := mR' (.atom s); simp at this; exact this
  have m₃ : Erlang.erlang.«++/2» (Term.list (Ds.map Term.atom)) .nil = .ok (Term.list (Ds.map Term.atom)) := by
    simpa using append_list (Ds.map Term.atom) []
  have mk0 : Erlang.erlang.«++/2» (Term.list (ks.map Term.atom)) .nil = .ok (Term.list (ks.map Term.atom)) := by
    simpa using append_list (ks.map Term.atom) []
  have e00 : ∀ L : List Term, List.foldl (fun acc y => List.eraseP (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc)
      ([] : List Term) L = [] := fun L => by induction L <;> simp_all
  have a0 : Erlang.erlang.«++/2» (Term.list ([] : List Term)) .nil = .ok .nil := by
    simp [Erlang.erlang.«++/2»]
  obtain ⟨c, hc⟩ := any_named_ok ob mz obT mono inB sub (fun S i hi => (ops S i hi).toU) (fun hi hj c d => obT.resp (sub hi) (sub hj) c d) (n := n) (by omega) lines hl (by unfold updLvlBW updMapsLvlBW at hM; omega) ([] ++ ks)
  have hcb : (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
      #[Term.list lines, Term.list (ks.map Term.atom), .nil]) #[] = .ok (boolAtom c) := by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-0-/0».pure]
    simp only [Elixir.Module.Types.Descr.«-map_update_static_dnf/6-fun-0-/3»]
    simpa [Erlang.erlang.«++/2»] using hc
  obtain ⟨f₁, val₁, mis₁, T₁, r₁, hT₁, sT₁, -, mD₁, vD₁, vf₁⟩ := upd_domains2 obT mono sub fT fN ops inB (n := n + 2) (by omega) lines
    (fun L mL => (hl L mL).1) _ ⟨c, hcb⟩ Ds (fN (fcost lines)) (len_le_fcost (fun L mL => (hl L mL).1)) (by unfold updLvlBW updMapsLvlBW at hM; omega)
  obtain ⟨errs, rE⟩ := domain_errors_ok (n + 5) mis₁ fun d md => by
    obtain ⟨s, ms, rfl⟩ := mD₁ d md; exact ⟨s, hDs s ms, rfl⟩
  have r₁' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines)
      (Term.list (Ds.map Term.atom)) (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr"
        "-map_update_static_dnf/6-fun-0-" 0 #[Term.list lines, Term.list (ks.map Term.atom), .nil]) =
      .ok (.tuple #[boolAtom f₁, Term.list val₁, Term.list mis₁, T₁]) := r₁
  have r₂' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines) .nil T₁ (.atom "true")
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[Term.list lines, Term.list (ks.map Term.atom), .nil]) =
      .ok (.tuple #[.atom "false", .nil, .nil, T₁]) := by
    simp [Elixir.Module.Types.Descr.«map_update_get_domains/5», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  have rE' : Erlang.lists.«map/2» (D (n + 6))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list mis₁) =
      .ok (Term.list errs) := rE
  have mv : Erlang.erlang.«++/2» (Term.list val₁) .nil = .ok (Term.list val₁) := by
    simpa using append_list val₁ []
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
  rcases hmd with rfl | rfl | rfl
  · simp [splitT, hR, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«not/1», m₃,
      r₁', r₂', rE', Erlang.erlang.«--/2», Term.properList?, mk0, Erlang.sets.«to_list/1»,
      Erlang.maps.«keys/1», keysN, append_list, rR', Lynx.Except.andAlso]
    have hks' : ∀ s ∈ ks, s ∉ setStrs N := fun s m h => setStrs_mem.mp h (hks s m)
    have lnKS' : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ setStrs N ∨ s ∈ ks := fun L mL s h =>
      (lnKS L mL s h).imp setStrs_mem.mpr id
    have hl' : ∀ L ∈ lines, MLine B L := fun L mL => (hl L mL).1
    obtain ⟨Ks, rKs, mKs, ndKs, subKs, lenKs⟩ := kinds_usort (Ds.map Term.atom) fun d md => by
      obtain ⟨s, ms, rfl⟩ := List.mem_map.mp md; exact ⟨s, hDs s ms, rfl⟩
    have memK0 : ∀ d, d ∈ Ks ↔ d ∈ Ds := fun d => by rw [mKs]; simp
    have aK : "atom" ∈ Ks := (memK0 _).mpr hat
    have dne' : Term.list (Ds.map Term.atom) ≠ .nil := by
      cases Ds with
      | nil => simp at hat
      | cons _ _ => simp [Term.list]
    have o1 : Lynx.Except.orElse (Except.ok (boolAtom f₁)) (Except.ok (.atom "true")) Bool.true = .ok (.atom "true") := by
      cases f₁ <;> rfl
    have o2 : Lynx.Except.orElse (Except.ok (boolAtom f₁)) (Except.ok (.atom "false")) Bool.true = .ok (boolAtom f₁) := by
      cases f₁ <;> rfl
    have lenK : Erlang.erlang.«length/1» (Term.list (Ks.map Term.atom)) = .ok (.integer (Ks.length : Int)) := by
      simpa using length_list (Ks.map Term.atom)
    have fullI : Ks.length = 12 ↔ FullK Ks := by
      rw [lenKs]
      exact ⟨fun h d md => (mKs d).mpr (h d md), fun h d md => (mKs d).mp (h d md)⟩
    have semAll : ∀ (Bx Ws : List String) (SB SW : MW V → Prop),
        (∀ w, SB w ↔ BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true "force"
          Bx w) →
        (∀ w, SW w ↔ Ws ≠ [] ∧ WRes den (fun u => ∃ L ∈ lines, InMLine den L u) (.map []) "force" Ws w) →
        ((FullK Ks ∧ Bx = Ks ∧ Ws = []) ∨ (¬FullK Ks ∧ Bx = Ks.filter (· = "atom") ∧ Ws = Ks.filter (· ≠ "atom"))) →
        ∀ w, (SB w ∨ SW w) ↔ UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "force" w := by
      intro Bx Ws SB SW hB hW hc w
      rw [hB, hW]
      rcases hc with ⟨hf, rfl, rfl⟩ | ⟨hf, rfl, rfl⟩
      · simp [UpdSemD, hf]
      · simp [UpdSemD, hf]
    -- The descr: the box, and the widened kinds.
    have hBox : ∀ Bx : List String, (∀ d ∈ Bx, d ∈ Ks) → (FullK Ks → Bx = Ks) →
        (¬FullK Ks → Bx = Ks.filter (· = "atom")) →
        ∃ X, Elixir.Module.Types.Descr.«map_update_box/6» (D (n + 6)) bdd (Term.list lines)
          (Term.list (ks.map Term.atom)) (Term.list (Bx.map Term.atom)) (cOp (.map []) Bool.true "force")
          (Term.list (AK.map Term.atom)) = .ok (.map X) ∧
        MapsD (F (boxGLvl lines)) Ty den X (BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true
          "force" Bx) := by
      intro Bx subX hf hnf
      have hAt : "atom" ∈ Bx ∨ ("force" = "reject" ∧ ∀ L ∈ lines, ∀ x, ¬LineTag den L "atom" x) := by
        by_cases ak : "atom" ∈ Ks
        · left
          by_cases full : FullK Ks
          · rw [hf full]; exact ak
          · rw [hnf full]; simp [ak]
        · exact absurd aK ak
      have hlen : Bx.length = 12 ↔ ∀ d ∈ domainKinds, d ∈ Bx := by
        by_cases full : FullK Ks
        · rw [hf full, fullI]; exact Iff.rfl
        · rw [hnf full]
          constructor
          · intro h
            have : (Ks.filter (· = "atom")).length ≤ 1 := by
              have nd := ndKs.filter (fun x => decide (x = "atom"))
              have all : ∀ x ∈ Ks.filter (· = "atom"), x = "atom" := fun x m => by
                simpa using (List.mem_filter.mp m).2
              generalize Ks.filter (· = "atom") = l at nd all
              match l, nd, all with
              | [], _, _ => simp
              | [_], _, _ => simp
              | x :: y :: t, nd, all =>
                exfalso
                have ex := all x List.mem_cons_self
                have ey := all y (List.mem_cons_of_mem _ List.mem_cons_self)
                exact (List.nodup_cons.mp nd).1 (by rw [ex, ← ey]; exact List.mem_cons_self)
            omega
          · intro h
            have := h "binary" (by simp [domainKinds])
            simp at this
      obtain ⟨X, rX, mX⟩ := box_part ob mz obT mono sub fT fN ops inB lines (by unfold updLvlBW updMapsLvlBW at hM; omega) (n := n + 2) (by omega) bdd hl hne fbd sbd ob.none (Or.inr ⟨[], rfl⟩) Bool.true
        (Or.inl rfl) (setStrs N) ks AK hks' (fun s => hAK s) lnKS' Bx
        (fun d md => subKs d (subX d md)) hAt hlen
      refine ⟨X, ?_, mX⟩
      exact rX
    simp [dne', o1, o2, rKs, Erlang.erlang.«element/2», lenK,
      Lynx.Term.compare_integers]
    by_cases full : FullK Ks
    · have hL' : ((Ks.length : Int) = 12) := by have := fullI.mpr full; omega
      obtain ⟨Z, rZ, MZ⟩ := hBox Ks (fun d m => m) (fun _ => rfl) (fun h => absurd full h)
      have semZ : ∀ w, BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true
          "force" Ks w ↔ UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "force" w := fun w => by
        have := semAll Ks [] _ (fun _ => False) (fun w => Iff.rfl) (fun w => by simp) (Or.inl ⟨full, rfl, rfl⟩) w
        simpa using this
      simp [hL', rZ, Term.list]
      rcases mapsD_cases MZ with ⟨rfl, emp⟩ | ⟨c, neZ, lc, fc, sc⟩
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_del (st := st) ob mz obT mono sub ops inB cv hn (Or.inl rfl) lines hl
          ks [] (by simp) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
          (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "force") fun w => by
            rw [sB', ← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
        simp only [Term.list] at rN1
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
          simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
          simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_del (st := st) ob mz obT mono sub ops inB cv hn (Or.inl rfl) lines hl
          ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
          (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "force") fun w => by
            rw [sB', ← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
          simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
          simp [Term.list] at rN1; simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
          simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
          simp [Term.list] at rN1; simp [rN1, rN2, rr]

    · have hL' : ¬((Ks.length : Int) = 12) := by intro h; exact full (fullI.mp (by omega))
      have part := partition_atom (n + 5) Ks
      obtain ⟨X, rX, mX⟩ := hBox (Ks.filter (· = "atom")) (fun d m => (List.mem_filter.mp m).1)
        (fun h => absurd h full) (fun _ => rfl)
      have hD' : ∀ d ∈ Ks.filter (· ≠ "atom"), d ∈ domainKinds := fun d m => subKs d (List.mem_filter.mp m).1
      have hA' : "atom" ∉ Ks.filter (· ≠ "atom") := fun m => by simpa using (List.mem_filter.mp m).2
      simp [hL', part, rX]
      by_cases wn : Ks.filter (· ≠ "atom") = []
      · have wn' : List.filter (fun x => !decide (x = "atom")) Ks = [] := by simpa using wn
        simp [wn', Term.list]
        have MZ := mX
        have semZ : ∀ w, BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true
            "force" (Ks.filter (· = "atom")) w ↔ UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) []
            (.map N) Ks "force" w := fun w => by
          have := semAll (Ks.filter (· = "atom")) (Ks.filter (· ≠ "atom")) _ (fun _ => False) (fun w => Iff.rfl)
            (fun w => ⟨False.elim, fun h => absurd wn h.1⟩) (Or.inr ⟨full, rfl, rfl⟩) w
          simpa using this
        rcases mapsD_cases MZ with ⟨rfl, emp⟩ | ⟨c, neZ, lc, fc, sc⟩
        · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_del (st := st) ob mz obT mono sub ops inB cv hn (Or.inl rfl) lines hl
            ks [] (by simp) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
          obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
            (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "force") fun w => by
              rw [sB', ← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
          simp only [Term.list] at rN1
          rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
          · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
          · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
        · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_del (st := st) ob mz obT mono sub ops inB cv hn (Or.inl rfl) lines hl
            ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
          obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
            (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "force") fun w => by
              rw [sB', ← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
          rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
          · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
            simp [Term.list] at rN1; simp [rN1, rN2, rr]
          · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
            simp [Term.list] at rN1; simp [rN1, rN2, rr]


      · obtain ⟨R, rW, mR⟩ := widen_part ob obT mono sub fT fN ops inB subcB lines (by unfold updLvlBW updMapsLvlBW at hM; omega) (n := n + 1) (by omega) ob.none Bool.true (Or.inl rfl) (Or.inl rfl)
          (Ks.filter (· ≠ "atom")) hA' hD' wn hl'
        obtain ⟨Z, rZ, MZ, -⟩ := mapsD_union obT mono sub ops (j := boxGLvl lines + wlev lines) (by unfold updLvlBW updMapsLvlBW at hM; omega) (m := n + 5) (by omega)
            (MapsD.mono (fun h => lvl_le mono (by omega) h) mX) (MapsD.mono (fun h => lvl_le mono (by omega) h) mR)
        have wsCmp : ¬(Term.list ((Ks.filter (· ≠ "atom")).map Term.atom) = .nil) := by
          cases h : Ks.filter (· ≠ "atom") with
          | nil => exact absurd h wn
          | cons d ds => simp [Term.list]
        simp at wsCmp rW
        simp [wsCmp, rW, rZ]
        have semZ : ∀ w, (BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true
            "force" (Ks.filter (· = "atom")) w ∨ WRes den (fun u => ∃ L ∈ lines, InMLine den L u) (.map [])
            "force" (Ks.filter (· ≠ "atom")) w) ↔ UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) []
            (.map N) Ks "force" w := fun w =>
          semAll (Ks.filter (· = "atom")) (Ks.filter (· ≠ "atom")) _ _ (fun w => Iff.rfl)
            (fun w => ⟨fun h => ⟨wn, h⟩, fun h => h.2⟩) (Or.inr ⟨full, rfl, rfl⟩) w
        rcases mapsD_cases MZ with ⟨rfl, emp⟩ | ⟨c, neZ, lc, fc, sc⟩
        · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_del (st := st) ob mz obT mono sub ops inB cv hn (Or.inl rfl) lines hl
            ks [] (by simp) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
          obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
            (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "force") fun w => by
              rw [sB', ← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
          simp only [Term.list] at rN1
          rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
          · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
          · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
        · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_del (st := st) ob mz obT mono sub ops inB cv hn (Or.inl rfl) lines hl
            ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
          obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
            (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "force") fun w => by
              rw [sB', ← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
          rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
          · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
            simp [Term.list] at rN1; simp [rN1, rN2, rr]
          · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
            simp [Term.list] at rN1; simp [rN1, rN2, rr]
  · simp [splitT, hR, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«not/1», m₃,
      r₁', r₂', rE', Erlang.erlang.«--/2», Term.properList?, mk0, Erlang.sets.«to_list/1»,
      Erlang.maps.«keys/1», keysN, append_list, rR']
    have hks' : ∀ s ∈ ks, s ∉ setStrs N := fun s m h => setStrs_mem.mp h (hks s m)
    have lnKS' : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ setStrs N ∨ s ∈ ks := fun L mL s h =>
      (lnKS L mL s h).imp setStrs_mem.mpr id
    have hl' : ∀ L ∈ lines, MLine B L := fun L mL => (hl L mL).1
    obtain ⟨Ks, rKs, mKs, ndKs, subKs, -⟩ := kinds_usort (Ds.map Term.atom) fun d md => by
      obtain ⟨s, ms, rfl⟩ := List.mem_map.mp md; exact ⟨s, hDs s ms, rfl⟩
    have memK0 : ∀ d, d ∈ Ks ↔ d ∈ Ds := fun d => by rw [mKs]; simp
    have memKs : ∀ d, d ∈ Ks ↔ d ∈ Ds ∧ ("keep" ≠ "reject" ∨
        KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d) := fun d => by simpa using memK0 d
    have aK : "atom" ∈ Ks := (memK0 _).mpr hat
    have full : ¬("keep" ≠ "keep" ∧ FullK Ks) := fun h => h.1 rfl
    have semAll : ∀ (Bx Ws : List String) (SB SW : MW V → Prop),
        (∀ w, SB w ↔ BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true "keep"
          Bx w) →
        (∀ w, SW w ↔ Ws ≠ [] ∧ WRes den (fun u => ∃ L ∈ lines, InMLine den L u) (.map []) "keep" Ws w) →
        Bx = Ks.filter (· = "atom") → Ws = Ks.filter (· ≠ "atom") →
        ∀ w, (SB w ∨ SW w) ↔ UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "keep" w := by
      intro Bx Ws SB SW hB hW eB eW w
      subst eB eW
      rw [hB, hW]
      simp [UpdSemD]
    have dne' : Term.list (Ds.map Term.atom) ≠ .nil := by
      cases Ds with
      | nil => simp at hat
      | cons _ _ => simp [Term.list]
    have part := partition_atom (n + 5) Ks
    obtain ⟨X, rX, mX⟩ : ∃ X, Elixir.Module.Types.Descr.«map_update_box/6» (D (n + 6)) bdd (Term.list lines)
        (Term.list (ks.map Term.atom)) (Term.list ((Ks.filter (· = "atom")).map Term.atom)) (cOp (.map []) Bool.true "keep")
        (Term.list (AK.map Term.atom)) = .ok (.map X) ∧
        MapsD (F (boxGLvl lines)) Ty den X (BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true
          "keep" (Ks.filter (· = "atom"))) := by
      have hlen : (Ks.filter (· = "atom")).length = 12 ↔ ∀ d ∈ domainKinds, d ∈ Ks.filter (· = "atom") := by
        constructor
        · intro h
          have : (Ks.filter (· = "atom")).length ≤ 1 := by
            have nd := ndKs.filter (fun x => decide (x = "atom"))
            have all : ∀ x ∈ Ks.filter (· = "atom"), x = "atom" := fun x m => by
              simpa using (List.mem_filter.mp m).2
            generalize Ks.filter (· = "atom") = l at nd all
            match l, nd, all with
            | [], _, _ => simp
            | [_], _, _ => simp
            | x :: y :: t, nd, all =>
              exfalso
              have ex := all x List.mem_cons_self
              have ey := all y (List.mem_cons_of_mem _ List.mem_cons_self)
              exact (List.nodup_cons.mp nd).1 (by rw [ex, ← ey]; exact List.mem_cons_self)
          omega
        · intro h
          have := h "binary" (by simp [domainKinds])
          simp at this
      obtain ⟨X, rX, mX⟩ := box_part ob mz obT mono sub fT fN ops inB lines (by unfold updLvlBW updMapsLvlBW at hM; omega) (n := n + 2) (by omega) bdd hl hne fbd sbd ob.none (Or.inr ⟨[], rfl⟩) Bool.true
        (Or.inr (Or.inl rfl)) (setStrs N) ks AK hks' (fun s => hAK s) lnKS' (Ks.filter (· = "atom"))
        (fun d m => subKs d (List.mem_filter.mp m).1) (Or.inl (by simp [aK])) hlen
      refine ⟨X, ?_, mX⟩
      exact rX
    have hD' : ∀ d ∈ Ks.filter (· ≠ "atom"), d ∈ domainKinds := fun d m => subKs d (List.mem_filter.mp m).1
    have hA' : "atom" ∉ Ks.filter (· ≠ "atom") := fun m => by simpa using (List.mem_filter.mp m).2
    have o1 : Lynx.Except.orElse (Except.ok (boolAtom f₁)) (Except.ok (.atom "true")) Bool.true = .ok (.atom "true") := by
      cases f₁ <;> rfl
    have o2 : Lynx.Except.orElse (Except.ok (boolAtom f₁)) (Except.ok (.atom "false")) Bool.true = .ok (boolAtom f₁) := by
      cases f₁ <;> rfl
    simp [dne', rKs, Erlang.erlang.«element/2», part, rX, o1, o2]
    by_cases wn : Ks.filter (· ≠ "atom") = []
    · have wn' : List.filter (fun x => !decide (x = "atom")) Ks = [] := by simpa using wn
      simp [wn', Term.list]
      have MZ := mX
      have semZ : ∀ w, BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true
          "keep" (Ks.filter (· = "atom")) w ↔ UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) []
          (.map N) Ks "keep" w := fun w => by
        have := semAll (Ks.filter (· = "atom")) (Ks.filter (· ≠ "atom")) _ (fun _ => False) (fun w => Iff.rfl)
          (fun w => ⟨False.elim, fun h => absurd wn h.1⟩) rfl rfl w
        simpa using this
      rcases mapsD_cases MZ with ⟨rfl, emp⟩ | ⟨c, neZ, lc, fc, sc⟩
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_del (st := st) ob mz obT mono sub ops inB cv hn (Or.inr (Or.inl rfl)) lines hl
          ks [] (by simp) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
          (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "keep") fun w => by
            rw [sB', ← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
        simp only [Term.list] at rN1
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_del (st := st) ob mz obT mono sub ops inB cv hn (Or.inr (Or.inl rfl)) lines hl
          ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
          (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "keep") fun w => by
            rw [sB', ← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [neZ, getMapKeys_single, lc, Option.toList] <;>
            simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [neZ, getMapKeys_single, lc, Option.toList] <;>
            simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]


    · obtain ⟨R, rW, mR⟩ := widen_part ob obT mono sub fT fN ops inB subcB lines (by unfold updLvlBW updMapsLvlBW at hM; omega) (n := n + 1) (by omega) ob.none Bool.true (Or.inl rfl) (Or.inr (Or.inl rfl))
        (Ks.filter (· ≠ "atom")) hA' hD' wn hl'
      obtain ⟨Z, rZ, MZ, -⟩ := mapsD_union obT mono sub ops (j := boxGLvl lines + wlev lines) (by unfold updLvlBW updMapsLvlBW at hM; omega) (m := n + 5) (by omega)
            (MapsD.mono (fun h => lvl_le mono (by omega) h) mX) (MapsD.mono (fun h => lvl_le mono (by omega) h) mR)
      have wsCmp : ¬(Term.list ((Ks.filter (· ≠ "atom")).map Term.atom) = .nil) := by
        cases h : Ks.filter (· ≠ "atom") with
        | nil => exact absurd h wn
        | cons d ds => simp [Term.list]
      simp at wsCmp rW
      simp [wsCmp, rW, rZ]
      have semZ : ∀ w, (BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true
          "keep" (Ks.filter (· = "atom")) w ∨ WRes den (fun u => ∃ L ∈ lines, InMLine den L u) (.map [])
          "keep" (Ks.filter (· ≠ "atom")) w) ↔ UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) []
          (.map N) Ks "keep" w := fun w =>
        semAll (Ks.filter (· = "atom")) (Ks.filter (· ≠ "atom")) _ _ (fun w => Iff.rfl)
          (fun w => ⟨fun h => ⟨wn, h⟩, fun h => h.2⟩) rfl rfl w
      rcases mapsD_cases MZ with ⟨rfl, emp⟩ | ⟨c, neZ, lc, fc, sc⟩
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_del (st := st) ob mz obT mono sub ops inB cv hn (Or.inr (Or.inl rfl)) lines hl
          ks [] (by simp) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
          (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "keep") fun w => by
            rw [sB', ← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
        simp only [Term.list] at rN1
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_del (st := st) ob mz obT mono sub ops inB cv hn (Or.inr (Or.inl rfl)) lines hl
          ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
          (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "keep") fun w => by
            rw [sB', ← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inl ⟨rfl, emp'⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [neZ, getMapKeys_single, lc, Option.toList] <;>
            simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memK0, Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [neZ, getMapKeys_single, lc, Option.toList] <;>
            simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]
  · simp [splitT, hR, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«not/1», mv,
      r₁', r₂', rE', Erlang.erlang.«--/2», Term.properList?, mk0, Erlang.sets.«to_list/1»,
      Erlang.maps.«keys/1», keysN, append_list, rR']
    have hks' : ∀ s ∈ ks, s ∉ setStrs N := fun s m h => setStrs_mem.mp h (hks s m)
    have lnKS' : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ setStrs N ∨ s ∈ ks := fun L mL s h =>
      (lnKS L mL s h).imp setStrs_mem.mpr id
    have hl' : ∀ L ∈ lines, MLine B L := fun L mL => (hl L mL).1
    obtain ⟨NK, -, -, -, lnNK, -, -⟩ := box_named (E := B) lines hl' AK
    have hA1 : ∀ d ∈ val₁, ∃ s ∈ domainKinds, d = .atom s := fun d md => by
      obtain ⟨s, ms, rfl, -⟩ := (vD₁ d).mp md; exact ⟨s, hDs s ms, rfl⟩
    obtain ⟨Ks, rKs, mKs, ndKs, subKs, lenKs⟩ := kinds_usort val₁ hA1
    have memKs : ∀ d, d ∈ Ks ↔ d ∈ Ds ∧ KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d := fun d => by
      rw [mKs, vD₁]
      constructor
      · rintro ⟨s, ms, e, h⟩
        cases e
        exact ⟨ms, (kind_held ob hl hne lnNK (hDs d ms)).mpr h⟩
      · rintro ⟨ms, h⟩
        exact ⟨d, ms, rfl, (kind_held ob hl hne lnNK (hDs d ms)).mp h⟩
    have noAtom : "atom" ∉ Ks → ∀ L ∈ lines, ∀ x, ¬LineTag den L "atom" x := fun na L mL x hx =>
      na ((memKs _).mpr ⟨hat, (kind_held ob hl hne lnNK (hDs _ hat)).mpr ⟨L, mL, x, hx⟩⟩)
    by_cases v0 : val₁ = []
    · subst v0
      have Ks0 : Ks = [] := by
        cases Ks with
        | nil => rfl
        | cons k _ => exact absurd ((mKs k).mp List.mem_cons_self) (by simp)
      subst Ks0
      have part := partition_atom (n + 5) []
      simp only [List.map_nil, List.filter_nil] at part
      obtain ⟨X, rX, mX⟩ := box_part ob mz obT mono sub fT fN ops inB lines (by unfold updLvlBW updMapsLvlBW at hM; omega) (n := n + 2) (by omega) bdd hl hne fbd sbd ob.none (Or.inr ⟨[], rfl⟩) Bool.true
        (Or.inr (Or.inr rfl)) (setStrs N) ks AK hks' (fun s => hAK s) lnKS' [] (by simp)
        (Or.inr ⟨rfl, noAtom (by simp)⟩)
        ⟨fun h => by simp at h, fun h => by simpa using h "atom" (by simp [domainKinds])⟩
      replace rX : Elixir.Module.Types.Descr.«map_update_box/6» (D (n + 6)) bdd (Term.list lines)
          (Term.list (ks.map Term.atom)) .nil (cOp (.map []) Bool.true "reject") (Term.list (AK.map Term.atom)) = .ok (.map X) := by
        exact rX
      simp [Term.list, boolAtom, Lynx.Except.orElse,
        Erlang.erlang.«element/2», Erlang.erlang.«length/1», Lynx.Term.compare_integers, part, rX]
      have semB : ∀ w, BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true "reject"
          [] w ↔ UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) [] "reject" w := by
        intro w
        have nf : ¬FullK ([] : List String) := fun h => by simpa using h "atom" (by simp [domainKinds])
        simp [UpdSemD, nf]
      rcases mapsD_cases mX with ⟨rfl, emp⟩ | ⟨c, neX, lc, fc, sc⟩
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_del (st := st) ob mz obT mono sub ops inB cv hn (Or.inr (Or.inr rfl)) lines hl
          ks [] (by simp) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
          (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) [] "reject") fun w => by
            rw [sB', ← semB]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
        simp only [Term.list] at rN1
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simpa using memKs d, Or.inl ⟨rfl, emp'⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simpa using memKs d,
            Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [rN1, rN2, rr]
      · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_del (st := st) ob mz obT mono sub ops inB cv hn (Or.inr (Or.inr rfl)) lines hl
          ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) f₁ hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
        obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
          (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) [] "reject") fun w => by
            rw [sB', ← semB]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
        have mapE : Term.map X ≠ Term.map [] := fun e => neX (by injection e)
        rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
        · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simpa using memKs d, Or.inl ⟨rfl, emp'⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [neX, getMapKeys_single, lc, Option.toList] <;>
            simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]
        · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, [], fun d => by simpa using memKs d,
            Or.inr ⟨r, rfl, fr, sr⟩⟩
          cases f₁ <;> simp [boolAtom] at rN1 rN2 ⊢ <;> simp [neX, getMapKeys_single, lc, Option.toList] <;>
            simp [Term.list] at rN1 <;> simp [rN1, rN2, rr]
    · have f1 : f₁ = Bool.true := vf₁ v0
      subst f1
      have vne' : Term.list val₁ ≠ .nil := by
        cases val₁ with
        | nil => exact absurd rfl v0
        | cons _ _ => simp [Term.list]
      have lenK : Erlang.erlang.«length/1» (Term.list (Ks.map Term.atom)) = .ok (.integer (Ks.length : Int)) := by
        simpa using length_list (Ks.map Term.atom)
      have fullI : Ks.length = 12 ↔ FullK Ks := by
        rw [lenKs]
        exact ⟨fun h d md => (mKs d).mpr (h d md), fun h d md => (mKs d).mp (h d md)⟩
      have semAll : ∀ (Bx Ws : List String) (SB SW : MW V → Prop),
          (∀ w, SB w ↔ BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true "reject"
            Bx w) →
          (∀ w, SW w ↔ Ws ≠ [] ∧ WRes den (fun u => ∃ L ∈ lines, InMLine den L u) (.map []) "reject" Ws w) →
          ((FullK Ks ∧ Bx = Ks ∧ Ws = []) ∨ (¬FullK Ks ∧ Bx = Ks.filter (· = "atom") ∧ Ws = Ks.filter (· ≠ "atom"))) →
          ∀ w, (SB w ∨ SW w) ↔ UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "reject" w := by
        intro Bx Ws SB SW hB hW hc w
        rw [hB, hW]
        rcases hc with ⟨hf, rfl, rfl⟩ | ⟨hf, rfl, rfl⟩
        · simp [UpdSemD, hf]
        · simp [UpdSemD, hf]
      -- The descr: the box, and the widened kinds.
      have hBox : ∀ Bx : List String, (∀ d ∈ Bx, d ∈ Ks) → (FullK Ks → Bx = Ks) →
          (¬FullK Ks → Bx = Ks.filter (· = "atom")) →
          ∃ X, Elixir.Module.Types.Descr.«map_update_box/6» (D (n + 6)) bdd (Term.list lines)
            (Term.list (ks.map Term.atom)) (Term.list (Bx.map Term.atom)) (cOp (.map []) Bool.true "reject")
            (Term.list (AK.map Term.atom)) = .ok (.map X) ∧
          MapsD (F (boxGLvl lines)) Ty den X (BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true
            "reject" Bx) := by
        intro Bx subX hf hnf
        have hAt : "atom" ∈ Bx ∨ ("reject" = "reject" ∧ ∀ L ∈ lines, ∀ x, ¬LineTag den L "atom" x) := by
          by_cases ak : "atom" ∈ Ks
          · left
            by_cases full : FullK Ks
            · rw [hf full]; exact ak
            · rw [hnf full]; simp [ak]
          · exact Or.inr ⟨rfl, noAtom ak⟩
        have hlen : Bx.length = 12 ↔ ∀ d ∈ domainKinds, d ∈ Bx := by
          by_cases full : FullK Ks
          · rw [hf full, fullI]; exact Iff.rfl
          · rw [hnf full]
            constructor
            · intro h
              have : (Ks.filter (· = "atom")).length ≤ 1 := by
                have nd := ndKs.filter (fun x => decide (x = "atom"))
                have all : ∀ x ∈ Ks.filter (· = "atom"), x = "atom" := fun x m => by
                  simpa using (List.mem_filter.mp m).2
                generalize Ks.filter (· = "atom") = l at nd all
                match l, nd, all with
                | [], _, _ => simp
                | [_], _, _ => simp
                | x :: y :: t, nd, all =>
                  exfalso
                  have ex := all x List.mem_cons_self
                  have ey := all y (List.mem_cons_of_mem _ List.mem_cons_self)
                  exact (List.nodup_cons.mp nd).1 (by rw [ex, ← ey]; exact List.mem_cons_self)
              omega
            · intro h
              have := h "binary" (by simp [domainKinds])
              simp at this
        obtain ⟨X, rX, mX⟩ := box_part ob mz obT mono sub fT fN ops inB lines (by unfold updLvlBW updMapsLvlBW at hM; omega) (n := n + 2) (by omega) bdd hl hne fbd sbd ob.none (Or.inr ⟨[], rfl⟩) Bool.true
          (Or.inr (Or.inr rfl)) (setStrs N) ks AK hks' (fun s => hAK s) lnKS' Bx
          (fun d md => subKs d (subX d md)) hAt hlen
        refine ⟨X, ?_, mX⟩
        exact rX
      simp [vne', boolAtom, Lynx.Except.orElse, rKs, Erlang.erlang.«element/2», lenK,
        Lynx.Term.compare_integers]
      by_cases full : FullK Ks
      · have hL' : ((Ks.length : Int) = 12) := by have := fullI.mpr full; omega
        obtain ⟨Z, rZ, MZ⟩ := hBox Ks (fun d m => m) (fun _ => rfl) (fun h => absurd full h)
        have semZ : ∀ w, BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true
            "reject" Ks w ↔ UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "reject" w := fun w => by
          have := semAll Ks [] _ (fun _ => False) (fun w => Iff.rfl) (fun w => by simp) (Or.inl ⟨full, rfl, rfl⟩) w
          simpa using this
        simp [hL', rZ, Term.list]
        rcases mapsD_cases MZ with ⟨rfl, emp⟩ | ⟨c, neZ, lc, fc, sc⟩
        · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_del (st := st) ob mz obT mono sub ops inB cv hn (Or.inr (Or.inr rfl)) lines hl
            ks [] (by simp) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
          obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
            (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "reject") fun w => by
              rw [sB', ← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
          simp only [Term.list] at rN1
          rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
          · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
          · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
        · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_del (st := st) ob mz obT mono sub ops inB cv hn (Or.inr (Or.inr rfl)) lines hl
            ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
          obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
            (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "reject") fun w => by
              rw [sB', ← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
          rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
          · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
            simp [Term.list] at rN1; simp [rN1, rN2, rr]
          · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
            simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
            simp [Term.list] at rN1; simp [rN1, rN2, rr]

      · have hL' : ¬((Ks.length : Int) = 12) := by intro h; exact full (fullI.mp (by omega))
        have part := partition_atom (n + 5) Ks
        obtain ⟨X, rX, mX⟩ := hBox (Ks.filter (· = "atom")) (fun d m => (List.mem_filter.mp m).1)
          (fun h => absurd h full) (fun _ => rfl)
        have hD' : ∀ d ∈ Ks.filter (· ≠ "atom"), d ∈ domainKinds := fun d m => subKs d (List.mem_filter.mp m).1
        have hA' : "atom" ∉ Ks.filter (· ≠ "atom") := fun m => by simpa using (List.mem_filter.mp m).2
        simp [hL', part, rX]
        by_cases wn : Ks.filter (· ≠ "atom") = []
        · have wn' : List.filter (fun x => !decide (x = "atom")) Ks = [] := by simpa using wn
          simp [wn', Term.list]
          have MZ := mX
          have semZ : ∀ w, BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true
              "reject" (Ks.filter (· = "atom")) w ↔ UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) []
              (.map N) Ks "reject" w := fun w => by
            have := semAll (Ks.filter (· = "atom")) (Ks.filter (· ≠ "atom")) _ (fun _ => False) (fun w => Iff.rfl)
              (fun w => ⟨False.elim, fun h => absurd wn h.1⟩) (Or.inr ⟨full, rfl, rfl⟩) w
            simpa using this
          rcases mapsD_cases MZ with ⟨rfl, emp⟩ | ⟨c, neZ, lc, fc, sc⟩
          · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_del (st := st) ob mz obT mono sub ops inB cv hn (Or.inr (Or.inr rfl)) lines hl
              ks [] (by simp) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
            obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
              (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "reject") fun w => by
                rw [sB', ← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
            simp only [Term.list] at rN1
            rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
            · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
            · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
          · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_del (st := st) ob mz obT mono sub ops inB cv hn (Or.inr (Or.inr rfl)) lines hl
              ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
            obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
              (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "reject") fun w => by
                rw [sB', ← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
            rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
            · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
              simp [Term.list] at rN1; simp [rN1, rN2, rr]
            · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
              simp [Term.list] at rN1; simp [rN1, rN2, rr]


        · obtain ⟨R, rW, mR⟩ := widen_part ob obT mono sub fT fN ops inB subcB lines (by unfold updLvlBW updMapsLvlBW at hM; omega) (n := n + 1) (by omega) ob.none Bool.true (Or.inl rfl) (Or.inr (Or.inr rfl))
            (Ks.filter (· ≠ "atom")) hA' hD' wn hl'
          obtain ⟨Z, rZ, MZ, -⟩ := mapsD_union obT mono sub ops (j := boxGLvl lines + wlev lines) (by unfold updLvlBW updMapsLvlBW at hM; omega) (m := n + 5) (by omega)
            (MapsD.mono (fun h => lvl_le mono (by omega) h) mX) (MapsD.mono (fun h => lvl_le mono (by omega) h) mR)
          have wsCmp : ¬(Term.list ((Ks.filter (· ≠ "atom")).map Term.atom) = .nil) := by
            cases h : Ks.filter (· ≠ "atom") with
            | nil => exact absurd h wn
            | cons d ds => simp [Term.list]
          simp at wsCmp rW
          simp [wsCmp, rW, rZ]
          have semZ : ∀ w, (BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (.map []) Bool.true
              "reject" (Ks.filter (· = "atom")) w ∨ WRes den (fun u => ∃ L ∈ lines, InMLine den L u) (.map [])
              "reject" (Ks.filter (· ≠ "atom")) w) ↔ UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) []
              (.map N) Ks "reject" w := fun w =>
            semAll (Ks.filter (· = "atom")) (Ks.filter (· ≠ "atom")) _ _ (fun w => Iff.rfl)
              (fun w => ⟨fun h => ⟨wn, h⟩, fun h => h.2⟩) (Or.inr ⟨full, rfl, rfl⟩) w
          rcases mapsD_cases MZ with ⟨rfl, emp⟩ | ⟨c, neZ, lc, fc, sc⟩
          · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_del (st := st) ob mz obT mono sub ops inB cv hn (Or.inr (Or.inr rfl)) lines hl
              ks [] (by simp) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
            obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
              (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "reject") fun w => by
                rw [sB', ← semZ]; simp only [List.not_mem_nil, false_and, exists_false, false_iff]; exact emp w
            simp only [Term.list] at rN1
            rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
            · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
            · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [rN1, rN2, rr]
          · obtain ⟨T₂, Er₂, T', Er', f₂, f', B', rN1, rN2, fB', sB'⟩ := named_tail_neg_del (st := st) ob mz obT mono sub ops inB cv hn (Or.inr (Or.inr rfl)) lines hl
              ks [c] (by simpa using mfield_lvl mono (by unfold updMapsLvlBW; omega) fc) Bool.true hT₁ (by unfold updLvlBW at hM; unfold updMapsLvlBW at hM ⊢; simp <;> omega) (Term.list errs)
            obtain ⟨r, rr, hr⟩ := union_Y2BW obT mono sub ops (m := n + 6) (by omega) B' fB' (S := UpdSemD den
              (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) Ks "reject") fun w => by
                rw [sB', ← semZ]; simp only [List.mem_singleton, exists_eq_left]; exact sc w
            rcases hr with ⟨rfl, emp'⟩ | ⟨bot, fr, sr⟩
            · refine ⟨T', .map [], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inl ⟨rfl, emp'⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
              simp [Term.list] at rN1; simp [rN1, rN2, rr]
            · refine ⟨T', .map [(.atom "map", r)], ⟨Er', boolAtom f', ?_⟩, Ks, memKs, Or.inr ⟨r, rfl, fr, sr⟩⟩
              simp [boolAtom] at rN1 rN2 ⊢; simp [neZ, getMapKeys_single, lc, Option.toList]
              simp [Term.list] at rN1; simp [rN1, rN2, rr]

end

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- `map_update_static_dnf/6` deleting a key at a split of keys. -/
theorem upd_dnf_del (ef : LEF E V den tl K) (mz : MapEx E V den (K + 4)) {n : Nat} (hn : K + 4 ≤ n) {md : String} (hmd : Mode md) (st : Bool)
    (bdd : Term) (fbd : MField E bdd)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine E L ∧ ∃ w, InMLine den L w) (hne : lines ≠ [])
    (sbd : ∀ w, denMF E den bdd w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N, neg = .map N → rk = [])
    (hneg : ∀ N, neg = .map N → (∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧ ∃ ks : List String,
      Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) bdd =
        .ok (Term.list (ks.map Term.atom)) ∧ (∀ s ∈ ks, mapLookup N (.atom s) = none) ∧
      ∀ L ∈ lines, ∀ s, LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks) :
    ∃ T Y er f, Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st) =
        .ok (.tuple #[T, Y, er, f]) ∧
      ∃ Dm : List String, (∀ d, d ∈ Dm ↔ d ∈ Ds ∧ (md ≠ "reject" ∨
          KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d)) ∧
        MapsY E den Y (UpdSemD den (fun u => ∃ L ∈ lines, InMLine den L u) rk neg Dm md) := by
  have hDs : ∀ s ∈ Ds, s ∈ domainKinds := fun s ms => by
    obtain ⟨s', ms', e⟩ := ok.hds _ (List.mem_map_of_mem ms); cases e; exact ms'
  rcases ok.hneg with rfl | ⟨N, rfl⟩
  · have hna : "atom" ∉ Ds := fun m => by
      obtain ⟨N, e⟩ := ok.hatom.mp (List.mem_map_of_mem m); cases e
    obtain ⟨T, Y, er, f, r, Dm, mDm, hY⟩ := upd_dnf_nil_del ef.optBase mz ef.optBase (F := fun _ => E) (fun h => h) (fun h => h) (fun _ => ef.term) (fun _ => ef.none)
      (fun S _ _ => ef.opt S) (fun h => h) (fun _ _ => rfl) ef.subc
      (M := updLvlBW lines rk.length Ds.length 0) hn hmd st bdd lines hl hne rk Ds hDs hna (Nat.le_refl _)
    exact ⟨T, Y, er, f, r, Dm, mDm, hY.toMapsY id⟩
  · obtain rfl := nr N rfl
    obtain ⟨hNa, ks, hR, hks, lnKS⟩ := hneg N rfl
    have hat : "atom" ∈ Ds := by
      have := ok.hatom.mpr ⟨N, rfl⟩
      obtain ⟨s, ms, e⟩ := List.mem_map.mp this; cases e; exact ms
    obtain ⟨T, Y, er, f, r, Dm, mDm, hY⟩ := upd_dnf_neg_del ef.optBase mz ef.optBase (F := fun _ => E) (fun h => h) (fun h => h) (fun _ => ef.term) (fun _ => ef.none)
      (fun S _ _ => ef.opt S) (fun h => h) (fun _ _ => rfl) ef.subc
      (M := updLvlBW lines 0 Ds.length ks.length) hn hmd st bdd fbd lines hl hne sbd N hNa ks hR hks lnKS Ds hDs hat
      (Nat.le_refl _)
    exact ⟨T, Y, er, f, r, Dm, mDm, hY.toMapsY id⟩

/-- `map_update_static/5` deleting a key at a split of keys, asking for the old values. -/
theorem del_update_static (ef : LEF E V den tl K) (mz : MapEx E V den (K + 4)) {n : Nat} (hn : K + 4 ≤ n) {md : String} (hmd : Mode md) (st : Bool)
    {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N, neg = .map N → rk = [])
    (hNa : ∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s)
    {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b) (fb : MField E b) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
        (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st) = .ok res ∧
      ((res = .atom "badmap" ∧ ∀ w, denMF E den b w = Bool.false) ∨
        ∃ T Y er f, res = .tuple #[T, Y, er, f] ∧ (∃ w, denMF E den b w = Bool.true) ∧
          ∃ Dm : List String, (∀ d, d ∈ Dm ↔ d ∈ Ds ∧ (md ≠ "reject" ∨
              KindHeld (fun u => denMF E den b u = Bool.true) d)) ∧
            MapsY E den Y (UpdSemD den (fun u => denMF E den b u = Bool.true) rk neg Dm md)) := by
  -- For negated sets, the keys outside the set, and the literals of the field naming only those or the set's.
  have negInfo : ∀ N, neg = .map N → ∃ ks : List String,
      Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) b =
        .ok (Term.list (ks.map Term.atom)) ∧ (∀ s ∈ ks, mapLookup N (.atom s) = none) ∧
      ∀ wb : Bdd (MLit E) b, Bdd (fun t => MLit E t ∧ LitIn (fun s => mapLookup N (.atom s) ≠ none ∨ s ∈ ks) t) b := by
    intro N _
    obtain ⟨R, rR, hR, -⟩ := neg_keys (den := den) ef.optBase N fb
    replace rR := rR (n + 5)
    obtain ⟨ks, rfl⟩ : ∃ ks : List String, R = ks.map Term.atom := by
      clear rR
      induction R with
      | nil => exact ⟨[], rfl⟩
      | cons r rs ih =>
        obtain ⟨s, rfl, -⟩ := hR r List.mem_cons_self
        obtain ⟨B, rfl⟩ := ih fun x mx => hR x (List.mem_cons_of_mem _ mx)
        exact ⟨s :: B, rfl⟩
    refine ⟨ks, rR, fun s ms => ?_, fun wb => ?_⟩
    · obtain ⟨s', e, h⟩ := hR _ (List.mem_map_of_mem ms); cases e; exact h
    · obtain ⟨R', rR', -, lits, -⟩ := neg_keys_lits (den := den) ef.optBase N (n + 5) wb
      have e : R' = ks.map Term.atom := list_inj (Except.ok.inj (rR'.symm.trans rR))
      subst e
      exact lits.mono fun t ⟨lt, it⟩ => ⟨lt, fun k tag l et s ms => (it k tag l et s ms).imp id (by simp)⟩
  -- The semantics over the field.
  have conv : ∀ {lines : List Term}, (∀ w, denMF E den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) →
      (fun u => ∃ L ∈ lines, InMLine den L u) = (fun u => denMF E den b u = Bool.true) := fun h =>
    funext fun u => propext (h u).symm
  by_cases three : ∃ k x y, b = .tuple #[k, x, y]
  · obtain ⟨k₀, x₀, y₀, e₀⟩ := three
    obtain ⟨k, tag, l, rfl, g, sl⟩ := mfield_three fb e₀
    have sem : ∀ w, denMF E den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔ MSem den tag l w :=
      fun w => denMF_leaf ef.optBase sl g w
    obtain ⟨e, run⟩ := init_total ef.mopsE ef.mdopsE ef.jopsU [] g.plain (fun e me => (sl.1 e me).2) (negs := []) (by simp)
    have run : Elixir.Module.Types.Descr.«map_line_empty?/4» (D (n + 6)) tag (fieldsTerm l) .nil (.map []) =
        .ok (boolAtom e) := run (n + 6) (by omega)
    cases e
    · have ne : ∃ w, MSem den tag l w := Classical.byContradiction fun none => by
        have := run.symm.trans (init_val ef.mopsE ef.mdopsE ef.msemZS ef.jopsU ef.jsemZ (m := n + 6) (by omega) rfl g sl
          (negs := []) (by simp) fun w hw => absurd ⟨w, hw⟩ none)
        simp [boolAtom] at this
      obtain ⟨w₀, h₀⟩ := ne
      have hl : ∀ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], MLine E L ∧ ∃ w, InMLine den L w := by
        intro L mL
        rw [List.mem_singleton] at mL; subst mL
        exact ⟨⟨tag, l, [], rfl, g, sl, by simp⟩, w₀, inMLine_iff.mpr ⟨h₀, fun N mN => by simp at mN⟩⟩
      have inB : ∀ w, denMF E den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔
          ∃ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], InMLine den L w := fun w => by
        rw [sem]
        simp only [List.mem_singleton, exists_eq_left]
        exact ⟨fun h => inMLine_iff.mpr ⟨h, fun N mN => by simp at mN⟩, fun h => (inMLine_iff.mp h).1⟩
      have hneg : ∀ N, neg = .map N → (∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧ ∃ ks : List String,
          Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N)
            (.tuple #[.integer k, tag, fieldsTerm l]) = .ok (Term.list (ks.map Term.atom)) ∧
          (∀ s ∈ ks, mapLookup N (.atom s) = none) ∧ ∀ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], ∀ s,
            LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks := by
        intro N eN
        obtain ⟨ks, hR, hks, litsQ⟩ := negInfo N eN
        have names : ∀ s ∈ keyStrs l, mapLookup N (.atom s) ≠ none ∨ s ∈ ks := by
          rcases fb with ⟨k', e'⟩ | wb
          · intro s ms
            obtain ⟨-, -, e₃⟩ := tuple3_inj e'
            have : l = [] := fieldsTerm_inj (l' := []) e₃
            subst this; simp [keyStrs] at ms
          · exact (Bdd.leaf_iff.mp (litsQ wb)).2 k tag l rfl
        refine ⟨hNa N eN, ks, hR, hks, fun L mL s ⟨tag', l', negs', e', h⟩ => ?_⟩
        rw [List.mem_singleton] at mL; subst mL
        obtain ⟨-, e₂, e₃⟩ := tuple3_inj e'
        rw [← fieldsTerm_inj e₂] at h
        rcases h with h | ⟨N', mN', -⟩
        · exact names s h
        · rw [← list_inj e₃] at mN'; simp at mN'
      obtain ⟨T, Y, er, f, rY, Dm, mDm, hY⟩ := upd_dnf_del (st := st) ef mz hn hmd (.tuple #[.integer k, tag, fieldsTerm l])
        fb _ hl (by simp) inB ok nr hneg
      rw [conv inB] at hY mDm
      refine ⟨_, ?_, Or.inr ⟨T, Y, er, f, rfl, ⟨w₀, (sem w₀).mpr h₀⟩, Dm, mDm, hY⟩⟩
      unfold Elixir.Module.Types.Descr.«map_update_static/5»
      simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
        Elixir.Module.Types.Descr.«map_line_empty?/3», run, Lynx.Term.isMember, boolAtom]
      simpa [Term.list, boolAtom] using rY
    · refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun w => ?_⟩⟩
      · unfold Elixir.Module.Types.Descr.«map_update_static/5»
        simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
          Elixir.Module.Types.Descr.«map_line_empty?/3», run, Lynx.Term.isMember, boolAtom]
      · cases h : denMF E den (.tuple #[.integer k, tag, fieldsTerm l]) w
        · rfl
        · obtain ⟨N', mN, -⟩ := init_sound ef.mopsE ef.mdopsE ef.msemZS.soundS ef.jopsU (m := n + 6) (by omega) rfl g sl
            (negs := []) (by simp) run w ((sem w).mp h)
          simp at mN
  · have wb : Bdd (MLit E) b := by
      rcases fb with ⟨k, rfl⟩ | wb
      · exact absurd ⟨_, _, _, rfl⟩ three
      · exact wb
    obtain ⟨lines, rl, hl, sl⟩ := dnf_neg_map (den := den) ef.mopsE ef.mdopsE ef.msemZS ef.jopsU ef.jsemZ rfl wb
    have rl := rl (n + 6) (by omega)
    have inB : ∀ w, denMF E den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w := fun w => by
      rw [denMF_bdd wb]; exact sl w
    have hneg : ∀ N, neg = .map N → (∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧ ∃ ks : List String,
        Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) b =
          .ok (Term.list (ks.map Term.atom)) ∧ (∀ s ∈ ks, mapLookup N (.atom s) = none) ∧
        ∀ L ∈ lines, ∀ s, LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks := by
      intro N eN
      obtain ⟨ks, hR, hks, litsQ⟩ := negInfo N eN
      obtain ⟨lines', rl', nl'⟩ := dnf_neg_names (den := den) ef.mopsE ef.mdopsE ef.msemZS ef.jopsU ef.jsemZ rfl
        (m := n + 6) (by omega) _ (litsQ wb)
      have e : lines' = lines := list_inj (Except.ok.inj (rl'.symm.trans rl))
      subst e
      exact ⟨hNa N eN, ks, hR, hks, nl'⟩
    cases lines with
    | nil =>
      refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun w => ?_⟩⟩
      · unfold Elixir.Module.Types.Descr.«map_update_static/5»
        rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
        · simp [getMapKeys_single, hb, rl, Term.list]
        · simp [getMapKeys_single, hb, rl, Term.list]
        · exact absurd ⟨_, _, _, rfl⟩ three
        · simp [getMapKeys_single, hb, rl, Term.list]
      · cases h : denMF E den b w
        · rfl
        · simpa using (inB w).mp h
    | cons L rest =>
      obtain ⟨T, Y, er, f, rY, Dm, mDm, hY⟩ := upd_dnf_del (st := st) ef mz hn hmd b fb (L :: rest) hl (by simp) inB ok nr
        hneg
      rw [conv inB] at hY mDm
      obtain ⟨w₀, h₀⟩ := (hl L List.mem_cons_self).2
      refine ⟨_, ?_, Or.inr ⟨T, Y, er, f, rfl, ⟨w₀, (inB w₀).mpr ⟨L, List.mem_cons_self, h₀⟩⟩, Dm, mDm, hY⟩⟩
      unfold Elixir.Module.Types.Descr.«map_update_static/5»
      rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
      · simpa [getMapKeys_single, hb, rl, Term.list] using rY
      · simpa [getMapKeys_single, hb, rl, Term.list] using rY
      · exact absurd ⟨_, _, _, rfl⟩ three
      · simpa [getMapKeys_single, hb, rl, Term.list] using rY


end



end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {V : Type} {den : Term → V → Prop}

/-! Monotonicity of the maps of `map_update/5` deleting a key. -/

/-- A deletion puts no value. -/
theorem newF_del_some (nn : ∀ x, ¬den (.map []) x) {md : String} {O : Option V → Prop} (x : V) :
    ¬NewF den (.map []) Bool.true md O (some x) := by
  unfold NewF
  intro h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · rcases h with ⟨h, -⟩ | ⟨y, e, hy⟩
    · cases h
    · cases e; exact nn _ hy
  · rcases h with ⟨-, ⟨h, -⟩ | ⟨y, e, hy⟩⟩ | ⟨-, h⟩
    · cases h
    · cases e; exact nn _ hy
    · cases h

theorem newDomS_del (nn : ∀ x, ¬den (.map []) x) {M : MW V → Prop} {md d : String} {x : V} :
    ¬NewDomS den M (.map []) md d x := fun h => nn x h.1

/-- Whether a deletion's updates hold old values or new ones only depends on the old ones. -/
theorem updHasS_del (nn : ∀ x, ¬den (.map []) x) {M : MW V → Prop} {S : List String} {md : String}
    {Ds : List String} {A : Prop → Prop → Prop} :
    UpdHasS den M S (.map []) Bool.true md Ds A ↔ UpdHasS den M S (.map []) Bool.true md Ds (fun o _ => A o False) := by
  have n₁ : ∀ s, (∃ x, NewF den (.map []) Bool.true md (Old M (.atom s)) (some x)) = False := fun s =>
    propext ⟨fun ⟨x, h⟩ => newF_del_some nn x h, False.elim⟩
  have n₂ : ∀ d, (∃ x, NewDomS den M (.map []) md d x) = False := fun d =>
    propext ⟨fun ⟨x, h⟩ => newDomS_del nn h, False.elim⟩
  unfold UpdHasS
  simp only [n₁, n₂]

/-- Not keeping, a deletion's box is never present. -/
theorem presentS_del (nn : ∀ x, ¬den (.map []) x) {M : MW V → Prop} {S : List String} {md : String}
    {Ds : List String} (hk : md ≠ "keep") : ¬PresentS den M S (.map []) Bool.true md Ds := by
  intro h
  have := (updHasS_del nn).mp (h.2 hk)
  rcases this with ⟨_, _, h'⟩ | ⟨_, _, _, _, h'⟩ <;> exact h'

theorem delAt_mono {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {md a : String} {w : MW V}
    (h : DelAt M₁ md a w) : DelAt M₂ md a w :=
  ⟨h.1, h.2.imp (fun ⟨x, hx⟩ => ⟨x, hM _ hx⟩) fun ⟨hr, hw⟩ => ⟨hr, hM _ hw⟩⟩

theorem wres_mono_del (nn : ∀ x, ¬den (.map []) x) {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {md : String}
    {Ds₁ Ds₂ : List String} (hD : ∀ d ∈ Ds₁, d ∈ Ds₂) {w : MW V} (h : WRes den M₁ (.map []) md Ds₁ w) :
    WRes den M₂ (.map []) md Ds₂ w := by
  obtain ⟨hs, -⟩ := h
  refine ⟨fun F => ?_, fun ⟨x, hx⟩ => absurd hx (nn x)⟩
  obtain ⟨u, hu, hr, a⟩ := hs F
  exact ⟨u, hM u hu, fun r => let ⟨d, md', hk⟩ := hr r; ⟨d, hD d md', hk⟩, agreeP_mono hD (fun d x h => h) a⟩

/-- The box of a deletion is monotone in the type, the atoms of the key type and the kinds. -/
theorem boxSem_mono_del (nn : ∀ x, ¬den (.map []) x) {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u)
    {S₁ S₂ : List String} (hS : ∀ s, s ∈ S₂ → s ∈ S₁) {md : String} {Ds₁ Ds₂ : List String}
    (hD : ∀ d ∈ Ds₁, d ∈ Ds₂) {w : MW V}
    (h : BoxSem den M₁ S₁ (.map []) Bool.true md Ds₁ w) : BoxSem den M₂ S₂ (.map []) Bool.true md Ds₂ w := by
  have hv : ∀ x, den (.map []) x → den (.map []) x := fun _ h => h
  obtain ⟨pre₁, hs₁, hn₁⟩ := h
  have pre₂ := updHasS_mono hM hS hv hD (A₁ := fun _ _ => True) (A₂ := fun _ _ => True) (fun _ _ _ _ _ _ h => h) pre₁
  have rs : ∀ s, RS den M₂ S₂ (.map []) Bool.true md Ds₂ s → RS den M₁ S₁ (.map []) Bool.true md Ds₁ s := by
    rintro s ⟨hr, nd, hk, uq⟩
    have nd₁ : ∀ d ∈ Ds₁, d ≠ "atom" → ¬DomNES den M₁ (.map []) Bool.true md d := fun d md' da h' =>
      nd d (hD d md') da (domNES_mono hM hv h')
    rcases pre₁ with ⟨s', hk', -⟩ | ⟨d, md', da, hne, -⟩
    · have := uq s' (keyNES_mono hM hS hv hk')
      subst this
      exact ⟨hr, nd₁, hk', fun s'' h'' => uq s'' (keyNES_mono hM hS hv h'')⟩
    · exact absurd hne (nd₁ d md' da)
  -- Old values of a key or kind of the box.
  have olds : UpdHasS den M₁ S₁ (.map []) Bool.true md Ds₁ (fun o _ => o) →
      UpdHasS den M₂ S₂ (.map []) Bool.true md Ds₂ (fun o _ => o) := fun h =>
    updHasS_mono hM hS hv hD (A₁ := fun o _ => o) (A₂ := fun o _ => o) (fun _ _ _ _ ho _ h => ho h) h
  refine ⟨pre₂, fun hs₂ => ?_, fun ns₂ => ?_⟩
  · have hs₁' : SameS den M₁ S₁ (.map []) Bool.true md Ds₁ := ⟨hs₂.1, fun h' => hs₂.2 (updHasS_mono hM hS hv hD
      (A₁ := fun o n => o ∨ n) (A₂ := fun o n => o ∨ n) (fun _ _ _ _ ho hn h => h.imp ho hn) h')⟩
    exact hM w (hs₁ hs₁')
  -- A present box: only when keeping, and then the type lacks the empty map, as does the box of the smaller one.
  have pres : PresentS den M₂ S₂ (.map []) Bool.true md Ds₂ → md = "keep" ∧ ¬M₂ wNone ∧
      PresentS den M₁ S₁ (.map []) Bool.true md Ds₁ := fun hp => by
    by_cases hk : md = "keep"
    · obtain ⟨nl, n0⟩ := hp.1 hk
      refine ⟨hk, n0, fun _ => ⟨fun h' => nl ?_, fun h0 => n0 (hM _ h0)⟩, fun h' => absurd hk h'⟩
      exact (updHasS_del nn).mpr (by
        have := olds (by
          have := (updHasS_del nn).mp h'
          exact updHasS_mono (fun u h => h) (fun s h => h) hv (fun d h => h) (A₁ := fun o _ => o ∧ ¬False)
            (A₂ := fun o _ => o) (fun _ _ _ _ ho _ h => ho h.1) this)
        exact updHasS_mono (fun u h => h) (fun s h => h) hv (fun d h => h) (A₁ := fun o _ => o)
          (A₂ := fun o _ => o ∧ ¬False) (fun _ _ _ _ ho _ h => ⟨ho h, id⟩) this)
    · exact absurd hp (presentS_del nn hk)
  by_cases sm₁ : SameS den M₁ S₁ (.map []) Bool.true md Ds₁
  · have wM := hM w (hs₁ sm₁)
    have hk : md = "keep" := sm₁.1
    refine ⟨⟨fun s => ?_, fun k i => ?_⟩, fun hp => ⟨fun hc => absurd hc.1 (by simp), fun _ => ?_⟩⟩
    · by_cases sS : s ∈ S₂
      · exact Or.inl ⟨sS, w, wM, rfl⟩
      · refine Or.inr ⟨sS, Or.inl ⟨fun r => ?_, w, wM, rfl⟩⟩
        have := r.1; rw [hk] at this; simp at this
    · cases e : w (.dom k i) with
      | none => exact Or.inl rfl
      | some x => exact Or.inr ⟨x, rfl, Or.inl ⟨w, k, i, wM, rfl, e⟩⟩
    · rintro rfl; exact (pres hp).2.1 wM
  obtain ⟨⟨ha, hd⟩, hq⟩ := hn₁ sm₁
  refine ⟨⟨fun s => ?_, fun k i => ?_⟩, fun hp => ⟨fun hc => absurd hc.1 (by simp), fun _ => ?_⟩⟩
  · rcases ha s with ⟨sS1, h⟩ | ⟨nS1, ⟨nr, h⟩ | h⟩
    · by_cases sS : s ∈ S₂
      · exact Or.inl ⟨sS, old_mono hM h⟩
      · exact Or.inr ⟨sS, Or.inl ⟨fun r => (rs s r).2.2.1.1 sS1, old_mono hM h⟩⟩
    · exact Or.inr ⟨fun m => nS1 (hS s m), Or.inl ⟨fun r => nr (rs s r), old_mono hM h⟩⟩
    · exact Or.inr ⟨fun m => nS1 (hS s m), Or.inr (newF_mono hv (fun _ => old_mono hM) h)⟩
  · rcases hd k i with h | ⟨x, h, hx | ⟨dk, hx⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, h, Or.inl (kindVal_mono hM hx)⟩
    · exact Or.inr ⟨x, h, Or.inr ⟨hD _ dk, newDomS_mono hM hv hx⟩⟩
  · exact (hq (pres hp).2.2).2 fun c => absurd c.1 (by simp)

/-- A deletion at a named atom of the key type gives maps of the box. -/
theorem del_box (nn : ∀ x, ¬den (.map []) x) {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {md : String}
    (hmd : Mode md) {S : List String} {Ds : List String} {a : String} (ha : a ∉ S) {w : MW V}
    (h : DelAt M₁ md a w) : BoxSem den M₂ S (.map []) Bool.true md Ds w := by
  obtain ⟨wa, h⟩ := h
  -- The key's old field and its update.
  have keyA : KeyNES den M₂ S (.map []) Bool.true md a := by
    refine ⟨ha, none, ?_⟩
    rcases h with ⟨y, hy⟩ | ⟨hr, hw⟩
    · exact Or.inl ⟨⟨y, _, hM _ hy, by simp [setK]⟩, Or.inl ⟨rfl, rfl⟩⟩
    · refine Or.inr ⟨⟨w, hM _ hw, wa⟩, ?_⟩
      rcases hmd with rfl | rfl | rfl
      · exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hr
  have notR : ∀ s, s ≠ a → ¬RS den M₂ S (.map []) Bool.true md Ds s := fun s ne r => ne (r.2.2.2 a keyA).symm
  refine ⟨Or.inl ⟨a, keyA, trivial⟩, fun hs => ?_, fun ns => ?_⟩
  · rcases h with ⟨y, hy⟩ | ⟨-, hw⟩
    · exact absurd (Or.inl ⟨a, keyA, Or.inl ⟨y, _, hM _ hy, by simp [setK]⟩⟩) hs.2
    · exact hM _ hw
  rcases h with ⟨y, hy⟩ | ⟨hr, hw⟩
  · -- The key held a value.
    have u₀ := hM _ hy
    refine ⟨⟨fun s => ?_, fun k i => ?_⟩, fun hp => ⟨fun hc => absurd hc.1 (by simp), fun _ => ?_⟩⟩
    · by_cases sa : s = a
      · subst sa
        refine Or.inr ⟨ha, Or.inr ?_⟩
        rw [wa]
        exact Or.inl ⟨⟨y, _, u₀, by simp [setK]⟩, Or.inl ⟨rfl, rfl⟩⟩
      · have ew : w (.atom s) = setK a (some y) w (.atom s) := by simp [setK, sa]
        by_cases sS : s ∈ S
        · exact Or.inl ⟨sS, _, u₀, ew.symm⟩
        · exact Or.inr ⟨sS, Or.inl ⟨notR s sa, _, u₀, ew.symm⟩⟩
    · cases e' : w (.dom k i) with
      | none => exact Or.inl rfl
      | some z => exact Or.inr ⟨z, rfl, Or.inl ⟨_, k, i, u₀, rfl, by simp [setK, e']⟩⟩
    · -- A present box keeps no key with old values.
      by_cases hk : md = "keep"
      · exact absurd ((updHasS_del nn).mpr (Or.inl ⟨a, keyA, ⟨y, _, u₀, by simp [setK]⟩, id⟩)) (hp.1 hk).1
      · exact absurd hp (presentS_del nn hk)
  · -- Not rejecting, a map lacking the key.
    have wM := hM _ hw
    refine ⟨⟨fun s => ?_, fun k i => ?_⟩, fun hp => ⟨fun hc => absurd hc.1 (by simp), fun _ => ?_⟩⟩
    · by_cases sS : s ∈ S
      · exact Or.inl ⟨sS, w, wM, rfl⟩
      · exact Or.inr ⟨sS, Or.inl ⟨fun r => hr r.1, w, wM, rfl⟩⟩
    · cases e' : w (.dom k i) with
      | none => exact Or.inl rfl
      | some z => exact Or.inr ⟨z, rfl, Or.inl ⟨w, k, i, wM, rfl, e'⟩⟩
    · by_cases hk : md = "keep"
      · rintro rfl; exact (hp.1 hk).2 wM
      · exact absurd hp (presentS_del nn hk)

/-- Not keeping, with every kind in the box: the widened kinds of a deletion give maps of the box. -/
theorem widen_box_del (nn : ∀ x, ¬den (.map []) x) {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {md : String}
    (hmd : Mode md) (hk : md ≠ "keep") {S Ws Ds : List String} (hA : "atom" ∉ Ws) (neW : Ws ≠ [])
    (hD : ∀ d ∈ Ws, d ∈ Ds) {w : MW V}
    (h : WRes den M₁ (.map []) md Ws w) : BoxSem den M₂ S (.map []) Bool.true md Ds w := by
  obtain ⟨hs, -⟩ := h
  obtain ⟨u₀, hu₀, hr₀, a₀⟩ := hs []
  -- An updated kind other than atoms.
  obtain ⟨d₀, md₀, dne⟩ : ∃ d₀ ∈ Ws, DomNES den M₂ (.map []) Bool.true md d₀ := by
    rcases hmd with rfl | rfl | rfl
    · obtain ⟨d₀, md₀⟩ := List.exists_mem_of_ne_nil Ws neW
      exact ⟨d₀, md₀, Or.inr ⟨Or.inl rfl, Or.inl rfl⟩⟩
    · exact absurd rfl hk
    · obtain ⟨d₀, md₀, hk₀⟩ := hr₀ rfl
      have da : d₀ ≠ "atom" := fun e => hA (e ▸ md₀)
      exact ⟨d₀, md₀, Or.inr ⟨Or.inr ⟨fun e => absurd e da, fun _ => ⟨u₀, hM _ hu₀, hk₀⟩⟩, Or.inl rfl⟩⟩
  have da : d₀ ≠ "atom" := fun e => hA (e ▸ md₀)
  refine ⟨Or.inr ⟨d₀, hD d₀ md₀, da, dne, trivial⟩, fun hs' => absurd hs'.1 hk, fun _ => ?_⟩
  refine ⟨⟨fun s => ?_, fun k i => ?_⟩, fun hp => absurd hp (presentS_del nn hk)⟩
  · by_cases sS : s ∈ S
    · exact Or.inl ⟨sS, u₀, hM _ hu₀, (a₀.1 s).symm⟩
    · exact Or.inr ⟨sS, Or.inl ⟨fun r => r.2.1 d₀ (hD d₀ md₀) da dne, u₀, hM _ hu₀, (a₀.1 s).symm⟩⟩
  · obtain ⟨u, hu, -, a⟩ := hs [.dom k i]
    have kv : ∀ o, o = u (.dom k i) → w (.dom k i) = o → w (.dom k i) = none ∨ ∃ x, w (.dom k i) = some x ∧
        (KindVal M₂ (domKind k) x ∨ (domKind k ∈ Ds ∧ NewDomS den M₂ (.map []) md (domKind k) x)) := by
      intro o eo ew
      subst eo
      cases e' : u (.dom k i) with
      | none => exact Or.inl (ew.trans e')
      | some z => exact Or.inr ⟨z, ew.trans e', Or.inl ⟨u, k, i, hM _ hu, rfl, e'⟩⟩
    by_cases dk : domKind k ∈ Ws
    · rcases a.2.2 k i (List.mem_singleton_self _) dk with e | e | ⟨x, e, hx, -⟩
      · exact Or.inl e
      · exact kv _ rfl e
      · exact absurd hx (nn x)
    · exact kv _ rfl (a.2.1 k i dk)

/-- `map_update/5` deleting a key is monotone in the type and the keys. -/
theorem del_mono (nn : ∀ x, ¬den (.map []) x) {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {md : String}
    (hmd : Mode md) {rs₁ rs₂ Ds₁ Ds₂ Dm₁ Dm₂ : List String} {neg₁ neg₂ : Term}
    (ok₁ : SplitOk (rs₁.map Term.atom) neg₁ (Ds₁.map Term.atom)) (ok₂ : SplitOk (rs₂.map Term.atom) neg₂ (Ds₂.map Term.atom))
    (nr₂ : ∀ N, neg₂ = .map N → rs₂ = [])
    (hK : ∀ κ, SplitKey (rs₁.map Term.atom) neg₁ (Ds₁.map Term.atom) κ →
      SplitKey (rs₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    (hDm₁ : ∀ d, d ∈ Dm₁ ↔ d ∈ Ds₁ ∧ (md ≠ "reject" ∨ KindHeld M₁ d))
    (hDm₂ : ∀ d, d ∈ Dm₂ ↔ d ∈ Ds₂ ∧ (md ≠ "reject" ∨ KindHeld M₂ d)) {w : MW V}
    (h : UpdSemD den M₁ rs₁ neg₁ Dm₁ md w) : UpdSemD den M₂ rs₂ neg₂ Dm₂ md w := by
  classical
  have hD₁ : ∀ s ∈ Ds₁, s ∈ domainKinds := fun s ms => by
    obtain ⟨s', ms', e⟩ := ok₁.hds _ (List.mem_map_of_mem ms); cases e; exact ms'
  -- The kinds of the small split are kinds of the large one.
  have dsub : ∀ d ∈ Ds₁, d ∈ Ds₂ := by
    intro d md
    by_cases da : d = "atom"
    · subst da
      obtain ⟨N₁, e₁⟩ := ok₁.hatom.mp (List.mem_map_of_mem md)
      subst e₁
      obtain ⟨c, hc⟩ := fresh_str (keyStrs N₁ ++ rs₂)
      have k₂ := hK (.atom c) (Or.inr ⟨N₁, rfl, lookup_fresh' fun m => hc (List.mem_append_left _ m)⟩)
      rcases k₂ with m | ⟨N₂, e₂, -⟩
      · obtain ⟨c', mc', e⟩ := List.mem_map.mp m
        cases e; exact absurd (List.mem_append_right _ mc') hc
      · have := ok₂.hatom.mpr ⟨N₂, e₂⟩
        obtain ⟨s, ms, e⟩ := List.mem_map.mp this; cases e; exact ms
    · obtain ⟨k, rfl⟩ := domKind_of (hD₁ _ md) da
      have := hK (.dom k 0) (List.mem_map_of_mem md)
      obtain ⟨s, ms, e⟩ := List.mem_map.mp this; cases e; exact ms
  have dmsub : ∀ d ∈ Dm₁, d ∈ Dm₂ := fun d m => by
    obtain ⟨md, h'⟩ := (hDm₁ d).mp m
    exact (hDm₂ d).mpr ⟨dsub d md, h'.imp id (kindHeld_mono hM)⟩
  have fullM : FullK Dm₁ → FullK Dm₂ := fun f d m => dmsub d (f d m)
  have filt : ∀ (p : String → Bool) d, d ∈ Dm₁.filter p → d ∈ Dm₂.filter p := fun p d m => by
    rw [List.mem_filter] at m ⊢; exact ⟨dmsub d m.1, m.2⟩
  -- The atoms of the small split are atoms of the large one.
  have named : ∀ a ∈ rs₁, (neg₂ = .atom "nil" → a ∈ rs₂) ∧ ∀ N₂, neg₂ = .map N₂ → a ∉ setStrs N₂ := by
    intro a ma
    have k₂ := hK (.atom a) (Or.inl (List.mem_map_of_mem ma))
    refine ⟨fun e => ?_, fun N₂ e => ?_⟩
    · rcases k₂ with m | ⟨N, e', -⟩
      · obtain ⟨a', ma', e⟩ := List.mem_map.mp m; cases e; exact ma'
      · rw [e] at e'; cases e'
    · rcases k₂ with m | ⟨N, e', hN⟩
      · rw [nr₂ N₂ e] at m; simp at m
      · rw [e] at e'; cases e'; exact fun m => setStrs_mem.mp m hN
  rcases h with ⟨rfl, hn | ⟨dne, hw⟩⟩ | ⟨N₁, rfl, h⟩
  · -- An atom of the small split.
    obtain ⟨a, ma, ha⟩ := hn
    rcases ok₂.hneg with rfl | ⟨N₂, rfl⟩
    · exact Or.inl ⟨rfl, Or.inl ⟨a, (named a ma).1 rfl, delAt_mono hM ha⟩⟩
    · have hb := fun Ds => del_box (Ds := Ds) nn hM hmd ((named a ma).2 N₂ rfl) ha
      by_cases f : md ≠ "keep" ∧ FullK Dm₂
      · exact Or.inr ⟨N₂, rfl, Or.inl ⟨f.1, f.2, hb Dm₂⟩⟩
      · exact Or.inr ⟨N₂, rfl, Or.inr ⟨f, Or.inl (hb _)⟩⟩
  · -- The widened kinds of the small split.
    have nA : "atom" ∉ Dm₁ := fun m => by
      obtain ⟨N, e⟩ := ok₁.hatom.mp (List.mem_map_of_mem ((hDm₁ _).mp m).1); cases e
    rcases ok₂.hneg with rfl | ⟨N₂, rfl⟩
    · refine Or.inl ⟨rfl, Or.inr ⟨fun e => dne ?_, wres_mono_del nn hM dmsub hw⟩⟩
      cases Dm₁ with
      | nil => rfl
      | cons d _ => have := dmsub d List.mem_cons_self; rw [e] at this; cases this
    · by_cases f : md ≠ "keep" ∧ FullK Dm₂
      · obtain ⟨kf, full⟩ := f
        exact Or.inr ⟨N₂, rfl, Or.inl ⟨kf, full, widen_box_del nn hM hmd kf nA dne dmsub hw⟩⟩
      · refine Or.inr ⟨N₂, rfl, Or.inr ⟨f, Or.inr ⟨fun e => dne ?_, wres_mono_del nn hM (fun d m => ?_) hw⟩⟩⟩
        · cases Dm₁ with
          | nil => rfl
          | cons d _ =>
            have := filt (fun x => decide (x ≠ "atom")) d (by
              simp only [List.mem_filter, List.mem_cons_self, true_and, decide_eq_true_eq]
              exact fun e' => nA (e' ▸ List.mem_cons_self))
            rw [e] at this; cases this
        · exact filt (fun x => decide (x ≠ "atom")) d (List.mem_filter.mpr ⟨m, by
            simp only [decide_eq_true_eq]; exact fun e' => nA (e' ▸ m)⟩)
  · -- The box and the widened kinds of a negated set.
    have at₁ : "atom" ∈ Ds₁ := by
      have := ok₁.hatom.mpr ⟨N₁, rfl⟩
      obtain ⟨s, ms, e⟩ := List.mem_map.mp this; cases e; exact ms
    obtain ⟨N₂, e₂⟩ : ∃ N₂, neg₂ = .map N₂ := ok₂.hatom.mp (List.mem_map_of_mem (dsub _ at₁))
    subst e₂
    have hS : ∀ s, s ∈ setStrs N₂ → s ∈ setStrs N₁ := fun s m => Classical.byContradiction fun nm => by
      have hN₁ : mapLookup N₁ (.atom s) = none := by
        cases e : mapLookup N₁ (.atom s) with
        | none => rfl
        | some _ => exact absurd (setStrs_mem.mpr (by rw [e]; simp)) nm
      have k₂ := hK (.atom s) (Or.inr ⟨N₁, rfl, hN₁⟩)
      rcases k₂ with m' | ⟨N, e, hN⟩
      · rw [nr₂ N₂ rfl] at m'; simp at m'
      · cases e; exact setStrs_mem.mp m hN
    have bm := fun {Ds₁' Ds₂' : List String} (hD : ∀ d ∈ Ds₁', d ∈ Ds₂') {w : MW V}
      (h : BoxSem den M₁ (setStrs N₁) (.map []) Bool.true md Ds₁' w) =>
      boxSem_mono_del nn hM hS hD h
    rcases h with ⟨kf, full, hb⟩ | ⟨nf, hb | ⟨wne, hw⟩⟩
    · exact Or.inr ⟨N₂, rfl, Or.inl ⟨kf, fullM full, bm dmsub hb⟩⟩
    · by_cases f : md ≠ "keep" ∧ FullK Dm₂
      · exact Or.inr ⟨N₂, rfl, Or.inl ⟨f.1, f.2, bm (fun d m => dmsub d (List.mem_filter.mp m).1) hb⟩⟩
      · exact Or.inr ⟨N₂, rfl, Or.inr ⟨f, Or.inl (bm (filt _) hb)⟩⟩
    · have nA : "atom" ∉ Dm₁.filter (· ≠ "atom") := fun m => by simpa using (List.mem_filter.mp m).2
      by_cases f : md ≠ "keep" ∧ FullK Dm₂
      · obtain ⟨kf, full⟩ := f
        exact Or.inr ⟨N₂, rfl, Or.inl ⟨kf, full, widen_box_del nn hM hmd kf nA wne
          (fun d m => dmsub d (List.mem_filter.mp m).1) hw⟩⟩
      · refine Or.inr ⟨N₂, rfl, Or.inr ⟨f, Or.inr ⟨fun e => wne ?_, wres_mono_del nn hM (filt _) hw⟩⟩⟩
        cases h' : Dm₁.filter (· ≠ "atom") with
        | nil => rfl
        | cons d _ =>
          have := filt _ d (by rw [h']; exact List.mem_cons_self)
          rw [e] at this; cases this

end

end Elixir.STTDescrProofsTest.Nest


namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-! Whether `map_update/5` finds the keys it updates, and the domains it reports missing. -/

/-- `++/2` of a list and any term. -/
theorem append_any (a : List Term) (b : Term) :
    Erlang.erlang.«++/2» (Term.list a) b = .ok (a.foldr Term.cons b) := by
  induction a with
  | nil => simp [Erlang.erlang.«++/2»]
  | cons h t ih => simp [Erlang.erlang.«++/2»] at ih ⊢; simp [ih]

/-- The type `domain_key_to_descr/1` gives a kind of keys. -/
def domDescr (s : String) : Term :=
  match Elixir.Module.Types.Descr.«domain_key_to_descr/1» (.atom s) with
  | .ok y => y
  | .error _ => .nil

/-- The error of a missing domain. -/
def bdErr : Term → Term
  | .atom s => .tuple #[.atom "baddomain", domDescr s]
  | _ => .nil

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4)) (obT : OptBase Ty V den K)
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a) (subB : ∀ {a}, B a → Ty a)
  (sub : ∀ {i a}, F i a → Ty a) (ops : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K S)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
  (resp : ∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → den e' v → den e v)
include ob mz obT mono inB subB sub ops cv resp


omit mz subB cv resp in
/-- `map_update_get_domains/5` finds a domain some line holds, or the atom domain when the callback finds a named atom
key, and reports the domains no line holds missing; the values climb one level per domain above the lines. -/
theorem upd_found {n : Nat} (hn : K + 4 ≤ n) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L) (cb : Term) (c : Bool) (hc : (D (n + 3)).pure cb #[] = .ok (boolAtom c))
    (Ds : List String) {acc : Term} {j : Nat} (ha : F j acc) (hlj : lines.length ≤ j) (hj : j + Ds.length ≤ M) :
    ∃ (f : Bool) (val mis : List Term) (T : Term),
      Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 4)) (Term.list lines) (Term.list (Ds.map Term.atom))
        acc (.atom "true") cb = .ok (.tuple #[boolAtom f, Term.list val, Term.list mis, T]) ∧ F (j + Ds.length) T ∧
      (f = Bool.true ↔ (∃ s ∈ Ds, ∃ L ∈ lines, ∃ x, LineTag den L s x) ∨ ("atom" ∈ Ds ∧ c = Bool.true)) ∧
      ∀ d, d ∈ mis ↔ ∃ s ∈ Ds, d = .atom s ∧ ¬∃ L ∈ lines, ∃ x, LineTag den L s x := by
  obtain ⟨r, ⟨f, val, mis, T, rfl, hT, fD, mD⟩, run⟩ := foldl_rel_atB (m := n + 4) "Elixir.Module.Types.Descr"
    "-map_update_get_domains/5-fun-0-" #[Term.list lines, .atom "true", cb]
    (fun pre a => ∃ (f : Bool) (val mis : List Term) (T : Term), a = .tuple #[boolAtom f, Term.list val, Term.list mis, T] ∧
      F (j + pre.length) T ∧ (f = Bool.true ↔ (∃ s, .atom s ∈ pre ∧ ∃ L ∈ lines, ∃ x, LineTag den L s x) ∨
        (.atom "atom" ∈ pre ∧ c = Bool.true)) ∧
      (∀ d, d ∈ mis ↔ ∃ s, .atom s ∈ pre ∧ d = .atom s ∧ ¬∃ L ∈ lines, ∃ x, LineTag den L s x))
    (Ds.map Term.atom) (fun pre x a ⟨rst, ex⟩ ⟨f, val, mis, T, ea, hT, fD, mD⟩ => by
      subst ea
      have mx : x ∈ Ds.map Term.atom := by rw [← ex]; simp
      have len : pre.length + 1 + rst.length = Ds.length := by
        have := congrArg List.length ex; simp at this; omega
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp mx
      obtain ⟨g, rg, hg, sg⟩ := get_domain1 obT mono (F := F) (fun g s => inB (tagType_value ob.mopsE g s)) (inB ob.none)
        (fun i hi => ops [] i hi) lines hl (by omega) s
      have rg := rg (n + 3) (by omega)
      obtain ⟨b, rb, sb⟩ := obT.empty1 (m := n + 3) (by omega) (sub hg)
      obtain ⟨u, hu, ru, su⟩ := (ops [] (j + pre.length) (by omega)).opt_unionU hT (lvl_le mono (by omega) hg)
      have ru := ru (n + 3) (by omega)
      have hu' : F (j + (pre ++ [Term.atom s]).length) u := by simpa [Nat.add_assoc] using hu
      have hT' : F (j + (pre ++ [Term.atom s]).length) T := by simpa [Nat.add_assoc] using mono hT
      rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_get_domains/5-fun-0-/2».pure]
      simp only [Elixir.Module.Types.Descr.«-map_update_get_domains/5-fun-0-/5», rg, rb, Lynx.Except.ok_bind,
        Elixir.Module.Types.Descr.«opt_union/2», ru, Erlang.erlang.«==/2», equal_eq_decide]
      have heldI : b = Bool.false ↔ ∃ L ∈ lines, ∃ x, LineTag den L s x := by
        constructor
        · intro hb
          subst hb
          obtain ⟨x, hx⟩ : ∃ x, den g x := Classical.byContradiction fun h => by
            have := sb.mpr fun y hy => h ⟨y, hy⟩; cases this
          obtain ⟨L, mL, hL⟩ := (sg x).mp hx
          exact ⟨L, mL, x, hL⟩
        · rintro ⟨L, mL, x, hx⟩
          cases b
          · rfl
          · exact absurd ((sg x).mpr ⟨L, mL, hx⟩) (sb.mp rfl x)
      have memA : ∀ s', .atom s' ∈ pre ++ [Term.atom s] ↔ .atom s' ∈ pre ∨ s' = s := fun s' => by simp
      have fTrue : (∃ L ∈ lines, ∃ x, LineTag den L s x) → ((∃ s', .atom s' ∈ pre ++ [Term.atom s] ∧
          ∃ L ∈ lines, ∃ x, LineTag den L s' x) ∨ (.atom "atom" ∈ pre ++ [Term.atom s] ∧ c = Bool.true)) :=
        fun h => Or.inl ⟨s, by simp, h⟩
      have fSame : (¬∃ L ∈ lines, ∃ x, LineTag den L s x) → (s ≠ "atom" ∨ c = Bool.false) →
          ((f = Bool.true) ↔ ((∃ s', .atom s' ∈ pre ++ [Term.atom s] ∧ ∃ L ∈ lines, ∃ x, LineTag den L s' x) ∨
            (.atom "atom" ∈ pre ++ [Term.atom s] ∧ c = Bool.true))) := fun nh hc' => by
        rw [fD]
        constructor
        · rintro (⟨s', m', h⟩ | ⟨m', hc''⟩)
          · exact Or.inl ⟨s', by simp [m'], h⟩
          · exact Or.inr ⟨by simp [m'], hc''⟩
        · rintro (⟨s', m', h⟩ | ⟨m', hc''⟩)
          · rcases (memA s').mp m' with m' | rfl
            · exact Or.inl ⟨s', m', h⟩
            · exact absurd h nh
          · rcases (memA "atom").mp m' with m' | e
            · exact Or.inr ⟨m', hc''⟩
            · rcases hc' with h | h
              · exact absurd e.symm h
              · rw [h] at hc''; cases hc''
      have misAdd : (¬∃ L ∈ lines, ∃ x, LineTag den L s x) → ∀ d, d ∈ Term.atom s :: mis ↔
          ∃ s', .atom s' ∈ pre ++ [Term.atom s] ∧ d = .atom s' ∧ ¬∃ L ∈ lines, ∃ x, LineTag den L s' x := by
        intro nh d
        rw [List.mem_cons, mD]
        constructor
        · rintro (rfl | ⟨s', m', e, h⟩)
          · exact ⟨s, by simp, rfl, nh⟩
          · exact ⟨s', by simp [m'], e, h⟩
        · rintro ⟨s', m', rfl, h⟩
          rcases (memA s').mp m' with m' | rfl
          · exact Or.inr ⟨s', m', rfl, h⟩
          · exact Or.inl rfl
      have misKeep : (∃ L ∈ lines, ∃ x, LineTag den L s x) → ∀ d, d ∈ mis ↔
          ∃ s', .atom s' ∈ pre ++ [Term.atom s] ∧ d = .atom s' ∧ ¬∃ L ∈ lines, ∃ x, LineTag den L s' x := by
        intro hh d
        rw [mD]
        constructor
        · rintro ⟨s', m', e, h⟩
          exact ⟨s', by simp [m'], e, h⟩
        · rintro ⟨s', m', rfl, h⟩
          rcases (memA s').mp m' with m' | rfl
          · exact ⟨s', m', rfl, h⟩
          · exact absurd hh h
      by_cases sa : s = "atom"
      · subst sa
        cases b
        · refine ⟨_, ⟨Bool.true, .atom "atom" :: val, mis, u, rfl, hu', ⟨fun _ => fTrue (heldI.mp rfl), fun _ => rfl⟩,
            misKeep (heldI.mp rfl)⟩, ?_⟩
          simp [boolAtom, Lynx.Term.isMember, Term.list]
        · have nh : ¬∃ L ∈ lines, ∃ x, LineTag den L "atom" x := fun h => by have := heldI.mpr h; cases this
          cases c
          · refine ⟨_, ⟨f, val, .atom "atom" :: mis, T, rfl, hT', fSame nh (Or.inr rfl), misAdd nh⟩, ?_⟩
            simp [boolAtom, Term.list, hc, Erlang.erlang.«/=/2»]
          · refine ⟨_, ⟨Bool.true, val, .atom "atom" :: mis, T, rfl, hT',
              ⟨fun _ => Or.inr ⟨by simp, rfl⟩, fun _ => rfl⟩, misAdd nh⟩, ?_⟩
            simp [boolAtom, Term.list, hc, Erlang.erlang.«/=/2»]
      · have ne : Term.compare (Term.fuel (.atom s) (.atom "atom")) (.atom s) (.atom "atom") ≠ .eq := by
          rw [atoms_cmp]; exact fun e => sa (Std.compare_eq_iff_eq.mp e)
        cases b
        · refine ⟨_, ⟨Bool.true, .atom s :: val, mis, u, rfl, hu', ⟨fun _ => fTrue (heldI.mp rfl), fun _ => rfl⟩,
            misKeep (heldI.mp rfl)⟩, ?_⟩
          simp [boolAtom, Lynx.Term.isMember, Term.list, ne]
        · have nh : ¬∃ L ∈ lines, ∃ x, LineTag den L s x := fun h => by have := heldI.mpr h; cases this
          refine ⟨_, ⟨f, val, .atom s :: mis, T, rfl, hT', fSame nh (Or.inl sa), misAdd nh⟩, ?_⟩
          simp [boolAtom, Term.list, ne])
    (.tuple #[.atom "false", .nil, .nil, acc]) ⟨Bool.false, [], [], acc, rfl, by simpa using ha, by simp, by simp⟩
  refine ⟨f, val, mis, T, ?_, by simpa using hT, ?_, fun d => ?_⟩
  · simpa [Elixir.Module.Types.Descr.«map_update_get_domains/5», boolAtom, Term.list] using run
  · rw [fD]; simp
  · rw [mD]; simp

omit ob inB mz subB cv resp in
/-- `map_update_named_keys/8` for a constant, asking for the old values on a static type: the errors it adds are
`badkey` errors, and it finds a key when forcing, or when some map holds a value there and no map lacks it. -/
theorem named_flag {n : Nat} (hn : K + 4 ≤ n) (lines : List Term) (fld : Term) {md : String}
    (hmd : Mode md) (req st : Bool) (bd : Term) {cl : Nat}
    (hk : ∀ a, ∃ (ba : List Term) (Fo : Term), Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3))
      (Term.list lines) (.atom a) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) bd (.atom "true") =
        .ok (.tuple #[Term.list ba, Fo]) ∧ FieldValue (F cl) Fo ∧ ∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o) :
    ∀ (ks : List String) (T Bs : Term) (Er : List Term) (f : Bool) (j : Nat), F j T → cl ≤ j → j + ks.length ≤ M →
      ∃ (T' B' : Term) (extra : List Term) (f' : Bool),
        Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 4)) (.tuple #[T, Bs, Term.list Er, boolAtom f])
          (Term.list lines) (Term.list (ks.map Term.atom)) (.tuple #[.tuple #[.atom "constant", fld], .atom md])
          (boolAtom req) (boolAtom st) (.atom "true") bd =
          .ok (.tuple #[T', B', Term.list (extra ++ Er), boolAtom f']) ∧ F (j + ks.length) T' ∧
        (∀ e ∈ extra, ∃ a, e = .tuple #[.atom "badkey", .atom a]) ∧
        (f' = Bool.true ↔ f = Bool.true ∨ (md = "force" ∧ ks ≠ []) ∨
          ∃ a ∈ ks, (∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∧ (st = Bool.true → ¬∃ L ∈ lines, LongM den L a none)) := by
  have loop : ∀ (ks : List String) (T Bs : Term) (Er : List Term) (f : Bool) (j : Nat), F j T → cl ≤ j →
      j + ks.length ≤ M →
      ∃ (T' B' : Term) (extra : List Term) (f' : Bool),
        Erlang.lists.«foldl_1/3» (D (n + 4))
          (.function false "Elixir.Module.Types.Descr" "-map_update_named_keys/8-fun-0-" 2
            #[Term.list lines, .tuple #[.tuple #[.atom "constant", fld], .atom md], boolAtom req, boolAtom st, bd,
              .atom "true", boolAtom (decide (md = "force"))])
          (.tuple #[T, Bs, Term.list Er, boolAtom f]) (Term.list (ks.map Term.atom)) =
          .ok (.tuple #[T', B', Term.list (extra ++ Er), boolAtom f']) ∧ F (j + ks.length) T' ∧
        (∀ e ∈ extra, ∃ a, e = .tuple #[.atom "badkey", .atom a]) ∧
        (f' = Bool.true ↔ f = Bool.true ∨ (md = "force" ∧ ks ≠ []) ∨
          ∃ a ∈ ks, (∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∧ (st = Bool.true → ¬∃ L ∈ lines, LongM den L a none)) := by
    intro ks
    induction ks with
    | nil =>
      intro T Bs Er f j hT _ _
      exact ⟨T, Bs, [], f, by simp [Erlang.lists.«foldl_1/3», Term.list], by simpa using hT, by simp, by simp⟩
    | cons a rest ih =>
      intro T Bs Er f j hT hcj hj
      simp only [List.length_cons] at hj
      obtain ⟨ba, Fo, rb, hF, sF⟩ := hk a
      obtain ⟨t, o, rfl, ht⟩ := hF
      obtain ⟨e, re, se⟩ := obT.empty1 (m := n + 3) (by omega) (sub ht)
      obtain ⟨u, hu, ru, su⟩ := (ops [] j (by omega)).opt_unionU (lvl_le mono hcj ht) hT
      have ru := ru (n + 3) (by omega)
      have someE : (∃ L ∈ lines, ∃ x, LongM den L a (some x)) ↔ e = Bool.false := by
        constructor
        · rintro ⟨L, mL, x, hx⟩
          cases e
          · rfl
          · exact absurd ((sF (some x)).mpr ⟨L, mL, hx⟩ |> (fieldSem_mk.mp) |>.elim (fun h => by cases h.1)
              (fun ⟨y, ey, hy⟩ => by cases ey; exact hy)) (se.mp rfl x)
        · intro he
          subst he
          obtain ⟨x, hx⟩ : ∃ x, den t x := Classical.byContradiction fun h => by
            have := se.mpr fun y hy => h ⟨y, hy⟩; cases this
          obtain ⟨L, mL, hL⟩ := (sF (some x)).mp (fieldSem_mk.mpr (Or.inr ⟨x, rfl, hx⟩))
          exact ⟨L, mL, x, hL⟩
      have noneE : (∃ L ∈ lines, LongM den L a none) ↔ o = Bool.true := by
        rw [← sF, fieldSem_mk]; simp
      -- One step of the fold.
      let T₁ := if md ≠ "force" ∧ e = Bool.true then T else u
      let e₁ : List Term := if md ≠ "force" ∧ req = Bool.true ∧ (e = Bool.true ∨ (st = Bool.true ∧ o = Bool.true)) then
        [.tuple #[.atom "badkey", .atom a]] else []
      let f₁ : Bool := if md = "force" then Bool.true else if e then f else f || !(st && o)
      have hT₁ : F (j + 1) T₁ := by simp only [T₁]; split; exact mono hT; exact hu
      have step : (D (n + 4)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_named_keys/8-fun-0-" 2
            #[Term.list lines, .tuple #[.tuple #[.atom "constant", fld], .atom md], boolAtom req, boolAtom st, bd,
              .atom "true", boolAtom (decide (md = "force"))]) #[.atom a, .tuple #[T, Bs, Term.list Er, boolAtom f]] =
          .ok (.tuple #[T₁, ba.foldr Term.cons Bs, Term.list (e₁ ++ Er), boolAtom f₁]) := by
        have rb' : Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines) (.atom a)
            (.tuple #[.tuple #[.atom "constant", fld], .atom md]) bd (.atom "true") =
            .ok (.tuple #[Term.list ba, .tuple #[t, boolAtom o]]) := rb
        simp only [Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_keys/8-fun-0-/2».pure,
          Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9»]
        rw [rb']
        rcases hmd with rfl | rfl | rfl <;> cases e <;> cases o <;> cases req <;> cases f <;> cases st <;>
          simp [T₁, e₁, f₁, re, Lynx.Term.isMember, Elixir.Module.Types.Descr.«opt_union/2», ru, boolAtom,
            Lynx.Except.andAlso, Lynx.Except.orElse, Erlang.erlang.«not/1», append_any, Term.list]
      obtain ⟨T', B', extra, f', r₁, hT', hx, hf⟩ := ih T₁ (ba.foldr Term.cons Bs) (e₁ ++ Er) f₁ (j + 1) hT₁ (by omega)
        (by omega)
      refine ⟨T', B', extra ++ e₁, f', ?_, by simpa [Nat.add_assoc, Nat.add_comm 1] using hT', fun x mx => ?_, ?_⟩
      · rw [Erlang.lists.«foldl_1/3».eq_def]
        simp only [Term.list, List.map] at r₁ ⊢
        simp at step
        simp [step, r₁, List.append_assoc]
      · rcases List.mem_append.mp mx with mx | mx
        · exact hx x mx
        · simp only [e₁] at mx; split at mx
          · rw [List.mem_singleton] at mx; exact ⟨a, mx⟩
          · cases mx
      · rw [hf]
        have f₁E : f₁ = Bool.true ↔ f = Bool.true ∨ md = "force" ∨
            ((∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∧ (st = Bool.true → ¬∃ L ∈ lines, LongM den L a none)) := by
          rw [someE, noneE]
          simp only [f₁]
          by_cases hf : md = "force" <;> cases e <;> cases o <;> cases f <;> cases st <;> simp
        rw [f₁E]
        constructor
        · rintro ((h | h | h) | ⟨h₁, -⟩ | ⟨a', ma, h⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨h, by simp⟩)
          · exact Or.inr (Or.inr ⟨a, List.mem_cons_self, h⟩)
          · exact Or.inr (Or.inl ⟨h₁, by simp⟩)
          · exact Or.inr (Or.inr ⟨a', List.mem_cons_of_mem _ ma, h⟩)
        · rintro (h | ⟨h, -⟩ | ⟨a', ma, h⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr (Or.inl h))
          · rcases List.mem_cons.mp ma with rfl | ma
            · exact Or.inl (Or.inr (Or.inr h))
            · exact Or.inr (Or.inr ⟨a', ma, h⟩)
  intro ks T Bs Er f j hT hcj hj
  obtain ⟨T', B', extra, f', r₁, hT', hx, hf⟩ := loop ks T Bs Er f j hT hcj hj
  refine ⟨T', B', extra, f', ?_, hT', hx, hf⟩
  rcases hmd with rfl | rfl | rfl
  all_goals
    simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
      Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Lynx.Except.orElse, boolAtom]
    rcases ks with _ | ⟨k, t⟩
    · simp [Term.list, Erlang.lists.«foldl_1/3»] at r₁ ⊢
      simpa [boolAtom] using r₁
    · simp only [Term.list, List.map] at r₁ ⊢; rw [Erlang.lists.«foldl_1/3».eq_def] at r₁; simpa [boolAtom] using r₁

omit subB cv in
/-- `map_update_any_named_key?/2` finds a named key some map holds a value at. -/
theorem any_named_sem {n : Nat} (hn : K + 4 ≤ n) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : fcost lines ≤ M) (ks : List String) :
    ∃ c : Bool, Elixir.Module.Types.Descr.«map_update_any_named_key?/2» (D (n + 4)) (Term.list lines)
      (Term.list (ks.map Term.atom)) = .ok (boolAtom c) ∧
      (c = Bool.true ↔ ∃ a ∈ ks, ∃ L ∈ lines, ∃ x, LongM den L a (some x)) := by
  classical
  let res : Term → Bool := fun k => match k with
    | .atom a => decide (∃ L ∈ lines, ∃ x, LongM den L a (some x))
    | _ => Bool.false
  refine ⟨(ks.map Term.atom).any res, ?_, ?_⟩
  · simp only [Elixir.Module.Types.Descr.«map_update_any_named_key?/2»]
    refine any_list _ _ _ _ res _ fun x mx => ?_
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp mx
    obtain ⟨Fo, rF, hF, sF⟩ := mdnf_fetch ob mz mono inB (fun i hi => ops [] i hi) resp a lines hl hc
    have rF := rF n hn
    obtain ⟨ty, o, rfl, hty⟩ := hF
    obtain ⟨b, rb, sb⟩ := obT.empty1 (m := n + 3) (by omega) (sub hty)
    have e : res (.atom a) = !b := by
      simp only [res]
      cases b
      · obtain ⟨x, hx⟩ : ∃ x, den ty x := Classical.byContradiction fun h => by
          have := sb.mpr fun y hy => h ⟨y, hy⟩; cases this
        obtain ⟨L, mL, hL⟩ := (sF (some x)).mp (fieldSem_mk.mpr (Or.inr ⟨x, rfl, hx⟩))
        simp only [Bool.not_false, decide_eq_true_eq]
        exact ⟨L, mL, x, hL⟩
      · simp only [Bool.not_true, decide_eq_false_iff_not]
        rintro ⟨L, mL, x, hL⟩
        have := (sF (some x)).mpr ⟨L, mL, hL⟩
        rw [fieldSem_mk] at this
        rcases this with ⟨h, -⟩ | ⟨y, ey, hy⟩
        · cases h
        · cases ey; exact sb.mp rfl _ hy
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_any_named_key?/2-fun-0-/1».pure, e]
    cases b <;> simp [Elixir.Module.Types.Descr.«-map_update_any_named_key?/2-fun-0-/2», rF, rb,
      Erlang.erlang.«not/1», boolAtom]
  · simp [res]

omit subB cv in
/-- `map_update_static_dnf/6` for a constant, asking for the old values: the errors are `badkey` errors and the
missing domains, which are those no line holds, and except when forcing, it finds a domain some line holds, a named
atom key some map holds a value at when updating atoms outside a set, or a named key every map holds a value at. -/
theorem dnf_flag {n : Nat} (hn : K + 4 ≤ n) (fld : Term) {md : String} (hmd : Mode md) (st : Bool)
    (bdd : Term) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) {cl : Nat}
    (hc : fcost lines ≤ cl) (hlc : lines.length ≤ cl) (rk : List String)
    (neg : Term) (Ds : List String) (hDs : ∀ s ∈ Ds, s ∈ domainKinds) (R : List String)
    (hR : Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) neg bdd = .ok (Term.list (R.map Term.atom)))
    (hRk : R = [] ∨ rk = []) (hM : cl + Ds.length + rk.length + R.length ≤ M)
    (hk : ∀ (bd : Bool) a, ∃ (ba : List Term) (Fo : Term), Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 5))
      (Term.list lines) (.atom a) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (boolAtom bd) (.atom "true") =
        .ok (.tuple #[Term.list ba, Fo]) ∧ FieldValue (F cl) Fo ∧ ∀ o, FieldSem den Fo o ↔ ∃ L ∈ lines, LongM den L a o)
    (r : Term)
    (h : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (.tuple #[.tuple #[.atom "constant", fld], .atom md])
      (.atom "true") (boolAtom st) = .ok r) :
    ∃ (T Y : Term) (extra mis : List Term) (f : Bool), r = .tuple #[T, Y, Term.list (extra ++ mis.map bdErr), boolAtom f] ∧
      (∀ e ∈ extra, ∃ a, e = .tuple #[.atom "badkey", .atom a]) ∧
      (∀ d, d ∈ mis ↔ ∃ s ∈ Ds, d = .atom s ∧ ¬∃ L ∈ lines, ∃ x, LineTag den L s x) ∧
      (md ≠ "force" → (f = Bool.true ↔ (∃ s ∈ Ds, ∃ L ∈ lines, ∃ x, LineTag den L s x) ∨
        ("atom" ∈ Ds ∧ ∃ a ∈ rk ++ R, ∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∨
        ∃ a ∈ rk ++ R, (∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∧ (st = Bool.true → ¬∃ L ∈ lines, LongM den L a none))) ∧
      (md = "force" → (f = Bool.true ↔ Ds ≠ [] ∨ rk ≠ [] ∨ R ≠ [])) := by
  classical
  have m₀ : Erlang.erlang.«--/2» (Term.list (R.map Term.atom)) .nil = .ok (Term.list (R.map Term.atom)) := by
    simp [Erlang.erlang.«--/2», Term.properList?]
  have m₁ : Erlang.erlang.«--/2» (Term.list (R.map Term.atom)) (Term.list (rk.map Term.atom)) =
      .ok (Term.list (R.map Term.atom)) := by
    rcases hRk with rfl | rfl
    · have e0 : ∀ L : List Term, List.foldl (fun acc y => List.eraseP (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc)
          ([] : List Term) L = [] := fun L => by induction L <;> simp_all
      simp [Erlang.erlang.«--/2», e0, Term.properList?, Term.list]
    · simp [Erlang.erlang.«--/2», Term.properList?, Term.list]
  have m₂ : Erlang.erlang.«++/2» (Term.list (R.map Term.atom)) .nil = .ok (Term.list (R.map Term.atom)) := by
    simpa using append_list (R.map Term.atom) []
  have m₃ : Erlang.erlang.«++/2» (Term.list (Ds.map Term.atom)) .nil = .ok (Term.list (Ds.map Term.atom)) := by
    simpa using append_list (Ds.map Term.atom) []
  obtain ⟨c, hc', sc⟩ := any_named_sem ob mz obT mono inB sub ops resp (n := n) (by omega) lines hl (by omega) (rk ++ R)
  have hcb : (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
      #[Term.list lines, Term.list (R.map Term.atom), Term.list (rk.map Term.atom)]) #[] = .ok (boolAtom c) := by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-0-/0».pure]
    simpa [Elixir.Module.Types.Descr.«-map_update_static_dnf/6-fun-0-/3», append_list] using hc'
  obtain ⟨f₁, val₁, mis₁, T₁, r₁, hT₁, fD₁, mD₁⟩ := upd_found ob obT mono inB sub ops (n := n + 2) (by omega) lines
    (fun L mL => (hl L mL).1) _ c hcb Ds (lvl_le mono (Nat.zero_le cl) (inB ob.none)) hlc (by omega)
  have rE' : Erlang.lists.«map/2» (D (n + 6))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list mis₁) =
      .ok (Term.list (mis₁.map bdErr)) := by
    refine map_list _ _ _ _ bdErr _ fun x mx => ?_
    obtain ⟨s, ms, rfl, -⟩ := (mD₁ x).mp mx
    obtain ⟨y, hy⟩ := domain_descr_ok (hDs s ms)
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-1-/1».pure]
    simp [Elixir.Module.Types.Descr.«-map_update_static_dnf/6-fun-1-/1», hy, bdErr, domDescr]
  have r₁'' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines)
      (Term.list (Ds.map Term.atom)) (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr"
        "-map_update_static_dnf/6-fun-0-" 0 #[Term.list lines, Term.list (R.map Term.atom), Term.list (rk.map Term.atom)]) =
      .ok (.tuple #[boolAtom f₁, Term.list val₁, Term.list mis₁, T₁]) := r₁
  have r₂' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines) .nil T₁ (.atom "true")
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[Term.list lines, Term.list (R.map Term.atom), Term.list (rk.map Term.atom)]) =
      .ok (.tuple #[.atom "false", .nil, .nil, T₁]) := by
    simp [Elixir.Module.Types.Descr.«map_update_get_domains/5», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  have mv : Erlang.erlang.«++/2» (Term.list val₁) .nil = .ok (Term.list val₁) := by
    simpa using append_list val₁ []
  -- The found flag of the named keys, from the domains.
  have fSem : ∀ f₀ f₂ f₃ : Bool, (f₀ = Bool.true ↔ f₁ = Bool.true) →
      (f₂ = Bool.true ↔ f₀ = Bool.true ∨ (md = "force" ∧ rk ≠ []) ∨
        ∃ a ∈ rk, (∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∧ (st = Bool.true → ¬∃ L ∈ lines, LongM den L a none)) →
      (f₃ = Bool.true ↔ f₂ = Bool.true ∨ (md = "force" ∧ R ≠ []) ∨
        ∃ a ∈ R, (∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∧ (st = Bool.true → ¬∃ L ∈ lines, LongM den L a none)) →
      md ≠ "force" → (f₃ = Bool.true ↔ (∃ s ∈ Ds, ∃ L ∈ lines, ∃ x, LineTag den L s x) ∨
        ("atom" ∈ Ds ∧ ∃ a ∈ rk ++ R, ∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∨
        ∃ a ∈ rk ++ R, (∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∧ (st = Bool.true → ¬∃ L ∈ lines, LongM den L a none)) := by
    intro f₀ f₂ f₃ e₀ e₂ e₃ nf
    rw [e₃, e₂, e₀, fD₁, sc]
    simp only [nf, false_and, false_or, List.mem_append]
    constructor
    · rintro (((h | ⟨ha, a, ma, hh⟩) | ⟨a, ma, hh⟩) | ⟨a, ma, hh⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨ha, a, ma, hh⟩)
      · exact Or.inr (Or.inr ⟨a, Or.inl ma, hh⟩)
      · exact Or.inr (Or.inr ⟨a, Or.inr ma, hh⟩)
    · rintro (h | ⟨ha, a, ma, hh⟩ | ⟨a, ma | ma, hh⟩)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr ⟨ha, a, ma, hh⟩))
      · exact Or.inl (Or.inr ⟨a, ma, hh⟩)
      · exact Or.inr ⟨a, ma, hh⟩
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6» at h
  simp only [splitT] at h
  have hmd₀ := hmd
  obtain ⟨md', hmd'⟩ : ∃ m, m = md := ⟨md, rfl⟩
  rcases hmd with rfl | rfl | rfl <;>
  simp [Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«not/1», hR, m₀, m₁, m₂, m₃, mv,
      r₁'', r₂', rE', Lynx.Except.andAlso] at h
  all_goals
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨v44, h44, h⟩ := bind_ok h
    obtain ⟨v51, h51, h⟩ := bind_ok h
    -- The found flag the named keys start with.
    obtain ⟨f₀, rfl, ef₀⟩ : ∃ f₀ : Bool, v51 = boolAtom f₀ ∧ (md' ≠ "force" → (f₀ = Bool.true ↔ f₁ = Bool.true)) := by
      subst hmd'
      cases f₁ <;> simp [Lynx.Except.orElse, boolAtom] at hx <;> subst hx <;>
        (split at h51 <;> simp [Lynx.Except.orElse] at h51 <;> subst h51 <;>
          first
          | exact ⟨Bool.true, rfl, by simp⟩
          | exact ⟨Bool.false, rfl, by simp⟩
          | (split at h51 <;> simp at h51 <;> subst h51 <;>
              first | exact ⟨Bool.true, rfl, by simp⟩ | exact ⟨Bool.false, rfl, by simp⟩))
    have ff₀ : md' = "force" → (f₀ = Bool.true ↔ Ds ≠ [] ∨ f₁ = Bool.true) := by
      intro hf
      subst hmd'
      first
      | (simp at hf; done)
      | (clear h hk hcb hc' r₁'' r₂' rE'
         cases f₁ <;> simp [Lynx.Except.orElse, boolAtom] at hx <;> subst hx <;>
           rcases Ds with _ | ⟨d, Ds⟩ <;> simp [Term.list, Lynx.Except.orElse] at h44 <;> subst h44 <;>
           cases f₀ <;> simp [boolAtom, Lynx.Except.orElse] at h51 ⊢)
    obtain ⟨X, hX, h⟩ := bind_ok h
    have hb : X.2 = .atom "false" ∨ X.2 = .atom "true" := by
      clear h
      simp only [bind, Except.bind, Except.tryWith] at hX
      repeat' split at hX
      all_goals first | (cases hX; done) | (injection hX with hX; subst hX; simp) | skip
      all_goals done
    obtain ⟨B96, -, h⟩ := bind_ok h
    obtain ⟨r97, h97, h⟩ := bind_ok h
    obtain ⟨T', B', extra, f₂, e97, hT', hx₁, hf₂⟩ := named_flag obT mono sub ops (n := n + 2) (by omega) lines
      fld hmd₀ Bool.true st (.atom "true") (fun a => hk Bool.true a) rk T₁ B96 (mis₁.map bdErr) f₀ _ hT₁ (by omega)
      (by omega)
    have e₁ := h97.symm.trans e97
    cases e₁
    obtain ⟨bd, ebd⟩ : ∃ bd : Bool, X.2 = boolAtom bd := by
      rcases hb with hb | hb
      · exact ⟨Bool.false, hb⟩
      · exact ⟨Bool.true, hb⟩
    rw [ebd] at h
    obtain ⟨r5, h5, h⟩ := bind_ok h
    obtain ⟨T'', B'', extra', f₃, e5, -, hx₂, hf₃⟩ := named_flag obT mono sub ops (n := n + 2) (by omega) lines
      fld hmd₀ Bool.false st (boolAtom bd) (fun a => hk bd a) R T' B' (extra ++ mis₁.map bdErr) f₂ _ hT' (by omega)
      (by omega)
    have e₂ := h5.symm.trans e5
    cases e₂
    obtain ⟨u, -, h⟩ := bind_ok h
    have fin : md' ≠ "force" → (f₃ = Bool.true ↔ (∃ s ∈ Ds, ∃ L ∈ lines, ∃ x, LineTag den L s x) ∨
        ("atom" ∈ Ds ∧ ∃ a ∈ rk ++ R, ∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∨
        ∃ a ∈ rk ++ R, (∃ L ∈ lines, ∃ x, LongM den L a (some x)) ∧ (st = Bool.true → ¬∃ L ∈ lines, LongM den L a none)) := by
      subst hmd'
      exact fun nf => fSem f₀ f₂ f₃ (ef₀ nf) hf₂ hf₃ nf
    have bk : ∀ e ∈ extra' ++ extra, ∃ a, e = .tuple #[.atom "badkey", .atom a] := fun e me => by
      rcases List.mem_append.mp me with me | me
      · exact hx₂ e me
      · exact hx₁ e me
    have fin2 : md' = "force" → (f₃ = Bool.true ↔ Ds ≠ [] ∨ rk ≠ [] ∨ R ≠ []) := by
      intro hf
      have f₁D : f₁ = Bool.true → Ds ≠ [] := fun h1 => by
        rcases fD₁.mp h1 with ⟨s, ms, -⟩ | ⟨ms, -⟩ <;> exact List.ne_nil_of_mem ms
      rw [hf₃, hf₂, ff₀ hf]
      subst hmd'
      first
      | (simp at hf; done)
      | (constructor
         · rintro (((h0 | h1) | ⟨-, h2⟩ | ⟨a, ma, -⟩) | ⟨-, h3⟩ | ⟨a, ma, -⟩)
           · exact Or.inl h0
           · exact Or.inl (f₁D h1)
           · exact Or.inr (Or.inl h2)
           · exact Or.inr (Or.inl (List.ne_nil_of_mem ma))
           · exact Or.inr (Or.inr h3)
           · exact Or.inr (Or.inr (List.ne_nil_of_mem ma))
         · rintro (h0 | h2 | h3)
           · exact Or.inl (Or.inl (Or.inl h0))
           · exact Or.inl (Or.inr (Or.inl ⟨rfl, h2⟩))
           · exact Or.inr (Or.inl ⟨rfl, h3⟩))
    subst hmd'
    split at h <;> (simp only [Except.ok.injEq] at h; subst h; exact ⟨T'', _, extra' ++ extra, mis₁, f₃, by rw [List.append_assoc], bk, mD₁, fin, fin2⟩)

end

/-- Whether an update finds a key, from the maps of a type: when forcing, whether the key type names an atom or holds a
kind; otherwise, without named atoms, whether some map holds a value at a key of the split, and with named atoms (and
no negated set), whether some map holds a key of a kind of the split, or holds a value at a named atom that, on static
types, every map holds. -/
def FoundS (M : MW V → Prop) (rk : List String) (neg : Term) (Ds : List String) (md : String) (st : Bool) : Prop :=
  (md = "force" ∧ (Ds ≠ [] ∨ rk ≠ [])) ∨
  (md ≠ "force" ∧ rk = [] ∧ ∃ x w, M w ∧ ∃ κ, SplitKey (rk.map Term.atom) neg (Ds.map Term.atom) κ ∧ w κ = some x) ∨
  (md ≠ "force" ∧ rk ≠ [] ∧ ((∃ s ∈ Ds, ∃ w, M w ∧ HasKind w s) ∨
    ∃ a ∈ rk, (∃ w x, M w ∧ w (.atom a) = some x) ∧ (st = Bool.true → ∀ w, M w → w (.atom a) ≠ none)))

/-- `dnf_flag` on the lines of a map field, for any mode, static or not: the found flag is `FoundS` of its maps. -/
theorem dnf_found (ef : LEF E V den tl K) (mz : MapEx E V den (K + 4)) {n : Nat} (hn : K + 4 ≤ n) (fld : Term) {md : String} (hmd : Mode md)
    (st : Bool)
    (hkL : ∀ lines : List Term, (∀ L ∈ lines, MLine E L ∧ ∃ w, InMLine den L w) → ∀ (bd : Bool) a,
      ∃ (ba : List Term) (F : Term), Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 5))
        (Term.list lines) (.atom a) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (boolAtom bd) (.atom "true") =
        .ok (.tuple #[Term.list ba, F]) ∧ FieldValue E F ∧ ∀ o, FieldSem den F o ↔ ∃ L ∈ lines, LongM den L a o)
    {b : Term} (fb : MField E b) (lines : List Term) (hl : ∀ L ∈ lines, MLine E L ∧ ∃ w, InMLine den L w)
    (sl : ∀ w, denMF E den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) {rk Ds : List String}
    {neg : Term} (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N, neg = .map N → rk = []) (r : Term)
    (h : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) b (Term.list lines)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (.tuple #[.tuple #[.atom "constant", fld], .atom md])
      (.atom "true") (boolAtom st) = .ok r) :
    ∃ (T Y : Term) (el : List Term) (f : Bool), r = .tuple #[T, Y, Term.list el, boolAtom f] ∧
      (f = Bool.true ↔ FoundS (fun u => denMF E den b u = Bool.true) rk neg Ds md st) := by
  have hDs : ∀ s ∈ Ds, s ∈ domainKinds := fun s ms => by
    obtain ⟨s', ms', e⟩ := ok.hds _ (List.mem_map_of_mem ms); cases e; exact ms'
  obtain ⟨R, rR, hR, swR⟩ := neg_keys_split (den := den) ef.optBase fb ok
  replace rR := rR (n + 5)
  obtain ⟨R', rfl⟩ := atoms_of fun r mr => let ⟨s, e, _⟩ := hR r mr; ⟨s, e⟩
  have hRk : R' = [] ∨ rk = [] := by
    cases R' with
    | nil => exact Or.inl rfl
    | cons r rs =>
      obtain ⟨s, -, N, eN, -⟩ := hR _ List.mem_cons_self
      exact Or.inr (nr N eN)
  obtain ⟨T, Y, extra, mis, f, rfl, -, -, hf, hff⟩ := dnf_flag ef.optBase mz ef.optBase (F := fun _ => E) (fun h => h) (fun h => h) (fun h => h)
    (fun S _ _ => (ef.opt S).toU) (fun he he' c d => ef.resp he he' c d)
    (M := fcost lines + lines.length + Ds.length + rk.length + R'.length) hn fld hmd st b lines hl
    (cl := fcost lines + lines.length) (Nat.le_add_right _ _) (Nat.le_add_left _ _) rk neg Ds hDs R' rR hRk (Nat.le_refl _)
    (hkL lines hl) r h
  refine ⟨T, Y, extra ++ mis.map bdErr, f, rfl, ?_⟩
  have atomR : ∀ a ∈ R', "atom" ∈ Ds := fun a ma => by
    obtain ⟨s, -, N, eN, -⟩ := hR _ (List.mem_map_of_mem ma)
    obtain ⟨s', ms', e⟩ := List.mem_map.mp (ok.hatom.mpr ⟨N, eN⟩)
    cases e; exact ms'
  by_cases fo : md = "force"
  · rw [hff fo]
    simp only [FoundS, fo, ne_eq, not_true_eq_false, false_and, or_false, true_and]
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr h
      · obtain ⟨a, as⟩ := List.exists_mem_of_ne_nil R' h
        exact Or.inl (List.ne_nil_of_mem (atomR a as))
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  rw [hf fo]
  by_cases rk0 : rk = []
  · subst rk0
    have pe := fun x => pieces_sem ef.optBase lines hl sl ok hR swR x
    simp only [FoundS, fo, false_and, false_or, ne_eq, not_false_eq_true, true_and, not_true_eq_false, and_false,
      or_false, List.map_nil, List.nil_append, List.not_mem_nil, exists_false] at pe ⊢
    constructor
    · rintro (⟨s, ms, L, mL, x, hx'⟩ | ⟨-, a, ma, L, mL, x, hx'⟩ | ⟨a, ma, ⟨L, mL, x, hx'⟩, -⟩)
      · exact ⟨x, (pe x).mp (Or.inr ⟨s, List.mem_map_of_mem ms, L, mL, hx'⟩)⟩
      · exact ⟨x, (pe x).mp (Or.inl ⟨a, List.mem_map_of_mem ma, L, mL, hx'⟩)⟩
      · exact ⟨x, (pe x).mp (Or.inl ⟨a, List.mem_map_of_mem ma, L, mL, hx'⟩)⟩
    · rintro ⟨x, hw⟩
      rcases (pe x).mpr hw with ⟨a, ma, L, mL, hx'⟩ | ⟨s, ms, L, mL, hx'⟩
      · obtain ⟨a', ma', e⟩ := List.mem_map.mp ma
        injection e with e; subst e
        exact Or.inr (Or.inl ⟨atomR a' ma', a', ma', L, mL, x, hx'⟩)
      · obtain ⟨s', ms', e⟩ := List.mem_map.mp ms
        injection e with e; subst e
        exact Or.inl ⟨s', ms', L, mL, x, hx'⟩
  · -- Named atoms: no negated set, so no atoms outside it and no atom kind.
    have nn : neg = .atom "nil" := by
      rcases ok.hneg with h | ⟨N, h⟩
      · exact h
      · exact absurd (nr N h) rk0
    have R0 : R' = [] := by
      cases R' with
      | nil => rfl
      | cons r rs =>
        obtain ⟨s, -, N, eN, -⟩ := hR _ List.mem_cons_self
        rw [nn] at eN; cases eN
    have na : "atom" ∉ Ds := fun ma => by
      obtain ⟨N, eN⟩ := ok.hatom.mp (List.mem_map_of_mem ma)
      rw [nn] at eN; cases eN
    subst R0
    have heldE : ∀ s ∈ Ds, ((∃ L ∈ lines, ∃ x, LineTag den L s x) ↔
        ∃ w, denMF E den b w = Bool.true ∧ HasKind w s) := fun s ms => by
      have sa : s ≠ "atom" := fun e => na (e ▸ ms)
      rw [← kind_held_ne ef.optBase hl (hDs s ms) sa]
      exact ⟨fun h => let ⟨u, hu, hk⟩ := h.2 sa; ⟨u, (sl u).mpr hu, hk⟩,
        fun ⟨u, hu, hk⟩ => ⟨fun e => absurd e sa, fun _ => ⟨u, (sl u).mp hu, hk⟩⟩⟩
    have lm := fun a o => longM_iff (E := E) (den := den) sl a o
    simp only [FoundS, fo, rk0, false_and, false_or, ne_eq, not_false_eq_true, true_and, List.append_nil, na,
      false_and, false_or] at lm ⊢
    constructor
    · rintro (⟨s, ms, h⟩ | ⟨a, ma, ⟨L, mL, x, hx'⟩, hn'⟩)
      · exact Or.inl ⟨s, ms, (heldE s ms).mp h⟩
      · obtain ⟨w, hw, wa⟩ := (lm a (some x)).mp ⟨L, mL, hx'⟩
        refine Or.inr ⟨a, ma, ⟨w, x, hw, wa⟩, fun hs w' hw' e => hn' hs ((lm a none).mpr ⟨w', hw', e⟩)⟩
    · rintro (⟨s, ms, w, hw, hk⟩ | ⟨a, ma, ⟨w, x, hw, wa⟩, hn'⟩)
      · obtain ⟨L, mL, x, hx'⟩ := (heldE s ms).mpr ⟨w, hw, hk⟩
        exact Or.inl ⟨s, ms, L, mL, x, hx'⟩
      · obtain ⟨L, mL, hL⟩ := (lm a (some x)).mpr ⟨w, hw, wa⟩
        refine Or.inr ⟨a, ma, ⟨L, mL, x, hL⟩, fun hs ⟨L', mL', h'⟩ => ?_⟩
        obtain ⟨w', hw', e⟩ := (lm a none).mp ⟨L', mL', h'⟩
        exact hn' hs w' hw' e




/-- `map_update_static/5` for a constant at a split of static keys, asking for the old values: `:badmap`, or the
found flag `dnf_found` gives, static or not. -/
theorem static_found (ef : LEF E V den tl K) (mz : MapEx E V den (K + 4)) {n : Nat} (hn : K + 4 ≤ n) (fld : Term) {md : String} (hmd : Mode md) (st : Bool)
    (hkL : ∀ lines : List Term, (∀ L ∈ lines, MLine E L ∧ ∃ w, InMLine den L w) → ∀ (bd : Bool) a,
      ∃ (ba : List Term) (F : Term), Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 5))
        (Term.list lines) (.atom a) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (boolAtom bd) (.atom "true") =
        .ok (.tuple #[Term.list ba, F]) ∧ FieldValue E F ∧ ∀ o, FieldSem den F o ↔ ∃ L ∈ lines, LongM den L a o)
    {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N, neg = .map N → rk = [])
    {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b) (fb : MField E b) (res : Term)
    (run : Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (.atom "true") (boolAtom st) = .ok res) :
    res = .atom "badmap" ∨ ∃ (T Y : Term) (er : List Term) (f : Bool), res = .tuple #[T, Y, Term.list er, boolAtom f] ∧
      (∃ w, denMF E den b w = Bool.true) ∧ (f = Bool.true ↔ FoundS (fun u => denMF E den b u = Bool.true) rk neg Ds md st) := by
  by_cases three : ∃ k x y, b = .tuple #[k, x, y]
  · obtain ⟨k₀, x₀, y₀, e₀⟩ := three
    obtain ⟨k, tag, l, rfl, g, sl⟩ := mfield_three fb e₀
    have sem : ∀ w, denMF E den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔ MSem den tag l w :=
      fun w => denMF_leaf ef.optBase sl g w
    obtain ⟨e, ri⟩ := init_total ef.mopsE ef.mdopsE ef.jopsU [] g.plain (fun e me => (sl.1 e me).2) (negs := []) (by simp)
    have ri : Elixir.Module.Types.Descr.«map_line_empty?/4» (D (n + 6)) tag (fieldsTerm l) .nil (.map []) =
        .ok (boolAtom e) := ri (n + 6) (by omega)
    cases e
    · have ne : ∃ w, MSem den tag l w := Classical.byContradiction fun none => by
        have := ri.symm.trans (init_val ef.mopsE ef.mdopsE ef.msemZS ef.jopsU ef.jsemZ (m := n + 6) (by omega) rfl g sl
          (negs := []) (by simp) fun w hw => absurd ⟨w, hw⟩ none)
        simp [boolAtom] at this
      obtain ⟨w₀, h₀⟩ := ne
      have hl : ∀ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], MLine E L ∧ ∃ w, InMLine den L w := by
        intro L mL
        rw [List.mem_singleton] at mL; subst mL
        exact ⟨⟨tag, l, [], rfl, g, sl, by simp⟩, w₀, inMLine_iff.mpr ⟨h₀, fun N mN => by simp at mN⟩⟩
      have inB : ∀ w, denMF E den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔
          ∃ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], InMLine den L w := fun w => by
        rw [sem]
        simp only [List.mem_singleton, exists_eq_left]
        exact ⟨fun h => inMLine_iff.mpr ⟨h, fun N mN => by simp at mN⟩, fun h => (inMLine_iff.mp h).1⟩
      have unf : Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
          (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (.atom "true") (boolAtom st) =
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) (.tuple #[.integer k, tag, fieldsTerm l])
            (Term.list [Term.tuple #[tag, fieldsTerm l, Term.list []]]) (splitT (rk.map Term.atom) neg (Ds.map Term.atom))
            (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (.atom "true") (boolAtom st) := by
        unfold Elixir.Module.Types.Descr.«map_update_static/5»
        simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
          Elixir.Module.Types.Descr.«map_line_empty?/3», ri, Lynx.Term.isMember, boolAtom, Term.list]
      rw [unf] at run
      obtain ⟨T, Y, er, f, e, hf⟩ := dnf_found ef mz hn fld hmd st hkL fb _ hl inB ok nr res run
      exact Or.inr ⟨T, Y, er, f, e, ⟨w₀, (sem w₀).mpr h₀⟩, hf⟩
    · left
      unfold Elixir.Module.Types.Descr.«map_update_static/5» at run
      simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
        Elixir.Module.Types.Descr.«map_line_empty?/3», ri, Lynx.Term.isMember, boolAtom] at run
      exact run.symm
  · have wb : Bdd (MLit E) b := by
      rcases fb with ⟨k, rfl⟩ | wb
      · exact absurd ⟨_, _, _, rfl⟩ three
      · exact wb
    obtain ⟨lines, rl, hl, sl⟩ := dnf_neg_map (den := den) ef.mopsE ef.mdopsE ef.msemZS ef.jopsU ef.jsemZ rfl wb
    have rl := rl (n + 6) (by omega)
    have inB : ∀ w, denMF E den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w := fun w => by
      rw [denMF_bdd wb]; exact sl w
    cases lines with
    | nil =>
      left
      unfold Elixir.Module.Types.Descr.«map_update_static/5» at run
      rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
      · simp [getMapKeys_single, hb, rl, Term.list] at run; exact run.symm
      · simp [getMapKeys_single, hb, rl, Term.list] at run; exact run.symm
      · exact absurd ⟨_, _, _, rfl⟩ three
      · simp [getMapKeys_single, hb, rl, Term.list] at run; exact run.symm
    | cons L rest =>
      have unf : Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X)
          (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (.atom "true") (boolAtom st) =
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) b (Term.list (L :: rest))
            (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (.atom "true") (boolAtom st) := by
        unfold Elixir.Module.Types.Descr.«map_update_static/5»
        rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
        · simp [getMapKeys_single, hb, rl, Term.list]
        · simp [getMapKeys_single, hb, rl, Term.list]
        · exact absurd ⟨_, _, _, rfl⟩ three
        · simp [getMapKeys_single, hb, rl, Term.list]
      rw [unf] at run
      obtain ⟨w₀, h₀⟩ := (hl L List.mem_cons_self).2
      obtain ⟨T, Y, er, f, e, hf⟩ := dnf_found ef mz hn fld hmd st hkL fb _ hl inB ok nr res run
      exact Or.inr ⟨T, Y, er, f, e, ⟨w₀, (inB w₀).mpr ⟨L, List.mem_cons_self, h₀⟩⟩, hf⟩



end









section
variable {t : Term} {n : Nat}

/-- `has_baddomain?/2` skips `badkey` errors. -/
theorem has_bd_keys (m : Nat) (T : Term) : ∀ (extra rest : List Term),
    (∀ e ∈ extra, ∃ a, e = .tuple #[.atom "badkey", .atom a]) →
    Elixir.STTDescrProofsTest.«has_baddomain?/2» (D m) (Term.list (extra ++ rest)) T =
      Elixir.STTDescrProofsTest.«has_baddomain?/2» (D m) (Term.list rest) T
  | [], rest, _ => rfl
  | e :: extra, rest, h => by
    obtain ⟨a, rfl⟩ := h e List.mem_cons_self
    rw [← has_bd_keys m T extra rest fun e me => h e (List.mem_cons_of_mem _ me)]
    simp [Term.list, Elixir.STTDescrProofsTest.«has_baddomain?/2»]

end





end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {t : Term} {n : Nat}

/-! Tuple operations on gradual types: the dynamic part and the static part are each updated as static types. -/

/-- The filters `tuple_insert_at_checked/3` applies to a gradual type: its static part, and that without tuples. -/
theorem filter_dyn (X : List (Term × Term)) :
    List.filter (fun entry => !decide (compareExact ((Term.atom "dynamic").fuel entry.fst) (.atom "dynamic") entry.fst = .eq)) X =
      rmDyn X := rfl

theorem filter_t (Y : List (Term × Term)) :
    List.filter (fun entry => !decide (compareExact ((Term.atom "tuple").fuel entry.fst) (.atom "tuple") entry.fst = .eq)) Y =
      rmT Y := rfl

theorem filter_tdyn (X : List (Term × Term)) :
    List.filter (fun a => !decide (compareExact ((Term.atom "tuple").fuel a.fst) (.atom "tuple") a.fst = .eq) &&
      !decide (compareExact ((Term.atom "dynamic").fuel a.fst) (.atom "dynamic") a.fst = .eq)) X = rmT (rmDyn X) := by
  simp [rmT, rmDyn, List.filter_filter, Bool.and_comm]


/-- Points of tuples with a value inserted. -/
def InsAt (P : List (level t n).V → Prop) (i : Nat) (Q : (level t n).V → Prop) (p : PN t n) : Prop :=
  ∃ w, (∀ Y : List (Term × Term), denD (.map Y) p ↔ TT t n Y w) ∧ Ins P i Q w

theorem insAt_q {P : List (level t n).V → Prop} {i : Nat} {Q Q' : (level t n).V → Prop} (hQ : ∀ y, Q y → Q' y)
    {p : PN t n} (h : InsAt P i Q p) : InsAt P i Q' p :=
  let ⟨w, hw, w₁, y, w₂, e, len, hy, hp⟩ := h
  ⟨w, hw, w₁, y, w₂, e, len, hQ y hy, hp⟩

theorem insAt_qor {P : List (level t n).V → Prop} {i : Nat} {Q Q' : (level t n).V → Prop} {p : PN t n} :
    InsAt P i (fun y => Q y ∨ Q' y) p ↔ InsAt P i Q p ∨ InsAt P i Q' p := by
  constructor
  · rintro ⟨w, hw, w₁, y, w₂, e, len, hy | hy, hp⟩
    · exact Or.inl ⟨w, hw, w₁, y, w₂, e, len, hy, hp⟩
    · exact Or.inr ⟨w, hw, w₁, y, w₂, e, len, hy, hp⟩
  · rintro (h | h)
    · exact insAt_q (fun y h => Or.inl h) h
    · exact insAt_q (fun y h => Or.inr h) h

end







section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop}

/-- The values of literals without negations are the values in their tuples. -/
theorem piece_vals {P : List Term} (tP : ∀ p ∈ P, Piece E p) {Q : List V → Prop}
    (sP : ∀ w, (∃ p ∈ P, PieceIn den p w) ↔ Q w) (y : V) :
    (∃ p ∈ P, PieceVal den p y) ↔ ∃ w, Q w ∧ y ∈ w := by
  constructor
  · rintro ⟨p, mp, tag, l, rfl, ne, h⟩
    obtain ⟨tag', l', e, g, -⟩ := tP _ mp
    simp only [Lynx.Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Lynx.Term.atom.injEq, and_true] at e
    obtain ⟨rfl, -⟩ := e
    by_cases op : tag = "open"
    · subst op
      obtain ⟨w, hw, -⟩ := inT_witness_open y ne 0
      refine ⟨w ++ [y], (sP _).mp ⟨_, mp, pieceIn_iff.mpr ?_⟩, by simp⟩
      simpa using InT.open_append [y] hw
    · have cl : tag = "closed" := g.resolve_left op
      subst cl
      obtain ⟨e, me, he⟩ := h.resolve_left (by simp)
      obtain ⟨w, hw, j, hj⟩ := inT_witness_closed ne me he
      exact ⟨w, (sP _).mp ⟨_, mp, pieceIn_iff.mpr (by simpa using hw)⟩, List.mem_of_getElem? hj⟩
  · rintro ⟨w, hw, my⟩
    obtain ⟨p, mp, hp⟩ := (sP w).mpr hw
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp my
    exact ⟨p, mp, pieceIn_val (tP p mp) hp hj⟩

end






section
variable {V : Type}

/-- `tuple_fetch_static/2` at an index of tuples `Q`: the values there, and whether some tuple is not longer. -/
def FetchSem (E : Term → Prop) (den : Term → V → Prop) (Q : List V → Prop) (i : Nat) (e : Term) (o : Bool) : Prop :=
  E e ∧ (∀ v₁ y v₂, List.length v₁ = i → Q (v₁ ++ y :: v₂) → den e y) ∧ (o = Bool.true ↔ ∃ v, Q v ∧ List.length v ≤ i) ∧
    (∀ y, den e y → ∃ v₁ v₂, List.length v₁ = i ∧ Q (v₁ ++ y :: v₂))

end



end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Updates of gradual types: the dynamic part is updated with errors computed as for gradual types, which change
neither the values nor the maps of the update. -/

/-- Accumulators of updates that agree on their value and maps. -/
def Rel4 (a b : Term) : Prop := ∃ v bd e₁ f₁ e₂ f₂, a = .tuple #[v, bd, e₁, f₁] ∧ b = .tuple #[v, bd, e₂, f₂]

/-- One step of `map_update_named_keys/8` gives the same value and maps whether the type is static or not. -/
theorem named_step_rel (d : Dispatcher) (dnf op req bld ov fo key : Term) (s₁ s₂ : Term)
    {v bd e₁ f₁ e₂ f₂ r₁ r₂ : Term}
    (h₁ : Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9» d dnf op req s₁ bld ov fo key
      (.tuple #[v, bd, e₁, f₁]) = .ok r₁)
    (h₂ : Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9» d dnf op req s₂ bld ov fo key
      (.tuple #[v, bd, e₂, f₂]) = .ok r₂) : Rel4 r₁ r₂ := by
  simp only [Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9»] at h₁ h₂
  cases hk : Elixir.Module.Types.Descr.«map_update_named_key/5» d dnf key op bld ov with
  | error e => simp [hk] at h₁
  | ok t =>
    simp only [hk, Lynx.Except.ok_bind] at h₁ h₂
    split at h₁
    case h_2 => simp at h₁
    rename_i bds old
    simp only at h₂
    cases hb : Erlang.erlang.«++/2» bds bd with
    | error e => simp [hb] at h₁
    | ok B =>
      simp only [hb, Lynx.Except.ok_bind] at h₁ h₂
      by_cases hn : old = .atom "nil"
      · subst hn
        simp only [pure, Except.pure, Except.ok.injEq] at h₁ h₂
        subst h₁ h₂
        exact ⟨_, _, _, _, _, _, rfl, rfl⟩
      by_cases ht : ∃ value opt, old = .tuple #[value, opt]
      · obtain ⟨value, opt, rfl⟩ := ht
        simp only [bind, Except.bind, Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Except.orElse, pure, Except.pure] at h₁ h₂
        split at h₁
        · simp at h₁
        rename_i b16 h16
        simp only [h16] at h₂
        simp only [Lynx.Except.tryWith] at h₁ h₂
        split at h₁
        · -- The old value has values: the value is updated.
          rename_i hm
          simp only [hm] at h₂
          cases hu : Elixir.Module.Types.Descr.«opt_union/2» d value v with
          | error e => simp [hu] at h₁
          | ok U =>
            simp only [hu] at h₁ h₂
            obtain ⟨e₁', f₁', rfl⟩ : ∃ e f, r₁ = .tuple #[U, B, e, f] := by
              clear h₂
              repeat' split at h₁
              all_goals first
                | (simp at h₁; done)
                | (simp only [Except.ok.injEq] at h₁; subst h₁; exact ⟨_, _, rfl⟩)
            obtain ⟨e₂', f₂', rfl⟩ : ∃ e f, r₂ = .tuple #[U, B, e, f] := by
              clear h₁
              repeat' split at h₂
              all_goals first
                | (simp at h₂; done)
                | (simp only [Except.ok.injEq] at h₂; subst h₂; exact ⟨_, _, rfl⟩)
            exact ⟨_, _, _, _, _, _, rfl, rfl⟩
        · rename_i hx
          cases hm : b16.isMember [Term.atom "false", Term.atom "nil"] with
          | atom a =>
            by_cases ha : a = "true"
            · subst ha; exact (hx hm).elim
            · simp only [hm] at h₂
              obtain ⟨e₁', f₁', rfl⟩ : ∃ e f, r₁ = .tuple #[v, B, e, f] := by
                clear h₂
                repeat' split at h₁
                all_goals first
                  | (simp at h₁; done)
                  | (simp only [Except.ok.injEq] at h₁; subst h₁; exact ⟨_, _, rfl⟩)
              obtain ⟨e₂', f₂', rfl⟩ : ∃ e f, r₂ = .tuple #[v, B, e, f] := by
                clear h₁
                split at h₂
                · simp_all
                repeat' split at h₂
                all_goals first
                  | (simp at h₂; done)
                  | (simp only [Except.ok.injEq] at h₂; subst h₂; exact ⟨_, _, rfl⟩)
              exact ⟨_, _, _, _, _, _, rfl, rfl⟩
          | _ =>
            simp only [hm] at h₂
            obtain ⟨e₁', f₁', rfl⟩ : ∃ e f, r₁ = .tuple #[v, B, e, f] := by
              clear h₂
              repeat' split at h₁
              all_goals first
                | (simp at h₁; done)
                | (simp only [Except.ok.injEq] at h₁; subst h₁; exact ⟨_, _, rfl⟩)
            obtain ⟨e₂', f₂', rfl⟩ : ∃ e f, r₂ = .tuple #[v, B, e, f] := by
              clear h₁
              repeat' split at h₂
              all_goals first
                | (simp at h₂; done)
                | (simp only [Except.ok.injEq] at h₂; subst h₂; exact ⟨_, _, rfl⟩)
            exact ⟨_, _, _, _, _, _, rfl, rfl⟩
      · split at h₁
        · exact absurd rfl hn
        · exact absurd ⟨_, _, rfl⟩ ht
        · simp at h₁

theorem foldl1_rel4 (d : Dispatcher) (f₁ f₂ : Term)
    (hs : ∀ x a b a' b', Rel4 a b → d.pure f₁ #[x, a] = .ok a' → d.pure f₂ #[x, b] = .ok b' → Rel4 a' b') :
    ∀ (l a b : Term) {r₁ r₂ : Term}, Rel4 a b → Erlang.lists.«foldl_1/3» d f₁ a l = .ok r₁ →
      Erlang.lists.«foldl_1/3» d f₂ b l = .ok r₂ → Rel4 r₁ r₂
  | .cons x l, a, b, r₁, r₂, hab, h₁, h₂ => by
    rw [Erlang.lists.«foldl_1/3».eq_def] at h₁ h₂
    simp only at h₁ h₂
    cases e₁ : d.pure f₁ #[x, a] with
    | error e => rw [e₁] at h₁; cases h₁
    | ok a' =>
      cases e₂ : d.pure f₂ #[x, b] with
      | error e => rw [e₂] at h₂; cases h₂
      | ok b' =>
        rw [e₁] at h₁; rw [e₂] at h₂
        exact foldl1_rel4 d f₁ f₂ hs l a' b' (hs x a b a' b' hab e₁ e₂) (by simpa using h₁) (by simpa using h₂)
  | .nil, a, b, r₁, r₂, hab, h₁, h₂ => by
    rw [Erlang.lists.«foldl_1/3».eq_def] at h₁ h₂
    simp only [pure, Except.pure, Except.ok.injEq] at h₁ h₂
    subst h₁ h₂; exact hab
  | .atom _, _, _, _, _, _, h₁, _ | .integer _, _, _, _, _, _, h₁, _ | .float _, _, _, _, _, _, h₁, _
  | .tuple _, _, _, _, _, _, h₁, _ | .map _, _, _, _, _, _, h₁, _ | .bitstring _ _ _, _, _, _, _, _, h₁, _
  | .function _ _ _ _ _, _, _, _, _, _, h₁, _ | .pid _, _, _, _, _, _, h₁, _ | .reference _, _, _, _, _, _, h₁, _ => by
    rw [Erlang.lists.«foldl_1/3».eq_def] at h₁; simp at h₁

theorem foldl_rel4 (d : Dispatcher) {mo nm : String} {c₁ c₂ : Array Term}
    (hs : ∀ x a b a' b', Rel4 a b → d.pure (.function false mo nm 2 c₁) #[x, a] = .ok a' →
      d.pure (.function false mo nm 2 c₂) #[x, b] = .ok b' → Rel4 a' b')
    (l a b : Term) {r₁ r₂ : Term} (hab : Rel4 a b)
    (h₁ : Erlang.lists.«foldl/3» d (.function false mo nm 2 c₁) a l = .ok r₁)
    (h₂ : Erlang.lists.«foldl/3» d (.function false mo nm 2 c₂) b l = .ok r₂) : Rel4 r₁ r₂ := by
  have conv : ∀ c acc r, Erlang.lists.«foldl/3» d (.function false mo nm 2 c) acc l = .ok r →
      Erlang.lists.«foldl_1/3» d (.function false mo nm 2 c) acc l = .ok r := by
    intro c acc r h
    simp only [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»] at h
    rw [Erlang.lists.«foldl_1/3».eq_def]
    cases l <;> simp_all
  replace h₁ := conv _ _ _ h₁
  replace h₂ := conv _ _ _ h₂
  exact foldl1_rel4 d _ _ hs l a b hab h₁ h₂

theorem named_keys_rel (m : Nat) (dnf keys op req rt bo s₁ s₂ : Term) {a b r₁ r₂ : Term} (hab : Rel4 a b)
    (h₁ : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 1)) a dnf keys op req s₁ rt bo = .ok r₁)
    (h₂ : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 1)) b dnf keys op req s₂ rt bo = .ok r₂) :
    Rel4 r₁ r₂ := by
  simp only [Elixir.Module.Types.Descr.«map_update_named_keys/8», bind, Except.bind, pure, Except.pure] at h₁ h₂
  repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (revert h₁; simp only [*] at h₂; intro h₁))
  all_goals
    refine foldl_rel4 _ (fun x a b a' b' hab e₁ e₂ => ?_) keys a b hab h₁ h₂
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_keys/8-fun-0-/2».pure] at e₁ e₂
    obtain ⟨v, bd, e₁', f₁', e₂', f₂', rfl, rfl⟩ := hab
    exact named_step_rel _ _ _ _ _ _ _ _ _ _ e₁ e₂

/-- `map_update_static_dnf/6` gives the same value and maps whether the type is static or not. -/
theorem dnf_rel (m : Nat) (bdd dnf split op rt s₁ s₂ : Term) {r₁ r₂ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 1)) bdd dnf split op rt s₁ = .ok r₁)
    (h₂ : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 1)) bdd dnf split op rt s₂ = .ok r₂) :
    Rel4 r₁ r₂ := by
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6» at h₁ h₂
  simp only [bind, Except.bind, Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Except.orElse, pure, Except.pure,
    Lynx.Except.tryWith] at h₁ h₂
  repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (revert h₁; simp only [*] at h₂; intro h₁))
  all_goals
    split at h₁
    · simp at h₁
    rename_i v₁ n₁
    split at h₂
    · simp at h₂
    rename_i v₂ n₂
    have r₀ := named_keys_rel _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, rfl, rfl⟩ n₁ n₂
    split at h₁
    · simp at h₁
    rename_i w₁ n₁'
    split at h₂
    · simp at h₂
    rename_i w₂ n₂'
    obtain ⟨V, BD, e₁, f₁, e₂, f₂, rfl, rfl⟩ := named_keys_rel _ _ _ _ _ _ _ _ _ r₀ n₁' n₂'
    simp only at h₁ h₂
    split at h₁
    · simp at h₁
    rename_i u hu
    simp only [hu] at h₂
    by_cases hbot : u = .atom "bdd_bot"
    · subst hbot
      simp only [Except.ok.injEq] at h₁ h₂
      subst h₁ h₂
      exact ⟨_, _, _, _, _, _, rfl, rfl⟩
    · split at h₁
      · exact absurd rfl hbot
      split at h₂
      · exact absurd rfl hbot
      simp only [Except.ok.injEq] at h₁ h₂
      subst h₁ h₂
      exact ⟨_, _, _, _, _, _, rfl, rfl⟩

theorem static_rel_ne (m : Nat) (descr split op rt s₁ s₂ : Term) (hd : descr ≠ .atom "term") {r₁ r₂ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 1)) descr split op rt s₁ = .ok r₁)
    (h₂ : Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 1)) descr split op rt s₂ = .ok r₂) :
    r₁ = r₂ ∨ Rel4 r₁ r₂ := by
  rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at h₁ h₂
  simp only [bind, Except.bind, Lynx.Except.guard, pure, Except.pure,
    Lynx.Except.tryWith] at h₁ h₂
  repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (revert h₁; simp only [*] at h₂; intro h₁))
  all_goals first
    | (simp only [Except.ok.injEq] at h₁ h₂; subst h₁ h₂; exact Or.inl rfl)
    | exact Or.inr (dnf_rel _ _ _ _ _ _ _ _ h₁ h₂)
    | exact absurd rfl hd
    | (split at h₁ <;> split at h₂ <;> simp_all)

/-- `map_update_static/5` gives the same value and maps whether the type is static or not. -/
theorem static_rel (m : Nat) (descr split op rt s₁ s₂ : Term) {r₁ r₂ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 1)) descr split op rt s₁ = .ok r₁)
    (h₂ : Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 1)) descr split op rt s₂ = .ok r₂) :
    r₁ = r₂ ∨ Rel4 r₁ r₂ := by
  by_cases h : descr = .atom "term"
  · subst h
    rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at h₁ h₂
    simp only at h₁ h₂
    exact static_rel_ne m _ split op rt s₁ s₂ (by simp) h₁ h₂
  · exact static_rel_ne m descr split op rt s₁ s₂ h h₁ h₂

/-- The gradual branch of `map_update_unchecked/4`: the update of the static part united with the dynamic update of the
dynamic part. -/
theorem grad_upd_inv {X : List (Term × Term)} {Dy : Term} (hD : mapLookup X (.atom "dynamic") = some Dy)
    {split op rt : Term} {m : Nat} {T R er : Term}
    (hdyn : ∀ Td Yd ed fd, Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 1)) Dy split op rt (.atom "false") =
      .ok (.tuple #[Td, Yd, ed, fd]) → ∃ Y', Yd = .map Y' ∧ mapLookup Y' (.atom "dynamic") = none)
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m + 1)) (.map X) split op rt =
      .ok (.tuple #[T, R, er])) :
    ∃ Yd res sd, (∃ Td ed fd, Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 1)) Dy split op rt (.atom "false") =
        .ok (.tuple #[Td, .map Yd, ed, fd])) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 1)) (.map (rmDyn X)) split op rt (.atom "true") = .ok res ∧
      ((res = .atom "badmap" ∧ sd = .map []) ∨ ∃ a e f, res = .tuple #[a, sd, e, f]) ∧
      Elixir.Module.Types.Descr.«opt_union/2» (D (m + 1)) sd (.map [(.atom "dynamic", .map Yd)]) = .ok R := by
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def] at run
  simp only [Erlang.maps.«take/2», hD, equalExact_eq_decide] at run
  simp only [filter_dyn, bind, Except.bind, pure, Except.pure] at run
  have fun1 : ∀ x, (D (m + 1)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_unchecked/4-fun-1-" 1 #[]) #[x] ≠
      .ok (.tuple #[T, R, er]) := fun x => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-1-/1».pure]
    unfold Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-1-/1»
    split <;> simp
  split at run
  · simp at run
  split at run
  rotate_left
  · exact absurd run (fun1 _)
  cases hd₀ : Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 1)) Dy split op rt (.atom "false") with
  | error e => rw [hd₀] at run; simp at run
  | ok r =>
    rw [hd₀] at run
    obtain ⟨Td, Yd₀, ed, fd, rfl⟩ : ∃ Td Yd ed fd, r = .tuple #[Td, Yd, ed, fd] := by
      by_cases h4 : ∃ Td Yd ed fd, r = .tuple #[Td, Yd, ed, fd]
      · exact h4
      · exfalso
        simp only at run
        split at run
        · exact h4 ⟨_, _, _, _, rfl⟩
        · exact fun1 _ run
    obtain ⟨Yd, rfl, sYd⟩ := hdyn Td Yd₀ ed fd hd₀
    generalize fd.isMember [Term.atom "false", Term.atom "nil"] = fm at run
    simp only at run
    cases hs₀ : Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 1)) (.map (rmDyn X)) split op rt (.atom "true") with
    | error e => rw [hs₀] at run; simp at run
    | ok res =>
      rw [hs₀] at run
      have gk : getMapKeys [Term.atom "dynamic"] (.map Yd) = [] := by simp [getMapKeys_single, sYd]
      obtain ⟨sd, hsd⟩ : ∃ sd, (res = .atom "badmap" ∧ sd = .map []) ∨ ∃ a e f, res = .tuple #[a, sd, e, f] := by
        by_cases hb : res = .atom "badmap"
        · exact ⟨_, Or.inl ⟨hb, rfl⟩⟩
        · by_cases h4 : ∃ a sd e f, res = .tuple #[a, sd, e, f]
          · obtain ⟨a, sd, e, f, rfl⟩ := h4
            exact ⟨sd, Or.inr ⟨a, e, f, rfl⟩⟩
          · exfalso
            simp only at run
            repeat' split at run
            all_goals simp_all
      refine ⟨Yd, res, sd, ⟨Td, ed, fd, rfl⟩, sYd, rfl, hsd, ?_⟩
      cases hR : Elixir.Module.Types.Descr.«opt_union/2» (D (m + 1)) sd (.map [(.atom "dynamic", .map Yd)]) with
      | error err =>
        exfalso
        rcases hsd with ⟨rfl, rfl⟩ | ⟨a, e, f, rfl⟩ <;> simp only [gk, hR] at run <;> (repeat' split at run) <;>
          first
          | (simp at run; done)
          | (simp_all; done)
          | (simp only [Lynx.Except.guard, Lynx.Except.tryWith] at run; split at run <;> first | (cases run; done) | simp_all)
      | ok R' =>
        rcases hsd with ⟨rfl, rfl⟩ | ⟨a, e, f, rfl⟩ <;> simp only [gk, hR] at run <;> (repeat' split at run) <;>
          first
          | (simp only at run
             exact congrArg Except.ok run.2.1.symm)
          | (simp at run; done)
          | (simp only [Lynx.Except.guard, Lynx.Except.tryWith] at run; split at run <;> first | (cases run; done) | simp_all)



/-- The static branch of `map_update_unchecked/4`. -/
theorem static_upd_inv {S : List (Term × Term)} (hS : mapLookup S (.atom "dynamic") = none)
    {split op rt : Term} {m : Nat} {T Y er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m + 1)) (.map S) split op rt =
      .ok (.tuple #[T, Y, er])) :
    ∃ f, Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 1)) (.map S) split op rt (.atom "true") =
      .ok (.tuple #[T, Y, er, f]) := by
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def] at run
  simp only [Erlang.maps.«take/2», hS] at run
  simp only [bind, Except.bind, pure, Except.pure] at run
  have fun0 : ∀ x, (D (m + 1)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_unchecked/4-fun-0-" 1 #[]) #[x] ≠
      .ok (.tuple #[T, Y, er]) := fun x => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure]
    unfold Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»
    split <;> simp
  split at run
  · simp at run
  split at run
  rotate_left
  · exact absurd run (fun0 _)
  cases hs : Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 1)) (.map S) split op rt (.atom "true") with
  | error e => rw [hs] at run; simp at run
  | ok r =>
    rw [hs] at run
    simp only at run
    split at run
    · rename_i T' Y' er' f'
      simp only [Lynx.Except.guard, Lynx.Except.tryWith] at run
      split at run
      · simp at run
      · simp only [Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at run
        obtain ⟨rfl, rfl, rfl, -⟩ := run
        exact ⟨f', rfl⟩
    · exact absurd run (fun0 _)



/-- `map_update/5` with a static value updates with the value at the split of the keys. -/
theorem upd5_val {m : Nat} (X : Term) {key v mode s : Term}
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok s)
    (hmode : mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject")
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) :
    Elixir.Module.Types.Descr.«map_update/5» (D m) X key v mode (.atom "true") =
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) X s
        (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], mode]) (.atom "true") := by
  unfold Elixir.Module.Types.Descr.«map_update/5»
  rcases sv with rfl | ⟨Z, rfl, sZ⟩
  · rcases hmode with rfl | rfl | rfl <;> simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2»,
      hk, Lynx.Term.getMapKeys]
  · rcases hmode with rfl | rfl | rfl <;> simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2»,
      hk, getMapKeys_single, sZ]

/-- `map_update/5` deleting updates with no value at the split of the keys. -/
theorem upd5_del {m : Nat} (X : Term) {key s : Term} {md : String}
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok s) (hmd : Mode md) :
    Elixir.Module.Types.Descr.«map_update/5» (D m) X key (.atom "delete") (.atom md) (.atom "true") =
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) X s (cOp (.map []) Bool.true md) (.atom "true") := by
  unfold Elixir.Module.Types.Descr.«map_update/5»
  rcases hmd with rfl | rfl | rfl <;> simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», hk] <;> rfl


/-! Splits of gradual keys: required and optional keys and domains update with the same maps as when all are
required, in the order `map_update_static_dnf/6` reads them. -/

/-- Accumulators of updates that agree on their maps. -/
def RelB (a b : Term) : Prop := ∃ v₁ bd e₁ f₁ v₂ e₂ f₂, a = .tuple #[v₁, bd, e₁, f₁] ∧ b = .tuple #[v₂, bd, e₂, f₂]

theorem relB_mk (v₁ bd e₁ f₁ v₂ e₂ f₂ : Term) : RelB (.tuple #[v₁, bd, e₁, f₁]) (.tuple #[v₂, bd, e₂, f₂]) :=
  ⟨_, _, _, _, _, _, _, rfl, rfl⟩

/-- A step of `map_update_named_keys/8` gives the maps of the key prepended to the accumulated ones. -/
theorem named_step_maps (d : Dispatcher) (dnf op req st bld ov fo key : Term) {v bd e f r : Term}
    (h : Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9» d dnf op req st bld ov fo key
      (.tuple #[v, bd, e, f]) = .ok r) :
    ∃ bds old B, Elixir.Module.Types.Descr.«map_update_named_key/5» d dnf key op bld ov = .ok (.tuple #[bds, old]) ∧
      Erlang.erlang.«++/2» bds bd = .ok B ∧ ∃ a e' f', r = .tuple #[a, B, e', f'] := by
  simp only [Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9»] at h
  cases hk : Elixir.Module.Types.Descr.«map_update_named_key/5» d dnf key op bld ov with
  | error e => simp [hk] at h
  | ok t =>
    simp only [hk, Lynx.Except.ok_bind] at h
    split at h
    · rename_i bds old
      cases hb : Erlang.erlang.«++/2» bds bd with
      | error e => simp [hb] at h
      | ok B =>
        refine ⟨bds, old, B, rfl, hb, ?_⟩
        simp only [hb, Lynx.Except.ok_bind] at h
        simp only [bind, Except.bind, Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Except.orElse, pure, Except.pure,
          Lynx.Except.tryWith] at h
        repeat' split at h
        all_goals first
          | (simp at h; done)
          | (simp only [Except.ok.injEq] at h; subst h; exact ⟨_, _, _, rfl⟩)
    · simp at h

theorem named_step_relB (d : Dispatcher) (dnf op req₁ req₂ s₁ s₂ bld ov fo key : Term) {a b r₁ r₂ : Term}
    (hab : RelB a b)
    (h₁ : Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9» d dnf op req₁ s₁ bld ov fo key a = .ok r₁)
    (h₂ : Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9» d dnf op req₂ s₂ bld ov fo key b = .ok r₂) :
    RelB r₁ r₂ := by
  obtain ⟨v₁, bd, e₁, f₁, v₂, e₂, f₂, rfl, rfl⟩ := hab
  obtain ⟨bds, old, B, k₁, b₁, a, e, f, rfl⟩ := named_step_maps d dnf op req₁ s₁ bld ov fo key h₁
  obtain ⟨bds', old', B', k₂, b₂, a', e', f', rfl⟩ := named_step_maps d dnf op req₂ s₂ bld ov fo key h₂
  rw [k₁] at k₂
  simp only [Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at k₂
  obtain ⟨rfl, rfl⟩ := k₂
  rw [b₁] at b₂; cases b₂
  exact ⟨_, _, _, _, _, _, _, rfl, rfl⟩

theorem foldl1_relP (P : Term → Term → Prop) (d : Dispatcher) (f₁ f₂ : Term)
    (hs : ∀ x a b a' b', P a b → d.pure f₁ #[x, a] = .ok a' → d.pure f₂ #[x, b] = .ok b' → P a' b') :
    ∀ (l a b : Term) {r₁ r₂ : Term}, P a b → Erlang.lists.«foldl_1/3» d f₁ a l = .ok r₁ →
      Erlang.lists.«foldl_1/3» d f₂ b l = .ok r₂ → P r₁ r₂
  | .cons x l, a, b, r₁, r₂, hab, h₁, h₂ => by
    rw [Erlang.lists.«foldl_1/3».eq_def] at h₁ h₂
    simp only at h₁ h₂
    cases e₁ : d.pure f₁ #[x, a] with
    | error e => rw [e₁] at h₁; cases h₁
    | ok a' =>
      cases e₂ : d.pure f₂ #[x, b] with
      | error e => rw [e₂] at h₂; cases h₂
      | ok b' =>
        rw [e₁] at h₁; rw [e₂] at h₂
        exact foldl1_relP P d f₁ f₂ hs l a' b' (hs x a b a' b' hab e₁ e₂) (by simpa using h₁) (by simpa using h₂)
  | .nil, a, b, r₁, r₂, hab, h₁, h₂ => by
    rw [Erlang.lists.«foldl_1/3».eq_def] at h₁ h₂
    simp only [pure, Except.pure, Except.ok.injEq] at h₁ h₂
    subst h₁ h₂; exact hab
  | .atom _, _, _, _, _, _, h₁, _ | .integer _, _, _, _, _, _, h₁, _ | .float _, _, _, _, _, _, h₁, _
  | .tuple _, _, _, _, _, _, h₁, _ | .map _, _, _, _, _, _, h₁, _ | .bitstring _ _ _, _, _, _, _, _, h₁, _
  | .function _ _ _ _ _, _, _, _, _, _, h₁, _ | .pid _, _, _, _, _, _, h₁, _ | .reference _, _, _, _, _, _, h₁, _ => by
    rw [Erlang.lists.«foldl_1/3».eq_def] at h₁; simp at h₁

theorem foldl_relP (P : Term → Term → Prop) (d : Dispatcher) {mo nm : String} {c₁ c₂ : Array Term}
    (hs : ∀ x a b a' b', P a b → d.pure (.function false mo nm 2 c₁) #[x, a] = .ok a' →
      d.pure (.function false mo nm 2 c₂) #[x, b] = .ok b' → P a' b')
    (l a b : Term) {r₁ r₂ : Term} (hab : P a b)
    (h₁ : Erlang.lists.«foldl/3» d (.function false mo nm 2 c₁) a l = .ok r₁)
    (h₂ : Erlang.lists.«foldl/3» d (.function false mo nm 2 c₂) b l = .ok r₂) : P r₁ r₂ := by
  have conv : ∀ c acc r, Erlang.lists.«foldl/3» d (.function false mo nm 2 c) acc l = .ok r →
      Erlang.lists.«foldl_1/3» d (.function false mo nm 2 c) acc l = .ok r := by
    intro c acc r h
    simp only [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»] at h
    rw [Erlang.lists.«foldl_1/3».eq_def]
    cases l <;> simp_all
  exact foldl1_relP P d _ _ hs l a b hab (conv _ _ _ h₁) (conv _ _ _ h₂)

/-- `map_update_named_keys/8` gives the same maps whatever the keys' requirement and the static flag. -/
theorem named_keys_relB (m : Nat) (dnf keys op rt bo req₁ req₂ s₁ s₂ : Term) {a b r₁ r₂ : Term} (hab : RelB a b)
    (h₁ : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 1)) a dnf keys op req₁ s₁ rt bo = .ok r₁)
    (h₂ : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 1)) b dnf keys op req₂ s₂ rt bo = .ok r₂) :
    RelB r₁ r₂ := by
  simp only [Elixir.Module.Types.Descr.«map_update_named_keys/8», bind, Except.bind, pure, Except.pure] at h₁ h₂
  repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (revert h₁; simp only [*] at h₂; intro h₁))
  all_goals
    refine foldl_relP RelB _ (fun x a b a' b' hab e₁ e₂ => ?_) keys a b hab h₁ h₂
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_keys/8-fun-0-/2».pure] at e₁ e₂
    exact named_step_relB _ _ _ _ _ _ _ _ _ _ _ hab e₁ e₂

/-- `map_update_named_keys/8` over appended keys updates the first keys and then the others. -/
theorem named_keys_append (m : Nat) (acc dnf op req st rt bo : Term) (A B : List Term) :
    Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 1)) acc dnf (Term.list (A ++ B)) op req st rt bo =
      (Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 1)) acc dnf (Term.list A) op req st rt bo >>=
        fun r => Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 1)) r dnf (Term.list B) op req st rt bo) := by
  simp only [Elixir.Module.Types.Descr.«map_update_named_keys/8»]
  cases h₁ : Erlang.erlang.«element/2» (.integer 2) op with
  | error e => simp
  | ok o =>
    cases h₂ : Erlang.erlang.«==/2» o (.atom "force") with
    | error e => simp [h₂]
    | ok fo =>
      cases h₃ : Lynx.Except.orElse (Except.ok rt) (Erlang.erlang.«not/1» fo) true with
      | error e => simp [h₂, h₃]
      | ok ov =>
        simp only [h₂, h₃, Lynx.Except.ok_bind, pure, Except.pure, foldl_fun]
        rw [foldl1_list_append]

/-- Accumulators of `map_update_get_domains/5`: the fold from a fresh accumulator, and from one with flags and lists,
over the same keys; their accumulated values may differ. -/
def GShift (f : Term) (v mi : List Term) (x y : Term) : Prop :=
  ∃ g V Mi a b, y = .tuple #[g, Term.list V, Term.list Mi, b] ∧
    ((g = .atom "true" ∧ x = .tuple #[.atom "true", Term.list (V ++ v), Term.list (Mi ++ mi), a]) ∨
     (g = .atom "false" ∧ x = .tuple #[f, Term.list (V ++ v), Term.list (Mi ++ mi), a])) ∧ (V ≠ [] → g = .atom "true")

theorem gd_step_shift (d : Dispatcher) (dnf rt cb₁ cb₂ key : Term) (hcb : d.pure cb₁ #[] = d.pure cb₂ #[])
    {f : Term} {v mi : List Term} {x y x' y' : Term} (hxy : GShift f v mi x y)
    (h₁ : Elixir.Module.Types.Descr.«-map_update_get_domains/5-fun-0-/5» d dnf rt cb₁ key x = .ok x')
    (h₂ : Elixir.Module.Types.Descr.«-map_update_get_domains/5-fun-0-/5» d dnf rt cb₂ key y = .ok y') :
    GShift f v mi x' y' := by
  obtain ⟨g, V, Mi, a, b, rfl, hx, hV⟩ := hxy
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [Elixir.Module.Types.Descr.«-map_update_get_domains/5-fun-0-/5»] at h₁ h₂
    simp only [bind, Except.bind, Lynx.Except.guard, Lynx.Except.andAlso, pure, Except.pure,
      Lynx.Except.tryWith] at h₁ h₂
    generalize hc₁ : d.pure cb₁ #[] = c at h₁
    generalize hc₂ : d.pure cb₂ #[] = c₂ at h₂
    obtain rfl : c = c₂ := hc₁ ▸ hc₂ ▸ hcb
    repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (revert h₁; simp only [*] at h₂; intro h₁))
    all_goals (repeat' split at h₁) <;> (try (cases h₁; done))
    all_goals (repeat' split at h₂) <;> (try (simp at h₂; done))
    all_goals (try (simp only [Except.ok.injEq] at h₁ h₂; subst h₁ h₂))
  all_goals first
    | exact ⟨.atom "true", .atom "atom" :: V, Mi, _, _, rfl, Or.inl ⟨rfl, rfl⟩,
        fun _ => rfl⟩
    | exact ⟨.atom "true", key :: V, Mi, _, _, rfl, Or.inl ⟨rfl, rfl⟩, fun _ => rfl⟩
    | exact ⟨.atom "true", V, .atom "atom" :: Mi, _, _, rfl, Or.inl ⟨rfl, rfl⟩,
        fun _ => rfl⟩
    | exact ⟨.atom "false", V, .atom "atom" :: Mi, _, _, rfl, Or.inr ⟨rfl, rfl⟩, hV⟩
    | exact ⟨.atom "true", V, key :: Mi, _, _, rfl, Or.inl ⟨rfl, rfl⟩, hV⟩
    | exact ⟨.atom "false", V, key :: Mi, _, _, rfl, Or.inr ⟨rfl, rfl⟩, hV⟩
    | trace_state

theorem gd_fold_shift (m : Nat) (dnf rt cb₁ cb₂ : Term) (hcb : (D m).pure cb₁ #[] = (D m).pure cb₂ #[])
    {f : Term} {v mi : List Term} (l : Term) {x y x' y' : Term} (hxy : GShift f v mi x y)
    (h₁ : Erlang.lists.«foldl/3» (D (m + 1))
      (.function false "Elixir.Module.Types.Descr" "-map_update_get_domains/5-fun-0-" 2 #[dnf, rt, cb₁]) x l = .ok x')
    (h₂ : Erlang.lists.«foldl/3» (D (m + 1))
      (.function false "Elixir.Module.Types.Descr" "-map_update_get_domains/5-fun-0-" 2 #[dnf, rt, cb₂]) y l = .ok y') :
    GShift f v mi x' y' := by
  refine foldl_relP (GShift f v mi) _ (fun k a b a' b' hab e₁ e₂ => ?_) l x y hxy h₁ h₂
  rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_get_domains/5-fun-0-/2».pure] at e₁ e₂
  exact gd_step_shift _ _ _ _ _ _ hcb hab e₁ e₂

/-- Fresh accumulators of `map_update_get_domains/5`, related to themselves. -/
theorem gshift_fresh (a b : Term) :
    GShift (.atom "false") [] [] (.tuple #[.atom "false", .nil, .nil, a]) (.tuple #[.atom "false", .nil, .nil, b]) :=
  ⟨_, [], [], a, b, rfl, Or.inr ⟨rfl, rfl⟩, fun h => absurd rfl h⟩

/-- A fold from a fresh accumulator and one from flags and lists. -/
theorem gshift_start (f : Term) (v mi : List Term) (a b : Term) :
    GShift f v mi (.tuple #[f, Term.list v, Term.list mi, a]) (.tuple #[.atom "false", .nil, .nil, b]) :=
  ⟨_, [], [], a, b, rfl, Or.inr ⟨rfl, rfl⟩, fun h => absurd rfl h⟩

/-- `map_update_get_domains/5` gives a boolean flag, set when some domain is valid, and lists of domains. -/
theorem gd_bool (m : Nat) (dnf ks acc rt cb : Term) {r : Term}
    (h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 1)) dnf ks acc rt cb = .ok r) :
    ∃ g V Mi a, r = .tuple #[g, Term.list V, Term.list Mi, a] ∧ (g = .atom "true" ∨ g = .atom "false") ∧
      (V ≠ [] → g = .atom "true") := by
  simp only [Elixir.Module.Types.Descr.«map_update_get_domains/5», pure, Except.pure, Lynx.Except.ok_bind] at h
  obtain ⟨g, V, Mi, a, b, rfl, hx, hV⟩ := gd_fold_shift m dnf rt cb cb rfl ks (gshift_fresh acc acc) h h
  refine ⟨g, V, Mi, b, rfl, ?_, hV⟩
  rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem gd_step_congr (d : Dispatcher) (dnf rt cb₁ cb₂ key x : Term) (hcb : d.pure cb₁ #[] = d.pure cb₂ #[]) :
    Elixir.Module.Types.Descr.«-map_update_get_domains/5-fun-0-/5» d dnf rt cb₁ key x =
      Elixir.Module.Types.Descr.«-map_update_get_domains/5-fun-0-/5» d dnf rt cb₂ key x := by
  simp only [Elixir.Module.Types.Descr.«-map_update_get_domains/5-fun-0-/5»]
  generalize hc₁ : d.pure cb₁ #[] = c₁
  generalize hc₂ : d.pure cb₂ #[] = c₂
  rw [hc₁, hc₂] at hcb
  subst hcb
  rfl

/-- `map_update_get_domains/5` over appended domains: the second domains fold on from the first. -/
theorem gd_append_rel (m : Nat) (dnf acc rt cb₁ cb₂ : Term) (hcb : (D m).pure cb₁ #[] = (D m).pure cb₂ #[])
    (A B : List Term) {g a R Y : Term} {V Mi : List Term}
    (hR : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 1)) dnf (Term.list (A ++ B)) acc rt cb₂ = .ok R)
    (hA : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 1)) dnf (Term.list A) acc rt cb₁ =
      .ok (.tuple #[g, Term.list V, Term.list Mi, a]))
    (hB : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 1)) dnf (Term.list B) a rt cb₁ = .ok Y) :
    GShift g V Mi R Y := by
  simp only [Elixir.Module.Types.Descr.«map_update_get_domains/5», pure, Except.pure, Lynx.Except.ok_bind,
    foldl_fun] at hR hA hB
  rw [foldl1_list_append] at hR
  have congr : ∀ (l : Term) (x : Term), Erlang.lists.«foldl_1/3» (D (m + 1))
      (.function false "Elixir.Module.Types.Descr" "-map_update_get_domains/5-fun-0-" 2 #[dnf, rt, cb₂]) x l =
      Erlang.lists.«foldl_1/3» (D (m + 1))
        (.function false "Elixir.Module.Types.Descr" "-map_update_get_domains/5-fun-0-" 2 #[dnf, rt, cb₁]) x l :=
    foldl1_congr _ _ _ fun k x => by
      rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_get_domains/5-fun-0-/2».pure,
        Erlang.program.«Elixir.Module.Types.Descr:-map_update_get_domains/5-fun-0-/2».pure]
      exact (gd_step_congr _ _ _ _ _ _ _ hcb).symm
  rw [congr, hA, Lynx.Except.ok_bind] at hR
  rw [← foldl_fun] at hR hB
  exact gd_fold_shift m dnf rt cb₂ cb₁ hcb.symm (Term.list B) (gshift_start g V Mi a a) hR hB

/-- `map_update_get_domains/5` finds the same domains whatever value it starts from. -/
theorem gd_acc (m : Nat) (dnf ks rt cb a b : Term) {g x Y : Term} {V Mi : List Term}
    (hA : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 1)) dnf ks a rt cb =
      .ok (.tuple #[g, Term.list V, Term.list Mi, x]))
    (hB : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 1)) dnf ks b rt cb = .ok Y) :
    ∃ y, Y = .tuple #[g, Term.list V, Term.list Mi, y] := by
  simp only [Elixir.Module.Types.Descr.«map_update_get_domains/5», pure, Except.pure, Lynx.Except.ok_bind] at hA hB
  obtain ⟨g', V', Mi', a', b', rfl, hx, -⟩ := gd_fold_shift m dnf rt cb cb rfl ks (gshift_fresh a b) hA hB
  rcases hx with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;>
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, List.append_nil, and_true] at e <;>
    obtain ⟨rfl, e₁, e₂, rfl⟩ := e <;> exact ⟨b', by rw [list_inj e₁, list_inj e₂]⟩

/-- `map_update_get_domains/5` over appended domains, against lookups of each part from any values. -/
theorem gd_append_rel2 (m : Nat) (dnf acc accA accB rt cb₁ cb₂ : Term)
    (hcb : (D m).pure cb₁ #[] = (D m).pure cb₂ #[]) (A B : List Term) {g a R Y : Term} {V Mi : List Term}
    (hR : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 1)) dnf (Term.list (A ++ B)) acc rt cb₂ = .ok R)
    (hA : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 1)) dnf (Term.list A) accA rt cb₁ =
      .ok (.tuple #[g, Term.list V, Term.list Mi, a]))
    (hB : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 1)) dnf (Term.list B) accB rt cb₁ = .ok Y) :
    GShift g V Mi R Y := by
  simp only [Elixir.Module.Types.Descr.«map_update_get_domains/5», pure, Except.pure, Lynx.Except.ok_bind] at hR hA hB
  rw [foldl_fun, foldl1_list_append] at hR
  obtain ⟨X, hX, hR'⟩ := bind_ok hR
  rw [← foldl_fun] at hX hR'
  obtain ⟨g', V', Mi', a', b', eA, hx, -⟩ := gd_fold_shift m dnf rt cb₂ cb₁ hcb.symm _ (gshift_fresh acc accA) hX hA
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at eA
  obtain ⟨e₁, eV, eM, -⟩ := eA
  rw [← e₁, ← list_inj eV, ← list_inj eM] at hx
  rcases hx with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e] at hR' <;> simp only [List.append_nil] at hR' <;>
    exact gd_fold_shift m dnf rt cb₂ cb₁ hcb.symm _ (gshift_start _ V Mi a' accB) hR' hB

theorem orElse_boolT {g g' : Term} (hg : g = .atom "true" ∨ g = .atom "false")
    (hg' : g' = .atom "true" ∨ g' = .atom "false") :
    ∃ F, Lynx.Except.orElse (.ok g) (.ok g') true = .ok F ∧ (F = .atom "true" ∨ F = .atom "false") := by
  rcases hg with rfl | rfl
  · exact ⟨_, rfl, Or.inl rfl⟩
  · exact ⟨g', by simp [Lynx.Except.orElse], hg'⟩

@[simp] theorem orElse_true_l (x : Except Exception Term) : Lynx.Except.orElse (.ok (.atom "true")) x true = .ok (.atom "true") := rfl

@[simp] theorem orElse_false_l (x : Except Exception Term) : Lynx.Except.orElse (.ok (.atom "false")) x true = x := by
  simp [Lynx.Except.orElse]

theorem minus_nil (l : List Term) : Erlang.erlang.«--/2» .nil (Term.list l) = .ok .nil := by
  have e00 : ∀ L : List Term, List.foldl (fun acc y => List.eraseP (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc)
      ([] : List Term) L = [] := fun L => by induction L <;> simp_all
  have pn : Term.properList? .nil = some [] := Term.properList?_list []
  simp [Erlang.erlang.«--/2», Term.properList?_list, pn, e00]

theorem minus_nil0 : Erlang.erlang.«--/2» .nil .nil = .ok .nil := minus_nil []

theorem app_nil_l (l : List Term) : Erlang.erlang.«++/2» .nil (Term.list l) = .ok (Term.list l) := append_list [] l

theorem app_nil0 : Erlang.erlang.«++/2» .nil .nil = .ok .nil := append_list [] []

theorem app_nil_r (l : List Term) : Erlang.erlang.«++/2» (Term.list l) .nil = .ok (Term.list l) := by
  simpa using append_list l []

theorem dnf_opt_relB_force (m : Nat) (bdd dnf : Term) (Rs Os Dr Do : List Term) (c : Term) (st₁ st₂ : Term) {r₁ r₂ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
      (.tuple #[Term.list Rs, Term.list Os, .atom "nil", Term.list Dr, Term.list Do]) (.tuple #[c, .atom "force"])
      (.atom "true") st₁ = .ok r₁)
    (h₂ : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
      (splitT (Rs ++ Os) (.atom "nil") (Dr ++ Do)) (.tuple #[c, .atom "force"])
      (.atom "true") st₂ = .ok r₂) : RelB r₁ r₂ := by
  have hcb : (D (m + 1)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
      #[dnf, Term.list Os, Term.list Rs]) #[] = (D (m + 1)).pure (.function false "Elixir.Module.Types.Descr"
        "-map_update_static_dnf/6-fun-0-" 0 #[dnf, .nil, Term.list (Rs ++ Os)]) #[] := by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-0-/0».pure,
      Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-0-/0».pure]
    simp [Elixir.Module.Types.Descr.«-map_update_static_dnf/6-fun-0-/3», append_list, app_nil_r]
  have gnil : ∀ a cb, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf .nil a (.atom "true") cb =
      .ok (.tuple #[.atom "false", .nil, .nil, a]) := fun a cb => by
    simp [Elixir.Module.Types.Descr.«map_update_get_domains/5», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6» at h₁ h₂
  simp only [splitT, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2»] at h₁ h₂
  simp [Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Erlang.erlang.«not/1», Lynx.Term.isMember,
    Lynx.Except.andAlso, minus_nil, minus_nil0, app_nil0, app_nil_l, app_nil_r, append_list, gnil] at h₁ h₂
  -- The first run looks up the required domains and then the optional ones.
  obtain ⟨G, hG⟩ : ∃ G, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Dr)
      (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[dnf, Term.list Os, Term.list Rs]) = .ok G := by
    cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Dr) (.map [])
        (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
          #[dnf, Term.list Os, Term.list Rs]) with
    | error e => simp [h] at h₁
    | ok G => exact ⟨G, rfl⟩
  obtain ⟨g₁, V₁, M₁, a₁, rfl, hg₁, -⟩ := gd_bool (m + 1) _ _ _ _ _ hG
  simp only [hG, Lynx.Except.ok_bind] at h₁
  obtain ⟨G', hG'⟩ : ∃ G', Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Do) a₁
      (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[dnf, Term.list Os, Term.list Rs]) = .ok G' := by
    cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Do) a₁
        (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
          #[dnf, Term.list Os, Term.list Rs]) with
    | error e => simp [h] at h₁
    | ok G => exact ⟨G, rfl⟩
  obtain ⟨g₁', V₁', M₁', a₁', rfl, hg₁', -⟩ := gd_bool (m + 1) _ _ _ _ _ hG'
  simp only [hG', Lynx.Except.ok_bind] at h₁
  obtain ⟨E₁, hE⟩ : ∃ E₁, Erlang.lists.«map/2» (D (m + 2))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list M₁) = .ok E₁ := by
    cases h : Erlang.lists.«map/2» (D (m + 2))
        (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list M₁) with
    | error e => simp [h] at h₁
    | ok E => exact ⟨E, rfl⟩
  simp only [hE, Lynx.Except.ok_bind] at h₁
  -- The second run looks up all domains at once.
  obtain ⟨H, hH⟩ : ∃ H, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list (Dr ++ Do))
      (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[dnf, .nil, Term.list (Rs ++ Os)]) = .ok H := by
    cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list (Dr ++ Do)) (.map [])
        (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
          #[dnf, .nil, Term.list (Rs ++ Os)]) with
    | error e => simp [h] at h₂
    | ok H => exact ⟨H, rfl⟩
  obtain ⟨gg, VV, MM, aa, bb, eY, hx, -⟩ := gd_append_rel (m + 1) dnf (.map []) (.atom "true") _ _ hcb Dr Do hH hG hG'
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at eY
  obtain ⟨rfl, -, -, rfl⟩ := eY
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [hH, Lynx.Except.ok_bind] at h₂
    obtain ⟨E₂, hE'⟩ : ∃ E₂, Erlang.lists.«map/2» (D (m + 2))
        (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list (MM ++ M₁)) =
          .ok E₂ := by
      cases h : Erlang.lists.«map/2» (D (m + 2))
          (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list (MM ++ M₁)) with
      | error e => simp [h] at h₂
      | ok E => exact ⟨E, rfl⟩
    simp only [hE', Lynx.Except.ok_bind] at h₂
  all_goals
    rcases hg₁ with rfl | rfl <;> simp only [orElse_true_l, orElse_false_l, Lynx.Except.ok_bind] at h₁ h₂
  all_goals
    try simp only [append_list, app_nil_r, Lynx.Except.ok_bind] at h₁ h₂
    simp only [bind, Except.bind,
      Lynx.Except.tryWith] at h₁ h₂
    repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (revert h₁; simp only [*] at h₂; intro h₁))
  all_goals
    rename_i xX vX hX x96 v96 h96
    have hb : vX.2 = .atom "true" := by
      clear h₁ h₂
      repeat' split at hX
      all_goals first | (simp at hX; done) | (simp only [Except.ok.injEq] at hX; subst hX; rfl)
    rw [hb] at h₁ h₂
    split at h₁ <;> try (simp at h₁; done)
    rename_i n₁ N₁
    split at h₁ <;> try (simp at h₁; done)
    rename_i n₁' N₁'
    split at h₂ <;> try (simp at h₂; done)
    rename_i n₂ N₂
    split at h₂ <;> try (simp at h₂; done)
    rename_i n₂' N₂'
    rw [named_keys_append] at N₂
    obtain ⟨p, Np, Np'⟩ := bind_ok N₂
    have R₁ := named_keys_relB (m + 1) (h₁ := N₁) (h₂ := Np) (hab := relB_mk _ _ _ _ _ _ _)
    have R₂ := named_keys_relB (m + 1) (h₁ := N₁') (h₂ := Np') (hab := R₁)
    have e₂ : n₂' = n₂ := by
      simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
        Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Lynx.Except.orElse] at N₂'
      exact N₂'.symm
    subst e₂
    obtain ⟨u₁, B, e₁, f₁, u₂, e₂, f₂, rfl, rfl⟩ := R₂
    simp only at h₁ h₂
    split at h₁ <;> try (simp at h₁; done)
    rename_i U hU
    simp only [hU] at h₂
    split at h₁ <;> split at h₂ <;> simp only [Except.ok.injEq] at h₁ h₂ <;> subst h₁ h₂ <;>
      first | exact ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | simp_all

theorem dnf_opt_relB_keep (m : Nat) (bdd dnf : Term) (Rs Os Dr Do : List Term) (c : Term) (st₁ st₂ : Term) {r₁ r₂ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
      (.tuple #[Term.list Rs, Term.list Os, .atom "nil", Term.list Dr, Term.list Do]) (.tuple #[c, .atom "keep"])
      (.atom "true") st₁ = .ok r₁)
    (h₂ : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
      (splitT (Rs ++ Os) (.atom "nil") (Dr ++ Do)) (.tuple #[c, .atom "keep"])
      (.atom "true") st₂ = .ok r₂) : RelB r₁ r₂ := by
  have hcb : (D (m + 1)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
      #[dnf, Term.list Os, Term.list Rs]) #[] = (D (m + 1)).pure (.function false "Elixir.Module.Types.Descr"
        "-map_update_static_dnf/6-fun-0-" 0 #[dnf, .nil, Term.list (Rs ++ Os)]) #[] := by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-0-/0».pure,
      Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-0-/0».pure]
    simp [Elixir.Module.Types.Descr.«-map_update_static_dnf/6-fun-0-/3», append_list, app_nil_r]
  have gnil : ∀ a cb, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf .nil a (.atom "true") cb =
      .ok (.tuple #[.atom "false", .nil, .nil, a]) := fun a cb => by
    simp [Elixir.Module.Types.Descr.«map_update_get_domains/5», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6» at h₁ h₂
  simp only [splitT, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2»] at h₁ h₂
  simp [Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember,
    Lynx.Except.andAlso, minus_nil, minus_nil0, app_nil0, app_nil_l, app_nil_r, append_list, gnil] at h₁ h₂
  -- The first run looks up the required domains and then the optional ones.
  obtain ⟨G, hG⟩ : ∃ G, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Dr)
      (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[dnf, Term.list Os, Term.list Rs]) = .ok G := by
    cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Dr) (.map [])
        (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
          #[dnf, Term.list Os, Term.list Rs]) with
    | error e => simp [h] at h₁
    | ok G => exact ⟨G, rfl⟩
  obtain ⟨g₁, V₁, M₁, a₁, rfl, hg₁, -⟩ := gd_bool (m + 1) _ _ _ _ _ hG
  simp only [hG, Lynx.Except.ok_bind] at h₁
  obtain ⟨G', hG'⟩ : ∃ G', Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Do) a₁
      (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[dnf, Term.list Os, Term.list Rs]) = .ok G' := by
    cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Do) a₁
        (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
          #[dnf, Term.list Os, Term.list Rs]) with
    | error e => simp [h] at h₁
    | ok G => exact ⟨G, rfl⟩
  obtain ⟨g₁', V₁', M₁', a₁', rfl, hg₁', -⟩ := gd_bool (m + 1) _ _ _ _ _ hG'
  simp only [hG', Lynx.Except.ok_bind] at h₁
  obtain ⟨E₁, hE⟩ : ∃ E₁, Erlang.lists.«map/2» (D (m + 2))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list M₁) = .ok E₁ := by
    cases h : Erlang.lists.«map/2» (D (m + 2))
        (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list M₁) with
    | error e => simp [h] at h₁
    | ok E => exact ⟨E, rfl⟩
  simp only [hE, Lynx.Except.ok_bind] at h₁
  -- The second run looks up all domains at once.
  obtain ⟨H, hH⟩ : ∃ H, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list (Dr ++ Do))
      (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[dnf, .nil, Term.list (Rs ++ Os)]) = .ok H := by
    cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list (Dr ++ Do)) (.map [])
        (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
          #[dnf, .nil, Term.list (Rs ++ Os)]) with
    | error e => simp [h] at h₂
    | ok H => exact ⟨H, rfl⟩
  obtain ⟨gg, VV, MM, aa, bb, eY, hx, -⟩ := gd_append_rel (m + 1) dnf (.map []) (.atom "true") _ _ hcb Dr Do hH hG hG'
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at eY
  obtain ⟨rfl, -, -, rfl⟩ := eY
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [hH, Lynx.Except.ok_bind] at h₂
    obtain ⟨E₂, hE'⟩ : ∃ E₂, Erlang.lists.«map/2» (D (m + 2))
        (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list (MM ++ M₁)) =
          .ok E₂ := by
      cases h : Erlang.lists.«map/2» (D (m + 2))
          (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list (MM ++ M₁)) with
      | error e => simp [h] at h₂
      | ok E => exact ⟨E, rfl⟩
    simp only [hE', Lynx.Except.ok_bind] at h₂
  all_goals
    rcases hg₁ with rfl | rfl <;> simp only [orElse_true_l, orElse_false_l, Lynx.Except.ok_bind] at h₁ h₂
  all_goals
    try simp only [append_list, app_nil_r, Lynx.Except.ok_bind] at h₁ h₂
    simp only [bind, Except.bind,
      Lynx.Except.tryWith] at h₁ h₂
    repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (revert h₁; simp only [*] at h₂; intro h₁))
  all_goals
    rename_i xX vX hX x96 v96 h96
    have hb : vX.2 = .atom "true" := by
      clear h₁ h₂
      repeat' split at hX
      all_goals first | (simp at hX; done) | (simp only [Except.ok.injEq] at hX; subst hX; rfl)
    rw [hb] at h₁ h₂
    split at h₁ <;> try (simp at h₁; done)
    rename_i n₁ N₁
    split at h₁ <;> try (simp at h₁; done)
    rename_i n₁' N₁'
    split at h₂ <;> try (simp at h₂; done)
    rename_i n₂ N₂
    split at h₂ <;> try (simp at h₂; done)
    rename_i n₂' N₂'
    rw [named_keys_append] at N₂
    obtain ⟨p, Np, Np'⟩ := bind_ok N₂
    have R₁ := named_keys_relB (m + 1) (h₁ := N₁) (h₂ := Np) (hab := relB_mk _ _ _ _ _ _ _)
    have R₂ := named_keys_relB (m + 1) (h₁ := N₁') (h₂ := Np') (hab := R₁)
    have e₂ : n₂' = n₂ := by
      simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
        Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Lynx.Except.orElse] at N₂'
      exact N₂'.symm
    subst e₂
    obtain ⟨u₁, B, e₁, f₁, u₂, e₂, f₂, rfl, rfl⟩ := R₂
    simp only at h₁ h₂
    split at h₁ <;> try (simp at h₁; done)
    rename_i U hU
    simp only [hU] at h₂
    split at h₁ <;> split at h₂ <;> simp only [Except.ok.injEq] at h₁ h₂ <;> subst h₁ h₂ <;>
      first | exact ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | simp_all

theorem dnf_opt_relB_reject (m : Nat) (bdd dnf : Term) (Rs Os Dr Do : List Term) (c : Term) (st₁ st₂ : Term) {r₁ r₂ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
      (.tuple #[Term.list Rs, Term.list Os, .atom "nil", Term.list Dr, Term.list Do]) (.tuple #[c, .atom "reject"])
      (.atom "true") st₁ = .ok r₁)
    (h₂ : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
      (splitT (Rs ++ Os) (.atom "nil") (Do ++ Dr)) (.tuple #[c, .atom "reject"])
      (.atom "true") st₂ = .ok r₂) : RelB r₁ r₂ := by
  have hcb : (D (m + 1)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
      #[dnf, Term.list Os, Term.list Rs]) #[] = (D (m + 1)).pure (.function false "Elixir.Module.Types.Descr"
        "-map_update_static_dnf/6-fun-0-" 0 #[dnf, .nil, Term.list (Rs ++ Os)]) #[] := by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-0-/0».pure,
      Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-0-/0».pure]
    simp [Elixir.Module.Types.Descr.«-map_update_static_dnf/6-fun-0-/3», append_list, app_nil_r]
  have gnil : ∀ a cb, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf .nil a (.atom "true") cb =
      .ok (.tuple #[.atom "false", .nil, .nil, a]) := fun a cb => by
    simp [Elixir.Module.Types.Descr.«map_update_get_domains/5», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6» at h₁ h₂
  simp only [splitT, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2»] at h₁ h₂
  simp [Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember,
    Lynx.Except.andAlso, minus_nil, minus_nil0, app_nil0, app_nil_l, gnil] at h₁ h₂
  -- The first run looks up the required domains and then the optional ones.
  obtain ⟨G, hG⟩ : ∃ G, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Dr)
      (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[dnf, Term.list Os, Term.list Rs]) = .ok G := by
    cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Dr) (.map [])
        (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
          #[dnf, Term.list Os, Term.list Rs]) with
    | error e => simp [h] at h₁
    | ok G => exact ⟨G, rfl⟩
  obtain ⟨g₁, V₁, M₁, a₁, rfl, hg₁, -⟩ := gd_bool (m + 1) _ _ _ _ _ hG
  simp only [hG, Lynx.Except.ok_bind] at h₁
  obtain ⟨G', hG'⟩ : ∃ G', Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Do) a₁
      (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[dnf, Term.list Os, Term.list Rs]) = .ok G' := by
    cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Do) a₁
        (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
          #[dnf, Term.list Os, Term.list Rs]) with
    | error e => simp [h] at h₁
    | ok G => exact ⟨G, rfl⟩
  obtain ⟨g₁', V₁', M₁', a₁', rfl, hg₁', -⟩ := gd_bool (m + 1) _ _ _ _ _ hG'
  simp only [hG', Lynx.Except.ok_bind] at h₁
  obtain ⟨E₁, hE⟩ : ∃ E₁, Erlang.lists.«map/2» (D (m + 2))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list M₁) = .ok E₁ := by
    cases h : Erlang.lists.«map/2» (D (m + 2))
        (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list M₁) with
    | error e => simp [h] at h₁
    | ok E => exact ⟨E, rfl⟩
  simp only [hE, Lynx.Except.ok_bind] at h₁
  -- The second run looks up all domains at once.
  obtain ⟨H, hH⟩ : ∃ H, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list (Do ++ Dr))
      (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[dnf, .nil, Term.list (Rs ++ Os)]) = .ok H := by
    cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list (Do ++ Dr)) (.map [])
        (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
          #[dnf, .nil, Term.list (Rs ++ Os)]) with
    | error e => simp [h] at h₂
    | ok H => exact ⟨H, rfl⟩
  obtain ⟨gg, VV, MM, aa, bb, eY, hx, -⟩ :=
    gd_append_rel2 (m + 1) dnf (.map []) a₁ (.map []) (.atom "true") _ _ hcb Do Dr hH hG' hG
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at eY
  obtain ⟨rfl, eV, eM, rfl⟩ := eY
  rw [← list_inj eV, ← list_inj eM] at hx
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [hH, Lynx.Except.ok_bind] at h₂
    obtain ⟨E₂, hE'⟩ : ∃ E₂, Erlang.lists.«map/2» (D (m + 2))
        (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list (M₁ ++ M₁')) =
          .ok E₂ := by
      cases h : Erlang.lists.«map/2» (D (m + 2))
          (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list (M₁ ++ M₁')) with
      | error e => simp [h] at h₂
      | ok E => exact ⟨E, rfl⟩
    simp only [hE', Lynx.Except.ok_bind] at h₂
  all_goals
    rcases hg₁' with h | h <;> (try subst h) <;>
      simp only [orElse_true_l, orElse_false_l, Lynx.Except.ok_bind] at h₁ h₂
  all_goals
    try simp only [append_list, app_nil_r, Lynx.Except.ok_bind] at h₁ h₂
    simp only [bind, Except.bind, Lynx.Except.orElse,
      Lynx.Except.tryWith] at h₁ h₂
    repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (revert h₁; simp only [*] at h₂; intro h₁))
  all_goals
    rename_i xX vX hX x96 v96 h96
    have hb : vX.2 = .atom "true" := by
      clear h₁ h₂
      repeat' split at hX
      all_goals first | (simp at hX; done) | (simp only [Except.ok.injEq] at hX; subst hX; rfl)
    rw [hb] at h₁ h₂
    split at h₁ <;> try (simp at h₁; done)
    rename_i n₁ N₁
    split at h₁ <;> try (simp at h₁; done)
    rename_i n₁' N₁'
    split at h₂ <;> try (simp at h₂; done)
    rename_i n₂ N₂
    split at h₂ <;> try (simp at h₂; done)
    rename_i n₂' N₂'
    rw [named_keys_append] at N₂
    obtain ⟨p, Np, Np'⟩ := bind_ok N₂
    have R₁ := named_keys_relB (m + 1) (h₁ := N₁) (h₂ := Np) (hab := relB_mk _ _ _ _ _ _ _)
    have R₂ := named_keys_relB (m + 1) (h₁ := N₁') (h₂ := Np') (hab := R₁)
    have e₂ : n₂' = n₂ := by
      simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
        Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Lynx.Except.orElse] at N₂'
      exact N₂'.symm
    subst e₂
    obtain ⟨u₁, B, e₁, f₁, u₂, e₂, f₂, rfl, rfl⟩ := R₂
    simp only at h₁ h₂
    split at h₁ <;> try (simp at h₁; done)
    rename_i U hU
    simp only [hU] at h₂
    split at h₁ <;> split at h₂ <;> simp only [Except.ok.injEq] at h₁ h₂ <;> subst h₁ h₂ <;>
      first | exact ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | simp_all

theorem dnf_opt_relB (m : Nat) (bdd dnf : Term) (Rs Os Dr Do : List Term) (c : Term) (md : String) (hmd : Mode md)
    (st₁ st₂ : Term) {r₁ r₂ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
      (.tuple #[Term.list Rs, Term.list Os, .atom "nil", Term.list Dr, Term.list Do]) (.tuple #[c, .atom md])
      (.atom "true") st₁ = .ok r₁)
    (h₂ : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
      (splitT (Rs ++ Os) (.atom "nil") (if md = "reject" then Do ++ Dr else Dr ++ Do)) (.tuple #[c, .atom md])
      (.atom "true") st₂ = .ok r₂) : RelB r₁ r₂ := by
  rcases hmd with rfl | rfl | rfl
  · exact dnf_opt_relB_force m bdd dnf Rs Os Dr Do c st₁ st₂ h₁ h₂
  · exact dnf_opt_relB_keep m bdd dnf Rs Os Dr Do c st₁ st₂ h₁ h₂
  · exact dnf_opt_relB_reject m bdd dnf Rs Os Dr Do c st₁ st₂ h₁ h₂

theorem dnf_neg_relB_keep (m : Nat) (bdd dnf : Term) (Rq : Term) (N : List (Term × Term)) (Dr Do : List Term) (c : Term)
    (st₁ st₂ : Term) {r₁ r₂ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
      (.tuple #[Rq, .nil, .map N, Term.list Dr, Term.list Do]) (.tuple #[c, .atom "keep"])
      (.atom "true") st₁ = .ok r₁)
    (h₂ : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
      (.tuple #[Rq, .nil, .map N, Term.list (Dr ++ Do), .nil]) (.tuple #[c, .atom "keep"])
      (.atom "true") st₂ = .ok r₂) : RelB r₁ r₂ := by
  have gnil : ∀ a cb, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf .nil a (.atom "true") cb =
      .ok (.tuple #[.atom "false", .nil, .nil, a]) := fun a cb => by
    simp [Elixir.Module.Types.Descr.«map_update_get_domains/5», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6» at h₁ h₂
  simp [Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember,
    Lynx.Except.andAlso, app_nil_r, append_list, gnil] at h₁ h₂
  simp only [bind, Except.bind] at h₁ h₂
  repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (revert h₁; simp only [*] at h₂; intro h₁))
  rename_i xo opt2 hopt
  -- The first run looks up the required domains and then the optional ones.
  obtain ⟨G, hG⟩ : ∃ G, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Dr)
      (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[dnf, opt2, Rq]) = .ok G := by
    cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Dr) (.map [])
        (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
          #[dnf, opt2, Rq]) with
    | error e => simp [h] at h₁
    | ok G => exact ⟨G, rfl⟩
  obtain ⟨g₁, V₁, M₁, a₁, rfl, hg₁, -⟩ := gd_bool (m + 1) _ _ _ _ _ hG
  simp only [hG] at h₁
  obtain ⟨G', hG'⟩ : ∃ G', Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Do) a₁
      (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[dnf, opt2, Rq]) = .ok G' := by
    cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Do) a₁
        (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
          #[dnf, opt2, Rq]) with
    | error e => simp [h] at h₁
    | ok G => exact ⟨G, rfl⟩
  obtain ⟨g₁', V₁', M₁', a₁', rfl, hg₁', -⟩ := gd_bool (m + 1) _ _ _ _ _ hG'
  simp only [hG'] at h₁
  obtain ⟨E₁, hE⟩ : ∃ E₁, Erlang.lists.«map/2» (D (m + 2))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list M₁) = .ok E₁ := by
    cases h : Erlang.lists.«map/2» (D (m + 2))
        (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list M₁) with
    | error e => simp [h] at h₁
    | ok E => exact ⟨E, rfl⟩
  simp only [hE] at h₁
  -- The second run looks up all domains at once.
  obtain ⟨H, hH⟩ : ∃ H, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list (Dr ++ Do))
      (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[dnf, opt2, Rq]) = .ok H := by
    cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list (Dr ++ Do)) (.map [])
        (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
          #[dnf, opt2, Rq]) with
    | error e => simp [h] at h₂
    | ok H => exact ⟨H, rfl⟩
  obtain ⟨gg, VV, MM, aa, bb, eY, hx, -⟩ := gd_append_rel (m + 1) dnf (.map []) (.atom "true") _ _ rfl Dr Do hH hG hG'
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at eY
  obtain ⟨rfl, -, -, rfl⟩ := eY
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [hH] at h₂
    obtain ⟨E₂, hE'⟩ : ∃ E₂, Erlang.lists.«map/2» (D (m + 2))
        (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list (MM ++ M₁)) =
          .ok E₂ := by
      cases h : Erlang.lists.«map/2» (D (m + 2))
          (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list (MM ++ M₁)) with
      | error e => simp [h] at h₂
      | ok E => exact ⟨E, rfl⟩
    simp only [hE'] at h₂
  all_goals
    rcases hg₁ with rfl | rfl <;> simp only [orElse_true_l, orElse_false_l] at h₁ h₂
  all_goals
    try simp only [append_list, app_nil_r, Lynx.Except.ok_bind] at h₁ h₂
    try simp only [bind, Except.bind, Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Except.orElse, pure, Except.pure,
      Lynx.Except.tryWith] at h₁ h₂
    repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (revert h₁; simp only [*] at h₂; intro h₁))
  all_goals
    split at h₁ <;> try (simp at h₁; done)
    rename_i n₁ N₁
    split at h₁ <;> try (simp at h₁; done)
    rename_i n₁' N₁'
    split at h₂ <;> try (simp at h₂; done)
    rename_i n₂ N₂
    split at h₂ <;> try (simp at h₂; done)
    rename_i n₂' N₂'
    have R₁ := named_keys_relB (m + 1) (h₁ := N₁) (h₂ := N₂) (hab := relB_mk _ _ _ _ _ _ _)
    have R₂ := named_keys_relB (m + 1) (h₁ := N₁') (h₂ := N₂') (hab := R₁)
    obtain ⟨u₁, B, e₁, f₁, u₂, e₂, f₂, rfl, rfl⟩ := R₂
    try simp only at h₁ h₂
    split at h₁ <;> try (simp at h₁; done)
    rename_i U hU
    simp only [hU] at h₂
    split at h₁ <;> split at h₂ <;> simp only [Except.ok.injEq] at h₁ h₂ <;> subst h₁ h₂ <;>
      first | exact ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | simp_all


theorem dnf_neg_relB_force (m : Nat) (bdd dnf : Term) (Rq : Term) (N : List (Term × Term)) (Dr Do : List Term) (c : Term)
    (st₁ st₂ : Term) {r₁ r₂ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
      (.tuple #[Rq, .nil, .map N, Term.list Dr, Term.list Do]) (.tuple #[c, .atom "force"])
      (.atom "true") st₁ = .ok r₁)
    (h₂ : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
      (.tuple #[Rq, .nil, .map N, Term.list (Dr ++ Do), .nil]) (.tuple #[c, .atom "force"])
      (.atom "true") st₂ = .ok r₂) : RelB r₁ r₂ := by
  have gnil : ∀ a cb, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf .nil a (.atom "true") cb =
      .ok (.tuple #[.atom "false", .nil, .nil, a]) := fun a cb => by
    simp [Elixir.Module.Types.Descr.«map_update_get_domains/5», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6» at h₁ h₂
  simp [Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Erlang.erlang.«not/1», Lynx.Term.isMember,
    Lynx.Except.andAlso, app_nil_r, append_list, gnil] at h₁ h₂
  simp only [bind, Except.bind] at h₁ h₂
  repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (revert h₁; simp only [*] at h₂; intro h₁))
  rename_i xo opt2 hopt
  -- The first run looks up the required domains and then the optional ones.
  obtain ⟨G, hG⟩ : ∃ G, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Dr)
      (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[dnf, opt2, Rq]) = .ok G := by
    cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Dr) (.map [])
        (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
          #[dnf, opt2, Rq]) with
    | error e => simp [h] at h₁
    | ok G => exact ⟨G, rfl⟩
  obtain ⟨g₁, V₁, M₁, a₁, rfl, hg₁, -⟩ := gd_bool (m + 1) _ _ _ _ _ hG
  simp only [hG] at h₁
  obtain ⟨G', hG'⟩ : ∃ G', Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Do) a₁
      (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[dnf, opt2, Rq]) = .ok G' := by
    cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Do) a₁
        (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
          #[dnf, opt2, Rq]) with
    | error e => simp [h] at h₁
    | ok G => exact ⟨G, rfl⟩
  obtain ⟨g₁', V₁', M₁', a₁', rfl, hg₁', -⟩ := gd_bool (m + 1) _ _ _ _ _ hG'
  simp only [hG'] at h₁
  obtain ⟨E₁, hE⟩ : ∃ E₁, Erlang.lists.«map/2» (D (m + 2))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list M₁) = .ok E₁ := by
    cases h : Erlang.lists.«map/2» (D (m + 2))
        (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list M₁) with
    | error e => simp [h] at h₁
    | ok E => exact ⟨E, rfl⟩
  simp only [hE] at h₁
  -- The second run looks up all domains at once.
  obtain ⟨H, hH⟩ : ∃ H, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list (Dr ++ Do))
      (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[dnf, opt2, Rq]) = .ok H := by
    cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list (Dr ++ Do)) (.map [])
        (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
          #[dnf, opt2, Rq]) with
    | error e => simp [h] at h₂
    | ok H => exact ⟨H, rfl⟩
  obtain ⟨gg, VV, MM, aa, bb, eY, hx, -⟩ := gd_append_rel (m + 1) dnf (.map []) (.atom "true") _ _ rfl Dr Do hH hG hG'
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at eY
  obtain ⟨rfl, -, -, rfl⟩ := eY
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [hH] at h₂
    obtain ⟨E₂, hE'⟩ : ∃ E₂, Erlang.lists.«map/2» (D (m + 2))
        (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list (MM ++ M₁)) =
          .ok E₂ := by
      cases h : Erlang.lists.«map/2» (D (m + 2))
          (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list (MM ++ M₁)) with
      | error e => simp [h] at h₂
      | ok E => exact ⟨E, rfl⟩
    simp only [hE'] at h₂
  all_goals
    rcases hg₁ with rfl | rfl <;> simp only [orElse_true_l, orElse_false_l] at h₁ h₂
  all_goals
    try simp only [append_list, app_nil_r, Lynx.Except.ok_bind] at h₁ h₂
    try simp only [bind, Except.bind, Lynx.Except.guard, Lynx.Except.andAlso, Lynx.Except.orElse, pure, Except.pure,
      Lynx.Except.tryWith] at h₁ h₂
    repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (revert h₁; simp only [*] at h₂; intro h₁))
  all_goals
    split at h₁ <;> try (simp at h₁; done)
    rename_i n₁ N₁
    split at h₁ <;> try (simp at h₁; done)
    rename_i n₁' N₁'
    split at h₂ <;> try (simp at h₂; done)
    rename_i n₂ N₂
    split at h₂ <;> try (simp at h₂; done)
    rename_i n₂' N₂'
    have R₁ := named_keys_relB (m + 1) (h₁ := N₁) (h₂ := N₂) (hab := relB_mk _ _ _ _ _ _ _)
    have R₂ := named_keys_relB (m + 1) (h₁ := N₁') (h₂ := N₂') (hab := R₁)
    obtain ⟨u₁, B, e₁, f₁, u₂, e₂, f₂, rfl, rfl⟩ := R₂
    try simp only at h₁ h₂
    split at h₁ <;> try (simp at h₁; done)
    rename_i U hU
    simp only [hU] at h₂
    split at h₁ <;> split at h₂ <;> simp only [Except.ok.injEq] at h₁ h₂ <;> subst h₁ h₂ <;>
      first | exact ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | simp_all


theorem dnf_neg_relB_reject (m : Nat) (bdd dnf : Term) (Rq : Term) (N : List (Term × Term)) (Dr Do : List Term) (c : Term)
    (st₁ st₂ : Term) {r₁ r₂ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
      (.tuple #[Rq, .nil, .map N, Term.list Dr, Term.list Do]) (.tuple #[c, .atom "reject"])
      (.atom "true") st₁ = .ok r₁)
    (h₂ : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
      (.tuple #[Rq, .nil, .map N, Term.list (Do ++ Dr), .nil]) (.tuple #[c, .atom "reject"])
      (.atom "true") st₂ = .ok r₂) : RelB r₁ r₂ := by
  have gnil : ∀ a cb, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf .nil a (.atom "true") cb =
      .ok (.tuple #[.atom "false", .nil, .nil, a]) := fun a cb => by
    simp [Elixir.Module.Types.Descr.«map_update_get_domains/5», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6» at h₁ h₂
  simp [Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember,
    Lynx.Except.andAlso, gnil] at h₁ h₂
  simp only [bind, Except.bind] at h₁ h₂
  repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (revert h₁; simp only [*] at h₂; intro h₁))
  rename_i xo opt2 hopt
  -- The first run looks up the required domains and then the optional ones.
  obtain ⟨G, hG⟩ : ∃ G, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Dr)
      (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[dnf, opt2, Rq]) = .ok G := by
    cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Dr) (.map [])
        (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
          #[dnf, opt2, Rq]) with
    | error e => simp [h] at h₁
    | ok G => exact ⟨G, rfl⟩
  obtain ⟨g₁, V₁, M₁, a₁, rfl, hg₁, -⟩ := gd_bool (m + 1) _ _ _ _ _ hG
  simp only [hG] at h₁
  obtain ⟨G', hG'⟩ : ∃ G', Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Do) a₁
      (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[dnf, opt2, Rq]) = .ok G' := by
    cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Do) a₁
        (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
          #[dnf, opt2, Rq]) with
    | error e => simp [h] at h₁
    | ok G => exact ⟨G, rfl⟩
  obtain ⟨g₁', V₁', M₁', a₁', rfl, hg₁', -⟩ := gd_bool (m + 1) _ _ _ _ _ hG'
  simp only [hG'] at h₁
  obtain ⟨E₁, hE⟩ : ∃ E₁, Erlang.lists.«map/2» (D (m + 2))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list M₁) = .ok E₁ := by
    cases h : Erlang.lists.«map/2» (D (m + 2))
        (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list M₁) with
    | error e => simp [h] at h₁
    | ok E => exact ⟨E, rfl⟩
  simp only [hE] at h₁
  -- The second run looks up all domains at once.
  obtain ⟨H, hH⟩ : ∃ H, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list (Do ++ Dr))
      (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[dnf, opt2, Rq]) = .ok H := by
    cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list (Do ++ Dr)) (.map [])
        (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
          #[dnf, opt2, Rq]) with
    | error e => simp [h] at h₂
    | ok H => exact ⟨H, rfl⟩
  obtain ⟨gg, VV, MM, aa, bb, eY, hx, -⟩ :=
    gd_append_rel2 (m + 1) dnf (.map []) a₁ (.map []) (.atom "true") _ _ rfl Do Dr hH hG' hG
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at eY
  obtain ⟨rfl, eV, eM, rfl⟩ := eY
  rw [← list_inj eV, ← list_inj eM] at hx
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [hH] at h₂
    obtain ⟨E₂, hE'⟩ : ∃ E₂, Erlang.lists.«map/2» (D (m + 2))
        (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list (M₁ ++ M₁')) =
          .ok E₂ := by
      cases h : Erlang.lists.«map/2» (D (m + 2))
          (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list (M₁ ++ M₁')) with
      | error e => simp [h] at h₂
      | ok E => exact ⟨E, rfl⟩
    simp only [hE'] at h₂
  all_goals
    rcases hg₁' with h | h <;> (try subst h) <;>
      simp only [orElse_true_l, orElse_false_l] at h₁ h₂
  all_goals
    try simp only [append_list, app_nil_r] at h₁ h₂
    try simp only [bind, Except.bind, Lynx.Except.orElse] at h₁ h₂
    repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (revert h₁; simp only [*] at h₂; intro h₁))
  all_goals
    split at h₁ <;> try (simp at h₁; done)
    rename_i n₁ N₁
    split at h₁ <;> try (simp at h₁; done)
    rename_i n₁' N₁'
    split at h₂ <;> try (simp at h₂; done)
    rename_i n₂ N₂
    split at h₂ <;> try (simp at h₂; done)
    rename_i n₂' N₂'
    have R₁ := named_keys_relB (m + 1) (h₁ := N₁) (h₂ := N₂) (hab := relB_mk _ _ _ _ _ _ _)
    have R₂ := named_keys_relB (m + 1) (h₁ := N₁') (h₂ := N₂') (hab := R₁)
    obtain ⟨u₁, B, e₁, f₁, u₂, e₂, f₂, rfl, rfl⟩ := R₂
    try simp only at h₁ h₂
    split at h₁ <;> try (simp at h₁; done)
    rename_i U hU
    simp only [hU] at h₂
    split at h₁ <;> split at h₂ <;> simp only [Except.ok.injEq] at h₁ h₂ <;> subst h₁ h₂ <;>
      first | exact ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | simp_all


/-! Splits of gradual keys with required atoms and a negated set holding them: the updates at the atoms outside
the set and at the required atoms. -/


/-- List difference of atoms keeps the first list when no atom of the second is in it. -/
theorem minus_disj (ks A : List String) (h : ∀ s ∈ ks, s ∉ A) :
    Erlang.erlang.«--/2» (Term.list (ks.map Term.atom)) (Term.list (A.map Term.atom)) =
      .ok (Term.list (ks.map Term.atom)) := by
  have keep : ∀ (B : List String), (∀ s ∈ ks, s ∉ B) →
      List.foldl (fun acc y => List.eraseP (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc)
        (ks.map Term.atom) (B.map Term.atom) = ks.map Term.atom := by
    intro B hB
    induction B with
    | nil => rfl
    | cons b B ih =>
      simp only [List.map_cons, List.foldl_cons]
      have e : List.eraseP (fun x => decide (compareExact (x.fuel (.atom b)) x (.atom b) = .eq)) (ks.map Term.atom) =
          ks.map Term.atom := by
        apply List.eraseP_of_forall_not
        intro x mx
        obtain ⟨s, ms, rfl⟩ := List.mem_map.mp mx
        simp only [decide_eq_true_eq, compareExact_eq_atom, Term.atom.injEq]
        intro e; subst e; exact hB s ms List.mem_cons_self
      rw [e]
      exact ih fun s ms m => hB s ms (List.mem_cons_of_mem _ m)
  simp [Erlang.erlang.«--/2», Term.properList?_list, keep A h]






/-! Forced updates build the same maps whether they return the old values or not. -/

/-- `map_update_named_key/5` builds the same maps whether it reads the old values or not. -/
theorem named_key_ov (d : Dispatcher) (dnf key op bld ov₁ ov₂ : Term) {t₁ t₂ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_named_key/5» d dnf key op bld ov₁ = .ok t₁)
    (h₂ : Elixir.Module.Types.Descr.«map_update_named_key/5» d dnf key op bld ov₂ = .ok t₂) :
    ∃ bds o₁ o₂, t₁ = .tuple #[bds, o₁] ∧ t₂ = .tuple #[bds, o₂] := by
  unfold Elixir.Module.Types.Descr.«map_update_named_key/5» at h₁ h₂
  simp only [bind, Except.bind, Lynx.Except.guard, pure, Except.pure,
    Lynx.Except.tryWith] at h₁ h₂
  repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (revert h₁; simp only [*] at h₂; intro h₁))
  all_goals (repeat' split at h₁) <;> (try (cases h₁; done))
  all_goals (repeat' split at h₂) <;> (try (simp at h₂; done))
  all_goals (try (simp only [Except.ok.injEq] at h₁ h₂; subst h₁ h₂))
  all_goals first
    | exact ⟨_, _, _, rfl, rfl⟩
    | trace_state

theorem named_step_relB2 (d : Dispatcher) (dnf op req₁ req₂ s₁ s₂ bld ov₁ ov₂ fo key : Term) {a b r₁ r₂ : Term}
    (hab : RelB a b)
    (h₁ : Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9» d dnf op req₁ s₁ bld ov₁ fo key a = .ok r₁)
    (h₂ : Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9» d dnf op req₂ s₂ bld ov₂ fo key b = .ok r₂) :
    RelB r₁ r₂ := by
  obtain ⟨v₁, bd, e₁, f₁, v₂, e₂, f₂, rfl, rfl⟩ := hab
  obtain ⟨bds, old, B, k₁, b₁, a, e, f, rfl⟩ := named_step_maps d dnf op req₁ s₁ bld ov₁ fo key h₁
  obtain ⟨bds', old', B', k₂, b₂, a', e', f', rfl⟩ := named_step_maps d dnf op req₂ s₂ bld ov₂ fo key h₂
  obtain ⟨c, o₁, o₂, e₁', e₂'⟩ := named_key_ov d dnf key op bld ov₁ ov₂ k₁ k₂
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e₁' e₂'
  obtain ⟨rfl, -⟩ := e₁'
  obtain ⟨rfl, -⟩ := e₂'
  rw [b₁] at b₂; cases b₂
  exact ⟨_, _, _, _, _, _, _, rfl, rfl⟩

/-- `map_update_named_keys/8` gives the same maps whatever the keys' requirement, the static flag, and whether it reads
the old values. -/
theorem named_keys_relB2 (m : Nat) (dnf keys op bo req₁ req₂ s₁ s₂ rt₁ rt₂ : Term) {a b r₁ r₂ : Term}
    (hab : RelB a b)
    (h₁ : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 1)) a dnf keys op req₁ s₁ rt₁ bo = .ok r₁)
    (h₂ : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (m + 1)) b dnf keys op req₂ s₂ rt₂ bo = .ok r₂) :
    RelB r₁ r₂ := by
  simp only [Elixir.Module.Types.Descr.«map_update_named_keys/8», bind, Except.bind, pure, Except.pure] at h₁ h₂
  repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (revert h₁; simp only [*] at h₂; intro h₁))
  all_goals (split at h₁ <;> (try (cases h₁; done)))
  all_goals (split at h₂ <;> (try (simp at h₂; done)))
  all_goals
    refine foldl_relP RelB _ (fun x a b a' b' hab e₁ e₂ => ?_) keys a b hab h₁ h₂
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_keys/8-fun-0-/2».pure] at e₁ e₂
    exact named_step_relB2 _ _ _ _ _ _ _ _ _ _ _ _ hab e₁ e₂

theorem dnf_rt_relB_force (m : Nat) (bdd dnf Rk Ok neg Rd Od c st₁ st₂ : Term) {r₁ r₂ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
      (.tuple #[Rk, Ok, neg, Rd, Od]) (.tuple #[c, .atom "force"]) (.atom "true") st₁ = .ok r₁)
    (h₂ : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
      (.tuple #[Rk, Ok, neg, Rd, Od]) (.tuple #[c, .atom "force"]) (.atom "false") st₂ = .ok r₂) : RelB r₁ r₂ := by
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6» at h₁ h₂
  simp [Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Erlang.erlang.«not/1», Lynx.Term.isMember,
    Lynx.Except.andAlso] at h₁ h₂
  simp only [bind, Except.bind] at h₁ h₂
  repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (revert h₁; simp only [*] at h₂; intro h₁))
  rename_i xo opt2 hopt
  -- The first run looks up the domains.
  obtain ⟨G, hG⟩ : ∃ G, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf Rd (.map [])
      (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0 #[dnf, opt2, Rk]) =
      .ok G := by
    cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf Rd (.map [])
        (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0 #[dnf, opt2, Rk]) with
    | error e => simp [h] at h₁
    | ok G => exact ⟨G, rfl⟩
  obtain ⟨g₁, V₁, M₁, a₁, rfl, hg₁, -⟩ := gd_bool (m + 1) _ _ _ _ _ hG
  simp only [hG] at h₁
  obtain ⟨G', hG'⟩ : ∃ G', Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf Od a₁
      (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0 #[dnf, opt2, Rk]) =
      .ok G' := by
    cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf Od a₁
        (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0 #[dnf, opt2, Rk]) with
    | error e => simp [h] at h₁
    | ok G => exact ⟨G, rfl⟩
  obtain ⟨g₁', V₁', M₁', a₁', rfl, hg₁', -⟩ := gd_bool (m + 1) _ _ _ _ _ hG'
  simp only [hG'] at h₁
  obtain ⟨E₁, hE⟩ : ∃ E₁, Erlang.lists.«map/2» (D (m + 2))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list M₁) = .ok E₁ := by
    cases h : Erlang.lists.«map/2» (D (m + 2))
        (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list M₁) with
    | error e => simp [h] at h₁
    | ok E => exact ⟨E, rfl⟩
  simp only [hE] at h₁
  obtain ⟨Dm, hDm⟩ : ∃ Dm, Erlang.erlang.«++/2» Rd Od = .ok Dm := by
    cases h : Erlang.erlang.«++/2» Rd Od with
    | error e => simp [h] at h₂
    | ok Dm => exact ⟨Dm, rfl⟩
  simp only [hDm] at h₁ h₂
  obtain ⟨F, hF, bF⟩ := orElse_boolT hg₁ hg₁'
  simp only [hF] at h₁
  have oT : Lynx.Except.orElse (.ok F) (.ok (.atom "true")) true = .ok (.atom "true") := by
    rcases bF with rfl | rfl <;> rfl
  simp only [oT] at h₁ h₂
  all_goals
    try simp only [
      Lynx.Except.tryWith] at h₁ h₂
    repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (revert h₁; simp only [*] at h₂; intro h₁))
    -- The found flags differ, but only end in the accumulators.
    split at h₁ <;> (try (cases h₁; done))
    split at h₂ <;> (try (simp at h₂; done))
    repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (revert h₁; simp only [*] at h₂; intro h₁))
  all_goals
    split at h₁ <;> try (simp at h₁; done)
    rename_i n₁ N₁
    split at h₁ <;> try (simp at h₁; done)
    rename_i n₁' N₁'
    split at h₂ <;> try (simp at h₂; done)
    rename_i n₂ N₂
    split at h₂ <;> try (simp at h₂; done)
    rename_i n₂' N₂'
    have R₁ := named_keys_relB2 (m + 1) (h₁ := N₁) (h₂ := N₂) (hab := relB_mk _ _ _ _ _ _ _)
    have R₂ := named_keys_relB2 (m + 1) (h₁ := N₁') (h₂ := N₂') (hab := R₁)
    obtain ⟨u₁, B, e₁, f₁, u₂, e₂, f₂, rfl, rfl⟩ := R₂
    try simp only at h₁ h₂
    split at h₁ <;> try (simp at h₁; done)
    rename_i U hU
    simp only [hU] at h₂
    split at h₁ <;> split at h₂ <;> simp only [Except.ok.injEq] at h₁ h₂ <;> subst h₁ h₂ <;>
      first | exact ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | simp_all

theorem static_rt_rel_ne (m : Nat) (descr Rk Ok neg Rd Od c st₁ st₂ : Term) (hd : descr ≠ .atom "term") {r₁ r₂ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 2)) descr (.tuple #[Rk, Ok, neg, Rd, Od])
      (.tuple #[c, .atom "force"]) (.atom "true") st₁ = .ok r₁)
    (h₂ : Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 2)) descr (.tuple #[Rk, Ok, neg, Rd, Od])
      (.tuple #[c, .atom "force"]) (.atom "false") st₂ = .ok r₂) :
    r₁ = r₂ ∨ RelB r₁ r₂ := by
  rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at h₁ h₂
  simp only [bind, Except.bind, Lynx.Except.guard, pure, Except.pure,
    Lynx.Except.tryWith] at h₁ h₂
  repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (revert h₁; simp only [*] at h₂; intro h₁))
  all_goals first
    | (simp only [Except.ok.injEq] at h₁ h₂; subst h₁ h₂; exact Or.inl rfl)
    | exact Or.inr (dnf_rt_relB_force _ _ _ _ _ _ _ _ _ _ _ h₁ h₂)
    | exact absurd rfl hd
    | (split at h₁ <;> split at h₂ <;> simp_all)
    | trace_state

/-- Forcing, `map_update_static/5` gives the same maps whether it returns the old values or not. -/
theorem static_rt_rel (m : Nat) (descr Rk Ok neg Rd Od c st₁ st₂ : Term) {r₁ r₂ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 2)) descr (.tuple #[Rk, Ok, neg, Rd, Od])
      (.tuple #[c, .atom "force"]) (.atom "true") st₁ = .ok r₁)
    (h₂ : Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 2)) descr (.tuple #[Rk, Ok, neg, Rd, Od])
      (.tuple #[c, .atom "force"]) (.atom "false") st₂ = .ok r₂) :
    r₁ = r₂ ∨ RelB r₁ r₂ := by
  by_cases h : descr = .atom "term"
  · subst h
    rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at h₁ h₂
    simp only at h₁ h₂
    exact static_rt_rel_ne m _ _ _ _ _ _ _ _ _ (by simp) h₁ h₂
  · exact static_rt_rel_ne m descr _ _ _ _ _ _ _ _ h h₁ h₂


/-! The shapes of the splits of keys. -/

section
variable {V : Type}

/-- Splits of keys `map_update_static_dnf/6` reads like static ones: without a negated set, the required and optional
atoms and domains; with one and without atoms, the domains; or required atoms inside a negated set; with the keys
`KP`. -/
def GForm (s : Term) (KP : MKey → Prop) : Prop :=
  (∃ Rs Os Ds Ds' : List Term, s = .tuple #[Term.list Rs, Term.list Os, .atom "nil", Term.list Ds, Term.list Ds'] ∧
    SplitOk (Rs ++ Os) (.atom "nil") (Ds ++ Ds') ∧ ∀ κ, SplitKey (Rs ++ Os) (.atom "nil") (Ds ++ Ds') κ ↔ KP κ) ∨
  (∃ (N : List (Term × Term)) (Ds Ds' : List Term), s = .tuple #[.nil, .nil, .map N, Term.list Ds, Term.list Ds'] ∧
    SplitOk [] (.map N) (Ds ++ Ds') ∧ (∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧
    ∀ κ, SplitKey [] (.map N) (Ds ++ Ds') κ ↔ KP κ) ∨
  (∃ (A : List String) (N : List (Term × Term)) (Ds Ds' : List Term),
    s = .tuple #[Term.list (A.map Term.atom), .nil, .map N, Term.list Ds, Term.list Ds'] ∧
    SplitOk [] (.map N) (Ds ++ Ds') ∧ (∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧
    (∀ a ∈ A, mapLookup N (.atom a) ≠ none) ∧
    ∀ κ, ((∃ a ∈ A, κ = .atom a) ∨ SplitKey [] (.map N) (Ds ++ Ds') κ) ↔ KP κ)

end



/-! The maps of updates at keys of the shapes, as those of static splits. -/


/-- Static splits: of atoms, of the atoms outside a negated set, or of required atoms inside one, with keys `KP`. -/
def SForm (s : Term) (KP : MKey → Prop) : Prop :=
  (∃ rs Ds : List Term, s = splitT rs (.atom "nil") Ds ∧ SplitOk rs (.atom "nil") Ds ∧
    ∀ κ, SplitKey rs (.atom "nil") Ds κ ↔ KP κ) ∨
  (∃ (N : List (Term × Term)) (Ds : List Term), s = splitT [] (.map N) Ds ∧ SplitOk [] (.map N) Ds ∧
    (∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧ ∀ κ, SplitKey [] (.map N) Ds κ ↔ KP κ) ∨
  (∃ (A : List String) (N : List (Term × Term)) (Ds : List Term), s = splitT (A.map Term.atom) (.map N) Ds ∧
    SplitOk [] (.map N) Ds ∧ (∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧ (∀ a ∈ A, mapLookup N (.atom a) ≠ none) ∧
    ∀ κ, ((∃ a ∈ A, κ = .atom a) ∨ SplitKey [] (.map N) Ds κ) ↔ KP κ)

theorem splitOk_swap {rs : List Term} {neg : Term} {A B : List Term} (h : SplitOk rs neg (A ++ B)) :
    SplitOk rs neg (B ++ A) :=
  ⟨h.hrs, h.hneg, fun d md => h.hds d (List.mem_append.mpr (List.mem_append.mp md).symm),
    ⟨fun m => h.hatom.mp (List.mem_append.mpr (List.mem_append.mp m).symm),
     fun e => List.mem_append.mpr (List.mem_append.mp (h.hatom.mpr e)).symm⟩⟩

theorem splitKey_swap {rs : List Term} {neg : Term} {A B : List Term} (κ : MKey) :
    SplitKey rs neg (B ++ A) κ ↔ SplitKey rs neg (A ++ B) κ := by
  cases κ <;> simp [SplitKey, or_comm]

/-- Splits of the shapes update with the maps of static splits. -/
theorem dnf_gform_relB {s : Term} {KP : MKey → Prop} (hs : GForm s KP) (md : String) (hmd : Mode md) :
    ∃ s', SForm s' KP ∧ ∀ (m : Nat) (bdd dnf c st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf s (.tuple #[c, .atom md])
        (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf s' (.tuple #[c, .atom md])
        (.atom "true") st₂ = .ok r₂ → RelB r₁ r₂ := by
  have sel : ∀ (Ds Ds' : List Term), ∃ L : List Term, (L = Ds ++ Ds' ∨ L = Ds' ++ Ds) ∧
      (md = "reject" → L = Ds' ++ Ds) ∧ (md ≠ "reject" → L = Ds ++ Ds') := fun Ds Ds' => by
    by_cases h : md = "reject"
    · exact ⟨Ds' ++ Ds, Or.inr rfl, fun _ => rfl, fun h' => absurd h h'⟩
    · exact ⟨Ds ++ Ds', Or.inl rfl, fun h' => absurd h' h, fun _ => rfl⟩
  have okL : ∀ {rs neg} {Ds Ds' L : List Term}, (L = Ds ++ Ds' ∨ L = Ds' ++ Ds) → SplitOk rs neg (Ds ++ Ds') →
      SplitOk rs neg L := fun hL ok => by rcases hL with rfl | rfl; exact ok; exact splitOk_swap ok
  have keyL : ∀ {rs neg} {Ds Ds' L : List Term}, (L = Ds ++ Ds' ∨ L = Ds' ++ Ds) → ∀ κ,
      SplitKey rs neg L κ ↔ SplitKey rs neg (Ds ++ Ds') κ := fun hL κ => by
    rcases hL with rfl | rfl; exact Iff.rfl; exact splitKey_swap κ
  rcases hs with ⟨Rs, Os, Ds, Ds', rfl, ok, sk⟩ | ⟨N, Ds, Ds', rfl, ok, na, sk⟩ | ⟨A, N, Ds, Ds', rfl, ok, na, hA, sk⟩
  · obtain ⟨L, hL, hr, hn⟩ := sel Ds Ds'
    refine ⟨splitT (Rs ++ Os) (.atom "nil") L, Or.inl ⟨_, L, rfl, okL hL ok, fun κ => (keyL hL κ).trans (sk κ)⟩, ?_⟩
    intro m bdd dnf c st₁ st₂ r₁ r₂ h₁ h₂
    refine dnf_opt_relB m bdd dnf Rs Os Ds Ds' c md hmd st₁ st₂ h₁ ?_
    by_cases h : md = "reject"
    · rw [ite_eq_left h, ← hr h]; exact h₂
    · rw [ite_eq_right h, ← hn h]; exact h₂
  · obtain ⟨L, hL, hr, hn⟩ := sel Ds Ds'
    refine ⟨splitT [] (.map N) L, Or.inr (Or.inl ⟨N, L, rfl, okL hL ok, na, fun κ => (keyL hL κ).trans (sk κ)⟩), ?_⟩
    intro m bdd dnf c st₁ st₂ r₁ r₂ h₁ h₂
    rcases hmd with rfl | rfl | rfl
    · exact dnf_neg_relB_force m bdd dnf .nil N Ds Ds' c st₁ st₂ h₁ (by rw [← hn (by decide)] at *; exact h₂)
    · exact dnf_neg_relB_keep m bdd dnf .nil N Ds Ds' c st₁ st₂ h₁ (by rw [← hn (by decide)] at *; exact h₂)
    · exact dnf_neg_relB_reject m bdd dnf .nil N Ds Ds' c st₁ st₂ h₁ (by rw [← hr rfl] at *; exact h₂)
  · obtain ⟨L, hL, hr, hn⟩ := sel Ds Ds'
    refine ⟨splitT (A.map Term.atom) (.map N) L, Or.inr (Or.inr ⟨A, N, L, rfl, okL hL ok, na, hA,
      fun κ => (or_congr_right (keyL hL κ)).trans (sk κ)⟩), ?_⟩
    intro m bdd dnf c st₁ st₂ r₁ r₂ h₁ h₂
    rcases hmd with rfl | rfl | rfl
    · exact dnf_neg_relB_force m bdd dnf _ N Ds Ds' c st₁ st₂ h₁ (by rw [← hn (by decide)] at *; exact h₂)
    · exact dnf_neg_relB_keep m bdd dnf _ N Ds Ds' c st₁ st₂ h₁ (by rw [← hn (by decide)] at *; exact h₂)
    · exact dnf_neg_relB_reject m bdd dnf _ N Ds Ds' c st₁ st₂ h₁ (by rw [← hr rfl] at *; exact h₂)

theorem static_split_rel_ne (m : Nat) (descr s s' op st₁ st₂ : Term) (hd : descr ≠ .atom "term")
    (HR : ∀ bdd dnf {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf s op (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf s' op (.atom "true") st₂ = .ok r₂ →
      RelB r₁ r₂) {r₁ r₂ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 2)) descr s op (.atom "true") st₁ = .ok r₁)
    (h₂ : Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 2)) descr s' op (.atom "true") st₂ = .ok r₂) :
    r₁ = r₂ ∨ RelB r₁ r₂ := by
  rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at h₁ h₂
  simp only [bind, Except.bind, Lynx.Except.guard, pure, Except.pure,
    Lynx.Except.tryWith] at h₁ h₂
  repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (revert h₁; simp only [*] at h₂; intro h₁))
  all_goals first
    | (simp only [Except.ok.injEq] at h₁ h₂; subst h₁ h₂; exact Or.inl rfl)
    | exact Or.inr (HR _ _ h₁ h₂)
    | exact absurd rfl hd
    | (split at h₁ <;> split at h₂ <;> simp_all)
    | trace_state

/-- `map_update_static/5` on splits updating with the same maps gives the same maps. -/
theorem static_split_rel (m : Nat) (descr s s' op st₁ st₂ : Term)
    (HR : ∀ bdd dnf {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf s op (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf s' op (.atom "true") st₂ = .ok r₂ →
      RelB r₁ r₂) {r₁ r₂ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 2)) descr s op (.atom "true") st₁ = .ok r₁)
    (h₂ : Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 2)) descr s' op (.atom "true") st₂ = .ok r₂) :
    r₁ = r₂ ∨ RelB r₁ r₂ := by
  by_cases h : descr = .atom "term"
  · subst h
    rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at h₁ h₂
    simp only at h₁ h₂
    exact static_split_rel_ne m _ s s' op st₁ st₂ (by simp) HR h₁ h₂
  · exact static_split_rel_ne m descr s s' op st₁ st₂ h HR h₁ h₂

section
variable {t : Term} {n : Nat}

theorem ds_of {l : List Term} (h : ∀ d ∈ l, ∃ s ∈ domainKinds, d = .atom s) :
    ∃ A : List String, l = A.map Term.atom ∧ ∀ s ∈ A, s ∈ domainKinds := by
  obtain ⟨A, rfl⟩ := atoms_of fun d md => let ⟨s, _, e⟩ := h d md; ⟨s, e⟩
  refine ⟨A, rfl, fun s ms => ?_⟩
  obtain ⟨s', ms', e⟩ := h _ (List.mem_map_of_mem ms)
  cases e; exact ms'


end




/-! Upper bounds of updates of gradual map types. -/



/-- `map_update/5` with a gradual value updates the dynamic part of the map type with the value's dynamic part. -/
theorem upd5_gval {m : Nat} (X : List (Term × Term)) {key mode s : Term} {Zv : List (Term × Term)} {Dv : Term}
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok s)
    (hmode : mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject")
    (hZ : mapLookup Zv (.atom "dynamic") = some Dv)
    (hmo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (.atom "true")) :
    Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key (.map Zv) mode (.atom "true") =
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map (dynG X)) s
        (.tuple #[.tuple #[.atom "constant", .tuple #[Dv, .atom "false"]], mode]) (.atom "true") := by
  have hmo' : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (X.filter fun entry =>
      !decide (compareExact ((Term.atom "dynamic").fuel entry.fst) (Term.atom "dynamic") entry.fst = .eq))) =
      .ok (.atom "true") := hmo
  unfold Elixir.Module.Types.Descr.«map_update/5»
  rw [Elixir.Module.Types.Descr.«map_gradual/1».eq_def]
  cases hX : mapLookup X (.atom "dynamic") <;>
    rcases hmode with rfl | rfl | rfl <;>
    simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», hk, getMapKeys_single, hZ, hX,
      dynG, Erlang.maps.«remove/2», hmo'] <;> rfl

/-- `map_update/5` with a gradual value on a map type whose static part may hold something other than maps:
`:badmap`. -/
theorem upd5_gval_bad {m : Nat} (X : List (Term × Term)) {key mode s : Term} {Zv : List (Term × Term)} {Dv : Term}
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok s)
    (hmode : mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject")
    (hZ : mapLookup Zv (.atom "dynamic") = some Dv)
    (hmo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (.atom "false")) :
    Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key (.map Zv) mode (.atom "true") = .ok (.atom "badmap") := by
  have hmo' : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (X.filter fun entry =>
      !decide (compareExact ((Term.atom "dynamic").fuel entry.fst) (Term.atom "dynamic") entry.fst = .eq))) =
      .ok (.atom "false") := hmo
  unfold Elixir.Module.Types.Descr.«map_update/5»
  rw [Elixir.Module.Types.Descr.«map_gradual/1».eq_def]
  rcases hmode with rfl | rfl | rfl <;>
    simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», hk, getMapKeys_single, hZ,
      Erlang.maps.«remove/2», hmo', Elixir.Module.Types.Descr.«map_update_unchecked/4»]


/-- `empty?/1` of a gradual type is that of its dynamic part. -/
theorem empty_gval {Zv : List (Term × Term)} {Dv : Term} (hZ : mapLookup Zv (.atom "dynamic") = some Dv)
    (sD : Dv = .atom "term" ∨ ∃ DX, Dv = .map DX ∧ mapLookup DX (.atom "dynamic") = none) (m : Nat) :
    Elixir.Module.Types.Descr.«empty?/1» (D m) (.map Zv) = Elixir.Module.Types.Descr.«empty?/1» (D m) Dv := by
  rcases sD with rfl | ⟨DX, rfl, sX⟩
  · simp only [Elixir.Module.Types.Descr.«empty?/1»]
    rw [Elixir.Module.Types.Descr.«empty_seen?/2».eq_def]
    simp [getMapKeys_single, hZ]
  · simp only [Elixir.Module.Types.Descr.«empty?/1»]
    rw [Elixir.Module.Types.Descr.«empty_seen?/2».eq_def, Elixir.Module.Types.Descr.«empty_seen?/2».eq_def]
    simp [getMapKeys_single, hZ, sX]

end Elixir.STTDescrProofsTest.Nest
