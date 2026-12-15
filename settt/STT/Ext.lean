import STT.Domain

/-!
# Extensional equality

`Ext` is bisimilarity, defined coinductively: two values are equal when they are equal data,
closures that return equal results on every argument, or sets with the same members.
-/

namespace STT

/-- One step of bisimilarity, with `R` relating the components. -/
def Step (R : D → D → Prop) : D → D → Prop
  | .atom a, .atom b => a = b
  | .int m, .int n => m = n
  | .pair a b, .pair c d => R a c ∧ R b d
  | .clo σ b, .clo τ c =>
      (∀ u w, Apply (.clo σ b) u w → ∃ w', Apply (.clo τ c) u w' ∧ R w w') ∧
      (∀ u w', Apply (.clo τ c) u w' → ∃ w, Apply (.clo σ b) u w ∧ R w w')
  | .set _ f, .set _ g => (∀ a, ∃ b, R (f a) (g b)) ∧ (∀ b, ∃ a, R (f a) (g b))
  | _, _ => False

def Bisimulation (R : D → D → Prop) : Prop := ∀ v w, R v w → Step R v w

def Ext (v w : D) : Prop := ∃ R, Bisimulation R ∧ R v w

theorem Step.mono {R S : D → D → Prop} (h : ∀ v w, R v w → S v w) :
    ∀ v w, Step R v w → Step S v w
  | .atom _, .atom _, hs => hs
  | .int _, .int _, hs => hs
  | .pair _ _, .pair _ _, hs => ⟨h _ _ hs.1, h _ _ hs.2⟩
  | .clo _ _, .clo _ _, hs =>
    ⟨fun u w hw => let ⟨w', h₁, h₂⟩ := hs.1 u w hw; ⟨w', h₁, h _ _ h₂⟩,
     fun u w' hw => let ⟨w, h₁, h₂⟩ := hs.2 u w' hw; ⟨w, h₁, h _ _ h₂⟩⟩
  | .set _ _, .set _ _, hs =>
    ⟨fun a => let ⟨b, hb⟩ := hs.1 a; ⟨b, h _ _ hb⟩, fun b => let ⟨a, ha⟩ := hs.2 b; ⟨a, h _ _ ha⟩⟩
  | .atom _, .int _, hs | .atom _, .pair _ _, hs | .atom _, .clo _ _, hs | .atom _, .set _ _, hs
  | .int _, .atom _, hs | .int _, .pair _ _, hs | .int _, .clo _ _, hs | .int _, .set _ _, hs
  | .pair _ _, .atom _, hs | .pair _ _, .int _, hs | .pair _ _, .clo _ _, hs
  | .pair _ _, .set _ _, hs | .clo _ _, .atom _, hs | .clo _ _, .int _, hs
  | .clo _ _, .pair _ _, hs | .clo _ _, .set _ _, hs | .set _ _, .atom _, hs
  | .set _ _, .int _, hs | .set _ _, .pair _ _, hs | .set _ _, .clo _ _, hs => hs.elim

namespace Ext

theorem coind {R : D → D → Prop} (hR : Bisimulation R) {v w : D} (h : R v w) : Ext v w :=
  ⟨R, hR, h⟩

theorem step {v w : D} (h : Ext v w) : Step Ext v w := by
  obtain ⟨R, hR, hvw⟩ := h
  exact Step.mono (fun _ _ h => ⟨R, hR, h⟩) v w (hR v w hvw)

theorem refl (v : D) : Ext v v := by
  refine coind (R := Eq) ?_ rfl
  intro v w h
  subst h
  cases v with
  | atom | int => rfl
  | pair => exact ⟨rfl, rfl⟩
  | clo => exact ⟨fun _ w h => ⟨w, h, rfl⟩, fun _ w h => ⟨w, h, rfl⟩⟩
  | set => exact ⟨fun a => ⟨a, rfl⟩, fun b => ⟨b, rfl⟩⟩

theorem symm {v w : D} (h : Ext v w) : Ext w v := by
  refine coind (R := fun v w => Ext w v) ?_ h
  intro v w h
  have hs := step h
  cases v <;> cases w <;> simp only [Step] at hs ⊢
  all_goals first
    | exact hs.symm
    | exact ⟨hs.1, hs.2⟩
    | exact ⟨fun u w hw => let ⟨w', h₁, h₂⟩ := hs.2 u w hw; ⟨w', h₁, h₂⟩,
             fun u w' hw => let ⟨w, h₁, h₂⟩ := hs.1 u w' hw; ⟨w, h₁, h₂⟩⟩
    | exact ⟨fun a => let ⟨b, hb⟩ := hs.2 a; ⟨b, hb⟩, fun b => let ⟨a, ha⟩ := hs.1 b; ⟨a, ha⟩⟩

theorem trans {u v w : D} (h₁ : Ext u v) (h₂ : Ext v w) : Ext u w := by
  refine coind (R := fun u w => ∃ v, Ext u v ∧ Ext v w) ?_ ⟨v, h₁, h₂⟩
  intro u w ⟨v, h₁, h₂⟩
  have s₁ := step h₁
  have s₂ := step h₂
  cases u <;> cases v <;> simp only [Step] at s₁ <;> cases w <;> simp only [Step] at s₂ ⊢
  all_goals first
    | exact s₁.trans s₂
    | exact ⟨⟨_, s₁.1, s₂.1⟩, ⟨_, s₁.2, s₂.2⟩⟩
    | exact ⟨fun x r hr =>
                let ⟨r', h, e⟩ := s₁.1 x r hr
                let ⟨r'', h', e'⟩ := s₂.1 x r' h
                ⟨r'', h', r', e, e'⟩,
             fun x r'' hr =>
                let ⟨r', h, e'⟩ := s₂.2 x r'' hr
                let ⟨r, h', e⟩ := s₁.2 x r' h
                ⟨r, h', r', e, e'⟩⟩
    | exact ⟨fun a => let ⟨b, e⟩ := s₁.1 a; let ⟨c, e'⟩ := s₂.1 b; ⟨c, _, e, e'⟩,
             fun c => let ⟨b, e'⟩ := s₂.2 c; let ⟨a, e⟩ := s₁.2 b; ⟨a, _, e, e'⟩⟩

theorem atom_iff {a : String} {w : D} : Ext (.atom a) w ↔ w = .atom a := by
  constructor
  · intro h
    have hs := step h
    cases w <;> simp only [Step] at hs
    rw [hs]
  · rintro rfl; exact refl _

theorem int_iff {n : Int} {w : D} : Ext (.int n) w ↔ w = .int n := by
  constructor
  · intro h
    have hs := step h
    cases w <;> simp only [Step] at hs
    rw [hs]
  · rintro rfl; exact refl _

theorem pair_inv {a b w : D} (h : Ext (.pair a b) w) : ∃ c d, w = .pair c d ∧ Ext a c ∧ Ext b d := by
  have hs := step h
  cases w <;> simp only [Step] at hs
  exact ⟨_, _, rfl, hs⟩

theorem clo_inv {σ : Nat → PV} {b : Tm} {w : D} (h : Ext (.clo σ b) w) : ∃ τ c, w = .clo τ c := by
  have hs := step h
  cases w <;> simp only [Step] at hs
  exact ⟨_, _, rfl⟩

theorem set_inv {α : Type} {f : α → D} {w : D} (h : Ext (.set α f) w) :
    ∃ β g, w = .set β g ∧ (∀ a, ∃ b, Ext (f a) (g b)) ∧ (∀ b, ∃ a, Ext (f a) (g b)) := by
  have hs := step h
  cases w <;> simp only [Step] at hs
  exact ⟨_, _, rfl, hs⟩

theorem pair {a b c d : D} (h₁ : Ext a c) (h₂ : Ext b d) : Ext (.pair a b) (.pair c d) := by
  refine coind (R := fun x y => Ext x y ∨ (x = .pair a b ∧ y = .pair c d)) ?_ (Or.inr ⟨rfl, rfl⟩)
  rintro x y (h | ⟨rfl, rfl⟩)
  · exact Step.mono (fun _ _ h => Or.inl h) x y (step h)
  · exact ⟨Or.inl h₁, Or.inl h₂⟩

theorem set {α β : Type} {f : α → D} {g : β → D} (h₁ : ∀ a, ∃ b, Ext (f a) (g b))
    (h₂ : ∀ b, ∃ a, Ext (f a) (g b)) : Ext (.set α f) (.set β g) := by
  refine coind (R := fun x y => Ext x y ∨ (x = .set α f ∧ y = .set β g)) ?_ (Or.inr ⟨rfl, rfl⟩)
  rintro x y (h | ⟨rfl, rfl⟩)
  · exact Step.mono (fun _ _ h => Or.inl h) x y (step h)
  · exact ⟨fun a => let ⟨b, e⟩ := h₁ a; ⟨b, Or.inl e⟩, fun b => let ⟨a, e⟩ := h₂ b; ⟨a, Or.inl e⟩⟩

theorem apply {f g u r : D} (h : Ext f g) (hr : Apply f u r) : ∃ r', Apply g u r' ∧ Ext r r' := by
  have hs := step h
  cases f <;> simp only [Apply] at hr
  cases g <;> simp only [Step] at hs
  exact hs.1 u r hr

end Ext

/-- A predicate on values that respects extensional equality. Types denote closed predicates. -/
def Closed (X : D → Prop) : Prop := ∀ v w, X v → Ext v w → X w

/-- Membership in a set, up to extensional equality. -/
def Mem (m : D) : D → Prop
  | .set _ f => ∃ a, Ext m (f a)
  | _ => False

def IsSet : D → Prop
  | .set _ _ => True
  | _ => False

theorem Mem.left {m m' s : D} (h : Mem m s) (e : Ext m m') : Mem m' s := by
  cases s <;> simp only [Mem] at h ⊢
  obtain ⟨a, ha⟩ := h
  exact ⟨a, e.symm.trans ha⟩

theorem Mem.right {m s s' : D} (h : Mem m s) (e : Ext s s') : Mem m s' := by
  cases s <;> simp only [Mem] at h
  obtain ⟨_, g, rfl, h₁, _⟩ := e.set_inv
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h₁ a
  exact ⟨b, ha.trans hb⟩

theorem IsSet.ext {s s' : D} (h : IsSet s) (e : Ext s s') : IsSet s' := by
  cases s <;> simp only [IsSet] at h
  obtain ⟨_, _, rfl, _⟩ := e.set_inv
  trivial

theorem Mem.isSet {m s : D} (h : Mem m s) : IsSet s := by
  cases s <;> simp_all [Mem, IsSet]

/-- Extensionality of sets. -/
theorem ext_of_mem {s s' : D} (hs : IsSet s) (hs' : IsSet s') (h : ∀ m, Mem m s ↔ Mem m s') :
    Ext s s' := by
  cases s <;> simp only [IsSet] at hs
  cases s' <;> simp only [IsSet] at hs'
  refine Ext.set (fun a => ?_) (fun b => ?_)
  · obtain ⟨b, hb⟩ := (h _).1 ⟨a, Ext.refl _⟩
    exact ⟨b, hb⟩
  · obtain ⟨a, ha⟩ := (h _).2 ⟨b, Ext.refl _⟩
    exact ⟨a, ha.symm⟩

end STT
