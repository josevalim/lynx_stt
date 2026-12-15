import STT.Programs

/-!
# Pure sets

The model contains sets of every rank. The pure ones (sets of sets, hereditarily) form a model of
ZFC. Their type is definable with the existing formers, as the least fixpoint
`V = μX. {s : set | el s ⊆ X}`, so ZFC needs no new type former.
-/

namespace STT

/-- Hereditarily sets. -/
def Pure : D → Prop
  | .set _ f => ∀ a, Pure (f a)
  | _ => False

theorem Pure.ext {v w : D} (e : Ext v w) (h : Pure v) : Pure w := by
  induction v generalizing w with
  | set α f ih =>
    obtain ⟨β, g, rfl, _, h₂⟩ := e.set_inv
    intro b
    obtain ⟨a, ha⟩ := h₂ b
    exact ih a ha (h a)
  | _ => exact h.elim

theorem Pure.isSet {v : D} (h : Pure v) : IsSet v := by
  cases v <;> first | trivial | exact h.elim

theorem Pure.mem {m v : D} (h : Pure v) (hm : Mem m v) : Pure m := by
  cases v with
  | set α f => obtain ⟨a, e⟩ := hm; exact (h a).ext e.symm
  | _ => exact h.elim

/-- The values that are sets: the complement of the other kinds. -/
def Ty.sets : Ty := .not (.or .atoms (.or .ints (.or (.prod .any .any) (.arr .empty .any))))

theorem den_sets (ρ : Env) (η : TEnv) (v : D) : den Ty.sets ρ η v ↔ IsSet v := by
  cases v <;> simp [Ty.sets, den, IsSet]

/-- The type of pure sets. -/
def Ty.V : Ty := .mu (.big Ty.sets (.and (.sing 0) (.le (.el 0) (.tvar 0))))

theorem Ty.V_pol : (Ty.big Ty.sets (.and (.sing 0) (.le (.el 0) (.tvar 0)))).pol true 0 = true := rfl

theorem den_V (ρ : Env) (η : TEnv) (v : D) : den Ty.V ρ η v ↔ Pure v := by
  have hP : Closed Pure := fun _ _ h e => h.ext e
  constructor
  · intro h
    refine h Pure hP fun w hw => ?_
    obtain ⟨u, hu, hw⟩ := hw
    rw [den_and, den_le] at hw
    obtain ⟨e, hsub⟩ := hw
    rw [den_sets] at hu
    have hpu : Pure u := by
      cases u with
      | set α f => exact fun a => hsub (f a) ⟨a, Ext.refl _⟩
      | _ => exact hu.elim
    exact hpu.ext (show Ext w u from e).symm
  · intro h X hX hpre
    induction v with
    | set α f ih =>
      refine hpre _ ⟨.set α f, (den_sets _ _ _).2 trivial, ?_⟩
      rw [den_and, den_le]
      refine ⟨Ext.refl _, fun m hm => ?_⟩
      obtain ⟨a, e⟩ := (show Mem m (.set α f) from hm)
      exact hX _ _ (ih a (h a)) e.symm
    | _ => exact h.elim

theorem Ty.V_rename (r : Nat → Nat) : Ty.V.rename r = Ty.V := rfl
theorem Ty.sets_rename (r : Nat → Nat) : Ty.sets.rename r = Ty.sets := rfl

/-- `el A ≡ B`, as a proposition. -/
def Ty.eqSet (A B : Ty) : Ty := .and (.le A B) (.le B A)

/-! ## The rules for sets -/

/-- The index type and members of a set. -/
def D.idx : D → Type
  | .set α _ => α
  | _ => Empty

def D.memb : (d : D) → d.idx → D
  | .set _ f, a => f a
  | .atom _, a | .int _, a | .pair _ _, a | .clo _ _, a => nomatch a

theorem mem_iff_memb {m d : D} (hd : IsSet d) : Mem m d ↔ ∃ i, Ext m (d.memb i) := by
  cases d with
  | set α f => exact Iff.rfl
  | _ => exact hd.elim

/-- Von Neumann naturals. -/
def vn : Nat → D
  | n => .set (Fin n) fun i => vn i.1
termination_by n => n
decreasing_by exact i.2

def omegaSet : D := .set Nat vn

theorem vn_pure : ∀ n, Pure (vn n)
  | n => by
    rw [vn]
    intro i
    exact vn_pure i.1
termination_by n => n
decreasing_by exact i.2

/-- Hilbert choice of a member, which depends only on the members. -/
noncomputable def pick (s : D) : D := Classical.epsilon fun m => Mem m s

theorem pick_mem {s : D} (h : ∃ m, Mem m s) : Mem (pick s) s := Classical.epsilon_spec h

theorem pick_ext {s s' : D} (e : Ext s s') : pick s = pick s' := by
  have : (fun m => Mem m s) = fun m => Mem m s' := by
    funext m; exact propext ⟨fun h => h.right e, fun h => h.right e.symm⟩
  simp only [pick, this]

end STT
