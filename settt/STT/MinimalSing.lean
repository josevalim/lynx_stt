import STT.Minimal
import STT.SetRules

/-!
# Singletons are needed only for data

`sing_necessary` uses atoms. For a variable holding a set, the singleton is definable from `⋃`
and `el`: `v` is `x` when `v` is a set that belongs to some set all of whose members have the
members of `x`. So in the pure-set part of the system (everything ZFC talks about), `⋃` and `el`
suffice; singletons are needed for the urelements, which are Elixir's data and closures.
-/

namespace STT

/-- `{x}` for a set-valued variable `x`, without singletons:
`sets ∩ ⋃ y : sets. el y ∩ ⋂ z : el y. el z ≡ el x`. -/
def singSet (x : Nat) : Ty :=
  .and .sets (.big .sets (.and (.el 0) (Ty.all (.el 0) (Ty.eqSet (.el 0) (.el (x + 2))))))

theorem singSet_noSing (x : Nat) : (singSet x).noSing = true := rfl

theorem den_singSet (x : Nat) (ρ : Env) (η : TEnv) (hx : IsSet (ρ x)) (v : D) :
    den (singSet x) ρ η v ↔ Ext v (ρ x) := by
  simp only [singSet, den_and, den_sets, den_all, den_eqSet, den, cons_zero, cons_succ]
  constructor
  · rintro ⟨hv, y, -, hvy, hz⟩
    obtain ⟨hzx, hxz⟩ := hz v hvy
    exact ext_of_mem hv hx fun m => ⟨fun h => hzx m h, fun h => hxz m h⟩
  · intro e
    refine ⟨IsSet.ext hx e.symm, .set Unit (fun _ => ρ x), trivial, ⟨(), e⟩, fun z ⟨_, ez⟩ => ?_⟩
    exact ⟨fun m h => h.right ez, fun m h => h.right ez.symm⟩

end STT

namespace STT

/-- The pure sets without singletons. -/
def Ty.V' : Ty := .mu (.big Ty.sets (.and (singSet 0) (.le (.el 0) (.tvar 0))))

theorem V'_noSing : Ty.V'.noSing = true := rfl

theorem den_V' (ρ : Env) (η : TEnv) (v : D) : den Ty.V' ρ η v ↔ den Ty.V ρ η v := by
  have key : ∀ (ρ : Env) (η : TEnv) w,
      den (.big Ty.sets (.and (singSet 0) (.le (.el 0) (.tvar 0)))) ρ η w ↔
        den (.big Ty.sets (.and (.sing 0) (.le (.el 0) (.tvar 0)))) ρ η w := by
    intro ρ η w
    show (∃ u, den .sets ρ η u ∧ _) ↔ (∃ u, den .sets ρ η u ∧ _)
    refine exists_congr fun u => and_congr_right fun hu => ?_
    rw [den_and, den_and, den_singSet 0 _ η ((den_sets _ _ _).1 hu)]
    rfl
  show (∀ X : D → Prop, Closed X → (∀ w, den _ ρ (X ⊳ η) w → X w) → X v) ↔
    (∀ X : D → Prop, Closed X → (∀ w, den _ ρ (X ⊳ η) w → X w) → X v)
  exact forall_congr' fun X => imp_congr_right fun _ =>
    imp_congr_left (forall_congr' fun w => imp_congr_left (key ρ _ w))

end STT
