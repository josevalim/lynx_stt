import STT.Programs
import STT.Algorithm

/-!
# Small structural rules

Rules used by the translations of higher-order logic and ZFC: the decision procedure on its
own, intersection and inhabitation of products, and singletons of atoms and pairs.
-/

namespace STT
namespace Sub
variable {Γ : Ctx}

theorem algPure {A B : Ty} (h : subAlg A B = true) : Sub Γ A B :=
  fun ρ _ v hv => subAlg_sound h ρ η₀_closed v hv

theorem algFuel {n : Nat} {A B : Ty} (h : subAlgF n A B = true) : Sub Γ A B :=
  fun ρ _ v hv => subAlgF_sound h ρ η₀_closed v hv

/-- Variance of the derived total arrow. -/
theorem tarr {A₁ A₂ B₁ B₂ : Ty} (h₁ : Sub Γ B₁ A₁) (h₂ : Sub Γ A₂ B₂) :
    Sub Γ (Ty.tarr A₁ A₂) (Ty.tarr B₁ B₂) := by
  intro ρ hρ v hv
  rw [den_tarr] at hv ⊢
  obtain ⟨hc, hf⟩ := hv
  refine ⟨hc, fun u hu => ?_⟩
  obtain ⟨w, hw, hA⟩ := hf u (h₁ ρ hρ u hu)
  exact ⟨w, hw, h₂ ρ hρ w hA⟩

/-- **Determinism.** On a domain with at most one value, a function that returns outside `B`
never returns inside it. -/
theorem det {C B : Ty} {x : Nat} (hC : Sub Γ C (.sing x)) :
    Sub Γ (.and (.arr .empty .any) (.not (.arr C B))) (.arr C (.not B)) := by
  intro ρ hρ v hv
  rw [den_and] at hv
  obtain ⟨⟨hc, -⟩, hn⟩ := hv
  refine ⟨hc, fun u hu w hw hB => hn ⟨hc, fun u' hu' w' hw' => Classical.byContradiction fun hB' => ?_⟩⟩
  have e : Ext u u' := (hC ρ hρ u hu).trans (hC ρ hρ u' hu').symm
  obtain ⟨w'', hw'', e'⟩ := Apply.congr hw (Ext.refl v) e
  cases Apply.det hw' hw''
  exact hB' (den_closed B ρ η₀ η₀_closed _ _ hB e')

theorem prodInter (A B C E : Ty) : Sub Γ (.and (.prod A B) (.prod C E)) (.prod (.and A C) (.and B E)) := by
  intro ρ _ v hv
  rw [den_and] at hv
  obtain ⟨⟨a, b, rfl, ha, hb⟩, ⟨c, e, he, hc, hce⟩⟩ := hv
  cases he
  exact ⟨a, b, rfl, (den_and _ _ _ _ _).2 ⟨ha, hc⟩, (den_and _ _ _ _ _).2 ⟨hb, hce⟩⟩

theorem prodNe {A B : Ty} (h₁ : Sub Γ .any A.ne) (h₂ : Sub Γ .any B.ne) : Sub Γ .any (Ty.prod A B).ne := by
  intro ρ hρ v _
  obtain ⟨a, ha, -⟩ := h₁ ρ hρ v (fun h => h)
  obtain ⟨b, hb, -⟩ := h₂ ρ hρ v (fun h => h)
  exact ⟨.pair a b, ⟨a, b, rfl, ha, hb⟩, fun h => h⟩

theorem constSing {x : Nat} (a : String) (h : Sub Γ (.sing x) (.atom a)) : Sub Γ (.atom a) (.sing x) := by
  intro ρ hρ v hv
  have hx : ρ x = .atom a := h ρ hρ _ (Ext.refl _)
  have hv' : v = .atom a := hv
  show Ext v (ρ x)
  rw [hx, hv']; exact Ext.refl _

theorem pairSing {p a b : Nat} (h : Sub Γ (.sing p) (.prod (.sing a) (.sing b))) :
    Sub Γ (.prod (.sing a) (.sing b)) (.sing p) := by
  intro ρ hρ v ⟨c, d, hv, hc, hd⟩
  obtain ⟨a', b', hp, ha', hb'⟩ := h ρ hρ _ (Ext.refl _)
  subst hv
  show Ext (D.pair c d) (ρ p)
  rw [hp]
  exact Ext.pair ((show Ext c (ρ a) from hc).trans (show Ext a' (ρ a) from ha').symm)
    ((show Ext d (ρ b) from hd).trans (show Ext b' (ρ b) from hb').symm)

theorem atomNe (a : String) : Sub Γ .any (Ty.atom a).ne := fun _ _ _ _ => ⟨.atom a, rfl, fun h => h⟩

end Sub
end STT
