import STT.Prov

/-!
# Checker parity

Every derivation of the calculus `Prov` becomes a derivation that the executable checker
accepts (`Prov.toDeriv`). With the checker's soundness (`Deriv.sound`), the calculus whose power
the translations measure is exactly what the proof assistant can check. In particular every
theorem of ZFC and of higher-order logic has a checkable derivation (`ZF`/`TST` corollaries in
`Parity` users).
-/

namespace STT

theorem PTaut.mono {Φ Ψ : List (Ty × Ty)} {A B : Ty} (h : PTaut Φ A B) (hs : ∀ f ∈ Φ, f ∈ Ψ) :
    PTaut Ψ A B :=
  fun v hv => h v fun f hf => hv f (hs f hf)

/-- A derivation that checks under every list of facts. -/
def Checks (Γ : Ctx) (A B : Ty) (d : Deriv) : Prop := ∀ Φ, d.check Γ Φ (.sub A B) = true

theorem haves {Γ : Ctx} {A B : Ty} : ∀ (L : List (Ty × Ty)), (∀ f ∈ L, ∃ d, Checks Γ f.1 f.2 d) →
    ∀ k : Deriv, (∀ Φ, (∀ g ∈ L, g ∈ Φ) → k.check Γ Φ (.sub A B) = true) → ∃ d, Checks Γ A B d
  | [], _, k, hk => ⟨k, fun Φ => hk Φ (fun _ h => nomatch h)⟩
  | f :: L, hL, k, hk => by
    obtain ⟨df, hdf⟩ := hL f List.mem_cons_self
    refine haves L (fun g hg => hL g (List.mem_cons_of_mem _ hg)) (.have f.1 f.2 df k) fun Φ hΦ => ?_
    simp only [Deriv.check, Bool.and_eq_true]
    exact ⟨hdf Φ, hk _ fun g hg => by
      rcases List.mem_cons.1 hg with rfl | hg
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hΦ g hg)⟩

/-- **Parity.** Every derivation of the calculus can be checked by the kernel. -/
theorem Prov.toDeriv {Γ : Ctx} {A B : Ty} (h : Prov Γ A B) : ∃ d, Checks Γ A B d := by
  induction h with
  | taut Φ _ ht ih =>
    exact haves Φ ih .taut fun Ψ hΨ => by
      simp only [Deriv.check]; exact (tautCheck_iff _ _ _).2 (ht.mono hΨ)
  | lookup x => exact ⟨.lookup, fun Φ => by simp [Deriv.check]⟩
  | hyp x hp => exact ⟨.hyp x, fun Φ => by simp [Deriv.check, hp]⟩
  | @propOf Γ x P hp _ ih =>
    obtain ⟨d, hd⟩ := ih; exact ⟨.propOf x d, fun Φ => by simp [Deriv.check, hp, hd Φ]⟩
  | neSelf A => exact ⟨.neSelf, fun Φ => by simp [Deriv.check]⟩
  | neProp hp => exact ⟨.neProp, fun Φ => by simp [Deriv.check, hp]⟩
  | bigIntro x _ ih => obtain ⟨d, hd⟩ := ih; exact ⟨.bigIntro x d, fun Φ => by simp [Deriv.check, hd Φ]⟩
  | bigElim _ ih => obtain ⟨d, hd⟩ := ih; exact ⟨.bigElim d, fun Φ => by simp [Deriv.check, hd _]⟩
  | singAtom x A => exact ⟨.singAtom x, fun Φ => by simp [Deriv.check]⟩
  | @rewrite Γ x y B _ ih =>
    obtain ⟨d, hd⟩ := ih; exact ⟨.rewrite B x y d, fun Φ => by simp [Deriv.check, hd Φ]⟩
  | prod _ _ ih₁ ih₂ =>
    obtain ⟨d₁, h₁⟩ := ih₁; obtain ⟨d₂, h₂⟩ := ih₂
    exact ⟨.prod d₁ d₂, fun Φ => by simp [Deriv.check, h₁ Φ, h₂ Φ]⟩
  | arr _ _ ih₁ ih₂ =>
    obtain ⟨d₁, h₁⟩ := ih₁; obtain ⟨d₂, h₂⟩ := ih₂
    exact ⟨.arr d₁ d₂, fun Φ => by simp [Deriv.check, h₁ Φ, h₂ Φ]⟩
  | @setExt Γ x y n m _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    obtain ⟨d₁, h₁⟩ := ih₁; obtain ⟨d₂, h₂⟩ := ih₂; obtain ⟨d₃, h₃⟩ := ih₃; obtain ⟨d₄, h₄⟩ := ih₄
    exact ⟨.setExt n m d₁ d₂ d₃ d₄, fun Φ => by simp [Deriv.check, h₁ Φ, h₂ Φ, h₃ Φ, h₄ Φ]⟩
  | @compr Γ T n _ ih => obtain ⟨d, hd⟩ := ih; exact ⟨.compr n T d, fun Φ => by simp [Deriv.check, hd Φ]⟩
  | univSucc n => exact ⟨.univSucc, fun Φ => by simp [Deriv.check]⟩
  | univRank n => exact ⟨.univRank, fun Φ => by simp [Deriv.check]⟩
  | @elRank Γ x n _ ih => obtain ⟨d, hd⟩ := ih; exact ⟨.elRank n d, fun Φ => by simp [Deriv.check, hd Φ]⟩
  | fold hp => exact ⟨.fold, fun Φ => by simp [Deriv.check, hp]⟩
  | unfold hp => exact ⟨.unfold, fun Φ => by simp [Deriv.check, hp]⟩
  | park _ ih => obtain ⟨d, hd⟩ := ih; exact ⟨.park d, fun Φ => by simp [Deriv.check, hd Φ]⟩
  | selfBig A => exact ⟨.selfBig, fun Φ => by simp [Deriv.check]⟩
  | @absurd Γ x A B _ ih => obtain ⟨d, hd⟩ := ih; exact ⟨.absurd x d, fun Φ => by simp [Deriv.check, hd Φ]⟩
  | distrib A B C => exact ⟨.distrib A B C, fun Φ => by simp [Deriv.check]⟩
  | prodEtaL A B => exact ⟨.prodEtaL, fun Φ => by simp [Deriv.check]⟩
  | prodEtaR A B => exact ⟨.prodEtaR, fun Φ => by simp [Deriv.check]⟩
  | @unpack Γ x A P hp _ ih =>
    obtain ⟨d, hd⟩ := ih; exact ⟨.unpack x A P d, fun Φ => by simp [Deriv.check, hp, hd Φ]⟩
  | @weaken Γ A B C _ ih =>
    obtain ⟨d, hd⟩ := ih; exact ⟨.weaken A B d, fun Φ => by simp [Deriv.check, hd []]⟩
  | alg h => exact ⟨.algPure, fun Φ => by simp [Deriv.check, h]⟩
  | algF n h => exact ⟨.algF n, fun Φ => by simp [Deriv.check, h]⟩
  | @tarr Γ A₁ A₂ B₁ B₂ _ _ ih₁ ih₂ =>
    obtain ⟨d₁, h₁⟩ := ih₁; obtain ⟨d₂, h₂⟩ := ih₂
    exact ⟨.tarrSub A₁ A₂ B₁ B₂ d₁ d₂, fun Φ => by simp [Deriv.check, h₁ Φ, h₂ Φ]⟩
  | @det Γ C B x _ ih =>
    obtain ⟨d, hd⟩ := ih; exact ⟨.det x C B d, fun Φ => by simp [Deriv.check, hd Φ]⟩
  | prodInter A B C E => exact ⟨.prodInter A B C E, fun Φ => by simp [Deriv.check]⟩
  | prodNe _ _ ih₁ ih₂ =>
    obtain ⟨d₁, h₁⟩ := ih₁; obtain ⟨d₂, h₂⟩ := ih₂
    exact ⟨.prodNe d₁ d₂, fun Φ => by simp [Deriv.check, Ty.ne]; exact ⟨h₁ Φ, h₂ Φ⟩⟩
  | constSing a _ ih => obtain ⟨d, hd⟩ := ih; exact ⟨.constSing d, fun Φ => by simp [Deriv.check, hd Φ]⟩
  | pairSing _ ih => obtain ⟨d, hd⟩ := ih; exact ⟨.pairSing d, fun Φ => by simp [Deriv.check, hd Φ]⟩
  | atomNe a => exact ⟨.atomNe, fun Φ => by simp [Deriv.check, Ty.ne]⟩
  | extS _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    obtain ⟨d₁, h₁⟩ := ih₁; obtain ⟨d₂, h₂⟩ := ih₂; obtain ⟨d₃, h₃⟩ := ih₃; obtain ⟨d₄, h₄⟩ := ih₄
    exact ⟨.extS d₁ d₂ d₃ d₄, fun Φ => by simp [Deriv.check, h₁ Φ, h₂ Φ, h₃ Φ, h₄ Φ]⟩
  | elV _ ih => obtain ⟨d, hd⟩ := ih; exact ⟨.elV d, fun Φ => by simp [Deriv.check, hd Φ]⟩
  | @sep Γ x T _ ih => obtain ⟨d, hd⟩ := ih; exact ⟨.sep x T d, fun Φ => by simp [Deriv.check, hd Φ]⟩
  | @pairS Γ x y _ _ ih₁ ih₂ =>
    obtain ⟨d₁, h₁⟩ := ih₁; obtain ⟨d₂, h₂⟩ := ih₂
    exact ⟨.pairS x y d₁ d₂, fun Φ => by simp [Deriv.check, h₁ Φ, h₂ Φ]⟩
  | @unionS Γ x _ ih => obtain ⟨d, hd⟩ := ih; exact ⟨.unionS x d, fun Φ => by simp [Deriv.check, hd Φ]⟩
  | @powerS Γ x _ ih => obtain ⟨d, hd⟩ := ih; exact ⟨.powerS x d, fun Φ => by simp [Deriv.check, hd Φ]⟩
  | @replS Γ x B _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨d₁, h₁⟩ := ih₁; obtain ⟨d₂, h₂⟩ := ih₂; obtain ⟨d₃, h₃⟩ := ih₃
    exact ⟨.replS x B d₁ d₂ d₃, fun Φ => by simp [Deriv.check, h₁ Φ, h₂ _, h₃ _]⟩
  | infS => exact ⟨.infS, fun Φ => by simp [Deriv.check]⟩
  | @foundS Γ x _ ih => obtain ⟨d, hd⟩ := ih; exact ⟨.foundS x d, fun Φ => by simp [Deriv.check, hd Φ]⟩
  | @choiceS Γ x _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨d₁, h₁⟩ := ih₁; obtain ⟨d₂, h₂⟩ := ih₂; obtain ⟨d₃, h₃⟩ := ih₃
    exact ⟨.choiceS x d₁ d₂ d₃, fun Φ => by simp [Deriv.check, h₁ Φ, h₂ _, h₃ _]⟩

/-- The checker accepts exactly what the calculus derives, up to soundness: every derivable
inclusion has an accepted derivation, and every accepted derivation is true. -/
theorem Prov.checkable {Γ : Ctx} {A B : Ty} (h : Prov Γ A B) :
    ∃ d : Deriv, d.check Γ [] (.sub A B) = true :=
  let ⟨d, hd⟩ := Prov.toDeriv h; ⟨d, hd []⟩

end STT
