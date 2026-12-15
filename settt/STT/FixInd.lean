import STT.Sets

/-!
# Fixpoint induction

Partial correctness of recursive functions, as Elixir's checker types them: if the body maps
`A` into `B` whenever the function itself does, then the function maps `A` into `B`
(`Sub.fixInd`). No termination argument is needed, since arrows are partial.

The codomain must be free of closures (data, and sets). Some condition is needed: fixpoint
induction is unsound for types that are not closed under limits.

Proof: the closure `c` is compared with its unfoldings `cs m`, which recurse `m` times and then
diverge. Each unfolding maps `A` into `B`, by induction on `m` (`cs_arr`). A terminating run of
`c` makes finitely many recursive calls, so a deep enough unfolding runs the same way
(`Eval.approx`), and returns the same value since it has no closures.
-/

namespace STT

/-- Partial correctness: every result of `e` is in `A`. -/
def HasP (Γ : Ctx) (e : Tm) (A : Ty) : Prop := ∀ ρ, Good Γ ρ → ∀ v, Eval ρ e v → den A ρ η₀ v

theorem HasP.ofHas {Γ : Ctx} {e : Tm} {A : Ty} (h : Has Γ e A) : HasP Γ e A := fun ρ hρ v hv => by
  obtain ⟨w, hw, hA⟩ := h ρ hρ
  cases hv.det hw
  exact hA

namespace HasP
variable {Γ : Ctx}

theorem sub {e : Tm} {A B : Ty} (h : HasP Γ e A) (s : Sub Γ A B) : HasP Γ e B :=
  fun ρ hρ v hv => s ρ hρ v (h ρ hρ v hv)

/-- Application of a partial arrow: no termination needed. -/
theorem app {f a : Tm} {A B : Ty} (hf : HasP Γ f (.arr A B)) (ha : HasP Γ a A) : HasP Γ (.app f a) B := by
  intro ρ hρ w hw
  cases hw with
  | app hf' ha' hb => exact (hf ρ hρ _ hf').2 _ (ha ρ hρ _ ha') w hb

theorem pair {a b : Tm} {A B : Ty} (ha : HasP Γ a A) (hb : HasP Γ b B) : HasP Γ (.pair a b) (.prod A B) := by
  intro ρ hρ v hv
  cases hv with
  | pair ha' hb' => exact ⟨_, _, rfl, ha ρ hρ _ ha', hb ρ hρ _ hb'⟩

theorem fst {a : Tm} {A B : Ty} (h : HasP Γ a (.prod A B)) : HasP Γ (.fst a) A := by
  intro ρ hρ v hv
  cases hv with
  | fst ha =>
    obtain ⟨_, _, e, hA, _⟩ := h ρ hρ _ ha
    cases e; exact hA

theorem snd {a : Tm} {A B : Ty} (h : HasP Γ a (.prod A B)) : HasP Γ (.snd a) B := by
  intro ρ hρ v hv
  cases hv with
  | snd ha =>
    obtain ⟨_, _, e, _, hB⟩ := h ρ hρ _ ha
    cases e; exact hB

theorem case {e e₁ e₂ : Tm} {t : Test} {C : Ty} (h₁ : HasP Γ e₁ C) (h₂ : HasP Γ e₂ C) :
    HasP Γ (.case e t e₁ e₂) C := by
  intro ρ hρ v hv
  cases hv with
  | caseT _ _ h => exact h₁ ρ hρ _ h
  | caseF _ _ h => exact h₂ ρ hρ _ h

end HasP

namespace Fix

theorem up_id : Ty.up id = id := by funext n; cases n <;> rfl

theorem Tm.rename_id : ∀ t : Tm, t.rename id = t
  | .var _ => rfl
  | .atom _ => rfl
  | .int _ => rfl
  | .pair a b => by simp only [Tm.rename, rename_id a, rename_id b]
  | .fst a => by simp only [Tm.rename, rename_id a]
  | .snd a => by simp only [Tm.rename, rename_id a]
  | .fix b => by simp only [Tm.rename, up_id, rename_id b]
  | .app f a => by simp only [Tm.rename, rename_id f, rename_id a]
  | .case e t e₁ e₂ => by simp only [Tm.rename, rename_id e, rename_id e₁, rename_id e₂]
  | .prim p a b => by simp only [Tm.rename, rename_id a, rename_id b]

/-- No closures outside sets. -/
def NoClo : D → Prop
  | .atom _ | .int _ | .set _ _ => True
  | .pair a b => NoClo a ∧ NoClo b
  | .clo _ _ => False

theorem check_clo (t : Test) {σ σ' : Nat → D} {b b' : Tm} :
    t.check (.clo σ b) = t.check (.clo σ' b') := by
  induction t <;> simp_all [Test.check]

/-! ## Evaluating renamed code -/

/-- Values related by renaming the code of closures. -/
inductive Rn : D → D → Prop
  | refl (v : D) : Rn v v
  | pair {a b a' b' : D} : Rn a a' → Rn b b' → Rn (.pair a b) (.pair a' b')
  | clo {σ σ' : Nat → D} {b : Tm} (r : Nat → Nat) : (∀ i, Rn (σ i) (σ' (r i))) →
      Rn (.clo σ b) (.clo σ' (b.rename (Ty.up (Ty.up r))))

theorem Rn.check {v v' : D} (h : Rn v v') (t : Test) : t.check v = t.check v' := by
  induction h generalizing t with
  | refl => rfl
  | clo => exact check_clo t
  | pair _ _ ih₁ ih₂ =>
    induction t with
    | prod s t => simp [Test.check, ih₁ s, ih₂ t]
    | or s t ihs iht => simp [Test.check, ihs, iht]
    | not t ih => simp [Test.check, ih]
    | _ => rfl

theorem Rn.data {v v' : D} (h : Rn v v') (hd : v'.isData = true) : v = v' := by
  induction h with
  | refl => rfl
  | pair _ _ ih₁ ih₂ =>
    simp only [D.isData, Bool.and_eq_true] at hd; rw [ih₁ hd.1, ih₂ hd.2]
  | clo => simp [D.isData] at hd

theorem Rn.noClo {v v' : D} (h : Rn v v') (hv : NoClo v) : v' = v := by
  induction h with
  | refl => rfl
  | pair _ _ ih₁ ih₂ => rw [ih₁ hv.1, ih₂ hv.2]
  | clo => exact hv.elim

/-- A run of renamed code is a run of the original code. -/
theorem Eval.unrename {σ' : Nat → D} {t' : Tm} {v' : D} (h : Eval σ' t' v') :
    ∀ (t : Tm) (r : Nat → Nat) (σ : Nat → D), t' = t.rename r → (∀ i, Rn (σ i) (σ' (r i))) →
      ∃ v, Eval σ t v ∧ Rn v v' := by
  induction h with
  | var σ' i =>
    intro t r σ ht hσ
    cases t <;> simp only [Tm.rename, Tm.var.injEq, reduceCtorEq] at ht
    subst ht; exact ⟨_, .var _ _, hσ _⟩
  | atom σ' a =>
    intro t r σ ht _
    cases t <;> simp only [Tm.rename, Tm.atom.injEq, reduceCtorEq] at ht
    subst ht; exact ⟨_, .atom _ _, .refl _⟩
  | int σ' n =>
    intro t r σ ht _
    cases t <;> simp only [Tm.rename, Tm.int.injEq, reduceCtorEq] at ht
    subst ht; exact ⟨_, .int _ _, .refl _⟩
  | pair _ _ iha ihb =>
    intro t r σ ht hσ
    cases t <;> simp only [Tm.rename, Tm.pair.injEq, reduceCtorEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    obtain ⟨v, hv, k₁⟩ := iha _ r σ rfl hσ
    obtain ⟨w, hw, k₂⟩ := ihb _ r σ rfl hσ
    exact ⟨_, .pair hv hw, .pair k₁ k₂⟩
  | fst _ ih =>
    intro t r σ ht hσ
    cases t <;> simp only [Tm.rename, Tm.fst.injEq, reduceCtorEq] at ht
    subst ht
    obtain ⟨z, hz, k⟩ := ih _ r σ rfl hσ
    cases k with
    | refl => exact ⟨_, .fst hz, .refl _⟩
    | pair k₁ _ => exact ⟨_, .fst hz, k₁⟩
  | snd _ ih =>
    intro t r σ ht hσ
    cases t <;> simp only [Tm.rename, Tm.snd.injEq, reduceCtorEq] at ht
    subst ht
    obtain ⟨z, hz, k⟩ := ih _ r σ rfl hσ
    cases k with
    | refl => exact ⟨_, .snd hz, .refl _⟩
    | pair _ k₂ => exact ⟨_, .snd hz, k₂⟩
  | fix σ' b =>
    intro t r σ ht hσ
    cases t <;> simp only [Tm.rename, Tm.fix.injEq, reduceCtorEq] at ht
    subst ht
    exact ⟨_, .fix σ _, .clo r hσ⟩
  | app _ _ _ ihf iha ihb =>
    intro t r σ ht hσ
    cases t <;> simp only [Tm.rename, Tm.app.injEq, reduceCtorEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    obtain ⟨z, hz, kz⟩ := ihf _ r σ rfl hσ
    obtain ⟨u, hu, ku⟩ := iha _ r σ rfl hσ
    cases kz with
    | refl =>
      obtain ⟨w, hw, kw⟩ := ihb _ id (u ⊳ _ ⊳ _) (Tm.rename_id _).symm (by
        intro i; rcases i with _ | _ | i
        · exact ku
        · exact .refl _
        · exact .refl _)
      exact ⟨w, .app hz hu hw, kw⟩
    | clo r₀ hτ =>
      obtain ⟨w, hw, kw⟩ := ihb _ (Ty.up (Ty.up r₀)) (u ⊳ _ ⊳ _) rfl (by
        intro i; rcases i with _ | _ | i
        · exact ku
        · exact .clo r₀ hτ
        · exact hτ i)
      exact ⟨w, .app hz hu hw, kw⟩
  | caseT _ hc _ ihe ih₁ =>
    intro t r σ ht hσ
    cases t <;> simp only [Tm.rename, Tm.case.injEq, reduceCtorEq] at ht
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ht
    obtain ⟨v, hv, kv⟩ := ihe _ r σ rfl hσ
    obtain ⟨w, hw, kw⟩ := ih₁ _ r σ rfl hσ
    exact ⟨w, .caseT hv (by rw [kv.check]; exact hc) hw, kw⟩
  | caseF _ hc _ ihe ih₂ =>
    intro t r σ ht hσ
    cases t <;> simp only [Tm.rename, Tm.case.injEq, reduceCtorEq] at ht
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ht
    obtain ⟨v, hv, kv⟩ := ihe _ r σ rfl hσ
    obtain ⟨w, hw, kw⟩ := ih₂ _ r σ rfl hσ
    exact ⟨w, .caseF hv (by rw [kv.check]; exact hc) hw, kw⟩
  | prim _ _ hp iha ihb =>
    intro t r σ ht hσ
    cases t <;> simp only [Tm.rename, Tm.prim.injEq, reduceCtorEq] at ht
    obtain ⟨rfl, rfl, rfl⟩ := ht
    obtain ⟨A, hA, kA⟩ := iha _ r σ rfl hσ
    obtain ⟨B, hB, kB⟩ := ihb _ r σ rfl hσ
    obtain ⟨dA, dB, _⟩ := primOp_data hp
    obtain rfl := kA.data dA
    obtain rfl := kB.data dB
    exact ⟨_, .prim hA hB hp, .refl _⟩

/-! ## Unfoldings -/

/-- A closure that never returns. -/
def Ω : D := .clo (fun _ => default) (.app (.var 1) (.var 0))

theorem Ω_div : ∀ {σ : Nat → D} {t : Tm} {w : D}, Eval σ t w → t = .app (.var 1) (.var 0) → σ 1 = Ω → False := by
  intro σ t w h
  induction h with
  | app hf _ _ _ _ ihb =>
    intro ht hσ
    cases ht
    have e1 := Eval.det (Eval.var _ 1) hf
    rw [hσ] at e1
    simp only [Ω, D.clo.injEq] at e1
    obtain ⟨rfl, rfl⟩ := e1
    exact ihb rfl rfl
  | _ => intro ht; cases ht

theorem Ω_apply {u w : D} : ¬Apply Ω u w := fun h => Ω_div h rfl rfl

/-- `cs m` runs the body with itself replaced by `cs (m - 1)`; `cs 0` never returns. -/
def cs (τ₀ : Nat → D) (b₀ : Tm) : Nat → D
  | 0 => Ω
  | m + 1 => .clo (cs τ₀ b₀ m ⊳ τ₀) (b₀.rename (Ty.up Nat.succ))

theorem cs_clo (τ₀ : Nat → D) (b₀ : Tm) : ∀ m, ∃ σ b, cs τ₀ b₀ m = .clo σ b
  | 0 => ⟨_, _, rfl⟩
  | _ + 1 => ⟨_, _, rfl⟩

/-- Values related by replacing `c` with deep enough unfoldings (at least `K`). -/
inductive Ap (c : D) (cs : Nat → D) : Nat → D → D → Prop
  | refl (K : Nat) (v : D) : Ap c cs K v v
  | pair {K : Nat} {a b a' b' : D} : Ap c cs K a a' → Ap c cs K b b' → Ap c cs K (.pair a b) (.pair a' b')
  | clo {K : Nat} {σ σ' : Nat → D} {b : Tm} (r : Nat → Nat) : (∀ i, Ap c cs K (σ i) (σ' (r i))) →
      Ap c cs K (.clo σ b) (.clo σ' (b.rename (Ty.up (Ty.up r))))
  | approx {K m : Nat} : K ≤ m → Ap c cs K c (cs m)

section
variable {τ₀ : Nat → D} {b₀ : Tm}

theorem Ap.mono {K K' : Nat} {v v' : D} (h : Ap (.clo τ₀ b₀) (cs τ₀ b₀) K v v') (hK : K' ≤ K) :
    Ap (.clo τ₀ b₀) (cs τ₀ b₀) K' v v' := by
  induction h with
  | refl => exact .refl _ _
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | clo r _ ih => exact .clo r ih
  | approx hm => exact .approx (Nat.le_trans hK hm)

theorem Ap.check {K : Nat} {v v' : D} (h : Ap (.clo τ₀ b₀) (cs τ₀ b₀) K v v') (t : Test) :
    t.check v = t.check v' := by
  induction h generalizing t with
  | refl => rfl
  | clo => exact check_clo t
  | approx =>
    obtain ⟨_, _, e⟩ := cs_clo τ₀ b₀ ‹_›
    rw [e]; exact check_clo t
  | pair _ _ ih₁ ih₂ =>
    induction t with
    | prod s t => simp [Test.check, ih₁ s, ih₂ t]
    | or s t ihs iht => simp [Test.check, ihs, iht]
    | not t ih => simp [Test.check, ih]
    | _ => rfl

theorem Ap.data {K : Nat} {v v' : D} (h : Ap (.clo τ₀ b₀) (cs τ₀ b₀) K v v') (hd : v.isData = true) :
    v' = v := by
  induction h with
  | refl => rfl
  | pair _ _ ih₁ ih₂ =>
    simp only [D.isData, Bool.and_eq_true] at hd; rw [ih₁ hd.1, ih₂ hd.2]
  | clo => simp [D.isData] at hd
  | approx => simp [D.isData] at hd

theorem Ap.noClo {K : Nat} {v v' : D} (h : Ap (.clo τ₀ b₀) (cs τ₀ b₀) K v v') (hv : NoClo v') :
    v = v' := by
  induction h with
  | refl => rfl
  | pair _ _ ih₁ ih₂ => rw [ih₁ hv.1, ih₂ hv.2]
  | clo => exact hv.elim
  | approx =>
    obtain ⟨_, _, e⟩ := cs_clo τ₀ b₀ ‹_›
    rw [e] at hv; exact hv.elim

/-- A terminating run is matched by deep enough unfoldings. -/
theorem Eval.approx {σ : Nat → D} {t : Tm} {v : D} (h : Eval σ t v) :
    ∃ N, ∀ (K : Nat) (r : Nat → Nat) (σ' : Nat → D), N < K →
      (∀ i, Ap (.clo τ₀ b₀) (cs τ₀ b₀) K (σ i) (σ' (r i))) →
      ∃ v', Eval σ' (t.rename r) v' ∧ Ap (.clo τ₀ b₀) (cs τ₀ b₀) (K - N) v v' := by
  induction h with
  | var σ i => exact ⟨0, fun K r σ' _ hσ => ⟨_, .var _ _, hσ i⟩⟩
  | atom σ a => exact ⟨0, fun K r σ' _ _ => ⟨_, .atom _ _, .refl _ _⟩⟩
  | int σ n => exact ⟨0, fun K r σ' _ _ => ⟨_, .int _ _, .refl _ _⟩⟩
  | pair _ _ iha ihb =>
    obtain ⟨Na, iha⟩ := iha
    obtain ⟨Nb, ihb⟩ := ihb
    refine ⟨Na + Nb, fun K r σ' hK hσ => ?_⟩
    obtain ⟨v', hv, k₁⟩ := iha K r σ' (by omega) hσ
    obtain ⟨w', hw, k₂⟩ := ihb K r σ' (by omega) hσ
    exact ⟨_, .pair hv hw, .pair (k₁.mono (by omega)) (k₂.mono (by omega))⟩
  | fst _ ih =>
    obtain ⟨N, ih⟩ := ih
    refine ⟨N, fun K r σ' hK hσ => ?_⟩
    obtain ⟨z, hz, k⟩ := ih K r σ' hK hσ
    cases k with
    | refl => exact ⟨_, .fst hz, .refl _ _⟩
    | pair k₁ _ => exact ⟨_, .fst hz, k₁⟩
  | snd _ ih =>
    obtain ⟨N, ih⟩ := ih
    refine ⟨N, fun K r σ' hK hσ => ?_⟩
    obtain ⟨z, hz, k⟩ := ih K r σ' hK hσ
    cases k with
    | refl => exact ⟨_, .snd hz, .refl _ _⟩
    | pair _ k₂ => exact ⟨_, .snd hz, k₂⟩
  | fix σ b => exact ⟨0, fun K r σ' _ hσ => ⟨_, .fix _ _, .clo r hσ⟩⟩
  | app _ _ _ ihf iha ihb =>
    obtain ⟨Nf, ihf⟩ := ihf
    obtain ⟨Na, iha⟩ := iha
    obtain ⟨Nb, ihb⟩ := ihb
    refine ⟨Nf + Na + Nb + 1, fun K r σ' hK hσ => ?_⟩
    obtain ⟨z, hz, kz⟩ := ihf K r σ' (by omega) hσ
    obtain ⟨u', hu, ku⟩ := iha K r σ' (by omega) hσ
    have kz' := kz.mono (K' := K - Nf - Na) (by omega)
    have ku' := ku.mono (K' := K - Nf - Na) (by omega)
    cases kz' with
    | refl =>
      obtain ⟨w', hw, kw⟩ := ihb (K - Nf - Na) id (u' ⊳ _ ⊳ _) (by omega) (by
        intro i; rcases i with _ | _ | i
        · exact ku'
        · exact .refl _ _
        · exact .refl _ _)
      rw [Tm.rename_id] at hw
      exact ⟨w', .app hz hu hw, kw.mono (by omega)⟩
    | clo r₀ hτ =>
      obtain ⟨w', hw, kw⟩ := ihb (K - Nf - Na) (Ty.up (Ty.up r₀)) (u' ⊳ _ ⊳ _) (by omega) (by
        intro i; rcases i with _ | _ | i
        · exact ku'
        · exact .clo r₀ hτ
        · exact hτ i)
      exact ⟨w', .app hz hu hw, kw.mono (by omega)⟩
    | @approx m hm =>
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨w', hw, kw⟩ := ihb (K - Nf - Na - 1) (Ty.up Nat.succ)
        (u' ⊳ cs τ₀ b₀ (m' + 1) ⊳ cs τ₀ b₀ m' ⊳ τ₀) (by omega) (by
        intro i; rcases i with _ | _ | i
        · exact ku'.mono (by omega)
        · exact .approx (by omega)
        · exact .refl _ _)
      exact ⟨w', .app hz hu hw, kw.mono (by omega)⟩
  | caseT _ hc _ ihe ih₁ =>
    obtain ⟨Ne, ihe⟩ := ihe
    obtain ⟨N₁, ih₁⟩ := ih₁
    refine ⟨Ne + N₁, fun K r σ' hK hσ => ?_⟩
    obtain ⟨v', he, kv⟩ := ihe K r σ' (by omega) hσ
    obtain ⟨w', h₁, kw⟩ := ih₁ K r σ' (by omega) hσ
    exact ⟨w', .caseT he (by rw [← kv.check]; exact hc) h₁, kw.mono (by omega)⟩
  | caseF _ hc _ ihe ih₂ =>
    obtain ⟨Ne, ihe⟩ := ihe
    obtain ⟨N₂, ih₂⟩ := ih₂
    refine ⟨Ne + N₂, fun K r σ' hK hσ => ?_⟩
    obtain ⟨v', he, kv⟩ := ihe K r σ' (by omega) hσ
    obtain ⟨w', h₂, kw⟩ := ih₂ K r σ' (by omega) hσ
    exact ⟨w', .caseF he (by rw [← kv.check]; exact hc) h₂, kw.mono (by omega)⟩
  | prim _ _ hp iha ihb =>
    obtain ⟨Na, iha⟩ := iha
    obtain ⟨Nb, ihb⟩ := ihb
    refine ⟨Na + Nb, fun K r σ' hK hσ => ?_⟩
    obtain ⟨A', ha, kA⟩ := iha K r σ' (by omega) hσ
    obtain ⟨B', hb, kB⟩ := ihb K r σ' (by omega) hσ
    obtain ⟨dA, dB, dw⟩ := primOp_data hp
    obtain rfl := kA.data dA
    obtain rfl := kB.data dB
    exact ⟨_, .prim ha hb hp, .refl _ _⟩

/-- The unfoldings map `A` into `B`. -/
theorem cs_arr {A B : Ty} {ρ : Env}
    (hB : ∀ v, den B ρ η₀ v → NoClo v)
    (H : ∀ f u w, den (.arr A B) ρ η₀ f → den A ρ η₀ u → Eval (u ⊳ f ⊳ τ₀) b₀ w → den B ρ η₀ w) :
    ∀ m, den (.arr A B) ρ η₀ (cs τ₀ b₀ m)
  | 0 => ⟨⟨_, _, rfl⟩, fun _ _ _ h => (Ω_apply h).elim⟩
  | m + 1 => by
    refine ⟨⟨_, _, rfl⟩, fun u hu w hw => ?_⟩
    obtain ⟨w₀, hw₀, k⟩ := Eval.unrename hw b₀ (Ty.up Nat.succ) (u ⊳ cs τ₀ b₀ m ⊳ τ₀) rfl (by
      intro i; rcases i with _ | _ | i <;> exact .refl _)
    have h₀ := H _ _ _ (cs_arr hB H m) hu hw₀
    rw [k.noClo (hB _ h₀)]
    exact h₀

/-- **Fixpoint induction, semantically.** -/
theorem fix_arr {A B : Ty} {ρ : Env}
    (hB : ∀ v, den B ρ η₀ v → NoClo v)
    (H : ∀ f u w, den (.arr A B) ρ η₀ f → den A ρ η₀ u → Eval (u ⊳ f ⊳ τ₀) b₀ w → den B ρ η₀ w) :
    den (.arr A B) ρ η₀ (.clo τ₀ b₀) := by
  refine ⟨⟨_, _, rfl⟩, fun u hu w hw => ?_⟩
  obtain ⟨N, hN⟩ := Eval.approx (τ₀ := τ₀) (b₀ := b₀) (show Eval (u ⊳ .clo τ₀ b₀ ⊳ τ₀) b₀ w from hw)
  obtain ⟨w', hw', k⟩ := hN (N + 1) (Ty.up Nat.succ) (u ⊳ cs τ₀ b₀ (N + 2) ⊳ cs τ₀ b₀ (N + 1) ⊳ τ₀)
    (by omega) (by
      intro i; rcases i with _ | _ | i
      · exact .refl _ _
      · exact .approx (Nat.le_refl _)
      · exact .refl _ _)
  have hB' : den B ρ η₀ w' := (cs_arr hB H (N + 2)).2 u hu w' hw'
  rw [k.noClo (hB _ hB')]
  exact hB'

end
end Fix

open Fix

/-- Values without closures outside sets: data and sets, nested in pairs. -/
def Ty.noClo : Ty := .mu (.or .atoms (.or .ints (.or .sets (.prod (.tvar 0) (.tvar 0)))))

theorem noClo_closed : Closed NoClo := by
  intro v w hv e
  induction v generalizing w with
  | atom => rw [Ext.atom_iff.1 e]; trivial
  | int => rw [Ext.int_iff.1 e]; trivial
  | pair a b iha ihb =>
    obtain ⟨c, d, rfl, e₁, e₂⟩ := Ext.pair_inv e
    exact ⟨iha _ hv.1 e₁, ihb _ hv.2 e₂⟩
  | clo => exact hv.elim
  | set => obtain ⟨_, _, rfl, -⟩ := Ext.set_inv e; trivial

theorem den_noClo {ρ : Env} {η : TEnv} {v : D} (h : den Ty.noClo ρ η v) : NoClo v := by
  refine h NoClo noClo_closed fun w hw => ?_
  rcases hw with ⟨a, rfl⟩ | ⟨n, rfl⟩ | hs | ⟨a, b, rfl, ha, hb⟩
  · trivial
  · trivial
  · rw [den_sets] at hs
    cases w <;> simp_all [IsSet, NoClo]
  · exact ⟨ha, hb⟩

/-- **Fixpoint induction.** A recursive function maps `A` into a closure-free `B` when its body
does, assuming the function itself does. -/
theorem Sub.fixInd {Γ : Ctx} {b : Tm} {A B : Ty} (hc : (Tm.fix b).closedAt 0 = true)
    (hB : Sub Γ B Ty.noClo) (h : HasP (A.shift :: .arr A B :: Γ) b B.shift.shift) :
    Sub Γ (.val (.fix b)) (.arr A B) := by
  intro ρ hρ x ⟨c, hc', e⟩
  cases hc'
  have hcl : b.closedAt 2 = true := hc
  refine den_closed _ ρ η₀ η₀_closed _ _ ?_ e.symm
  refine fix_arr (fun v hv => den_noClo (hB ρ hρ v hv)) fun f u w hf hu hw => ?_
  have hgood : Good (A.shift :: .arr A B :: Γ) (u ⊳ f ⊳ ρ) :=
    ⟨(den_shift _ _ _ _ _).2 hu, hf, hρ⟩
  obtain ⟨w', hw', rel⟩ := Eval.rel hw (u ⊳ f ⊳ ρ) 2 hcl fun i hi => by
    match i, hi with
    | 0, _ => exact Rel.refl _
    | 1, _ => exact Rel.refl _
  have := h _ hgood w' hw'
  rw [den_shift, den_shift] at this
  exact den_closed B ρ η₀ η₀_closed _ _ this rel.ext.symm

end STT
