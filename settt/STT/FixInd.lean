import STT.Sets
import STT.Unfold
import STT.Algorithm

/-!
# Fixpoint induction

Partial correctness of recursive functions, as Elixir's checker types them: if the body maps
`A` into `B` whenever the function itself does, then the function maps `A` into `B`
(`Sub.fixInd`). No termination argument is needed, since arrows are partial.

The codomain must be admissible: closed under limits of the unfoldings (`Ty.adm`). This covers
data, products, unions, intersections, complements of data, partial arrows into admissible types,
and recursive types whose recursion goes through pairs, such as lists of functions. Some
condition is needed: fixpoint induction is unsound for types that are not closed under limits.

Proof: the closure `c` is compared with its unfoldings `cs m`, which recurse `m` times and then
diverge. Each unfolding maps `A` into `B`, by induction on `m` (`cs_arr`). A terminating run of
`c` makes finitely many recursive calls, so a deep enough unfolding runs the same way
(`Eval.approx`), and its result is the limit of the unfoldings' results, which lie in the
codomain; admissibility (`den_adm`) puts the limit there too.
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

/-- Closure-free types: data and sets, built positively. -/
def Ty.cf : Ty → Bool
  | .atom _ | .atoms | .num _ | .ints | .empty | .univ _ | .tvar _ => true
  | .prod A B | .or A B => A.cf && B.cf
  | .not (.or (.not A) (.not B)) => A.cf && B.cf
  | .mu A => A.cf
  | _ => false

/-- Type variable `X` occurs only under a product (arrow codomains are closed, see `adm`). -/
def Ty.pg : Nat → Ty → Bool
  | X, .tvar Y => Y != X
  | X, .or A B => A.pg X && B.pg X
  | X, .not A => A.pg X
  | X, .mu A => A.pg (X + 1)
  | _, _ => true

mutual
/-- Down-closed types: approximations of their members (functions that return less often) stay
in them. -/
def Ty.dn : Ty → Bool
  | .prod A B | .or A B => A.dn && B.dn
  | .not C => C.ndn
  | .arr _ B => B.dn && B.tfree 0
  | .mu A => A.dn && A.pg 0 && A.tfree 1 && A.pol true 0
  | .atom _ | .atoms | .num _ | .ints | .empty | .univ _ | .tvar _ => true
  | _ => false

/-- The complement is down-closed (the type is up-closed). -/
def Ty.ndn : Ty → Bool
  | .or X Y => X.ndn && Y.ndn
  | .not A => A.dn
  | C => C.cf && C.tfree 0
end

mutual
/-- **Admissible codomains** for fixpoint induction: data, products, unions, intersections,
negations of closure-free types, partial arrows into admissible types, and recursive types
whose recursion goes through pairs (lists and trees of functions, for example). -/
def Ty.adm : Ty → Bool
  | .prod A B | .or A B => A.adm && B.adm
  | .not C => C.nadm
  | .arr _ B => B.adm && B.tfree 0
  | .mu A => A.adm && A.pg 0 && A.tfree 1 && A.pol true 0
  | .atom _ | .atoms | .num _ | .ints | .empty | .univ _ | .tvar _ | .sing _ | .val _ => true
  | _ => false

/-- The complement of the type is admissible: complements of closure-free types, and by
De Morgan, intersections (`¬(X ∨ Y)`) and double complements. -/
def Ty.nadm : Ty → Bool
  | .or X Y => X.nadm && Y.nadm
  | .not A => A.adm
  | .prod X Y => X.nadm && Y.nadm
  | .arr _ B => B.dn && B.tfree 0
  | C => C.cf && C.tfree 0
end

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

theorem noClo_ext : ∀ {v w : D}, NoClo v → Ext v w → NoClo w
  | .atom _, w, _, e => by rw [Ext.atom_iff.1 e]; trivial
  | .int _, w, _, e => by rw [Ext.int_iff.1 e]; trivial
  | .pair _ _, w, h, e => by
    obtain ⟨c, d, rfl, e₁, e₂⟩ := Ext.pair_inv e
    exact ⟨noClo_ext h.1 e₁, noClo_ext h.2 e₂⟩
  | .clo _ _, _, h, _ => h.elim
  | .set _ _, w, _, e => by obtain ⟨_, _, rfl, -⟩ := Ext.set_inv e; trivial

/-- Closure-free types contain no closures. -/
theorem den_cf : ∀ (A : Ty), A.cf = true → ∀ (k : Nat), A.tfree k = true → ∀ (ρ : Env) (η : TEnv),
    (∀ X w, X < k → η X w → NoClo w) → ∀ w, den A ρ η w → NoClo w
  | .atom _, _, _, _, _, _, _, w, h => by rw [show w = _ from h]; trivial
  | .atoms, _, _, _, _, _, _, w, ⟨_, h⟩ => by rw [h]; trivial
  | .num _, _, _, _, _, _, _, w, h => by rw [show w = _ from h]; trivial
  | .ints, _, _, _, _, _, _, w, ⟨_, h⟩ => by rw [h]; trivial
  | .empty, _, _, _, _, _, _, _, h => h.elim
  | .univ _, _, _, _, _, _, _, w, ⟨hs, _⟩ => by cases w <;> simp_all [IsSet, NoClo]
  | .tvar X, _, _, hf, _, _, hη, w, h => hη X w (by simpa [Ty.tfree] using hf) h
  | .prod A B, hc, k, hf, ρ, η, hη, w, ⟨a, b, e, ha, hb⟩ => by
    simp only [Ty.cf, Ty.tfree, Bool.and_eq_true] at hc hf
    subst e
    exact ⟨den_cf A hc.1 k hf.1 ρ η hη a ha, den_cf B hc.2 k hf.2 ρ η hη b hb⟩
  | .or A B, hc, k, hf, ρ, η, hη, w, h => by
    simp only [Ty.cf, Ty.tfree, Bool.and_eq_true] at hc hf
    rcases h with h | h
    · exact den_cf A hc.1 k hf.1 ρ η hη w h
    · exact den_cf B hc.2 k hf.2 ρ η hη w h
  | .not (.or (.not A) (.not B)), hc, k, hf, ρ, η, hη, w, h => by
    simp only [Ty.cf, Ty.tfree, Bool.and_eq_true] at hc hf
    exact den_cf A hc.1 k hf.1 ρ η hη w (Classical.byContradiction fun h' => h (.inl h'))
  | .mu A, hc, k, hf, ρ, η, hη, w, h => by
    simp only [Ty.cf, Ty.tfree] at hc hf
    refine h NoClo (fun v w h e => noClo_ext h e) fun w' hw' => ?_
    refine den_cf A hc (k + 1) hf ρ _ (fun X v hX hv => ?_) w' hw'
    cases X with
    | zero => exact hv
    | succ X => exact hη X v (by omega) hv

theorem check_clo (t : Test) {σ σ' : Nat → PV} {b b' : Tm} :
    t.check (.clo σ b) = t.check (.clo σ' b') := by
  induction t <;> simp_all [Test.check]

/-! ## Evaluating renamed code -/

/-- Values related by renaming the code of closures. -/
inductive Rn : D → D → Prop
  | refl (v : D) : Rn v v
  | pair {a b a' b' : D} : Rn a a' → Rn b b' → Rn (.pair a b) (.pair a' b')
  | clo {σ σ' : Nat → PV} {b : Tm} (r : Nat → Nat) : (∀ i, Rn (σ i).emb (σ' (r i)).emb) →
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

theorem Rn.toPV {v v' : D} (h : Rn v v') : Rn v.toPV.emb v'.toPV.emb := by
  induction h with
  | refl => exact .refl _
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | clo r h => exact .clo r h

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
    exact ⟨_, .fix σ _, .clo r fun i => (hσ i).toPV⟩
  | app _ _ _ ihf iha ihb =>
    intro t r σ ht hσ
    cases t <;> simp only [Tm.rename, Tm.app.injEq, reduceCtorEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    obtain ⟨z, hz, kz⟩ := ihf _ r σ rfl hσ
    obtain ⟨u, hu, ku⟩ := iha _ r σ rfl hσ
    cases kz with
    | refl =>
      obtain ⟨w, hw, kw⟩ := ihb _ id (u ⊳ _ ⊳ embE _) (Tm.rename_id _).symm (by
        intro i; rcases i with _ | _ | i
        · exact ku
        · exact .refl _
        · exact .refl _)
      exact ⟨w, .app hz hu hw, kw⟩
    | clo r₀ hτ =>
      obtain ⟨w, hw, kw⟩ := ihb _ (Ty.up (Ty.up r₀)) (u ⊳ _ ⊳ embE _) rfl (by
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

theorem Rn.dataL {v v' : D} (h : Rn v v') (hd : v.isData = true) : v' = v := by
  induction h with
  | refl => rfl
  | pair _ _ ih₁ ih₂ =>
    simp only [D.isData, Bool.and_eq_true] at hd; rw [ih₁ hd.1, ih₂ hd.2]
  | clo => simp [D.isData] at hd

/-- A run of the original code is a run of renamed code. -/
theorem Eval.rename {σ : Nat → D} {t : Tm} {v : D} (h : Eval σ t v) :
    ∀ (r : Nat → Nat) (σ' : Nat → D), (∀ i, Rn (σ i) (σ' (r i))) →
      ∃ v', Eval σ' (t.rename r) v' ∧ Rn v v' := by
  induction h with
  | var σ i => exact fun r σ' hσ => ⟨_, .var _ _, hσ i⟩
  | atom σ a => exact fun r σ' _ => ⟨_, .atom _ _, .refl _⟩
  | int σ n => exact fun r σ' _ => ⟨_, .int _ _, .refl _⟩
  | pair _ _ iha ihb =>
    intro r σ' hσ
    obtain ⟨v', hv, k₁⟩ := iha r σ' hσ
    obtain ⟨w', hw, k₂⟩ := ihb r σ' hσ
    exact ⟨_, .pair hv hw, .pair k₁ k₂⟩
  | fst _ ih =>
    intro r σ' hσ
    obtain ⟨z, hz, k⟩ := ih r σ' hσ
    cases k with
    | refl => exact ⟨_, .fst hz, .refl _⟩
    | pair k₁ _ => exact ⟨_, .fst hz, k₁⟩
  | snd _ ih =>
    intro r σ' hσ
    obtain ⟨z, hz, k⟩ := ih r σ' hσ
    cases k with
    | refl => exact ⟨_, .snd hz, .refl _⟩
    | pair _ k₂ => exact ⟨_, .snd hz, k₂⟩
  | fix σ b => exact fun r σ' hσ => ⟨_, .fix _ _, .clo r fun i => (hσ i).toPV⟩
  | app _ _ _ ihf iha ihb =>
    intro r σ' hσ
    obtain ⟨z, hz, kz⟩ := ihf r σ' hσ
    obtain ⟨u', hu, ku⟩ := iha r σ' hσ
    cases kz with
    | refl =>
      obtain ⟨w', hw, kw⟩ := ihb id (u' ⊳ _ ⊳ embE _) (by
        intro i; rcases i with _ | _ | i
        · exact ku
        · exact .refl _
        · exact .refl _)
      rw [Tm.rename_id] at hw
      exact ⟨w', .app hz hu hw, kw⟩
    | clo r₀ hτ =>
      obtain ⟨w', hw, kw⟩ := ihb (Ty.up (Ty.up r₀)) (u' ⊳ _ ⊳ embE _) (by
        intro i; rcases i with _ | _ | i
        · exact ku
        · exact .clo r₀ hτ
        · exact hτ i)
      exact ⟨w', .app hz hu hw, kw⟩
  | caseT _ hc _ ihe ih₁ =>
    intro r σ' hσ
    obtain ⟨v', he, kv⟩ := ihe r σ' hσ
    obtain ⟨w', h₁, kw⟩ := ih₁ r σ' hσ
    exact ⟨w', .caseT he (by rw [← kv.check]; exact hc) h₁, kw⟩
  | caseF _ hc _ ihe ih₂ =>
    intro r σ' hσ
    obtain ⟨v', he, kv⟩ := ihe r σ' hσ
    obtain ⟨w', h₂, kw⟩ := ih₂ r σ' hσ
    exact ⟨w', .caseF he (by rw [← kv.check]; exact hc) h₂, kw⟩
  | prim _ _ hp iha ihb =>
    intro r σ' hσ
    obtain ⟨A', ha, kA⟩ := iha r σ' hσ
    obtain ⟨B', hb, kB⟩ := ihb r σ' hσ
    obtain ⟨dA, dB, _⟩ := primOp_data hp
    obtain rfl := kA.dataL dA
    obtain rfl := kB.dataL dB
    exact ⟨_, .prim ha hb hp, .refl _⟩

/-- **Renaming the code of closures does not change them.** -/
theorem Rn.ext {v v' : D} (h : Rn v v') : Ext v v' := by
  refine Ext.coind (R := fun a b => Rn a b ∨ Ext a b) ?_ (.inl h)
  rintro a b (h | e)
  · cases h with
    | refl v => exact Step.mono (fun _ _ h => .inr h) _ _ (Ext.step (Ext.refl _))
    | pair h₁ h₂ => exact ⟨.inl h₁, .inl h₂⟩
    | @clo σ σ' b r hσ =>
      have env : ∀ u, ∀ i, Rn ((u ⊳ D.clo σ b ⊳ embE σ) i)
          ((u ⊳ D.clo σ' (b.rename (Ty.up (Ty.up r))) ⊳ embE σ') (Ty.up (Ty.up r) i)) := by
        intro u i; rcases i with _ | _ | i
        · exact .refl _
        · exact .clo r hσ
        · exact hσ i
      refine ⟨fun u w hw => ?_, fun u w' hw' => ?_⟩
      · obtain ⟨w', hw', k⟩ := Eval.rename (show Eval (u ⊳ D.clo σ b ⊳ embE σ) b w from hw) _ _ (env u)
        exact ⟨w', hw', .inl k⟩
      · obtain ⟨w, hw, k⟩ := Eval.unrename hw' b _ (u ⊳ D.clo σ b ⊳ embE σ) rfl (env u)
        exact ⟨w, hw, .inl k⟩
  · exact Step.mono (fun _ _ h => .inr h) _ _ (Ext.step e)

/-! ## Unfoldings -/

/-- A closure that never returns. -/
def Ω : D := .clo (fun _ => default) (.app (.var 1) (.var 0))

def ΩP : PV := .clo (fun _ => default) (.app (.var 1) (.var 0))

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
def csP (τ₀ : Nat → PV) (b₀ : Tm) : Nat → PV
  | 0 => ΩP
  | m + 1 => .clo (csP τ₀ b₀ m ⊳ τ₀) (b₀.rename (Ty.up Nat.succ))

def cs (τ₀ : Nat → PV) (b₀ : Tm) (m : Nat) : D := (csP τ₀ b₀ m).emb

theorem cs_clo (τ₀ : Nat → PV) (b₀ : Tm) : ∀ m, ∃ σ b, cs τ₀ b₀ m = .clo σ b
  | 0 => ⟨_, _, rfl⟩
  | _ + 1 => ⟨_, _, rfl⟩

/-- Values related by replacing `c` with deep enough unfoldings (at least `K`). -/
inductive Ap (c : D) (cs : Nat → D) : Nat → D → D → Prop
  | refl (K : Nat) (v : D) : Ap c cs K v v
  | pair {K : Nat} {a b a' b' : D} : Ap c cs K a a' → Ap c cs K b b' → Ap c cs K (.pair a b) (.pair a' b')
  | clo {K : Nat} {σ σ' : Nat → PV} {b : Tm} (r : Nat → Nat) : (∀ i, Ap c cs K (σ i).emb (σ' (r i)).emb) →
      Ap c cs K (.clo σ b) (.clo σ' (b.rename (Ty.up (Ty.up r))))
  | approx {K m : Nat} : K ≤ m → Ap c cs K c (cs m)

/-- `P` is admissible at `w` for the unfoldings of `clo τ₀ b₀`: it holds at `w` when it holds at
approximations of `w` by arbitrarily deep unfoldings. -/
def AdmAt (τ₀ : Nat → PV) (b₀ : Tm) (P : D → Prop) (w : D) : Prop :=
  (∀ L, ∃ K w', L ≤ K ∧ Ap (.clo τ₀ b₀) (cs τ₀ b₀) K w w' ∧ P w') → P w

section
variable {τ₀ : Nat → PV} {b₀ : Tm}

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

theorem Ap.toPV {K : Nat} {v v' : D} (h : Ap (.clo τ₀ b₀) (cs τ₀ b₀) K v v') :
    Ap (.clo τ₀ b₀) (cs τ₀ b₀) K v.toPV.emb v'.toPV.emb := by
  induction h with
  | refl => exact .refl _ _
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | clo r h => exact .clo r h
  | approx hm =>
    show Ap _ _ _ (D.clo τ₀ b₀) (cs τ₀ b₀ _).toPV.emb
    rw [cs, PV.toPV_emb]
    exact .approx hm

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
  | fix σ b => exact ⟨0, fun K r σ' _ hσ => ⟨_, .fix _ _, .clo r fun i => (hσ i).toPV⟩⟩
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
      obtain ⟨w', hw, kw⟩ := ihb (K - Nf - Na) id (u' ⊳ _ ⊳ embE _) (by omega) (by
        intro i; rcases i with _ | _ | i
        · exact ku'
        · exact .refl _ _
        · exact .refl _ _)
      rw [Tm.rename_id] at hw
      exact ⟨w', .app hz hu hw, kw.mono (by omega)⟩
    | clo r₀ hτ =>
      obtain ⟨w', hw, kw⟩ := ihb (K - Nf - Na) (Ty.up (Ty.up r₀)) (u' ⊳ _ ⊳ embE _) (by omega) (by
        intro i; rcases i with _ | _ | i
        · exact ku'
        · exact .clo r₀ hτ
        · exact hτ i)
      exact ⟨w', .app hz hu hw, kw.mono (by omega)⟩
    | @approx m hm =>
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨w', hw, kw⟩ := ihb (K - Nf - Na - 1) (Ty.up Nat.succ)
        (u' ⊳ cs τ₀ b₀ (m' + 1) ⊳ embE (csP τ₀ b₀ m' ⊳ τ₀)) (by omega) (by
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

theorem Ap.pair_invR {K : Nat} {w w' a' b' : D} (h : Ap (.clo τ₀ b₀) (cs τ₀ b₀) K w w')
    (e : w' = .pair a' b') :
    ∃ a b, w = .pair a b ∧ Ap (.clo τ₀ b₀) (cs τ₀ b₀) K a a' ∧ Ap (.clo τ₀ b₀) (cs τ₀ b₀) K b b' := by
  cases h with
  | refl => subst e; exact ⟨_, _, rfl, .refl _ _, .refl _ _⟩
  | pair h₁ h₂ => cases e; exact ⟨_, _, rfl, h₁, h₂⟩
  | clo => cases e
  | approx =>
    obtain ⟨_, _, he⟩ := cs_clo τ₀ b₀ ‹_›
    rw [he] at e; cases e

theorem Ap.isClo {K : Nat} {w w' : D} (h : Ap (.clo τ₀ b₀) (cs τ₀ b₀) K w w')
    (e : ∃ σ b, w' = .clo σ b) : ∃ σ b, w = .clo σ b := by
  cases h with
  | refl => exact e
  | pair => obtain ⟨_, _, e⟩ := e; cases e
  | clo => exact ⟨_, _, rfl⟩
  | approx => exact ⟨_, _, rfl⟩

/-- An application is matched by deep enough approximations of the function. -/
theorem Apply.approx {w u r : D} (h : Apply w u r) : ∃ M, ∀ (K : Nat) (w' : D), M < K →
    Ap (.clo τ₀ b₀) (cs τ₀ b₀) K w w' →
      ∃ r', Apply w' u r' ∧ Ap (.clo τ₀ b₀) (cs τ₀ b₀) (K - M) r r' := by
  cases w with
  | clo τ b =>
    obtain ⟨N, hN⟩ := Eval.approx (τ₀ := τ₀) (b₀ := b₀) (show Eval (u ⊳ .clo τ b ⊳ embE τ) b r from h)
    refine ⟨N + 1, fun K w' hK hw => ?_⟩
    cases hw with
    | refl =>
      obtain ⟨r', hr', k⟩ := hN K id (u ⊳ .clo τ b ⊳ embE τ) (by omega) (fun i => .refl _ _)
      rw [Tm.rename_id] at hr'
      exact ⟨r', hr', k.mono (by omega)⟩
    | @clo _ σ' _ r₀ hτ =>
      obtain ⟨r', hr', k⟩ := hN K (Ty.up (Ty.up r₀))
        (u ⊳ D.clo σ' (b.rename (Ty.up (Ty.up r₀))) ⊳ embE σ') (by omega) (by
        intro i; rcases i with _ | _ | i
        · exact .refl _ _
        · exact .clo r₀ hτ
        · exact hτ i)
      exact ⟨r', hr', k.mono (by omega)⟩
    | @approx m hm =>
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨r', hr', k⟩ := hN (K - 1) (Ty.up Nat.succ)
        (u ⊳ cs τ₀ b₀ (m' + 1) ⊳ embE (csP τ₀ b₀ m' ⊳ τ₀)) (by omega) (by
        intro i; rcases i with _ | _ | i
        · exact .refl _ _
        · exact .approx (by omega)
        · exact .refl _ _)
      exact ⟨r', hr', k.mono (by omega)⟩
  | _ => exact h.elim

theorem Ap.noCloL {K : Nat} {w w' : D} (h : Ap (.clo τ₀ b₀) (cs τ₀ b₀) K w w') (hw : NoClo w) :
    w' = w := by
  induction h with
  | refl => rfl
  | pair _ _ ih₁ ih₂ => rw [ih₁ hw.1, ih₂ hw.2]
  | clo => exact hw.elim
  | approx => exact hw.elim

theorem adm_noClo {P : D → Prop} (hP : ∀ v, P v → NoClo v) (w : D) : AdmAt τ₀ b₀ P w := by
  intro hco
  obtain ⟨K, w', -, hk, hw'⟩ := hco 0
  rw [hk.noClo (hP _ hw')]
  exact hw'

theorem Ap.dataR {K : Nat} {v v' : D} (h : Ap (.clo τ₀ b₀) (cs τ₀ b₀) K v v') (hd : v'.isData = true) :
    v = v' := by
  induction h with
  | refl => rfl
  | pair _ _ ih₁ ih₂ =>
    simp only [D.isData, Bool.and_eq_true] at hd; rw [ih₁ hd.1, ih₂ hd.2]
  | clo => simp [D.isData] at hd
  | approx =>
    obtain ⟨_, _, e⟩ := cs_clo τ₀ b₀ ‹_›
    rw [e] at hd; simp [D.isData] at hd

/-- **The approximations are below the function.** A run of an approximation is matched by a
run of the function itself. -/
theorem Eval.approxRev {σ' : Nat → D} {t' : Tm} {v' : D} (h : Eval σ' t' v') :
    ∀ (t : Tm) (r : Nat → Nat) (σ : Nat → D), t' = t.rename r →
      (∀ i, Ap (.clo τ₀ b₀) (cs τ₀ b₀) 0 (σ i) (σ' (r i))) →
      ∃ v, Eval σ t v ∧ Ap (.clo τ₀ b₀) (cs τ₀ b₀) 0 v v' := by
  induction h with
  | var σ' i =>
    intro t r σ ht hσ
    cases t <;> simp only [Tm.rename, Tm.var.injEq, reduceCtorEq] at ht
    subst ht; exact ⟨_, .var _ _, hσ _⟩
  | atom σ' a =>
    intro t r σ ht _
    cases t <;> simp only [Tm.rename, Tm.atom.injEq, reduceCtorEq] at ht
    subst ht; exact ⟨_, .atom _ _, .refl _ _⟩
  | int σ' n =>
    intro t r σ ht _
    cases t <;> simp only [Tm.rename, Tm.int.injEq, reduceCtorEq] at ht
    subst ht; exact ⟨_, .int _ _, .refl _ _⟩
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
    obtain ⟨a, b, rfl, k₁, -⟩ := k.pair_invR rfl
    exact ⟨_, .fst hz, k₁⟩
  | snd _ ih =>
    intro t r σ ht hσ
    cases t <;> simp only [Tm.rename, Tm.snd.injEq, reduceCtorEq] at ht
    subst ht
    obtain ⟨z, hz, k⟩ := ih _ r σ rfl hσ
    obtain ⟨a, b, rfl, -, k₂⟩ := k.pair_invR rfl
    exact ⟨_, .snd hz, k₂⟩
  | fix σ' b =>
    intro t r σ ht hσ
    cases t <;> simp only [Tm.rename, Tm.fix.injEq, reduceCtorEq] at ht
    subst ht
    exact ⟨_, .fix σ _, .clo r fun i => (hσ i).toPV⟩
  | @app σ' f' a' τ' b' u' w' _ _ hb ihf iha ihb =>
    intro t r σ ht hσ
    cases t <;> simp only [Tm.rename, Tm.app.injEq, reduceCtorEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    obtain ⟨z, hz, kz⟩ := ihf _ r σ rfl hσ
    obtain ⟨u, hu, ku⟩ := iha _ r σ rfl hσ
    generalize ez : D.clo τ' b' = z' at kz
    cases kz with
    | refl =>
      subst ez
      obtain ⟨w, hw, kw⟩ := ihb _ id (u ⊳ _ ⊳ embE _) (Tm.rename_id _).symm (by
        intro i; rcases i with _ | _ | i
        · exact ku
        · exact .refl _ _
        · exact .refl _ _)
      exact ⟨w, .app hz hu hw, kw⟩
    | pair => cases ez
    | @clo τ₁ τ₂ b₁ r₀ hτ =>
      simp only [D.clo.injEq] at ez
      obtain ⟨rfl, rfl⟩ := ez
      obtain ⟨w, hw, kw⟩ := ihb _ (Ty.up (Ty.up r₀)) (u ⊳ _ ⊳ embE _) rfl (by
        intro i; rcases i with _ | _ | i
        · exact ku
        · exact .clo r₀ hτ
        · exact hτ i)
      exact ⟨w, .app hz hu hw, kw⟩
    | @approx m _ =>
      cases m with
      | zero =>
        simp only [cs, csP, ΩP, PV.emb, D.clo.injEq] at ez
        obtain ⟨rfl, rfl⟩ := ez
        exact (Ω_div hb rfl rfl).elim
      | succ m' =>
        simp only [cs, csP, PV.emb, D.clo.injEq] at ez
        obtain ⟨rfl, rfl⟩ := ez
        obtain ⟨w, hw, kw⟩ := ihb b₀ (Ty.up Nat.succ) (u ⊳ D.clo τ₀ b₀ ⊳ embE τ₀) rfl (by
          intro i; rcases i with _ | _ | i
          · exact ku
          · exact .approx (Nat.zero_le _)
          · exact .refl _ _)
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
    obtain rfl := kA.dataR dA
    obtain rfl := kB.dataR dB
    exact ⟨_, .prim hA hB hp, .refl _ _⟩

/-- Application, as evaluation of `x y` with `x, y` bound to the function and argument. -/
theorem apply_iff {f u w : D} (σ : Nat → D) :
    Apply f u w ↔ Eval (f ⊳ u ⊳ σ) (.app (.var 0) (.var 1)) w := by
  constructor
  · intro h
    cases f with
    | clo τ b => exact .app (.var _ 0) (.var _ 1) h
    | _ => exact h.elim
  · intro h
    cases h with
    | app hf hu hb =>
      have e₁ := Eval.det (Eval.var _ 0) hf
      have e₂ := Eval.det (Eval.var _ 1) hu
      simp only [cons_zero, cons_succ] at e₁ e₂
      subst e₁ e₂
      exact hb

/-- An application of an approximation is matched by an application of the function. -/
theorem Apply.approxRev {w w' u r' : D} (h : Apply w' u r') (k : Ap (.clo τ₀ b₀) (cs τ₀ b₀) 0 w w') :
    ∃ r, Apply w u r ∧ Ap (.clo τ₀ b₀) (cs τ₀ b₀) 0 r r' := by
  have h' := (apply_iff (fun _ => default)).1 h
  obtain ⟨r, hr, kr⟩ := Eval.approxRev h' (.app (.var 0) (.var 1)) id (w ⊳ u ⊳ fun _ => default) rfl (by
    intro i; rcases i with _ | _ | i
    · exact k
    · exact .refl _ _
    · exact .refl _ _)
  exact ⟨r, (apply_iff _).2 hr, kr⟩

theorem Ap.cloL {K : Nat} {w w' : D} (h : Ap (.clo τ₀ b₀) (cs τ₀ b₀) K w w')
    (e : ∃ σ b, w = .clo σ b) : ∃ σ b, w' = .clo σ b := by
  cases h with
  | refl => exact e
  | pair => obtain ⟨_, _, e⟩ := e; cases e
  | clo => exact ⟨_, _, rfl⟩
  | approx => exact cs_clo τ₀ b₀ _

theorem Ap.pair_invL {K : Nat} {a b w' : D} (h : Ap (.clo τ₀ b₀) (cs τ₀ b₀) K (.pair a b) w') :
    ∃ a' b', w' = .pair a' b' ∧ Ap (.clo τ₀ b₀) (cs τ₀ b₀) K a a' ∧ Ap (.clo τ₀ b₀) (cs τ₀ b₀) K b b' := by
  cases h with
  | refl => exact ⟨_, _, rfl, .refl _ _, .refl _ _⟩
  | pair h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩

/-- **Equality to a fixed value is admissible**: if deep enough approximations of `w` are all
equal to `g`, so is `w`. -/
theorem adm_ext (g : D) (w : D) : AdmAt τ₀ b₀ (fun v => Ext v g) w := by
  intro hco
  refine Ext.coind (R := fun w g => (∀ L, ∃ K w', L ≤ K ∧ Ap (.clo τ₀ b₀) (cs τ₀ b₀) K w w' ∧ Ext w' g) ∨
    Ext w g) ?_ (.inl hco)
  have hE : ∀ a b, Ext a b → (∀ L, ∃ K w', L ≤ K ∧ Ap (.clo τ₀ b₀) (cs τ₀ b₀) K a w' ∧ Ext w' b) ∨ Ext a b :=
    fun _ _ e => .inr e
  rintro w g (hco | e)
  · obtain ⟨K₀, w₀, -, k₀, e₀⟩ := hco 0
    cases w with
    | atom a =>
      rw [k₀.noCloL trivial] at e₀; exact Step.mono hE _ _ (Ext.step e₀)
    | int n =>
      rw [k₀.noCloL trivial] at e₀; exact Step.mono hE _ _ (Ext.step e₀)
    | set α f =>
      rw [k₀.noCloL trivial] at e₀; exact Step.mono hE _ _ (Ext.step e₀)
    | pair a b =>
      obtain ⟨a₀, b₀', rfl, -, -⟩ := k₀.pair_invL
      obtain ⟨g₁, g₂, rfl, -, -⟩ := Ext.pair_inv e₀
      refine ⟨.inl fun L => ?_, .inl fun L => ?_⟩
      · obtain ⟨K, w', hL, k, e⟩ := hco L
        obtain ⟨a', b', rfl, k₁, -⟩ := k.pair_invL
        obtain ⟨_, _, he, e₁, -⟩ := Ext.pair_inv e
        cases he
        exact ⟨K, a', hL, k₁, e₁⟩
      · obtain ⟨K, w', hL, k, e⟩ := hco L
        obtain ⟨a', b', rfl, -, k₂⟩ := k.pair_invL
        obtain ⟨_, _, he, -, e₂⟩ := Ext.pair_inv e
        cases he
        exact ⟨K, b', hL, k₂, e₂⟩
    | clo σ b =>
      obtain ⟨τ, c, rfl⟩ : ∃ τ c, g = .clo τ c := by
        obtain ⟨σ₀, b₀', rfl⟩ := k₀.cloL ⟨σ, b, rfl⟩
        exact Ext.clo_inv e₀
      have fwd : ∀ u r, Apply (.clo σ b) u r → ∃ s, Apply (.clo τ c) u s ∧
          ((∀ L, ∃ K w', L ≤ K ∧ Ap (.clo τ₀ b₀) (cs τ₀ b₀) K r w' ∧ Ext w' s) ∨ Ext r s) := by
        intro u r hr
        obtain ⟨M, hM⟩ := Apply.approx (τ₀ := τ₀) (b₀ := b₀) hr
        obtain ⟨K₁, w₁, hL₁, k₁, e₁⟩ := hco (M + 1)
        obtain ⟨r₁, hr₁, -⟩ := hM K₁ w₁ (by omega) k₁
        obtain ⟨s, hs, -⟩ := Ext.apply e₁ hr₁
        refine ⟨s, hs, .inl fun L => ?_⟩
        obtain ⟨K, w', hL, k, e⟩ := hco (L + M + 1)
        obtain ⟨r', hr', kr'⟩ := hM K w' (by omega) k
        obtain ⟨s', hs', es'⟩ := Ext.apply e hr'
        cases Apply.det hs hs'
        exact ⟨K - M, r', by omega, kr', es'⟩
      refine ⟨fwd, fun u s hs => ?_⟩
      obtain ⟨r₀, hr₀, -⟩ := Ext.apply e₀.symm hs
      obtain ⟨r, hr, -⟩ := Apply.approxRev hr₀ (k₀.mono (Nat.zero_le _))
      obtain ⟨s', hs', hR⟩ := fwd u r hr
      cases Apply.det hs hs'
      exact ⟨r, hr, hR⟩
  · exact Step.mono (fun _ _ h => .inr h) _ _ (Ext.step e)

mutual
/-- **Down-closed types are down-closed**: an approximation of a member is a member. -/
theorem den_dn : ∀ (B : Ty), B.dn = true → ∀ (k : Nat), B.tfree k = true → ∀ (ρ : Env) (η : TEnv),
    (∀ X, Closed (η X)) → ∀ (r : D),
    (∀ X v v', X < k → v.depth + (if B.pg X then 1 else 0) ≤ r.depth → η X v →
      Ap (.clo τ₀ b₀) (cs τ₀ b₀) 0 v v' → η X v') →
    ∀ r', den B ρ η r → Ap (.clo τ₀ b₀) (cs τ₀ b₀) 0 r r' → den B ρ η r'
  | .atom _, _, _, _, _, _, _, r, _, r', h, k => by rw [k.noCloL (by rw [show r = _ from h]; trivial)]; exact h
  | .atoms, _, _, _, _, _, _, r, _, r', h, k => by
    obtain ⟨_, e⟩ := h; subst e; rw [k.noCloL trivial]; exact ⟨_, rfl⟩
  | .num _, _, _, _, _, _, _, r, _, r', h, k => by rw [k.noCloL (by rw [show r = _ from h]; trivial)]; exact h
  | .ints, _, _, _, _, _, _, r, _, r', h, k => by
    obtain ⟨_, e⟩ := h; subst e; rw [k.noCloL trivial]; exact ⟨_, rfl⟩
  | .empty, _, _, _, _, _, _, _, _, _, h, _ => h.elim
  | .univ _, _, _, _, _, _, _, r, _, r', h, k => by
    have : NoClo r := by obtain ⟨hs, _⟩ := h; cases r <;> simp_all [IsSet, NoClo]
    rw [k.noCloL this]; exact h
  | .tvar X, _, k, hf, _, _, _, r, hyp, r', h, kr =>
    hyp X r r' (by simpa [Ty.tfree] using hf) (by simp [Ty.pg]) h kr
  | .prod A B, hB, k, hf, ρ, η, hη, r, hyp, r', ⟨a, b, e, ha, hb⟩, kr => by
    simp only [Ty.dn, Ty.tfree, Bool.and_eq_true] at hB hf
    subst e
    obtain ⟨a', b', rfl, k₁, k₂⟩ := kr.pair_invL
    have hsub : ∀ (C : Ty) (v : D), v.depth < (D.pair a b).depth →
        ∀ X u u', X < k → u.depth + (if C.pg X then 1 else 0) ≤ v.depth → η X u →
          Ap (.clo τ₀ b₀) (cs τ₀ b₀) 0 u u' → η X u' := by
      intro C v hv X u u' hX hu
      refine hyp X u u' hX ?_
      split at hu <;> split <;> omega
    exact ⟨a', b', rfl, den_dn A hB.1 k hf.1 ρ η hη a (hsub A a (by simp [D.depth]; omega)) a' ha k₁,
      den_dn B hB.2 k hf.2 ρ η hη b (hsub B b (by simp [D.depth]; omega)) b' hb k₂⟩
  | .or A B, hB, k, hf, ρ, η, hη, r, hyp, r', h, kr => by
    simp only [Ty.dn, Ty.tfree, Bool.and_eq_true] at hB hf
    have hyp' : ∀ (C : Ty), (∀ X, (Ty.or A B).pg X = true → C.pg X = true) →
        ∀ X v v', X < k → v.depth + (if C.pg X then 1 else 0) ≤ r.depth → η X v →
          Ap (.clo τ₀ b₀) (cs τ₀ b₀) 0 v v' → η X v' := by
      intro C hC X v v' hX hv
      refine hyp X v v' hX ?_
      have := hC X
      split at hv <;> split <;> simp_all <;> omega
    rcases h with h | h
    · exact .inl (den_dn A hB.1 k hf.1 ρ η hη r (hyp' A fun X h => by
        simp only [Ty.pg, Bool.and_eq_true] at h; exact h.1) r' h kr)
    · exact .inr (den_dn B hB.2 k hf.2 ρ η hη r (hyp' B fun X h => by
        simp only [Ty.pg, Bool.and_eq_true] at h; exact h.2) r' h kr)
  | .not C, hB, k, hf, ρ, η, hη, r, hyp, r', h, kr => fun h' =>
    h (den_ndn C (by simpa [Ty.dn] using hB) k (by simpa [Ty.tfree] using hf) ρ η hη r
      (fun X v v' hX hv => hyp X v v' hX hv) r' h' kr)
  | .arr A' B', hB, _, _, ρ, η, hη, r, _, r', ⟨hc, hf⟩, kr => by
    simp only [Ty.dn, Bool.and_eq_true] at hB
    refine ⟨kr.cloL hc, fun u hu s' hs' => ?_⟩
    obtain ⟨s, hs, ks⟩ := Apply.approxRev hs' kr
    exact den_dn B' hB.1 0 hB.2 ρ η hη s (fun _ _ _ hX => absurd hX (Nat.not_lt_zero _)) s' (hf u hu s hs) ks
  | .mu A, hB, k, hf, ρ, η, hη, r, _, r', h, kr => by
    simp only [Ty.dn, Bool.and_eq_true] at hB
    obtain ⟨⟨⟨hA, hpg⟩, hf1⟩, hpol⟩ := hB
    have hμ : Closed (den (.mu A) ρ η) := den_closed _ ρ η hη
    have unf : ∀ v, den (.mu A) ρ η v ↔ den A ρ (den (.mu A) ρ η ⊳ η) v := by
      intro v; rw [den_mu_iff hpol ρ hη v, den_open1]
    suffices ∀ n, ∀ r r' : D, r.depth < n → den (.mu A) ρ η r →
        Ap (.clo τ₀ b₀) (cs τ₀ b₀) 0 r r' → den (.mu A) ρ η r' from this _ r r' (Nat.lt_succ_self _) h kr
    intro n
    induction n with
    | zero => intro r _ h; omega
    | succ n ih =>
      intro r r' hr h kr
      rw [unf] at h ⊢
      refine den_dn A hA 1 hf1 ρ _ (closed_tcons hμ hη) r (fun X v v' hX hv hvμ kv => ?_) r' h kr
      obtain rfl : X = 0 := by omega
      simp only [hpg, ite_true] at hv
      exact ih v v' (by omega) hvμ kv
  | .sing _, h, _, _, _, _, _, _, _, _, _, _ => by simp [Ty.dn] at h
  | .big _ _, h, _, _, _, _, _, _, _, _, _, _ => by simp [Ty.dn] at h
  | .el _, h, _, _, _, _, _, _, _, _, _, _ => by simp [Ty.dn] at h
  | .val _, h, _, _, _, _, _, _, _, _, _, _ => by simp [Ty.dn] at h

/-- Complements of down-closed types are up-closed. -/
theorem den_ndn : ∀ (C : Ty), C.ndn = true → ∀ (k : Nat), C.tfree k = true → ∀ (ρ : Env) (η : TEnv),
    (∀ X, Closed (η X)) → ∀ (r : D),
    (∀ X v v', X < k → v.depth + (if C.pg X then 1 else 0) ≤ r.depth → η X v →
      Ap (.clo τ₀ b₀) (cs τ₀ b₀) 0 v v' → η X v') →
    ∀ r', den C ρ η r' → Ap (.clo τ₀ b₀) (cs τ₀ b₀) 0 r r' → den C ρ η r
  | .or X Y, hC, k, hf, ρ, η, hη, r, hyp, r', h, kr => by
    simp only [Ty.ndn, Ty.tfree, Bool.and_eq_true] at hC hf
    have hyp' : ∀ (C : Ty), (∀ Z, (Ty.or X Y).pg Z = true → C.pg Z = true) →
        ∀ Z v v', Z < k → v.depth + (if C.pg Z then 1 else 0) ≤ r.depth → η Z v →
          Ap (.clo τ₀ b₀) (cs τ₀ b₀) 0 v v' → η Z v' := by
      intro C hC' Z v v' hZ hv
      refine hyp Z v v' hZ ?_
      have := hC' Z
      split at hv <;> split <;> simp_all <;> omega
    rcases h with h | h
    · exact .inl (den_ndn X hC.1 k hf.1 ρ η hη r (hyp' X fun Z h => by
        simp only [Ty.pg, Bool.and_eq_true] at h; exact h.1) r' h kr)
    · exact .inr (den_ndn Y hC.2 k hf.2 ρ η hη r (hyp' Y fun Z h => by
        simp only [Ty.pg, Bool.and_eq_true] at h; exact h.2) r' h kr)
  | .not A, hC, k, hf, ρ, η, hη, r, hyp, r', h, kr => fun h' =>
    h (den_dn A (by simpa [Ty.ndn] using hC) k (by simpa [Ty.tfree] using hf) ρ η hη r
      (fun X v v' hX hv => hyp X v v' hX hv) r' h' kr)
  | .atom _, hC, _, _, ρ, η, _, r, _, r', h, kr | .atoms, hC, _, _, ρ, η, _, r, _, r', h, kr
  | .num _, hC, _, _, ρ, η, _, r, _, r', h, kr | .ints, hC, _, _, ρ, η, _, r, _, r', h, kr
  | .empty, hC, _, _, ρ, η, _, r, _, r', h, kr | .univ _, hC, _, _, ρ, η, _, r, _, r', h, kr
  | .tvar _, hC, _, _, ρ, η, _, r, _, r', h, kr | .prod _ _, hC, _, _, ρ, η, _, r, _, r', h, kr
  | .arr _ _, hC, _, _, ρ, η, _, r, _, r', h, kr | .mu _, hC, _, _, ρ, η, _, r, _, r', h, kr
  | .sing _, hC, _, _, ρ, η, _, r, _, r', h, kr | .big _ _, hC, _, _, ρ, η, _, r, _, r', h, kr
  | .el _, hC, _, _, ρ, η, _, r, _, r', h, kr | .val _, hC, _, _, ρ, η, _, r, _, r', h, kr => by
    have hC' := hC
    simp only [Ty.ndn, Bool.and_eq_true] at hC'
    have hnc := den_cf _ hC'.1 0 hC'.2 ρ η (fun X _ h => absurd h (Nat.not_lt_zero _)) r' h
    rw [kr.noClo hnc]
    exact h
end

mutual
/-- **Admissible types are admissible.** The bound on depths lets recursive types be handled by
induction on the nesting of pairs: their variable occurs only under a pair. -/
theorem den_adm : ∀ (B : Ty), B.adm = true → ∀ (k : Nat), B.tfree k = true → ∀ (ρ : Env) (η : TEnv),
    (∀ X, Closed (η X)) → ∀ (w : D),
    (∀ X v, X < k → v.depth + (if B.pg X then 1 else 0) ≤ w.depth → AdmAt τ₀ b₀ (η X) v) →
    AdmAt τ₀ b₀ (den B ρ η) w
  | .atom _, _, _, _, _, _, _, w, _ => adm_noClo (fun v h => by rw [show v = _ from h]; trivial) w
  | .atoms, _, _, _, _, _, _, w, _ => adm_noClo (fun v ⟨_, h⟩ => by rw [h]; trivial) w
  | .num _, _, _, _, _, _, _, w, _ => adm_noClo (fun v h => by rw [show v = _ from h]; trivial) w
  | .ints, _, _, _, _, _, _, w, _ => adm_noClo (fun v ⟨_, h⟩ => by rw [h]; trivial) w
  | .empty, _, _, _, _, _, _, w, _ => adm_noClo (fun _ h => h.elim) w
  | .univ _, _, _, _, _, _, _, w, _ =>
    adm_noClo (fun v ⟨hs, _⟩ => by cases v <;> simp_all [IsSet, NoClo]) w
  | .tvar X, _, k, hf, ρ, η, _, w, hyp =>
    hyp X w (by simpa [Ty.tfree] using hf) (by simp [Ty.pg])
  | .prod A B, hB, k, hf, ρ, η, hη, w, hyp => by
    simp only [Ty.adm, Ty.tfree, Bool.and_eq_true] at hB hf
    intro hco
    obtain ⟨K₀, w₀, -, hk₀, ⟨a₀, b₀', e₀, -, -⟩⟩ := hco 0
    obtain ⟨a, b, rfl, -, -⟩ := hk₀.pair_invR e₀
    have comp : ∀ L, ∃ K a' b', L ≤ K ∧ Ap (.clo τ₀ b₀) (cs τ₀ b₀) K a a' ∧
        Ap (.clo τ₀ b₀) (cs τ₀ b₀) K b b' ∧ den A ρ η a' ∧ den B ρ η b' := by
      intro L
      obtain ⟨K, w', hL, hk, ⟨a', b', e, ha, hb⟩⟩ := hco L
      obtain ⟨a₁, b₁, e₁, k₁, k₂⟩ := hk.pair_invR e
      cases e₁
      exact ⟨K, a', b', hL, k₁, k₂, ha, hb⟩
    have hsub : ∀ (C : Ty) (v : D), v.depth < (D.pair a b).depth →
        ∀ X u, X < k → u.depth + (if C.pg X then 1 else 0) ≤ v.depth → AdmAt τ₀ b₀ (η X) u := by
      intro C v hv X u hX hu
      refine hyp X u hX ?_
      split at hu <;> split <;> omega
    refine ⟨a, b, rfl, ?_, ?_⟩
    · refine den_adm A hB.1 k hf.1 ρ η hη a (hsub A a (by simp [D.depth]; omega)) fun L => ?_
      obtain ⟨K, a', -, hL, k₁, -, ha, -⟩ := comp L
      exact ⟨K, a', hL, k₁, ha⟩
    · refine den_adm B hB.2 k hf.2 ρ η hη b (hsub B b (by simp [D.depth]; omega)) fun L => ?_
      obtain ⟨K, -, b', hL, -, k₂, -, hb⟩ := comp L
      exact ⟨K, b', hL, k₂, hb⟩
  | .or A B, hB, k, hf, ρ, η, hη, w, hyp => by
    simp only [Ty.adm, Ty.tfree, Bool.and_eq_true] at hB hf
    have hyp' : ∀ (C : Ty), (∀ X, (Ty.or A B).pg X = true → C.pg X = true) →
        ∀ X v, X < k → v.depth + (if C.pg X then 1 else 0) ≤ w.depth → AdmAt τ₀ b₀ (η X) v := by
      intro C hC X v hX hv
      refine hyp X v hX ?_
      have := hC X
      split at hv <;> split <;> simp_all <;> omega
    intro hco
    by_cases hA : ∀ L, ∃ K w', L ≤ K ∧ Ap (.clo τ₀ b₀) (cs τ₀ b₀) K w w' ∧ den A ρ η w'
    · exact .inl (den_adm A hB.1 k hf.1 ρ η hη w (hyp' A fun X h => by
        simp only [Ty.pg, Bool.and_eq_true] at h; exact h.1) hA)
    · obtain ⟨L₀, hL₀⟩ := Classical.not_forall.mp hA
      refine .inr (den_adm B hB.2 k hf.2 ρ η hη w (hyp' B fun X h => by
        simp only [Ty.pg, Bool.and_eq_true] at h; exact h.2) fun L => ?_)
      obtain ⟨K, w', hL, hk, hw'⟩ := hco (max L L₀)
      rcases hw' with hw' | hw'
      · exact (hL₀ ⟨K, w', by omega, hk, hw'⟩).elim
      · exact ⟨K, w', by omega, hk, hw'⟩
  | .not C, hB, k, hf, ρ, η, hη, w, hyp =>
    den_nadm C (by simpa [Ty.adm] using hB) k (by simpa [Ty.tfree] using hf) ρ η hη w
      (fun X v hX hv => hyp X v hX hv)
  | .arr A' B', hB, k, hf, ρ, η, hη, w, hyp => by
    simp only [Ty.adm, Bool.and_eq_true] at hB
    intro hco
    obtain ⟨K₀, w₀, -, hk₀, ⟨hc₀, -⟩⟩ := hco 0
    refine ⟨hk₀.isClo hc₀, fun u hu r hr => ?_⟩
    obtain ⟨M, hM⟩ := Apply.approx (τ₀ := τ₀) (b₀ := b₀) hr
    refine den_adm B' hB.1 0 hB.2 ρ η hη r (fun X _ hX => absurd hX (Nat.not_lt_zero _)) fun L => ?_
    obtain ⟨K, w', hL, hk, ⟨-, hf'⟩⟩ := hco (L + M + 1)
    obtain ⟨r', hr', k'⟩ := hM K w' (by omega) hk
    exact ⟨K - M, r', by omega, k', hf' u hu r' hr'⟩
  | .mu A, hB, k, hf, ρ, η, hη, w, _ => by
    simp only [Ty.adm, Bool.and_eq_true] at hB
    obtain ⟨⟨⟨hA, hpg⟩, hf1⟩, hpol⟩ := hB
    have hμ : Closed (den (.mu A) ρ η) := den_closed _ ρ η hη
    suffices ∀ n, ∀ w : D, w.depth < n → AdmAt τ₀ b₀ (den (.mu A) ρ η) w from this _ w (Nat.lt_succ_self _)
    intro n
    induction n with
    | zero => intro w h; omega
    | succ n ih =>
      intro w hw hco
      have unf : ∀ v, den (.mu A) ρ η v ↔ den A ρ (den (.mu A) ρ η ⊳ η) v := by
        intro v; rw [den_mu_iff hpol ρ hη v, den_open1]
      rw [unf]
      refine den_adm A hA 1 hf1 ρ _ (closed_tcons hμ hη) w (fun X v hX hv => ?_) fun L => ?_
      · obtain rfl : X = 0 := by omega
        simp only [hpg, ite_true] at hv
        exact ih v (by omega)
      · obtain ⟨K, w', hL, hk, hw'⟩ := hco L
        exact ⟨K, w', hL, hk, (unf w').1 hw'⟩
  | .sing y, _, _, _, ρ, _, _, w, _ => adm_ext (τ₀ := τ₀) (b₀ := b₀) (ρ y) w
  | .val t, _, _, _, _, _, _, w, _ => by
    intro hco
    obtain ⟨_, _, -, -, ⟨w₀, hw₀, -⟩⟩ := hco 0
    refine ⟨w₀, hw₀, adm_ext (τ₀ := τ₀) (b₀ := b₀) w₀ w fun L => ?_⟩
    obtain ⟨K, w', hL, k, ⟨w₁, hw₁, e₁⟩⟩ := hco L
    cases hw₀.det hw₁
    exact ⟨K, w', hL, k, e₁⟩
  | .big _ _, h, _, _, _, _, _, _, _ => by simp [Ty.adm] at h
  | .el _, h, _, _, _, _, _, _, _ => by simp [Ty.adm] at h

/-- Complements of `nadm` types are admissible. -/
theorem den_nadm : ∀ (C : Ty), C.nadm = true → ∀ (k : Nat), C.tfree k = true → ∀ (ρ : Env) (η : TEnv),
    (∀ X, Closed (η X)) → ∀ (w : D),
    (∀ X v, X < k → v.depth + (if C.pg X then 1 else 0) ≤ w.depth → AdmAt τ₀ b₀ (η X) v) →
    AdmAt τ₀ b₀ (fun v => ¬den C ρ η v) w
  | .or X Y, hC, k, hf, ρ, η, hη, w, hyp => by
    simp only [Ty.nadm, Ty.tfree, Bool.and_eq_true] at hC hf
    have hyp' : ∀ (C : Ty), (∀ Z, (Ty.or X Y).pg Z = true → C.pg Z = true) →
        ∀ Z v, Z < k → v.depth + (if C.pg Z then 1 else 0) ≤ w.depth → AdmAt τ₀ b₀ (η Z) v := by
      intro C hC' Z v hZ hv
      refine hyp Z v hZ ?_
      have := hC' Z
      split at hv <;> split <;> simp_all <;> omega
    intro hco hw
    have nX := den_nadm X hC.1 k hf.1 ρ η hη w (hyp' X fun Z h => by
      simp only [Ty.pg, Bool.and_eq_true] at h; exact h.1) fun L => by
        obtain ⟨K, w', hL, hk, hw'⟩ := hco L
        exact ⟨K, w', hL, hk, fun h => hw' (.inl h)⟩
    have nY := den_nadm Y hC.2 k hf.2 ρ η hη w (hyp' Y fun Z h => by
      simp only [Ty.pg, Bool.and_eq_true] at h; exact h.2) fun L => by
        obtain ⟨K, w', hL, hk, hw'⟩ := hco L
        exact ⟨K, w', hL, hk, fun h => hw' (.inr h)⟩
    rcases hw with h | h
    · exact nX h
    · exact nY h
  | .not A, hC, k, hf, ρ, η, hη, w, hyp => by
    simp only [Ty.nadm] at hC
    intro hco hn
    refine hn (den_adm A hC k (by simpa [Ty.tfree] using hf) ρ η hη w
      (fun X v hX hv => hyp X v hX hv) fun L => ?_)
    obtain ⟨K, w', hL, hk, hw'⟩ := hco L
    exact ⟨K, w', hL, hk, Classical.byContradiction hw'⟩
  | .prod X Y, hC, k, hf, ρ, η, hη, w, hyp => by
    simp only [Ty.nadm, Ty.tfree, Bool.and_eq_true] at hC hf
    intro hco hw
    obtain ⟨a, b, rfl, ha, hb⟩ := hw
    have hsub : ∀ (C : Ty) (v : D), v.depth < (D.pair a b).depth →
        ∀ Z u, Z < k → u.depth + (if C.pg Z then 1 else 0) ≤ v.depth → AdmAt τ₀ b₀ (η Z) u := by
      intro C v hv Z u hZ hu
      refine hyp Z u hZ ?_
      split at hu <;> split <;> omega
    have comp : ∀ L, ∃ K a' b', L ≤ K ∧ Ap (.clo τ₀ b₀) (cs τ₀ b₀) K a a' ∧
        Ap (.clo τ₀ b₀) (cs τ₀ b₀) K b b' ∧ ¬(den X ρ η a' ∧ den Y ρ η b') := by
      intro L
      obtain ⟨K, w', hL, k', hw'⟩ := hco L
      obtain ⟨a', b', rfl, k₁, k₂⟩ := k'.pair_invL
      exact ⟨K, a', b', hL, k₁, k₂, fun ⟨h₁, h₂⟩ => hw' ⟨a', b', rfl, h₁, h₂⟩⟩
    by_cases hX : ∀ L, ∃ K a', L ≤ K ∧ Ap (.clo τ₀ b₀) (cs τ₀ b₀) K a a' ∧ ¬den X ρ η a'
    · exact den_nadm X hC.1 k hf.1 ρ η hη a (hsub X a (by simp [D.depth]; omega)) hX ha
    · obtain ⟨L₀, hL₀⟩ := Classical.not_forall.mp hX
      refine den_nadm Y hC.2 k hf.2 ρ η hη b (hsub Y b (by simp [D.depth]; omega)) (fun L => ?_) hb
      obtain ⟨K, a', b', hL, k₁, k₂, hn⟩ := comp (max L L₀)
      refine ⟨K, b', by omega, k₂, fun hb' => hL₀ ⟨K, a', by omega, k₁, fun ha' => hn ⟨ha', hb'⟩⟩⟩
  | .arr A' B', hC, _, _, ρ, η, hη, w, _ => by
    simp only [Ty.nadm, Bool.and_eq_true] at hC
    intro hco ⟨hc, hf⟩
    obtain ⟨K, w', -, k, hw'⟩ := hco 0
    refine hw' ⟨k.cloL hc, fun u hu s' hs' => ?_⟩
    obtain ⟨s, hs, ks⟩ := Apply.approxRev hs' (k.mono (Nat.zero_le _))
    exact den_dn B' hC.1 0 hC.2 ρ η hη s (fun _ _ _ hX => absurd hX (Nat.not_lt_zero _)) s' (hf u hu s hs) ks
  | .atom _, hC, _, _, ρ, η, _, w, _ | .atoms, hC, _, _, ρ, η, _, w, _
  | .num _, hC, _, _, ρ, η, _, w, _ | .ints, hC, _, _, ρ, η, _, w, _
  | .empty, hC, _, _, ρ, η, _, w, _ | .univ _, hC, _, _, ρ, η, _, w, _
  | .tvar _, hC, _, _, ρ, η, _, w, _ | .mu _, hC, _, _, ρ, η, _, w, _
  | .sing _, hC, _, _, ρ, η, _, w, _ | .big _ _, hC, _, _, ρ, η, _, w, _
  | .el _, hC, _, _, ρ, η, _, w, _ | .val _, hC, _, _, ρ, η, _, w, _ => by
    have hC' := hC
    simp only [Ty.nadm, Bool.and_eq_true] at hC'
    intro hco hw
    have hnc := den_cf _ hC'.1 0 hC'.2 ρ η (fun X _ h => absurd h (Nat.not_lt_zero _)) w hw
    obtain ⟨K, w', -, hk, hw'⟩ := hco 0
    rw [hk.noCloL hnc] at hw'
    exact hw' hw
end

/-- A partial specification: on every `u` with `P u`, every result `w` satisfies `Q u w`. -/
def Spec (P : D → Prop) (Q : D → D → Prop) (f : D) : Prop :=
  (∃ σ b, f = .clo σ b) ∧ ∀ u, P u → ∀ w, Apply f u w → Q u w

/-- The unfoldings meet the specification. -/
theorem cs_spec {P : D → Prop} {Q : D → D → Prop} (hQ : ∀ u w w', Q u w → Ext w w' → Q u w')
    (H : ∀ f u w, Spec P Q f → P u → Eval (u ⊳ f ⊳ embE τ₀) b₀ w → Q u w) :
    ∀ m, Spec P Q (cs τ₀ b₀ m)
  | 0 => ⟨⟨_, _, rfl⟩, fun _ _ _ h => (Ω_apply h).elim⟩
  | m + 1 => by
    refine ⟨⟨_, _, rfl⟩, fun u hu w hw => ?_⟩
    obtain ⟨w₀, hw₀, k⟩ := Eval.unrename hw b₀ (Ty.up Nat.succ) (u ⊳ cs τ₀ b₀ m ⊳ embE τ₀) rfl (by
      intro i; rcases i with _ | _ | i <;> exact .refl _)
    exact hQ _ _ _ (H _ _ _ (cs_spec hQ H m) hu hw₀) k.ext

/-- **Fixpoint induction, semantically**, for a specification admissible in its results. -/
theorem fix_spec {P : D → Prop} {Q : D → D → Prop} (hadm : ∀ u, P u → ∀ w, AdmAt τ₀ b₀ (Q u) w)
    (hQ : ∀ u w w', Q u w → Ext w w' → Q u w')
    (H : ∀ f u w, Spec P Q f → P u → Eval (u ⊳ f ⊳ embE τ₀) b₀ w → Q u w) :
    Spec P Q (.clo τ₀ b₀) := by
  refine ⟨⟨_, _, rfl⟩, fun u hu w hw => ?_⟩
  obtain ⟨N, hN⟩ := Eval.approx (τ₀ := τ₀) (b₀ := b₀) (show Eval (u ⊳ .clo τ₀ b₀ ⊳ embE τ₀) b₀ w from hw)
  refine hadm u hu w fun L => ?_
  obtain ⟨w', hw', k⟩ := hN (N + L + 1) (Ty.up Nat.succ)
    (u ⊳ cs τ₀ b₀ (N + L + 2) ⊳ embE (csP τ₀ b₀ (N + L + 1) ⊳ τ₀)) (by omega) (by
      intro i; rcases i with _ | _ | i
      · exact .refl _ _
      · exact .approx (Nat.le_refl _)
      · exact .refl _ _)
  exact ⟨N + L + 1 - N, w', by omega, k, (cs_spec hQ H (N + L + 2)).2 u hu w' hw'⟩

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

/-- Fixpoint induction from admissibility of the codomain. -/
theorem fixInd_of {Γ : Ctx} {b : Tm} {A B : Ty} (hc : (Tm.fix b).closedAt 0 = true)
    (hB : ∀ ρ, Good Γ ρ → ∀ w, AdmAt (toPVE fun _ => default) b (den B ρ η₀) w)
    (h : HasP (A.shift :: .arr A B :: Γ) b B.shift.shift) :
    Sub Γ (.val (.fix b)) (.arr A B) := by
  intro ρ hρ x ⟨c, hc', e⟩
  cases hc'
  have hcl : b.closedAt 2 = true := hc
  refine den_closed _ ρ η₀ η₀_closed _ _ ?_ e.symm
  refine fix_spec (P := den A ρ η₀) (Q := fun _ => den B ρ η₀) (fun _ _ => hB ρ hρ)
    (fun _ w w' h e => den_closed B ρ η₀ η₀_closed w w' h e) fun f u w hf hu hw => ?_
  have hgood : Good (A.shift :: .arr A B :: Γ) (u ⊳ f ⊳ ρ) :=
    ⟨(den_shift _ _ _ _ _).2 hu, hf, hρ⟩
  obtain ⟨w', hw', rel⟩ := Eval.rel hw (u ⊳ f ⊳ ρ) 2 hcl fun i hi => by
    match i, hi with
    | 0, _ => exact Rel.refl _
    | 1, _ => exact Rel.refl _
  have := h _ hgood w' hw'
  rw [den_shift, den_shift] at this
  exact den_closed B ρ η₀ η₀_closed _ _ this rel.ext.symm

/-- **Fixpoint induction**, for a closure-free codomain. -/
theorem Sub.fixInd {Γ : Ctx} {b : Tm} {A B : Ty} (hc : (Tm.fix b).closedAt 0 = true)
    (hB : Sub Γ B Ty.noClo) (h : HasP (A.shift :: .arr A B :: Γ) b B.shift.shift) :
    Sub Γ (.val (.fix b)) (.arr A B) :=
  fixInd_of hc (fun ρ hρ w => adm_noClo (fun v hv => den_noClo (hB ρ hρ v hv)) w) h

/-- **Fixpoint induction**, for an admissible codomain: data, products, unions, intersections,
complements of data, partial arrows into admissible types, and recursion through pairs. For
example, codomains like `int → int`, `list (int → int)` or `{:ok, int → int} ∨ :error`. -/
theorem Sub.fixIndAdm {Γ : Ctx} {b : Tm} {A B : Ty} (hc : (Tm.fix b).closedAt 0 = true)
    (hB : B.adm = true) (hB0 : B.tfree 0 = true) (h : HasP (A.shift :: .arr A B :: Γ) b B.shift.shift) :
    Sub Γ (.val (.fix b)) (.arr A B) :=
  fixInd_of hc (fun ρ _ w => den_adm B hB 0 hB0 ρ η₀ η₀_closed w
    fun _ _ hX => absurd hX (Nat.not_lt_zero _)) h

/-- **Fixpoint induction with a dependent codomain**: `fix b ∈ ⋂ x : A. {x} → B(x)` when the
body maps `x` into `B(x)` assuming the function does, for an admissible `B`. Singletons are
admissible, so `B` can name the argument: `⋂ x : A. {x} → {x}` for a partial identity. -/
theorem Sub.fixIndDep {Γ : Ctx} {b : Tm} {A B : Ty} (hc : (Tm.fix b).closedAt 0 = true)
    (hB : B.adm = true) (hB0 : B.tfree 0 = true)
    (h : HasP (A.shift :: A.all (.arr (.sing 0) B) :: Γ) b (B.rename (Ty.up Nat.succ))) :
    Sub Γ (.val (.fix b)) (A.all (.arr (.sing 0) B)) := by
  intro ρ hρ x ⟨c, hc', e⟩
  cases hc'
  have hcl : b.closedAt 2 = true := hc
  refine den_closed _ ρ η₀ η₀_closed _ _ ?_ e.symm
  -- A specification on `A` with results in `B(u)` gives the dependent arrow.
  have toDep : ∀ f, Spec (den A ρ η₀) (fun u => den B (u ⊳ ρ) η₀) f →
      den (A.all (.arr (.sing 0) B)) ρ η₀ f := by
    intro f ⟨hcf, hf⟩
    rw [den_all]
    intro u hu
    refine ⟨hcf, fun u' eu w hw => ?_⟩
    have eu' : Ext u' u := eu
    have hu' := den_closed A ρ η₀ η₀_closed _ _ hu eu'.symm
    refine (den_env B _ _ η₀ ?_ w).1 (hf u' hu' w hw)
    intro i; cases i with
    | zero => exact eu'
    | succ => exact Ext.refl _
  refine toDep _ (fix_spec (P := den A ρ η₀) (Q := fun u => den B (u ⊳ ρ) η₀)
    (fun u _ w => den_adm B hB 0 hB0 (u ⊳ ρ) η₀ η₀_closed w fun _ _ hX => absurd hX (Nat.not_lt_zero _))
    (fun u w w' h e => den_closed B (u ⊳ ρ) η₀ η₀_closed w w' h e) fun f u w hf hu hw => ?_)
  have hgood : Good (A.shift :: A.all (.arr (.sing 0) B) :: Γ) (u ⊳ f ⊳ ρ) :=
    ⟨(den_shift _ _ _ _ _).2 hu, toDep f hf, hρ⟩
  obtain ⟨w', hw', rel⟩ := Eval.rel hw (u ⊳ f ⊳ ρ) 2 hcl fun i hi => by
    match i, hi with
    | 0, _ => exact Rel.refl _
    | 1, _ => exact Rel.refl _
  have := h _ hgood w' hw'
  rw [den_rename] at this
  have e₁ : (u ⊳ f ⊳ ρ) ∘ Ty.up Nat.succ = u ⊳ ρ := by funext i; cases i <;> rfl
  rw [e₁] at this
  exact den_closed B _ η₀ η₀_closed _ _ this rel.ext.symm

end STT
