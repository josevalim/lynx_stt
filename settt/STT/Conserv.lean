import STT.Algorithm
import STT.Congr

/-!
# Relation to Castagna's subtyping

The extension does not change what a pure Castagna type means: `den` of a type without the new
formers is the same function as before, so inclusions between such types are the same facts.
Castagna's algorithm is sound for them (`subAlg_sound`), with sets as one more kind of value.

It is not complete, and this has nothing to do with the extension. Here a function belongs to an
arrow type by what it does, and programs are continuous: a function that returns without calling
its argument returns the same on every argument. The set-theoretic model of Castagna, where
functions are arbitrary relations, has no such constraint. So

  `((int → int) → :a) ∧ ((fn ∖ (int → int)) → :b)  ≤  (any → 0) → 0`

holds here (`gap_holds`): on a function that never returns, which is in `int → int`, the result
would be `:a`, and so would it be on `fun _ -> true`, which must give `:b`. Castagna's algorithm
rejects it (`gap_rejected`), as it must: in its model a relation may send the diverging function
to `:a` and `fun _ -> true` to `:b`.
-/

namespace STT
namespace Gap

/-- Values related by replacing a function that never returns, `h`, with any function `g`. -/
inductive Rl (h g : D) : D → D → Prop
  | atom (a : String) : Rl h g (.atom a) (.atom a)
  | int (n : Int) : Rl h g (.int n) (.int n)
  | pair {a b a' b' : D} : Rl h g a a' → Rl h g b b' → Rl h g (.pair a b) (.pair a' b')
  | clo {σ σ' : Nat → PV} (b : Tm) : (∀ i, Rl h g (σ i).emb (σ' i).emb) → Rl h g (.clo σ b) (.clo σ' b)
  | set (α : Type) (f : α → D) : Rl h g (.set α f) (.set α f)
  | swap : Rl h g h g

variable {h g : D}

theorem Rl.reflPV : ∀ p : PV, Rl h g p.emb p.emb
  | .atom a => .atom a
  | .int n => .int n
  | .pair a b => .pair (reflPV a) (reflPV b)
  | .clo σ b => .clo b fun i => reflPV (σ i)

theorem Rl.refl : ∀ v : D, Rl h g v v
  | .atom a => .atom a
  | .int n => .int n
  | .pair a b => .pair (refl a) (refl b)
  | .clo σ b => .clo b fun i => reflPV (σ i)
  | .set α f => .set α f

/-- `h` and `g` are closures, and `h` never returns. -/
structure Div (h g : D) : Prop where
  hclo : ∃ σ b, h = .clo σ b
  gclo : ∃ σ b, g = .clo σ b
  div : ∀ u w, ¬Apply h u w

theorem check_clo (t : Test) {σ σ' : Nat → PV} {b b' : Tm} :
    t.check (.clo σ b) = t.check (.clo σ' b') := by
  induction t <;> simp_all [Test.check]

theorem Rl.check (hd : Div h g) {v v' : D} (hr : Rl h g v v') (t : Test) : t.check v = t.check v' := by
  induction hr generalizing t with
  | atom => rfl
  | int => rfl
  | set => rfl
  | clo => exact check_clo t
  | swap =>
    obtain ⟨_, _, rfl⟩ := hd.hclo
    obtain ⟨_, _, rfl⟩ := hd.gclo
    exact check_clo t
  | pair _ _ ih₁ ih₂ =>
    induction t with
    | prod s t => simp [Test.check, ih₁ s, ih₂ t]
    | or s t ihs iht => simp [Test.check, ihs, iht]
    | not t ih => simp [Test.check, ih]
    | _ => rfl

theorem Rl.data (hd : Div h g) {v v' : D} (hr : Rl h g v v') (hv : v.isData = true) : v' = v := by
  induction hr with
  | atom => rfl
  | int => rfl
  | pair _ _ ih₁ ih₂ =>
    simp only [D.isData, Bool.and_eq_true] at hv; rw [ih₁ hv.1, ih₂ hv.2]
  | clo => simp [D.isData] at hv
  | set => simp [D.isData] at hv
  | swap => obtain ⟨_, _, rfl⟩ := hd.hclo; simp [D.isData] at hv

theorem Rl.toPV (hd : Div h g) {v v' : D} (hr : Rl h g v v') : Rl h g v.toPV.emb v'.toPV.emb := by
  induction hr with
  | atom a => exact .atom a
  | int n => exact .int n
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | clo b hσ => exact .clo b hσ
  | set => exact .atom _
  | swap =>
    obtain ⟨_, _, e₁⟩ := hd.hclo
    obtain ⟨_, _, e₂⟩ := hd.gclo
    rw [e₁, e₂] at *
    rw [← e₁, ← e₂]
    exact .swap

/-- Evaluation cannot tell `h` from `g`: it can only call `h`, which never returns. -/
theorem Eval.rl (hd : Div h g) {σ : Nat → D} {t : Tm} {v : D} (he : Eval σ t v) :
    ∀ σ', (∀ i, Rl h g (σ i) (σ' i)) → ∃ v', Eval σ' t v' ∧ Rl h g v v' := by
  induction he with
  | var σ i => intro σ' hσ; exact ⟨_, .var σ' i, hσ i⟩
  | atom σ a => intro σ' _; exact ⟨_, .atom σ' a, .atom a⟩
  | int σ n => intro σ' _; exact ⟨_, .int σ' n, .int n⟩
  | pair _ _ iha ihb =>
    intro σ' hσ
    obtain ⟨v', ha, hv⟩ := iha σ' hσ
    obtain ⟨w', hb, hw⟩ := ihb σ' hσ
    exact ⟨_, .pair ha hb, .pair hv hw⟩
  | fst _ ih =>
    intro σ' hσ
    obtain ⟨z, hz, hs⟩ := ih σ' hσ
    cases hs with
    | pair h₁ _ => exact ⟨_, .fst hz, h₁⟩
    | swap => obtain ⟨_, _, e⟩ := hd.hclo; cases e
  | snd _ ih =>
    intro σ' hσ
    obtain ⟨z, hz, hs⟩ := ih σ' hσ
    cases hs with
    | pair _ h₂ => exact ⟨_, .snd hz, h₂⟩
    | swap => obtain ⟨_, _, e⟩ := hd.hclo; cases e
  | fix σ b => intro σ' hσ; exact ⟨_, .fix σ' b, .clo b fun i => (hσ i).toPV hd⟩
  | app hf _ hb ihf iha ihb =>
    intro σ' hσ
    obtain ⟨z, hz, hs⟩ := ihf σ' hσ
    cases hs with
    | clo _ hτ =>
      obtain ⟨u', hu, hsu⟩ := iha σ' hσ
      obtain ⟨w', hw, hsw⟩ := ihb (u' ⊳ .clo _ _ ⊳ _) (by
        intro i; rcases i with _ | _ | i
        · exact hsu
        · exact .clo _ hτ
        · exact hτ i)
      exact ⟨w', .app hz hu hw, hsw⟩
    | swap => exact (hd.div _ _ hb).elim
  | caseT _ hc _ ihe ih₁ =>
    intro σ' hσ
    obtain ⟨v', he, hv⟩ := ihe σ' hσ
    obtain ⟨w', h₁, hw⟩ := ih₁ σ' hσ
    exact ⟨w', .caseT he (by rw [← hv.check hd]; exact hc) h₁, hw⟩
  | caseF _ hc _ ihe ih₂ =>
    intro σ' hσ
    obtain ⟨v', he, hv⟩ := ihe σ' hσ
    obtain ⟨w', h₂, hw⟩ := ih₂ σ' hσ
    exact ⟨w', .caseF he (by rw [← hv.check hd]; exact hc) h₂, hw⟩
  | prim _ _ hp iha ihb =>
    intro σ' hσ
    obtain ⟨A', ha, hA⟩ := iha σ' hσ
    obtain ⟨B', hb, hB⟩ := ihb σ' hσ
    obtain ⟨dA, dB, dw⟩ := primOp_data hp
    obtain rfl := hA.data hd dA
    obtain rfl := hB.data hd dB
    exact ⟨_, .prim ha hb hp, Rl.refl _⟩

/-- A function that returns on `h` returns the same on `g`, up to `h ↦ g`. -/
theorem apply_swap (hd : Div h g) {σ : Nat → PV} {b : Tm} {w : D} (he : Apply (.clo σ b) h w) :
    ∃ w', Apply (.clo σ b) g w' ∧ Rl h g w w' :=
  Eval.rl hd (σ := h ⊳ .clo σ b ⊳ embE σ) he _ (by
    intro i; rcases i with _ | _ | i
    · exact .swap
    · exact Rl.refl _
    · exact Rl.refl _)

end Gap

open Gap

def gapL : Ty :=
  .and (.arr (.arr .ints .ints) (.atom "a"))
    (.arr (.and (.arr .empty .any) (.not (.arr .ints .ints))) (.atom "b"))

def gapR : Ty := .arr (.arr .any .empty) .empty

/-- `fun _ -> true`. -/
def constTrue : D := .clo (fun _ => default) (.atom "true")

/-- **The inclusion holds for programs.** -/
theorem gap_holds (ρ : Env) (η : TEnv) (v : D) (hv : den gapL ρ η v) : den gapR ρ η v := by
  simp only [gapL, den_and] at hv
  obtain ⟨⟨hc, ha⟩, ⟨-, hb⟩⟩ := hv
  obtain ⟨σ, b, rfl⟩ := hc
  refine ⟨⟨σ, b, rfl⟩, fun h hh w hw => ?_⟩
  obtain ⟨hclo, hdiv⟩ := hh
  have hd : Div h constTrue := ⟨hclo, ⟨_, _, rfl⟩, fun u w hw' => hdiv u (fun h => h) w hw'⟩
  -- On `h`, which is in `int → int`, the result is `:a`.
  have hwa : w = .atom "a" := ha h ⟨hclo, fun u _ w' hw' => (hdiv u (fun h => h) w' hw').elim⟩ w hw
  subst hwa
  -- On `fun _ -> true`, it is the same, but it must be `:b`.
  obtain ⟨w', hw', hr⟩ := apply_swap hd hw
  have : w' = .atom "a" := hr.data hd rfl
  subst this
  have hg : den (.and (.arr .empty .any) (.not (.arr .ints .ints))) ρ η constTrue := by
    rw [den_and]
    refine ⟨⟨⟨_, _, rfl⟩, fun _ h => h.elim⟩, fun ⟨_, hf⟩ => ?_⟩
    obtain ⟨n, hn⟩ := hf (.int 0) ⟨0, rfl⟩ (.atom "true") (.atom _ _)
    cases hn
  have := hb constTrue hg _ hw'
  simp [den] at this

/-- **Castagna's algorithm rejects it.** -/
theorem gap_rejected : subAlg gapL gapR = false := by decide +kernel

end STT

namespace STT

/-! ## Determinism

A second gap, already for first-order domains. A function that returns something other than `2`
on `1` cannot also return `2` on `1`, because programs are deterministic:

  `fn ∖ ({1} → {2})  ≤  {1} → ¬{2}`

Castagna's model allows relations, which may return both, so the algorithm rejects it. -/

def detL : Ty := .and (.arr .empty .any) (.not (.arr (.num 1) (.num 2)))
def detR : Ty := .arr (.num 1) (.not (.num 2))

/-- **The inclusion holds for deterministic functions.** -/
theorem det_holds (ρ : Env) (η : TEnv) (v : D) (hv : den detL ρ η v) : den detR ρ η v := by
  simp only [detL, den_and] at hv
  obtain ⟨⟨hc, -⟩, hn⟩ := hv
  refine ⟨hc, fun u hu w hw hw2 => hn ⟨hc, fun u' hu' w' hw' => ?_⟩⟩
  have hu1 : u = .int 1 := hu
  have hu1' : u' = .int 1 := hu'
  subst hu1 hu1'
  cases Apply.det hw hw'
  exact hw2

/-- **Castagna's algorithm rejects it.** -/
theorem det_rejected : subAlg detL detR = false := by decide +kernel

end STT
