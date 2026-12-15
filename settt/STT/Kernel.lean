import STT.Arith
import STT.Algorithm
import STT.MoreRules
import STT.SetRules
import STT.Taut
import STT.FixInd

/-!
# The kernel

Derivations are explicit trees, checked by a decidable function. A judgment is an inclusion
or a program typing. Derivations carry a list of facts: inclusions proven earlier with `have`.
The rule `alg` concludes `A ≤ B` when Castagna's algorithm shows `A ∖ B` covered by the
differences `F ∖ G` of the facts, which subsumes transitivity, case analysis and
contraposition. Facts move under binders by shifting.

`Deriv.sound` proves that accepted derivations establish their judgments.
-/

namespace STT

/-! ## Additional rules -/

namespace Sub
variable {Γ : Ctx}

theorem weaken {C F G : Ty} (h : Sub Γ F G) : Sub (C :: Γ) F.shift G.shift := by
  intro ρ hρ v hv
  rw [env_eta ρ, den_shift] at hv ⊢
  exact h _ hρ.2 v hv

/-- A proposition held by a variable is true. -/
theorem hyp (x : Nat) (hp : (lookup Γ x).isProp = true) : Sub Γ .any (lookup Γ x) :=
  fun ρ hρ v _ => den_prop _ hp ρ η₀ _ v (hρ.lookup x)

theorem neSelf (A : Ty) : Sub Γ A A.ne := fun _ _ v hv => ⟨v, hv, fun h => h⟩

theorem neProp {P : Ty} (hp : P.isProp = true) : Sub Γ P.ne P :=
  fun ρ _ v ⟨u, hu, _⟩ => den_prop P hp ρ η₀ u v hu

theorem prod {A₁ A₂ B₁ B₂ : Ty} (h₁ : Sub Γ A₁ B₁) (h₂ : Sub Γ A₂ B₂) :
    Sub Γ (.prod A₁ A₂) (.prod B₁ B₂) :=
  fun ρ hρ _ ⟨a, b, e, ha, hb⟩ => ⟨a, b, e, h₁ ρ hρ a ha, h₂ ρ hρ b hb⟩

theorem arr {A₁ A₂ B₁ B₂ : Ty} (h₁ : Sub Γ B₁ A₁) (h₂ : Sub Γ A₂ B₂) :
    Sub Γ (.arr A₁ A₂) (.arr B₁ B₂) := by
  intro ρ hρ _ ⟨hc, hf⟩
  exact ⟨hc, fun u hu w hw => h₂ ρ hρ w (hf u (h₁ ρ hρ u hu) w hw)⟩

/-- Every value is in its own singleton: the way to name "the value itself". -/
theorem selfBig (A : Ty) : Sub Γ A (.big A (.sing 0)) := fun _ _ v hv => ⟨v, hv, Ext.refl v⟩

/-- A variable of an empty type makes the context inconsistent. -/
theorem absurd {x : Nat} (A B : Ty) (h : Sub Γ (.sing x) .empty) : Sub Γ A B :=
  fun ρ hρ _ _ => (h ρ hρ _ (Ext.refl _)).elim

/-- Castagna's algorithm, modulo facts: `A ∖ B` is covered by the differences of facts. -/
theorem alg {A B : Ty} (Φ : List (Ty × Ty)) (hΦ : ∀ f ∈ Φ, Sub Γ f.1 f.2)
    (h : subAlg (.and A (.not B)) (bigOr (Φ.map fun f => .and f.1 (.not f.2))) = true) :
    Sub Γ A B := by
  intro ρ hρ v hv
  apply Classical.byContradiction
  intro hB
  have := subAlg_sound h ρ η₀_closed v ((den_and _ _ _ _ _).2 ⟨hv, hB⟩)
  obtain ⟨T, hT, hv'⟩ := den_bigOr.mp this
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hT
  rw [den_and] at hv'
  exact hv'.2 (hΦ f hf ρ hρ v hv'.1)

end Sub

/-! ## Derivations -/

/-- Judgments: inclusions and program typings. -/
inductive J where
  | sub (A B : Ty)
  | has (e : Tm) (A : Ty)
  /-- Partial correctness: every result of `e` is in `A`. -/
  | hasP (e : Tm) (A : Ty)
  deriving DecidableEq, Repr

def J.holds (Γ : Ctx) : J → Prop
  | .sub A B => Sub Γ A B
  | .has e A => Has Γ e A
  | .hasP e A => HasP Γ e A

inductive Deriv where
  /-- The algorithm, modulo the facts. -/
  | alg
  /-- Prove `F ≤ G`, then continue with it as a fact. -/
  | have (F G : Ty) (d k : Deriv)
  | lookup
  | hyp (x : Nat)
  | neSelf
  | neProp
  | bigIntro (x : Nat) (d : Deriv)
  | bigElim (d : Deriv)
  | singAtom (x : Nat)
  | rewrite (B : Ty) (x y : Nat) (d : Deriv)
  | prod (d₁ d₂ : Deriv)
  | arr (d₁ d₂ : Deriv)
  | setExt (n m : Nat) (d₁ d₂ d₃ d₄ : Deriv)
  | compr (n : Nat) (T : Ty) (d : Deriv)
  | univSucc
  | univRank
  | elRank (n : Nat) (d : Deriv)
  | fold
  | unfold
  | park (d : Deriv)
  | selfBig
  /-- A variable of empty type proves any judgment. -/
  | absurd (x : Nat) (d : Deriv)
  | distrib (A B C : Ty)
  | prodEtaL
  | prodEtaR
  | unpack (x : Nat) (A P : Ty) (d : Deriv)
  | valHas (d : Deriv)
  | valFix (A B : Ty) (d : Deriv)
  | accSub
  | var
  | sub (A : Ty) (d s : Deriv)
  | inter (A₁ A₂ : Ty) (d₁ d₂ : Deriv)
  | atom
  | int
  | pair (d₁ d₂ : Deriv)
  | fst (B : Ty) (d : Deriv)
  | snd (A : Ty) (d : Deriv)
  | app (A : Ty) (d₁ d₂ : Deriv)
  | appAll (A B : Ty) (d₁ d₂ : Deriv)
  | case (d₁ d₂ : Deriv)
  /-- `n`: the variables the body can see; `dcap` shows they hold program values. -/
  | letIn (n : Nat) (dcap d₁ d₂ : Deriv)
  | fix (A L B : Ty) (n : Nat) (dcap dacc d : Deriv)
  | self (A : Ty) (d : Deriv)
  | arith (d₁ d₂ : Deriv)
  | cmp (d₁ d₂ : Deriv)
  | eqv (d₁ d₂ : Deriv)
  | run
  /-- Linear arithmetic over proven atoms, with a certificate. -/
  | linarith (hs : List Atom) (g : Atom) (ks : List Nat)
  /-- A comparison of integer variables records its outcome. -/
  | cmpAtom (x y : Nat) (d₁ d₂ : Deriv)
  /-- A proposition met by a variable holds. -/
  | propOf (x : Nat) (d : Deriv)
  /-- A propositional tautology over the facts, decided by truth tables. -/
  | taut
  | weaken (A B : Ty) (d : Deriv)
  | algPure
  | prodInter (A B C E : Ty)
  | prodNe (d₁ d₂ : Deriv)
  | constSing (d : Deriv)
  | pairSing (d : Deriv)
  | atomNe
  | extS (d₁ d₂ d₃ d₄ : Deriv)
  | elV (d : Deriv)
  | sep (x : Nat) (T : Ty) (d : Deriv)
  | pairS (x y : Nat) (d₁ d₂ : Deriv)
  | unionS (x : Nat) (d : Deriv)
  | powerS (x : Nat) (d : Deriv)
  | replS (x : Nat) (B : Ty) (d₁ d₂ d₃ : Deriv)
  | infS
  | foundS (x : Nat) (d : Deriv)
  | choiceS (x : Nat) (d₁ d₂ d₃ : Deriv)
  /-- Partial correctness from total correctness. -/
  | ofHas (d : Deriv)
  | subP (A : Ty) (d s : Deriv)
  | appP (A : Ty) (d₁ d₂ : Deriv)
  | pairP (d₁ d₂ : Deriv)
  | fstP (B : Ty) (d : Deriv)
  | sndP (A : Ty) (d : Deriv)
  | caseP (d₁ d₂ : Deriv)
  /-- Fixpoint induction, for admissible or closure-free codomains. -/
  | fixInd (A B : Ty) (d₁ d₂ : Deriv)
  /-- Fixpoint induction with a dependent, admissible codomain. -/
  | fixIndDep (A B : Ty) (d : Deriv)
  /-- The algorithm with more fuel. -/
  | algF (n : Nat)
  | tarrSub (A₁ A₂ B₁ B₂ : Ty) (d₁ d₂ : Deriv)
  | det (x : Nat) (C B : Ty) (d : Deriv)
  deriving Repr

abbrev Facts := List (Ty × Ty)

def Facts.shift (Φ : Facts) : Facts := Φ.map fun f => (f.1.shift, f.2.shift)

def Deriv.check : Ctx → Facts → J → Deriv → Bool
  | _, Φ, j, .alg =>
    match j with
    | .sub A B => subAlg (.and A (.not B)) (bigOr (Φ.map fun f => .and f.1 (.not f.2)))
    | _ => false
  | Γ, Φ, j, .have F G d k => d.check Γ Φ (.sub F G) && k.check Γ ((F, G) :: Φ) j
  | Γ, _, j, .lookup =>
    match j with
    | .sub (.sing x) B => B == STT.lookup Γ x
    | _ => false
  | Γ, _, j, .hyp x =>
    match j with
    | .sub A B => A == .any && B == STT.lookup Γ x && B.isProp
    | _ => false
  | _, _, j, .neSelf =>
    match j with
    | .sub A B => B == A.ne
    | _ => false
  | _, _, j, .neProp =>
    match j with
    | .sub A B => A == B.ne && B.isProp
    | _ => false
  | Γ, Φ, j, .bigIntro x d =>
    match j with
    | .sub A (.big A' B') => A == B'.inst x && d.check Γ Φ (.sub (.sing x) A')
    | _ => false
  | Γ, Φ, j, .bigElim d =>
    match j with
    | .sub (.big A' B') C => d.check (A' :: Γ) Φ.shift (.sub B' C.shift)
    | _ => false
  | _, _, j, .singAtom x =>
    match j with
    | .sub A B => A == .and (.sing x) (.mem x B)
    | _ => false
  | Γ, Φ, j, .rewrite B x y d =>
    match j with
    | .sub A C => A == B.inst x && C == B.inst y && d.check Γ Φ (.sub (.sing x) (.sing y))
    | _ => false
  | Γ, Φ, j, .prod d₁ d₂ =>
    match j with
    | .sub (.prod A₁ A₂) (.prod B₁ B₂) => d₁.check Γ Φ (.sub A₁ B₁) && d₂.check Γ Φ (.sub A₂ B₂)
    | _ => false
  | Γ, Φ, j, .arr d₁ d₂ =>
    match j with
    | .sub (.arr A₁ A₂) (.arr B₁ B₂) => d₁.check Γ Φ (.sub B₁ A₁) && d₂.check Γ Φ (.sub A₂ B₂)
    | _ => false
  | Γ, Φ, j, .setExt n m d₁ d₂ d₃ d₄ =>
    match j with
    | .sub (.sing x) (.sing y) =>
      d₁.check Γ Φ (.sub (.sing x) (.univ n)) && d₂.check Γ Φ (.sub (.sing y) (.univ m)) &&
      d₃.check Γ Φ (.sub (.el x) (.el y)) && d₄.check Γ Φ (.sub (.el y) (.el x))
    | _ => false
  | Γ, Φ, j, .compr n T d =>
    match j with
    | .sub A B =>
      A == .any && B == .big (.univ n) (.and (.le (.el 0) T.shift) (.le T.shift (.el 0))) &&
        d.check Γ Φ (.sub T (Ty.rank n))
    | _ => false
  | _, _, j, .univSucc =>
    match j with
    | .sub (.univ n) (.univ m) => m == n + 1
    | _ => false
  | _, _, j, .univRank =>
    match j with
    | .sub (.univ n) B => B == Ty.rank (n + 1)
    | _ => false
  | Γ, Φ, j, .elRank n d =>
    match j with
    | .sub (.el x) B => B == Ty.rank n && d.check Γ Φ (.sub (.sing x) (.univ n))
    | _ => false
  | _, _, j, .fold =>
    match j with
    | .sub A (.mu T) => T.pol true 0 && A == T.open1 (.mu T)
    | _ => false
  | _, _, j, .unfold =>
    match j with
    | .sub (.mu T) B => T.pol true 0 && B == T.open1 (.mu T)
    | _ => false
  | Γ, Φ, j, .park d =>
    match j with
    | .sub (.mu T) B => d.check Γ Φ (.sub (T.open1 B) B)
    | _ => false
  | _, _, j, .selfBig =>
    match j with
    | .sub A B => B == .big A (.sing 0)
    | _ => false
  | Γ, Φ, _, .absurd x d => d.check Γ Φ (.sub (.sing x) .empty)
  | _, _, j, .distrib A B C =>
    match j with
    | .sub X Y => X == .and A (.big B C) && Y == .big B (.and A.shift C)
    | _ => false
  | _, _, j, .prodEtaL =>
    match j with
    | .sub (.prod A B) Y => Y == .big A (.prod (.sing 0) B.shift)
    | _ => false
  | _, _, j, .prodEtaR =>
    match j with
    | .sub (.prod A B) Y => Y == .big B (.prod A.shift (.sing 0))
    | _ => false
  | Γ, Φ, j, .unpack x A P d =>
    match j with
    | .sub X Y => X == .any && Y == P.inst x && P.isProp &&
        d.check Γ Φ (.sub (.sing x) (.big A (.and (.sing 0) P)))
    | _ => false
  | Γ, Φ, j, .valHas d =>
    match j with
    | .sub (.val t) A => t.closedAt 0 && d.check Γ Φ (.has t A)
    | _ => false
  | Γ, Φ, j, .valFix A B d =>
    match j with
    | .sub (.val (.fix b)) T =>
      T == A.all (Ty.tarr (.sing 0) B) && (Tm.fix b).closedAt 0 &&
        d.check (A.shift :: .val (.fix b) :: Γ) Φ.shift.shift (.has b (B.rename (Ty.up Nat.succ)))
    | _ => false
  | _, _, j, .accSub =>
    match j with
    | .sub A B => B == Ty.acc A Ty.parts
    | _ => false
  | _, _, j, .var =>
    match j with
    | .has (.var x) (.sing y) => x == y
    | _ => false
  | Γ, Φ, j, .sub A' d s =>
    match j with
    | .has e A => d.check Γ Φ (.has e A') && s.check Γ Φ (.sub A' A)
    | _ => false
  | Γ, Φ, j, .inter A₁ A₂ d₁ d₂ =>
    match j with
    | .has e A => A == .and A₁ A₂ && d₁.check Γ Φ (.has e A₁) && d₂.check Γ Φ (.has e A₂)
    | _ => false
  | _, _, j, .atom =>
    match j with
    | .has (.atom a) (.atom b) => a == b
    | _ => false
  | _, _, j, .int =>
    match j with
    | .has (.int n) (.num m) => n == m
    | _ => false
  | Γ, Φ, j, .pair d₁ d₂ =>
    match j with
    | .has (.pair a b) (.prod A B) => d₁.check Γ Φ (.has a A) && d₂.check Γ Φ (.has b B)
    | _ => false
  | Γ, Φ, j, .fst B d =>
    match j with
    | .has (.fst a) A => d.check Γ Φ (.has a (.prod A B))
    | _ => false
  | Γ, Φ, j, .snd A d =>
    match j with
    | .has (.snd a) B => d.check Γ Φ (.has a (.prod A B))
    | _ => false
  | Γ, Φ, j, .app A d₁ d₂ =>
    match j with
    | .has (.app f a) B => d₁.check Γ Φ (.has f (Ty.tarr A B)) && d₂.check Γ Φ (.has a A)
    | _ => false
  | Γ, Φ, j, .appAll A B d₁ d₂ =>
    match j with
    | .has (.app f a) C =>
      C == .big A B && d₁.check Γ Φ (.has f (A.all (Ty.tarr (.sing 0) B))) && d₂.check Γ Φ (.has a A)
    | _ => false
  | Γ, Φ, j, .case d₁ d₂ =>
    match j with
    | .has (.case (.var x) t e₁ e₂) C =>
      d₁.check (refine Γ x (testTy t)) Φ (.has e₁ C) &&
        d₂.check (refine Γ x (.not (testTy t))) Φ (.has e₂ C)
    | _ => false
  | Γ, Φ, j, .letIn n dcap d₁ d₂ =>
    match j with
    | .has (.app (.fix b) a) (.big A B) =>
      b.closedAt (n + 2) && dcap.check Γ Φ (.sub .any (Ty.capt n)) && d₁.check Γ Φ (.has a A) &&
        d₂.check (A.shift :: .arr .empty .any :: Γ) Φ.shift.shift (.has b (B.rename (Ty.up Nat.succ)))
    | _ => false
  | Γ, Φ, j, .fix A L B n dcap dacc d =>
    match j with
    | .has (.fix b) C =>
      C == A.pi B && b.closedAt (n + 2) && dcap.check Γ Φ (.sub .any (Ty.capt n)) &&
        dacc.check Γ Φ (.sub A (Ty.acc A L)) &&
        d.check (.big A.shift (.and (.sing 0) (Has.recHyp A L B)) :: .arr .empty .any :: Γ)
          Φ.shift.shift (.has b (B.rename (Ty.up Nat.succ)))
    | _ => false
  | Γ, Φ, j, .self A d =>
    match j with
    | .has t (.val t') => t == t' && t.closedAt 0 && d.check Γ Φ (.has t A)
    | _ => false
  | Γ, Φ, j, .arith d₁ d₂ =>
    match j with
    | .has (.prim p a b) T =>
      T == .ints && (p == .add || p == .sub || p == .mul) &&
        d₁.check Γ Φ (.has a .ints) && d₂.check Γ Φ (.has b .ints)
    | _ => false
  | Γ, Φ, j, .cmp d₁ d₂ =>
    match j with
    | .has (.prim p a b) T =>
      T == boolTy && (p == .lt || p == .le) &&
        d₁.check Γ Φ (.has a .ints) && d₂.check Γ Φ (.has b .ints)
    | _ => false
  | Γ, Φ, j, .eqv d₁ d₂ =>
    match j with
    | .has (.prim p a b) T =>
      T == boolTy && p == .eqv &&
        d₁.check Γ Φ (.has a Ty.dataT) && d₂.check Γ Φ (.has b Ty.dataT)
    | _ => false
  | _, _, j, .run =>
    match j with
    | .has t T =>
      t.closedAt 0 &&
        match STT.run runFuel (fun _ => default) t with
        | some v => lit v == some T
        | none => false
    | _ => false
  | _, Φ, j, .linarith hs g ks =>
    match j with
    | .sub A B => A == .any && B == g.ty && linarithOK Φ hs g ks
    | _ => false
  | Γ, Φ, j, .cmpAtom x y d₁ d₂ =>
    match j with
    | .has (.prim p a b) T =>
      T == cmpTy p x y && (p == .le || p == .lt) &&
        d₁.check Γ Φ (.has a (.and (.sing x) .ints)) && d₂.check Γ Φ (.has b (.and (.sing y) .ints))
    | _ => false
  | Γ, Φ, j, .propOf x d =>
    match j with
    | .sub A P => A == .any && P.isProp && d.check Γ Φ (.sub (.sing x) P)
    | _ => false
  | _, Φ, j, .taut =>
    match j with
    | .sub A B => tautCheck Φ A B
    | _ => false
  | Γ, _, j, .weaken A B d =>
    match Γ, j with
    | _ :: Γ', .sub A' B' => A' == A.shift && B' == B.shift && d.check Γ' [] (.sub A B)
    | _, _ => false
  | _, _, j, .algPure =>
    match j with
    | .sub A B => subAlg A B
    | _ => false
  | _, _, j, .prodInter A B C E =>
    match j with
    | .sub X Y => X == .and (.prod A B) (.prod C E) && Y == .prod (.and A C) (.and B E)
    | _ => false
  | Γ, Φ, j, .prodNe d₁ d₂ =>
    match j with
    | .sub X (.big (.prod A B) T) =>
      X == .any && T == .any && d₁.check Γ Φ (.sub .any A.ne) && d₂.check Γ Φ (.sub .any B.ne)
    | _ => false
  | Γ, Φ, j, .constSing d =>
    match j with
    | .sub (.atom a) (.sing x) => d.check Γ Φ (.sub (.sing x) (.atom a))
    | _ => false
  | Γ, Φ, j, .pairSing d =>
    match j with
    | .sub (.prod (.sing a) (.sing b)) (.sing p) => d.check Γ Φ (.sub (.sing p) (.prod (.sing a) (.sing b)))
    | _ => false
  | _, _, j, .atomNe =>
    match j with
    | .sub X (.big (.atom _) T) => X == .any && T == .any
    | _ => false
  | Γ, Φ, j, .extS d₁ d₂ d₃ d₄ =>
    match j with
    | .sub (.sing x) (.sing y) =>
      d₁.check Γ Φ (.sub (.sing x) .sets) && d₂.check Γ Φ (.sub (.sing y) .sets) &&
        d₃.check Γ Φ (.sub (.el x) (.el y)) && d₄.check Γ Φ (.sub (.el y) (.el x))
    | _ => false
  | Γ, Φ, j, .elV d =>
    match j with
    | .sub (.el x) Y => Y == .V && d.check Γ Φ (.sub (.sing x) .V)
    | _ => false
  | Γ, Φ, j, .sep x T d =>
    match j with
    | .sub X Y => X == .any && Y == .big .V (.eqSet (.el 0) (.and (.el (x + 1)) T.shift)) &&
        d.check Γ Φ (.sub (.sing x) .V)
    | _ => false
  | Γ, Φ, j, .pairS x y d₁ d₂ =>
    match j with
    | .sub X Y => X == .any && Y == .big .V (.eqSet (.el 0) (.or (.sing (x + 1)) (.sing (y + 1)))) &&
        d₁.check Γ Φ (.sub (.sing x) .V) && d₂.check Γ Φ (.sub (.sing y) .V)
    | _ => false
  | Γ, Φ, j, .unionS x d =>
    match j with
    | .sub X Y => X == .any && Y == .big .V (.eqSet (.el 0) (.big (.el (x + 1)) (.el 0))) &&
        d.check Γ Φ (.sub (.sing x) .V)
    | _ => false
  | Γ, Φ, j, .powerS x d =>
    match j with
    | .sub X Y => X == .any &&
        Y == .big .V (.eqSet (.el 0) (.big .V (.and (.sing 0) (.le (.el 0) (.el (x + 2)))))) &&
        d.check Γ Φ (.sub (.sing x) .V)
    | _ => false
  | Γ, Φ, j, .replS x B d₁ d₂ d₃ =>
    match j with
    | .sub X Y => X == .any &&
        Y == .big .V (.eqSet (.el 0) (.big (.el (x + 1)) (B.rename (Ty.up Nat.succ)))) &&
        d₁.check Γ Φ (.sub (.sing x) .V) && d₂.check (.el x :: Γ) Φ.shift (.sub B .V) &&
        d₃.check (B :: .el x :: Γ) Φ.shift.shift (.sub B.shift (.sing 0))
    | _ => false
  | _, _, j, .infS =>
    match j with
    | .sub X Y => X == .any && Y == Ty.infTy
    | _ => false
  | Γ, Φ, j, .foundS x d =>
    match j with
    | .sub X Y => X == .any && Y == .or (.le (.el x) .empty)
        (.ne (.and (.el x) (.big .V (.and (.sing 0) (.le (.and (.el 0) (.el (x + 1))) .empty))))) &&
        d.check Γ Φ (.sub (.sing x) .V)
    | _ => false
  | Γ, Φ, j, .ofHas d =>
    match j with
    | .hasP e A => d.check Γ Φ (.has e A)
    | _ => false
  | Γ, Φ, j, .subP A d s =>
    match j with
    | .hasP e B => d.check Γ Φ (.hasP e A) && s.check Γ Φ (.sub A B)
    | _ => false
  | Γ, Φ, j, .appP A d₁ d₂ =>
    match j with
    | .hasP (.app f a) B => d₁.check Γ Φ (.hasP f (.arr A B)) && d₂.check Γ Φ (.hasP a A)
    | _ => false
  | Γ, Φ, j, .pairP d₁ d₂ =>
    match j with
    | .hasP (.pair a b) (.prod A B) => d₁.check Γ Φ (.hasP a A) && d₂.check Γ Φ (.hasP b B)
    | _ => false
  | Γ, Φ, j, .fstP B d =>
    match j with
    | .hasP (.fst a) A => d.check Γ Φ (.hasP a (.prod A B))
    | _ => false
  | Γ, Φ, j, .sndP A d =>
    match j with
    | .hasP (.snd a) B => d.check Γ Φ (.hasP a (.prod A B))
    | _ => false
  | Γ, Φ, j, .caseP d₁ d₂ =>
    match j with
    | .hasP (.case _ _ e₁ e₂) C => d₁.check Γ Φ (.hasP e₁ C) && d₂.check Γ Φ (.hasP e₂ C)
    | _ => false
  | Γ, Φ, j, .fixInd A B d₁ d₂ =>
    match j with
    | .sub (.val (.fix b)) Y => Y == .arr A B && (Tm.fix b).closedAt 0 &&
        (B.adm && B.tfree 0 || d₁.check Γ Φ (.sub B .noClo)) &&
        d₂.check (A.shift :: .arr A B :: Γ) Φ.shift.shift (.hasP b B.shift.shift)
    | _ => false
  | Γ, Φ, j, .fixIndDep A B d =>
    match j with
    | .sub (.val (.fix b)) Y => Y == A.all (.arr (.sing 0) B) && (Tm.fix b).closedAt 0 &&
        B.adm && B.tfree 0 &&
        d.check (A.shift :: A.all (.arr (.sing 0) B) :: Γ) Φ.shift.shift (.hasP b (B.rename (Ty.up Nat.succ)))
    | _ => false
  | _, _, j, .algF n =>
    match j with
    | .sub A B => subAlgF n A B
    | _ => false
  | Γ, Φ, j, .tarrSub A₁ A₂ B₁ B₂ d₁ d₂ =>
    match j with
    | .sub X Y => X == Ty.tarr A₁ A₂ && Y == Ty.tarr B₁ B₂ &&
        d₁.check Γ Φ (.sub B₁ A₁) && d₂.check Γ Φ (.sub A₂ B₂)
    | _ => false
  | Γ, Φ, j, .det x C B d =>
    match j with
    | .sub X Y => X == .and (.arr .empty .any) (.not (.arr C B)) && Y == .arr C (.not B) &&
        d.check Γ Φ (.sub C (.sing x))
    | _ => false
  | Γ, Φ, j, .choiceS x d₁ d₂ d₃ =>
    match j with
    | .sub X Y => X == .any && Y == .big .V (.all (.el (x + 1)) (.and (.ne (.and (.el 0) (.el 1)))
          (.all (.and (.el 0) (.el 1)) (.le (.and (.el 1) (.el 2)) (.sing 0))))) &&
        d₁.check Γ Φ (.sub (.sing x) .V) && d₂.check (.el x :: Γ) Φ.shift (.sub .any (Ty.el 0).ne) &&
        d₃.check (.el (x + 1) :: .el x :: Γ) Φ.shift.shift
          (.sub (Ty.ne (.and (.el 0) (.el 1))) (.ne (.and (.sing 0) (.sing 1))))
    | _ => false

/-! ## Soundness -/

def Valid (Γ : Ctx) (Φ : Facts) : Prop := ∀ f ∈ Φ, Sub Γ f.1 f.2

theorem Valid.shift {Γ : Ctx} {Φ : Facts} (h : Valid Γ Φ) (C : Ty) : Valid (C :: Γ) Φ.shift := by
  intro f hf
  simp only [Facts.shift, List.mem_map] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  exact Sub.weaken (h g hg)

theorem good_refine {Γ : Ctx} {x : Nat} {T : Ty} {ρ : Env} (h : Good (refine Γ x T) ρ) : Good Γ ρ := by
  induction Γ generalizing x ρ with
  | nil => trivial
  | cons A Γ ih =>
    cases x with
    | zero => exact ⟨((den_and _ _ _ _ _).1 h.1).1, h.2⟩
    | succ x => exact ⟨h.1, ih h.2⟩

theorem Valid.refine {Γ : Ctx} {Φ : Facts} (h : Valid Γ Φ) (x : Nat) (T : Ty) :
    Valid (refine Γ x T) Φ :=
  fun f hf ρ hρ => h f hf ρ (good_refine hρ)

/-- Soundness of the kernel: an accepted derivation establishes its judgment. -/
theorem Deriv.sound (d : Deriv) : ∀ (Γ : Ctx) (Φ : Facts) (j : J), d.check Γ Φ j = true →
    Valid Γ Φ → j.holds Γ := by
  induction d with
  | alg =>
    intro Γ Φ j h hΦ
    cases j <;> simp only [Deriv.check, Bool.false_eq_true] at h
    exact Sub.alg Φ hΦ h
  | «have» F G d k ihd ihk =>
    intro Γ Φ j h hΦ
    simp only [Deriv.check, Bool.and_eq_true] at h
    have hFG : Sub Γ F G := ihd Γ Φ (.sub F G) h.1 hΦ
    exact ihk Γ _ j h.2 fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hFG
      · exact hΦ f hf
  | lookup =>
    intro Γ Φ j h _
    rcases j with ⟨A, B⟩ | _ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases A <;> simp only [Bool.false_eq_true] at h
    simp only [beq_iff_eq] at h; subst h; exact Sub.sing_lookup _
  | hyp x =>
    intro Γ Φ j h _
    cases j <;> simp only [Deriv.check, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, hp⟩ := h
    exact Sub.hyp x hp
  | neSelf =>
    intro Γ Φ j h _
    cases j <;> simp only [Deriv.check, Bool.false_eq_true] at h
    simp only [beq_iff_eq] at h; subst h; exact Sub.neSelf _
  | neProp =>
    intro Γ Φ j h _
    cases j <;> simp only [Deriv.check, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hp⟩ := h; exact Sub.neProp hp
  | bigIntro x d ih =>
    intro Γ Φ j h hΦ
    rcases j with ⟨A, B⟩ | _ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases B <;> simp only [Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact Sub.big_intro (ih Γ Φ (.sub _ _) h hΦ)
  | bigElim d ih =>
    intro Γ Φ j h hΦ
    rcases j with ⟨A, C⟩ | _ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases A <;> simp only [Bool.false_eq_true] at h
    exact Sub.big_elim (ih _ _ (.sub _ _) h (hΦ.shift _))
  | singAtom x =>
    intro Γ Φ j h _
    cases j <;> simp only [Deriv.check, Bool.false_eq_true] at h
    simp only [beq_iff_eq] at h; subst h; exact Sub.sing_atom x _
  | rewrite B x y d ih =>
    intro Γ Φ j h hΦ
    cases j <;> simp only [Deriv.check, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    exact Sub.rewrite B (ih Γ Φ (.sub _ _) h hΦ)
  | prod d₁ d₂ ih₁ ih₂ =>
    intro Γ Φ j h hΦ
    rcases j with ⟨A, B⟩ | _ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases A <;> cases B <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    exact Sub.prod (ih₁ Γ Φ (.sub _ _) h.1 hΦ) (ih₂ Γ Φ (.sub _ _) h.2 hΦ)
  | arr d₁ d₂ ih₁ ih₂ =>
    intro Γ Φ j h hΦ
    rcases j with ⟨A, B⟩ | _ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases A <;> cases B <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    exact Sub.arr (ih₁ Γ Φ (.sub _ _) h.1 hΦ) (ih₂ Γ Φ (.sub _ _) h.2 hΦ)
  | setExt n m d₁ d₂ d₃ d₄ ih₁ ih₂ ih₃ ih₄ =>
    intro Γ Φ j h hΦ
    rcases j with ⟨A, B⟩ | _ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases A <;> cases B <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
    exact Sub.set_ext (ih₁ Γ Φ (.sub _ _) h₁ hΦ) (ih₂ Γ Φ (.sub _ _) h₂ hΦ)
      (ih₃ Γ Φ (.sub _ _) h₃ hΦ) (ih₄ Γ Φ (.sub _ _) h₄ hΦ)
  | compr n T d ih =>
    intro Γ Φ j h hΦ
    cases j <;> simp only [Deriv.check, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    exact Sub.compr (ih Γ Φ (.sub _ _) h hΦ)
  | univSucc =>
    intro Γ Φ j h _
    rcases j with ⟨A, B⟩ | _ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases A <;> cases B <;> simp only [Bool.false_eq_true] at h
    simp only [beq_iff_eq] at h; subst h; exact Sub.univ_succ _
  | univRank =>
    intro Γ Φ j h _
    rcases j with ⟨A, B⟩ | _ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases A <;> simp only [Bool.false_eq_true] at h
    simp only [beq_iff_eq] at h; subst h; exact Sub.univ_rank _
  | elRank n d ih =>
    intro Γ Φ j h hΦ
    rcases j with ⟨A, B⟩ | _ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases A <;> simp only [Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact Sub.el_rank (ih Γ Φ (.sub _ _) h hΦ)
  | fold =>
    intro Γ Φ j h _
    rcases j with ⟨A, B⟩ | _ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases B <;> simp only [Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hp, rfl⟩ := h; exact Sub.fold hp
  | unfold =>
    intro Γ Φ j h _
    rcases j with ⟨A, B⟩ | _ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases A <;> simp only [Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hp, rfl⟩ := h; exact Sub.unfold hp
  | park d ih =>
    intro Γ Φ j h hΦ
    rcases j with ⟨A, B⟩ | _ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases A <;> simp only [Bool.false_eq_true] at h
    exact Sub.park (ih Γ Φ (.sub _ _) h hΦ)
  | selfBig =>
    intro Γ Φ j h _
    cases j <;> simp only [Deriv.check, Bool.false_eq_true] at h
    simp only [beq_iff_eq] at h; subst h; exact Sub.selfBig _
  | absurd x d ih =>
    intro Γ Φ j h hΦ
    simp only [Deriv.check] at h
    have hx : Sub Γ (.sing x) .empty := ih Γ Φ (.sub _ _) h hΦ
    cases j with
    | sub A B => exact Sub.absurd A B hx
    | has e A => exact Has.absurd e A hx
    | hasP e A => exact fun ρ hρ _ _ => (hx ρ hρ _ (Ext.refl _)).elim
  | distrib A B C =>
    intro Γ Φ j h _
    cases j <;> simp only [Deriv.check, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h; exact Sub.distrib A B C
  | prodEtaL =>
    intro Γ Φ j h _
    rcases j with ⟨A, B⟩ | _ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases A <;> simp only [Bool.false_eq_true] at h
    simp only [beq_iff_eq] at h; subst h; exact Sub.prodEtaL _ _
  | prodEtaR =>
    intro Γ Φ j h _
    rcases j with ⟨A, B⟩ | _ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases A <;> simp only [Bool.false_eq_true] at h
    simp only [beq_iff_eq] at h; subst h; exact Sub.prodEtaR _ _
  | unpack x A P d ih =>
    intro Γ Φ j h hΦ
    cases j <;> simp only [Deriv.check, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, hp⟩, h⟩ := h
    exact Sub.unpack hp (ih Γ Φ (.sub _ _) h hΦ)
  | valHas d ih =>
    intro Γ Φ j h hΦ
    rcases j with ⟨A, B⟩ | _ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases A <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    exact Sub.valHas h.1 (ih Γ Φ (.has _ _) h.2 hΦ)
  | valFix A B d ih =>
    intro Γ Φ j h hΦ
    rcases j with ⟨X, T⟩ | _ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases X <;> try simp only [Bool.false_eq_true] at h
    rename_i t
    cases t <;> simp only [Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hc⟩, h⟩ := h
    exact Sub.valFix hc (ih _ _ (.has _ _) h ((hΦ.shift _).shift _))
  | accSub =>
    intro Γ Φ j h _
    cases j <;> simp only [Deriv.check, Bool.false_eq_true] at h
    simp only [beq_iff_eq] at h; subst h; exact Sub.accSub _
  | var =>
    intro Γ Φ j h _
    rcases j with _ | ⟨e, A⟩ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases e <;> cases A <;> simp only [Bool.false_eq_true] at h
    simp only [beq_iff_eq] at h; subst h; exact Has.var _
  | sub A' d s ihd ihs =>
    intro Γ Φ j h hΦ
    cases j <;> simp only [Deriv.check, Bool.false_eq_true, Bool.and_eq_true] at h
    exact (ihd Γ Φ (.has _ _) h.1 hΦ).sub (ihs Γ Φ (.sub _ _) h.2 hΦ)
  | inter A₁ A₂ d₁ d₂ ih₁ ih₂ =>
    intro Γ Φ j h hΦ
    cases j <;> simp only [Deriv.check, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, h₁⟩, h₂⟩ := h
    exact Has.inter (ih₁ Γ Φ (.has _ _) h₁ hΦ) (ih₂ Γ Φ (.has _ _) h₂ hΦ)
  | atom =>
    intro Γ Φ j h _
    rcases j with _ | ⟨e, A⟩ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases e <;> cases A <;> simp only [Bool.false_eq_true] at h
    simp only [beq_iff_eq] at h; subst h; exact Has.atom _
  | int =>
    intro Γ Φ j h _
    rcases j with _ | ⟨e, A⟩ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases e <;> cases A <;> simp only [Bool.false_eq_true] at h
    simp only [beq_iff_eq] at h; subst h; exact Has.int _
  | pair d₁ d₂ ih₁ ih₂ =>
    intro Γ Φ j h hΦ
    rcases j with _ | ⟨e, A⟩ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases e <;> cases A <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    exact Has.pair (ih₁ Γ Φ (.has _ _) h.1 hΦ) (ih₂ Γ Φ (.has _ _) h.2 hΦ)
  | fst B d ih =>
    intro Γ Φ j h hΦ
    rcases j with _ | ⟨e, A⟩ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases e <;> simp only [Bool.false_eq_true] at h
    exact Has.fst (ih Γ Φ (.has _ _) h hΦ)
  | snd A d ih =>
    intro Γ Φ j h hΦ
    rcases j with _ | ⟨e, B⟩ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases e <;> simp only [Bool.false_eq_true] at h
    exact Has.snd (ih Γ Φ (.has _ _) h hΦ)
  | app A d₁ d₂ ih₁ ih₂ =>
    intro Γ Φ j h hΦ
    rcases j with _ | ⟨e, B⟩ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases e <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    exact Has.app (ih₁ Γ Φ (.has _ _) h.1 hΦ) (ih₂ Γ Φ (.has _ _) h.2 hΦ)
  | appAll A B d₁ d₂ ih₁ ih₂ =>
    intro Γ Φ j h hΦ
    rcases j with _ | ⟨e, C⟩ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases e <;> simp only [Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, h₁⟩, h₂⟩ := h
    exact Has.appAll (ih₁ Γ Φ (.has _ _) h₁ hΦ) (ih₂ Γ Φ (.has _ _) h₂ hΦ)
  | case d₁ d₂ ih₁ ih₂ =>
    intro Γ Φ j h hΦ
    rcases j with _ | ⟨e, C⟩ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases e <;> try simp only [Bool.false_eq_true] at h
    rename_i s _ _ _
    cases s <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    exact Has.case (ih₁ _ Φ (.has _ _) h.1 (hΦ.refine _ _)) (ih₂ _ Φ (.has _ _) h.2 (hΦ.refine _ _))
  | letIn n dcap d₁ d₂ ihc ih₁ ih₂ =>
    intro Γ Φ j h hΦ
    rcases j with _ | ⟨e, C⟩ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases e <;> try simp only [Bool.false_eq_true] at h
    rename_i f _
    cases f <;> cases C <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hc, hcap⟩, h₁⟩, h₂⟩ := h
    exact Has.letIn hc (ihc Γ Φ (.sub _ _) hcap hΦ) (ih₁ Γ Φ (.has _ _) h₁ hΦ)
      (ih₂ _ _ (.has _ _) h₂ ((hΦ.shift _).shift _))
  | fix A L B n dcap dacc d ihc ihacc ih =>
    intro Γ Φ j h hΦ
    rcases j with _ | ⟨e, C⟩ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases e <;> simp only [Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, hc⟩, hcap⟩, hacc⟩, h⟩ := h
    exact Has.fix hc (ihc Γ Φ (.sub _ _) hcap hΦ) (ihacc Γ Φ (.sub _ _) hacc hΦ)
      (ih _ _ (.has _ _) h ((hΦ.shift _).shift _))
  | self A d ih =>
    intro Γ Φ j h hΦ
    rcases j with _ | ⟨e, T⟩ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases T <;> simp only [Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hc⟩, h⟩ := h
    exact Has.self hc (ih Γ Φ (.has _ _) h hΦ)
  | arith d₁ d₂ ih₁ ih₂ =>
    intro Γ Φ j h hΦ
    rcases j with _ | ⟨e, T⟩ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases e <;> simp only [Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
    obtain ⟨⟨⟨rfl, hp⟩, h₁⟩, h₂⟩ := h
    exact Has.arith (by rcases hp with (h | h) | h <;> simp_all) (ih₁ Γ Φ (.has _ _) h₁ hΦ)
      (ih₂ Γ Φ (.has _ _) h₂ hΦ)
  | cmp d₁ d₂ ih₁ ih₂ =>
    intro Γ Φ j h hΦ
    rcases j with _ | ⟨e, T⟩ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases e <;> simp only [Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
    obtain ⟨⟨⟨rfl, hp⟩, h₁⟩, h₂⟩ := h
    exact Has.cmp hp (ih₁ Γ Φ (.has _ _) h₁ hΦ) (ih₂ Γ Φ (.has _ _) h₂ hΦ)
  | eqv d₁ d₂ ih₁ ih₂ =>
    intro Γ Φ j h hΦ
    rcases j with _ | ⟨e, T⟩ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases e <;> simp only [Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, h₁⟩, h₂⟩ := h
    exact Has.eqv (ih₁ Γ Φ (.has _ _) h₁ hΦ) (ih₂ Γ Φ (.has _ _) h₂ hΦ)
  | run =>
    intro Γ Φ j h _
    rcases j with _ | ⟨t, T⟩ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc, h⟩ := h
    split at h
    · rename_i v hv
      simp only [beq_iff_eq] at h
      exact Has.run hc hv h
    · simp at h
  | linarith hs g ks =>
    intro Γ Φ j h hΦ
    cases j <;> simp only [Deriv.check, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    exact Sub.linarith hΦ h
  | cmpAtom x y d₁ d₂ ih₁ ih₂ =>
    intro Γ Φ j h hΦ
    rcases j with _ | ⟨e, T⟩ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases e <;> simp only [Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
    obtain ⟨⟨⟨rfl, hp⟩, h₁⟩, h₂⟩ := h
    exact Has.cmpAtom hp (ih₁ Γ Φ (.has _ _) h₁ hΦ) (ih₂ Γ Φ (.has _ _) h₂ hΦ)
  | propOf x d ih =>
    intro Γ Φ j h hΦ
    cases j <;> simp only [Deriv.check, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hp⟩, h⟩ := h
    exact Sub.propOf hp (ih Γ Φ (.sub _ _) h hΦ)
  | taut =>
    intro Γ Φ j h hΦ
    cases j <;> simp only [Deriv.check, Bool.false_eq_true] at h
    exact Sub.taut Φ hΦ ((tautCheck_iff Φ _ _).1 h)
  | weaken A B d ih =>
    intro Γ Φ j h _
    rcases Γ with _ | ⟨C, Γ'⟩ <;> cases j <;> simp only [Deriv.check, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    exact Sub.weaken (ih Γ' [] (.sub _ _) h fun _ h => nomatch h)
  | algPure =>
    intro Γ Φ j h _
    cases j <;> simp only [Deriv.check, Bool.false_eq_true] at h
    exact Sub.algPure h
  | prodInter A B C E =>
    intro Γ Φ j h _
    cases j <;> simp only [Deriv.check, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h; exact Sub.prodInter A B C E
  | prodNe d₁ d₂ ih₁ ih₂ =>
    intro Γ Φ j h hΦ
    rcases j with ⟨X, Y⟩ | _ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases Y <;> try simp only [Bool.false_eq_true] at h
    rename_i P T
    cases P <;> simp only [Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, h₁⟩, h₂⟩ := h
    exact Sub.prodNe (ih₁ Γ Φ (.sub _ _) h₁ hΦ) (ih₂ Γ Φ (.sub _ _) h₂ hΦ)
  | constSing d ih =>
    intro Γ Φ j h hΦ
    rcases j with ⟨X, Y⟩ | _ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases X <;> cases Y <;> simp only [Bool.false_eq_true] at h
    exact Sub.constSing _ (ih Γ Φ (.sub _ _) h hΦ)
  | pairSing d ih =>
    intro Γ Φ j h hΦ
    rcases j with ⟨X, Y⟩ | _ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases X <;> cases Y <;> try simp only [Bool.false_eq_true] at h
    rename_i P Q _
    cases P <;> cases Q <;> simp only [Bool.false_eq_true] at h
    exact Sub.pairSing (ih Γ Φ (.sub _ _) h hΦ)
  | atomNe =>
    intro Γ Φ j h _
    rcases j with ⟨X, Y⟩ | _ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases Y <;> try simp only [Bool.false_eq_true] at h
    rename_i P T
    cases P <;> simp only [Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h; exact Sub.atomNe _
  | extS d₁ d₂ d₃ d₄ ih₁ ih₂ ih₃ ih₄ =>
    intro Γ Φ j h hΦ
    rcases j with ⟨X, Y⟩ | _ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases X <;> cases Y <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
    exact Sub.extS (ih₁ Γ Φ (.sub _ _) h₁ hΦ) (ih₂ Γ Φ (.sub _ _) h₂ hΦ) (ih₃ Γ Φ (.sub _ _) h₃ hΦ)
      (ih₄ Γ Φ (.sub _ _) h₄ hΦ)
  | elV d ih =>
    intro Γ Φ j h hΦ
    rcases j with ⟨X, Y⟩ | _ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases X <;> simp only [Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h; exact Sub.elV (ih Γ Φ (.sub _ _) h hΦ)
  | sep x T d ih =>
    intro Γ Φ j h hΦ
    cases j <;> simp only [Deriv.check, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h; exact Sub.sep T (ih Γ Φ (.sub _ _) h hΦ)
  | pairS x y d₁ d₂ ih₁ ih₂ =>
    intro Γ Φ j h hΦ
    cases j <;> simp only [Deriv.check, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, h₁⟩, h₂⟩ := h
    exact Sub.pairS (ih₁ Γ Φ (.sub _ _) h₁ hΦ) (ih₂ Γ Φ (.sub _ _) h₂ hΦ)
  | unionS x d ih =>
    intro Γ Φ j h hΦ
    cases j <;> simp only [Deriv.check, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h; exact Sub.unionS (ih Γ Φ (.sub _ _) h hΦ)
  | powerS x d ih =>
    intro Γ Φ j h hΦ
    cases j <;> simp only [Deriv.check, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h; exact Sub.powerS (ih Γ Φ (.sub _ _) h hΦ)
  | replS x B d₁ d₂ d₃ ih₁ ih₂ ih₃ =>
    intro Γ Φ j h hΦ
    cases j <;> simp only [Deriv.check, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, h₁⟩, h₂⟩, h₃⟩ := h
    exact Sub.replS (ih₁ Γ Φ (.sub _ _) h₁ hΦ) (ih₂ _ _ (.sub _ _) h₂ (hΦ.shift _))
      (ih₃ _ _ (.sub _ _) h₃ ((hΦ.shift _).shift _))
  | infS =>
    intro Γ Φ j h _
    cases j <;> simp only [Deriv.check, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h; exact Sub.infS
  | foundS x d ih =>
    intro Γ Φ j h hΦ
    cases j <;> simp only [Deriv.check, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h; exact Sub.foundS (ih Γ Φ (.sub _ _) h hΦ)
  | ofHas d ih =>
    intro Γ Φ j h hΦ
    cases j <;> simp only [Deriv.check, Bool.false_eq_true] at h
    exact HasP.ofHas (ih Γ Φ (.has _ _) h hΦ)
  | subP A d s ih ihs =>
    intro Γ Φ j h hΦ
    cases j <;> simp only [Deriv.check, Bool.false_eq_true, Bool.and_eq_true] at h
    exact HasP.sub (ih Γ Φ (.hasP _ _) h.1 hΦ) (ihs Γ Φ (.sub _ _) h.2 hΦ)
  | appP A d₁ d₂ ih₁ ih₂ =>
    intro Γ Φ j h hΦ
    rcases j with _ | _ | ⟨e, B⟩ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases e <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    exact HasP.app (ih₁ Γ Φ (.hasP _ _) h.1 hΦ) (ih₂ Γ Φ (.hasP _ _) h.2 hΦ)
  | pairP d₁ d₂ ih₁ ih₂ =>
    intro Γ Φ j h hΦ
    rcases j with _ | _ | ⟨e, B⟩ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases e <;> cases B <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    exact HasP.pair (ih₁ Γ Φ (.hasP _ _) h.1 hΦ) (ih₂ Γ Φ (.hasP _ _) h.2 hΦ)
  | fstP B d ih =>
    intro Γ Φ j h hΦ
    rcases j with _ | _ | ⟨e, A⟩ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases e <;> simp only [Bool.false_eq_true] at h
    exact HasP.fst (ih Γ Φ (.hasP _ _) h hΦ)
  | sndP A d ih =>
    intro Γ Φ j h hΦ
    rcases j with _ | _ | ⟨e, B⟩ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases e <;> simp only [Bool.false_eq_true] at h
    exact HasP.snd (ih Γ Φ (.hasP _ _) h hΦ)
  | caseP d₁ d₂ ih₁ ih₂ =>
    intro Γ Φ j h hΦ
    rcases j with _ | _ | ⟨e, C⟩ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases e <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    exact HasP.case (ih₁ Γ Φ (.hasP _ _) h.1 hΦ) (ih₂ Γ Φ (.hasP _ _) h.2 hΦ)
  | fixInd A B d₁ d₂ ih₁ ih₂ =>
    intro Γ Φ j h hΦ
    rcases j with ⟨X, Y⟩ | _ | _ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases X <;> try simp only [Bool.false_eq_true] at h
    rename_i t
    cases t <;> simp only [Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, hc⟩, h₁⟩, h₂⟩ := h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h₁
    rcases h₁ with ⟨ha, h0⟩ | h₁
    · exact Sub.fixIndAdm hc ha h0 (ih₂ _ _ (.hasP _ _) h₂ ((hΦ.shift _).shift _))
    · exact Sub.fixInd hc (ih₁ Γ Φ (.sub _ _) h₁ hΦ) (ih₂ _ _ (.hasP _ _) h₂ ((hΦ.shift _).shift _))
  | fixIndDep A B d ih =>
    intro Γ Φ j h hΦ
    rcases j with ⟨X, Y⟩ | _ | _ <;> simp only [Deriv.check, Bool.false_eq_true] at h
    cases X <;> try simp only [Bool.false_eq_true] at h
    rename_i t
    cases t <;> simp only [Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, hc⟩, ha⟩, h0⟩, h⟩ := h
    exact Sub.fixIndDep hc ha h0 (ih _ _ (.hasP _ _) h ((hΦ.shift _).shift _))
  | algF n =>
    intro Γ Φ j h _
    cases j <;> simp only [Deriv.check, Bool.false_eq_true] at h
    exact Sub.algFuel h
  | tarrSub A₁ A₂ B₁ B₂ d₁ d₂ ih₁ ih₂ =>
    intro Γ Φ j h hΦ
    cases j <;> simp only [Deriv.check, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, h₁⟩, h₂⟩ := h
    exact Sub.tarr (ih₁ Γ Φ (.sub _ _) h₁ hΦ) (ih₂ Γ Φ (.sub _ _) h₂ hΦ)
  | det x C B d ih =>
    intro Γ Φ j h hΦ
    cases j <;> simp only [Deriv.check, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    exact Sub.det (ih Γ Φ (.sub _ _) h hΦ)
  | choiceS x d₁ d₂ d₃ ih₁ ih₂ ih₃ =>
    intro Γ Φ j h hΦ
    cases j <;> simp only [Deriv.check, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, h₁⟩, h₂⟩, h₃⟩ := h
    exact Sub.choiceS (ih₁ Γ Φ (.sub _ _) h₁ hΦ) (ih₂ _ _ (.sub _ _) h₂ (hΦ.shift _))
      (ih₃ _ _ (.sub _ _) h₃ ((hΦ.shift _).shift _))

/-- A closed derivation of `1 ≤ P` proves the proposition `P` for every value. -/
theorem check_true {P : Ty} {d : Deriv} (h : d.check [] [] (.sub .any P) = true) :
    ∀ v, den P (fun _ => default) η₀ v :=
  fun v => Deriv.sound d [] [] (.sub _ _) h (fun _ h => nomatch h) _ trivial v (fun h => h)

/-- **Consistency.** No closed derivation proves the empty type contains a value. -/
theorem consistent (d : Deriv) : d.check [] [] (.sub .any .empty) = false := by
  cases h : d.check [] [] (.sub .any .empty)
  · rfl
  · exact (check_true h default).elim

end STT
