import STT.Kernel

/-!
# The proof calculus

`Prov Γ A B` is derivability of the inclusion `A ≤ B`. Its rules are the rules of the core.
Propositional reasoning is one rule, `taut`: an inclusion that is a propositional tautology
over its non-Boolean subterms, given inclusions already derived. The decision procedures of
the kernel are not needed here: this is the calculus whose power the translation of
higher-order logic measures.
-/

namespace STT

inductive Prov : Ctx → Ty → Ty → Prop where
  | taut {Γ A B} (Φ : List (Ty × Ty)) : (∀ f ∈ Φ, Prov Γ f.1 f.2) → PTaut Φ A B → Prov Γ A B
  | lookup {Γ} (x : Nat) : Prov Γ (.sing x) (lookup Γ x)
  | hyp {Γ} (x : Nat) : (lookup Γ x).isProp = true → Prov Γ .any (lookup Γ x)
  | propOf {Γ x P} : P.isProp = true → Prov Γ (.sing x) P → Prov Γ .any P
  | neSelf {Γ} (A : Ty) : Prov Γ A A.ne
  | neProp {Γ P} : P.isProp = true → Prov Γ P.ne P
  | bigIntro {Γ A B} (x : Nat) : Prov Γ (.sing x) A → Prov Γ (B.inst x) (.big A B)
  | bigElim {Γ A B C} : Prov (A :: Γ) B C.shift → Prov Γ (.big A B) C
  | singAtom {Γ} (x : Nat) (A : Ty) : Prov Γ (.and (.sing x) (.mem x A)) A
  | rewrite {Γ x y} (B : Ty) : Prov Γ (.sing x) (.sing y) → Prov Γ (B.inst x) (B.inst y)
  | prod {Γ A₁ A₂ B₁ B₂} : Prov Γ A₁ B₁ → Prov Γ A₂ B₂ → Prov Γ (.prod A₁ A₂) (.prod B₁ B₂)
  | arr {Γ A₁ A₂ B₁ B₂} : Prov Γ B₁ A₁ → Prov Γ A₂ B₂ → Prov Γ (.arr A₁ A₂) (.arr B₁ B₂)
  | setExt {Γ x y n m} : Prov Γ (.sing x) (.univ n) → Prov Γ (.sing y) (.univ m) →
      Prov Γ (.el x) (.el y) → Prov Γ (.el y) (.el x) → Prov Γ (.sing x) (.sing y)
  | compr {Γ T n} : Prov Γ T (Ty.rank n) →
      Prov Γ .any (.big (.univ n) (.and (.le (.el 0) T.shift) (.le T.shift (.el 0))))
  | univSucc {Γ} (n : Nat) : Prov Γ (.univ n) (.univ (n + 1))
  | univRank {Γ} (n : Nat) : Prov Γ (.univ n) (Ty.rank (n + 1))
  | elRank {Γ x n} : Prov Γ (.sing x) (.univ n) → Prov Γ (.el x) (Ty.rank n)
  | fold {Γ A} : A.pol true 0 = true → Prov Γ (A.open1 (.mu A)) (.mu A)
  | unfold {Γ A} : A.pol true 0 = true → Prov Γ (.mu A) (A.open1 (.mu A))
  | park {Γ A P} : Prov Γ (A.open1 P) P → Prov Γ (.mu A) P
  | selfBig {Γ} (A : Ty) : Prov Γ A (.big A (.sing 0))
  | absurd {Γ x} (A B : Ty) : Prov Γ (.sing x) .empty → Prov Γ A B
  | distrib {Γ} (A B C : Ty) : Prov Γ (.and A (.big B C)) (.big B (.and A.shift C))
  | prodEtaL {Γ} (A B : Ty) : Prov Γ (.prod A B) (.big A (.prod (.sing 0) B.shift))
  | prodEtaR {Γ} (A B : Ty) : Prov Γ (.prod A B) (.big B (.prod A.shift (.sing 0)))
  | unpack {Γ x A P} : P.isProp = true → Prov Γ (.sing x) (.big A (.and (.sing 0) P)) →
      Prov Γ .any (P.inst x)
  | weaken {Γ A B} (C : Ty) : Prov Γ A B → Prov (C :: Γ) A.shift B.shift
  /-- The decision procedure, as a rule. -/
  | alg {Γ A B} : subAlg A B = true → Prov Γ A B
  | algF {Γ A B} (n : Nat) : subAlgF n A B = true → Prov Γ A B
  | tarr {Γ A₁ A₂ B₁ B₂} : Prov Γ B₁ A₁ → Prov Γ A₂ B₂ → Prov Γ (Ty.tarr A₁ A₂) (Ty.tarr B₁ B₂)
  | det {Γ C B x} : Prov Γ C (.sing x) →
      Prov Γ (.and (.arr .empty .any) (.not (.arr C B))) (.arr C (.not B))
  | prodInter {Γ} (A B C E : Ty) : Prov Γ (.and (.prod A B) (.prod C E)) (.prod (.and A C) (.and B E))
  | prodNe {Γ A B} : Prov Γ .any A.ne → Prov Γ .any B.ne → Prov Γ .any (Ty.prod A B).ne
  /-- An atom type has one value. -/
  | constSing {Γ x} (a : String) : Prov Γ (.sing x) (.atom a) → Prov Γ (.atom a) (.sing x)
  /-- A pair of singletons has one value. -/
  | pairSing {Γ p a b} : Prov Γ (.sing p) (.prod (.sing a) (.sing b)) →
      Prov Γ (.prod (.sing a) (.sing b)) (.sing p)
  | atomNe {Γ} (a : String) : Prov Γ .any (Ty.atom a).ne
  -- Sets (ZFC). `V` is the derived type of pure sets.
  | extS {Γ x y} : Prov Γ (.sing x) .sets → Prov Γ (.sing y) .sets → Prov Γ (.el x) (.el y) →
      Prov Γ (.el y) (.el x) → Prov Γ (.sing x) (.sing y)
  | elV {Γ x} : Prov Γ (.sing x) .V → Prov Γ (.el x) .V
  | sep {Γ x} (T : Ty) : Prov Γ (.sing x) .V →
      Prov Γ .any (.big .V (.eqSet (.el 0) (.and (.el (x + 1)) T.shift)))
  | pairS {Γ x y} : Prov Γ (.sing x) .V → Prov Γ (.sing y) .V →
      Prov Γ .any (.big .V (.eqSet (.el 0) (.or (.sing (x + 1)) (.sing (y + 1)))))
  | unionS {Γ x} : Prov Γ (.sing x) .V → Prov Γ .any (.big .V (.eqSet (.el 0) (.big (.el (x + 1)) (.el 0))))
  | powerS {Γ x} : Prov Γ (.sing x) .V →
      Prov Γ .any (.big .V (.eqSet (.el 0) (.big .V (.and (.sing 0) (.le (.el 0) (.el (x + 2)))))))
  | replS {Γ x B} : Prov Γ (.sing x) .V → Prov (.el x :: Γ) B .V → Prov (B :: .el x :: Γ) B.shift (.sing 0) →
      Prov Γ .any (.big .V (.eqSet (.el 0) (.big (.el (x + 1)) (B.rename (Ty.up Nat.succ)))))
  | infS {Γ} : Prov Γ .any Ty.infTy
  | foundS {Γ x} : Prov Γ (.sing x) .V → Prov Γ .any (.or (.le (.el x) .empty)
      (.ne (.and (.el x) (.big .V (.and (.sing 0) (.le (.and (.el 0) (.el (x + 1))) .empty))))))
  | choiceS {Γ x} : Prov Γ (.sing x) .V → Prov (.el x :: Γ) .any (Ty.el 0).ne →
      Prov (.el (x + 1) :: .el x :: Γ) (Ty.ne (.and (.el 0) (.el 1))) (.ne (.and (.sing 0) (.sing 1))) →
      Prov Γ .any (.big .V (.all (.el (x + 1)) (.and (.ne (.and (.el 0) (.el 1)))
        (.all (.and (.el 0) (.el 1)) (.le (.and (.el 1) (.el 2)) (.sing 0))))))

theorem Prov.sound {Γ : Ctx} {A B : Ty} (h : Prov Γ A B) : Sub Γ A B := by
  induction h with
  | taut Φ _ ht ih => exact Sub.taut Φ ih ht
  | lookup x => exact Sub.sing_lookup x
  | hyp x hp => exact Sub.hyp x hp
  | propOf hp _ ih => exact Sub.propOf hp ih
  | neSelf A => exact Sub.neSelf A
  | neProp hp => exact Sub.neProp hp
  | bigIntro x _ ih => exact Sub.big_intro ih
  | bigElim _ ih => exact Sub.big_elim ih
  | singAtom x A => exact Sub.sing_atom x A
  | rewrite B _ ih => exact Sub.rewrite B ih
  | prod _ _ ih₁ ih₂ => exact Sub.prod ih₁ ih₂
  | arr _ _ ih₁ ih₂ => exact Sub.arr ih₁ ih₂
  | setExt _ _ _ _ ih₁ ih₂ ih₃ ih₄ => exact Sub.set_ext ih₁ ih₂ ih₃ ih₄
  | compr _ ih => exact Sub.compr ih
  | univSucc n => exact Sub.univ_succ n
  | univRank n => exact Sub.univ_rank n
  | elRank _ ih => exact Sub.el_rank ih
  | fold hp => exact Sub.fold hp
  | unfold hp => exact Sub.unfold hp
  | park _ ih => exact Sub.park ih
  | selfBig A => exact Sub.selfBig A
  | absurd A B _ ih => exact Sub.absurd A B ih
  | distrib A B C => exact Sub.distrib A B C
  | prodEtaL A B => exact Sub.prodEtaL A B
  | prodEtaR A B => exact Sub.prodEtaR A B
  | unpack hp _ ih => exact Sub.unpack hp ih
  | weaken C _ ih => exact Sub.weaken ih
  | alg h => exact Sub.algPure h
  | algF n h => exact Sub.algFuel h
  | tarr _ _ ih₁ ih₂ => exact Sub.tarr ih₁ ih₂
  | det _ ih => exact Sub.det ih
  | prodInter A B C E => exact Sub.prodInter A B C E
  | prodNe _ _ ih₁ ih₂ => exact Sub.prodNe ih₁ ih₂
  | constSing a _ ih => exact Sub.constSing a ih
  | pairSing _ ih => exact Sub.pairSing ih
  | atomNe a => exact Sub.atomNe a
  | extS _ _ _ _ ih₁ ih₂ ih₃ ih₄ => exact Sub.extS ih₁ ih₂ ih₃ ih₄
  | elV _ ih => exact Sub.elV ih
  | sep T _ ih => exact Sub.sep T ih
  | pairS _ _ ih₁ ih₂ => exact Sub.pairS ih₁ ih₂
  | unionS _ ih => exact Sub.unionS ih
  | powerS _ ih => exact Sub.powerS ih
  | replS _ _ _ ih₁ ih₂ ih₃ => exact Sub.replS ih₁ ih₂ ih₃
  | infS => exact Sub.infS
  | foundS _ ih => exact Sub.foundS ih
  | choiceS _ _ _ ih₁ ih₂ ih₃ => exact Sub.choiceS ih₁ ih₂ ih₃

/-- **Consistency of the calculus.** -/
theorem Prov.consistent : ¬Prov [] .any .empty := fun h =>
  (h.sound (fun _ => default) trivial default (fun h => h)).elim

end STT
