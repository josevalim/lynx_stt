import ProofSTT.Foundation

/-! Regression tests for the separate limit experiment. -/
namespace ProofSTT.Foundation.Omega.Tests
open Term Ty

example (c : Hierarchy.Certificate) :
    (Certificate.quote c).check ↔ (Certificate.direct c).check :=
  (Certificate.quote_iff _).trans (Certificate.direct_iff _).symm

example (rs) : Certificate.check ⟨truth,.bot,rs⟩ = false := Certificate.consistent rs

-- No proof, even for reflexivity. Neither bridge obtains evidence from truth.
def skipped : Hierarchy.Certificate := ⟨0,.bot,.bot,[]⟩
example : (Certificate.quote skipped).check = false :=
  Bool.eq_false_iff.mpr (fun k => Bool.noConfusion ((Certificate.quote_iff _).mp k))
example : (Certificate.direct skipped).check = false :=
  Bool.eq_false_iff.mpr (fun k => Bool.noConfusion ((Certificate.direct_iff _).mp k))

example : ((Term.var 0).box).recursive? = none := by decide
example : (Term.all (.box (.var 1))).recursive? = none := by decide
example : (Term.all (.box (.var 0))).positive := by decide
example (ρ) : eval ρ ((ladder (.var 0)).inst ranks) = eval ρ ranks :=
  fixed ρ ladder_positive

-- A componentwise box has many inhabitants, even when its argument is empty.
example (ρ) : ¬holds ρ (single (.box .bot)) := by
  rw [holds_single,eval_box]
  rintro ⟨x,h⟩
  have k (i) : Obj.box i (slice i (eval ρ .bot)) = x := by
    change one x _
    rw [← h]
    exact ⟨i,rfl⟩
  have p := (Obj.box.inj ((k 0).trans (k 1).symm)).1
  contradiction

-- Mixed pairs are genuine values and invisible to the finite slices.
def mixed := Obj.pair (runtime Val.nil) (marker 0)
example : boxes (one mixed) = boxes empty := by
  have e (i) : slice i (one mixed) = slice i empty := by
    funext x; apply propext
    constructor
    · intro h
      have u : i = 1 := (height_embed i x).symm.trans (congrArg height (show embed i x = mixed from h))
      subst i
      change Hierarchy.Tier Val at x
      cases x with
      | box => contradiction
      | pair x y =>
        have k := (Obj.pair.inj h).1
        exact Nat.one_ne_zero ((height_embed 1 x).symm.trans (congrArg height k))
    · exact fun h => False.elim h
  exact Ty.ext ((Check.boxes_iff ..).mpr e) ((Check.boxes_iff ..).mpr (fun i => (e i).symm))

example (ρ i) : eval ρ (rankAt (.lit (T.encode i))) = carrier i := rank_eq rfl
example (ρ i) : eval ρ (region i) = carrier i := region_eq ρ i

example (i a b) : (∀ ρ, eval ρ (atRank i a) ⊑ eval ρ (atRank i b)) ↔
    ∀ σ, Hierarchy.Term.eval σ i a ⊑ Hierarchy.Term.eval σ i b := inclusion ..

example (ρ i a b) (ha : Hierarchy.Term.valid [] i a) (hb : Hierarchy.Term.valid [] i b) :
    eval ρ reflects (runtime (Hierarchy.Rank.code (Hierarchy.Term.inc i a b))) ↔
    ∀ σ, Hierarchy.Term.eval σ i a ⊑ Hierarchy.Term.eval σ i b :=
  reflects_subtyping ρ ha hb

example (ρ) (t : Hierarchy.Term) (i) :
    eval ρ (uniform (.lit (T.encode i)) (.lit (Hierarchy.Rank.code t))) =
    spread (Hierarchy.Term.eval Hierarchy.zero i t) := uniform_code t i rfl rfl

example : Defines witness ∧ ∀ n, ¬Hierarchy.Rank.Numeric.Defines n witness := beyond_ranks
example (p) : ¬∀ n, Hierarchy.Higher.Reverse.test p n ↔ witness n := beyond_finite_types p

example (ρ) : Families.claim.valid 0 ∧ holds ρ Families.claim :=
  ⟨Families.valid_claim,Families.separation ρ⟩
example (f : Hierarchy.Slot → Obj) : ¬ Function.Injective f := Size.no_injection f

example : ¬Defines Ceiling.missing := Ceiling.beyond_limit
example (q) (s : valid 0 q) :
    ¬∀ a b : Term, a.valid 0 → b.valid 0 →
      (eval emptyEnv q (Ceiling.code (inc a b)) ↔ eval emptyEnv a ⊑ eval emptyEnv b) :=
  Ceiling.no_inclusion_test q s

-- The whole translation can hide names from statements. A prescribed
-- single leaf is never itself definable in that reduced grammar.
example (a b) : Reduction.plain (Reduction.query a b) ∧
    ((∀ ρ, holds ρ (Reduction.query a b)) ↔ ∀ ρ, eval ρ a ⊑ eval ρ b) :=
  ⟨Reduction.plain_query ..,Reduction.query_iff ..⟩
example (t) (h : Reduction.plain t) : eval emptyEnv t ≠ one (marker 0) :=
  Reduction.no_single_code 0 _ t h
example (c : Certificate) : c.hide.check ↔ c.check := Certificate.hide_iff _
example {a b} (s : valid 0 a) (k : valid 0 b) :
    (∃ rs, Certificate.check ⟨a,b,rs⟩) ↔
      ∃ rs, Certificate.check ⟨truth,Reduction.query a b,rs⟩ := Certificate.provable_iff s k

-- Without indexed union, higher binders cannot inspect an unbounded
-- suffix of a numeral. The six-constructor syntax keeps only a global test.
example (P) : (∃ t : Term, t.valid 0 ∧ LocalNumbers.Limit.localOnly t ∧
    ∀ n, eval emptyEnv t (num n) ↔ P n) ↔ LocalNumbers.EventuallyConstant P :=
  LocalNumbers.Limit.exact_limit P

example {t : Term} (s : t.valid 0) (p : LocalNumbers.Limit.localOnly t) :
    ¬∀ n, eval emptyEnv t (num n) ↔ eval emptyEnv Pure.Small.even.expand (num n) :=
  Pure.Small.separates s p

example (P) : Defines P ↔ ∃ t : Pure.Small, t.expand.valid 0 ∧
    ∀ n, eval emptyEnv t.expand (num n) ↔ P n := Pure.Small.numerical P

example (ρ) : eval ρ Pure.Small.even.expand (num 6) := (Pure.Small.even_iff ..).mpr rfl
example (ρ) : ¬eval ρ Pure.Small.even.expand (num 7) := by
  rw [Pure.Small.even_iff]; decide

example {n a b} (s : valid n a) (k : valid n b) :
    ∃ t : Pure.Small, t.expand.valid n ∧ ((∀ ρ, eval ρ Pure.Small.leaves.expand ⊑
      eval ρ t.expand) ↔ ∀ ρ, eval ρ a ⊑ eval ρ b) :=
  ⟨_,Pure.Small.choose_valid (Pure.query_valid s k).1,Pure.Small.validity s k⟩

example : ∃ t : Pure.Small, t.expand.valid 0 ∧ ∀ p : Hierarchy.Higher.Reverse.Unary,
    ¬∀ n, Hierarchy.Higher.Reverse.test p n ↔ eval emptyEnv t.expand (num n) :=
  Pure.Small.strict

example : Parity.proof.certificate.check := Parity.accepted
example (t) (s : T.scopedAt 0 t) (p : Boundary.plain t) :
    t.den LocalNumbers.emptyModel ≠ Parity.even.den LocalNumbers.emptyModel :=
  Parity.no_local t s p

end ProofSTT.Foundation.Omega.Tests
