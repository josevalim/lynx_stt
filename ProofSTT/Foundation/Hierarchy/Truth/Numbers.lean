import ProofSTT.Foundation.Hierarchy.Truth.Separation

/-!
The comparison on subsets of ℕ, using the same unary numerals on both
sides. It applies to arbitrary level-zero syntax including arrows, and to
parameter-free predicates of full standard second-order arithmetic.
-/
namespace ProofSTT.Foundation.Hierarchy.Truth.Numbers
open Ty Term Algebra.Arithmetic
open Algebra.Upper (pack value tuple nv F nilV pairV conj conj_iff existsN existsN_iff)

def closedCodes : F := conj (.mem (tuple .zero nilV) 0)
  (.allNum (.allNum (.imp (.mem (tuple (nv 1) (nv 0)) 0)
    (.mem (tuple (.succ (nv 1)) (pairV nilV (nv 0))) 0))))

def isNumeral : F := .allSet (.imp closedCodes (.mem (tuple (nv 1) (nv 0)) 0))

def valNum (n : Nat) := value (Algebra.T.encode n)
def step (c : Nat) := pack 2 (pack (value .nil) c)
def Closed (X : Ty Nat) := X (pack 0 (valNum 0)) ∧ ∀ n c, X (pack n c) → X (pack (n+1) (step c))

theorem closure (ν : Numbers) (σ : Sets) : closedCodes.holds ν σ ↔ Closed (σ 0) := by
  simp only [closedCodes,conj_iff,Formula.holds,Algebra.Upper.tuple_val,pairV,nilV,Algebra.Upper.key_val]
  rfl

theorem numeral_iff (ν : Numbers) (σ : Sets) :
    isNumeral.holds ν σ ↔ ν 0 = valNum (ν 1) := by
  simp only [isNumeral,Formula.holds,closure]
  change (∀ X : Ty Nat, Closed X → X (pack (ν 1) (ν 0))) ↔ _
  constructor
  · intro h
    let X : Ty Nat := fun z => ∃ n, z = pack n (valNum n)
    have k : Closed X := by
      refine ⟨⟨0,rfl⟩,?_⟩
      rintro n c ⟨m,e⟩
      obtain ⟨rfl,rfl⟩ := Algebra.Upper.pack_eq.mp e
      exact ⟨n+1,rfl⟩
    obtain ⟨m,e⟩ := h X k
    obtain ⟨p,q⟩ := Algebra.Upper.pack_eq.mp e
    rw [p]; exact q
  · intro e X k
    rw [e]
    induction ν 1 with
    | zero => exact k.1
    | succ n ih => exact k.2 _ _ ih

def predicate (a : T) : F := existsN (conj isNumeral (Upper.membership a 0))

theorem predicate_iff (a : T) (n : Nat) :
    test (predicate a) n ↔ a.den (fun _ => empty) (Algebra.T.encode n) := by
  let ν := Algebra.push n (fun _ => 0)
  let σ : Sets := fun _ => empty
  have hn (m : Nat) : isNumeral.holds (Algebra.push m ν) σ ↔ m = valNum n :=
    numeral_iff _ _
  rw [test,predicate,existsN_iff]
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨k,w⟩ := (conj_iff ..).mp h
    cases (hn _).mp k
    exact (Upper.membership_iff _ _ _ _ _ rfl).mp w
  · intro h
    exact ⟨valNum n,(conj_iff ..).mpr ⟨(hn _).mpr rfl,(Upper.membership_iff _ _ _ _ _ rfl).mpr h⟩⟩

def subset (p : F) : T := .refinement nums (bodyOf p)
theorem subset_closed (p : F) : (subset p).scopedAt 0 := by
  simp [subset,T.refinement,T.whenTrue,T.scopedAt,T.up,T.rename,nums_closed,body_closed]
theorem subset_minimal (p : F) : (subset p).minimal := by
  simp [subset,T.refinement,T.whenTrue,T.minimal,T.up,T.rename,nums_minimal,body_minimal]
theorem subset_iff (p : F) (ρ : Model) (n : Nat) :
    (subset p).den ρ (Algebra.T.encode n) ↔ test p n := by
  rw [subset,T.den,T.eval_refinement]
  exact ⟨fun h => let ⟨w,q⟩ := h.2; (body_iff p ρ n w).mp q,
    fun h => ⟨(nums_den ..).mpr ⟨n,rfl⟩,.nil,(body_iff p ρ n _).mpr h⟩⟩

/-- Exact agreement on definable sets of natural numbers. -/
theorem exact_zero (P : Ty Nat) :
    (∃ t : T, t.scopedAt 0 ∧ ∀ n, t.den (fun _ => empty) (Algebra.T.encode n) ↔ P n) ↔
      ∃ p : Formula, ∀ n, test p n ↔ P n := by
  constructor
  · rintro ⟨a,_,h⟩
    exact ⟨predicate a,fun n => (predicate_iff a n).trans (h n)⟩
  · rintro ⟨p,h⟩
    exact ⟨subset p,subset_closed p,fun n => (subset_iff p _ n).trans (h n)⟩

/-- Dropping level annotations at bound zero is lossless. -/
theorem ground_only {t : Term} {Γ : Scope} (s : t.valid Γ 0) (k : t.bounded 0) :
    ∃ a : T, t = base a := by
  induction t generalizing Γ with
  | bot => exact ⟨.bot,rfl⟩
  | lit v => exact ⟨.lit v,rfl⟩
  | var n => exact ⟨.var n,rfl⟩
  | box => contradiction
  | neg a ih =>
    obtain ⟨x,rfl⟩ := ih s k
    exact ⟨.neg x,rfl⟩
  | join a b l r | meet a b l r | prod a b l r | arr a b l r =>
    simp [valid] at s
    obtain ⟨x,rfl⟩ := l s.1 (Bool.and_eq_true_iff.mp k).1
    obtain ⟨y,rfl⟩ := r s.2 (Bool.and_eq_true_iff.mp k).2
    first
    | exact ⟨.join x y,rfl⟩
    | exact ⟨.meet x y,rfl⟩
    | exact ⟨.prod x y,rfl⟩
    | exact ⟨.arr x y,rfl⟩
  | all j b ih =>
    simp [bounded] at k
    obtain ⟨rfl,u⟩ := k
    obtain ⟨x,rfl⟩ := ih s u
    exact ⟨.all x,rfl⟩
  | iUnion j a b l r =>
    simp [bounded] at k
    obtain ⟨⟨rfl,u⟩,v⟩ := k
    obtain ⟨x,rfl⟩ := l (Bool.and_eq_true_iff.mp s).1 u
    obtain ⟨y,rfl⟩ := r (Bool.and_eq_true_iff.mp s).2 v
    exact ⟨.iUnion x y,rfl⟩

/-- The gap already appears when the observable data are restricted
to runtime numerals. Both the higher term and the comparison terms
have result level zero. -/
theorem strict_rank (ρ : Assignment) :
    numeric.valid [] 0 ∧ numeric.bounded 1 ∧
    ∀ t : Term, t.valid [] 0 → t.bounded 0 →
    ¬∀ n, eval ρ 0 numeric (Algebra.T.encode n) ↔ eval ρ 0 t (Algebra.T.encode n) := by
  refine ⟨valid_numeric,bounded_numeric,?_⟩
  intro t s k h
  obtain ⟨a,e⟩ := ground_only s k
  apply beyond_second_order ρ (predicate a)
  intro n
  rw [h,Term.closed s ρ zero,e,base_eval,predicate_iff]
  rfl

end ProofSTT.Foundation.Hierarchy.Truth.Numbers
