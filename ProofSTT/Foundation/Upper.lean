import ProofSTT.Foundation.Upper.Rules
import ProofSTT.Foundation.Legacy
import ProofSTT.Algebra.Upper
import ProofSTT.Algebra.Arithmetic.Open

/-!
The revised, single-domain calculus still has a semantic upper bound in
full standard second-order arithmetic. Number variables code runtime
values, including captured environments. A bound value brings a fresh
set variable whose extension is fixed to that one number. The arrow
formula excludes failure separately from quantifying successful results.
-/
namespace ProofSTT.Foundation.Upper
open Algebra.Upper Algebra.Arithmetic Ty

def singleton : F :=
  .allNum (conj (.imp (.mem (nv 0) 0) (.eq (nv 0) (nv 1)))
                (.imp (.eq (nv 0) (nv 1)) (.mem (nv 0) 0)))

theorem singleton_iff (ν : Numbers) (σ : Sets) :
    singleton.holds ν σ ↔ σ 0 = one (ν 0) := by
  simp only [singleton,Formula.holds,conj_iff,nv,Num.value,Algebra.push]
  exact ⟨fun h => funext fun n => propext ⟨(h n).1,(h n).2⟩,
    fun k n => by rw [k]; exact ⟨id,id⟩⟩

def atValue (p : F) := Formula.allSet (.imp singleton p)

theorem atValue_iff (ν : Numbers) (σ : Sets) (p : F) :
    (atValue p).holds ν σ ↔ p.holds ν (Algebra.push (one (ν 0)) σ) := by
  simp only [atValue,Formula.holds,singleton_iff,Algebra.push,forall_eq]

theorem pull_one (x : Val) (σ : Sets) :
    pull (Algebra.push (one (value x)) σ) = push (one x) (pull σ) := by
  rw [pull_push,Legacy.push_eq]
  have e : (fun v => one (value x) (value v)) = one x :=
    funext fun _ => propext (value_eq _ _)
  rw [e]

def membership : T → Nat → F
  | .bot, _ => .falsum
  | .lit v, i => .eq (nv i) (lit (value v))
  | .var j, i => .mem (nv i) j
  | .neg a, i => neg (membership a i)
  | .join a b, i => .imp (neg (membership a i)) (membership b i)
  | .meet a b, i => conj (membership a i) (membership b i)
  | .prod a b, i =>
    someV (someV (conj (.eq (nv (i+2)) (pairV (nv 1) (nv 0)))
      (conj (membership a 1) (membership b 0))))
  | .arr a b, i =>
    conj (functionTag i) (qVal (.imp (membership a 0)
      (conj (neg (fails (nv (i+1)) (nv 0)))
        (qVal (.imp (terminates (nv (i+2)) (nv 1) (nv 0)) (membership b 0))))))
  | .iUnion a b, i => someV (conj (membership a 0) (atValue (membership b (i+1))))
  | .all b, i => .allSet (membership b i)

theorem membership_iff (t : T) (ν : Numbers) (σ : Sets) (i : Nat) (v : Val)
    (h : ν i = value v) :
    (membership t i).holds ν σ ↔ t.den (pull σ) v := by
  induction t generalizing ν σ i v with
  | bot => rfl
  | lit x =>
    rw [membership,Formula.holds,lit_val]
    exact (iff_of_eq (congrArg (· = value x) h)).trans (value_eq ..)
  | var j =>
    change σ j (ν i) ↔ σ j (value v)
    rw [h]
  | neg a ha => exact not_congr (ha ν σ i v h)
  | join a b ha hb =>
    rw [membership,Algebra.Upper.neg,Formula.holds,Formula.holds,Formula.holds,ha ν σ i v h,hb ν σ i v h]
    constructor
    · intro p
      by_cases k : a.den (pull σ) v
      · exact .inl k
      · exact .inr (p k)
    · exact fun p n => Or.resolve_left p n
  | meet a b ha hb =>
    rw [membership,conj_iff,ha ν σ i v h,hb ν σ i v h]; rfl
  | prod a b ha hb =>
    have u (x y : Val) :
        (Formula.eq (nv (i+2)) (pairV (nv 1) (nv 0))).holds
          (Algebra.push (value y) (Algebra.push (value x) ν)) σ ↔ v = .cons x y := by
      rw [Formula.holds,pairV,key_val,tuple_val]
      change ν i = value (.cons x y) ↔ _
      rw [h,value_eq]
    rw [membership,someV_iff]
    constructor
    · rintro ⟨x,k⟩
      obtain ⟨y,e⟩ := (someV_iff ..).mp k
      rw [conj_iff,u,conj_iff,ha _ _ _ x rfl,hb _ _ _ y rfl] at e
      rw [e.1]
      exact e.2
    · intro p
      cases v <;> try contradiction
      rename_i x y
      refine ⟨x,(someV_iff ..).mpr ⟨y,?_⟩⟩
      rw [conj_iff,u,conj_iff,ha _ _ _ x rfl,hb _ _ _ y rfl]
      exact ⟨rfl,p⟩
  | arr a b ha hb =>
    rw [membership,conj_iff,functionTag_iff ν σ i v h,qVal_iff]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro x
    rw [Formula.holds,ha _ _ _ x rfl,conj_iff,Algebra.Upper.neg,Formula.holds,Formula.holds,
      fails_iff (Algebra.push (value x) ν) σ
        (f := nv (i+1)) (x := nv 0) (g := v) (v := x) h rfl,qVal_iff]
    apply imp_congr_right
    intro _
    apply and_congr_right
    intro _
    apply forall_congr'
    intro y
    rw [Formula.holds,terminates_iff (Algebra.push (value y) (Algebra.push (value x) ν)) σ
      (f := nv (i+2)) (a := nv 1) (y := nv 0) (g := v) (x := x) (v := y) h rfl rfl,hb _ _ _ y rfl]
  | iUnion a b ha hb =>
    rw [membership,someV_iff]
    apply exists_congr
    intro x
    rw [conj_iff,ha _ _ _ x rfl,atValue_iff,hb _ _ (i+1) v h]
    change _ ∧ b.den (pull (Algebra.push (one (value x)) σ)) v ↔ _
    rw [pull_one]
  | all b ih =>
    rw [membership,Formula.holds]
    constructor
    · intro k A
      change b.den (push A (pull σ)) v
      rw [Legacy.push_eq,← pull_extend]
      exact (ih _ _ _ _ h).mp (k _)
    · intro k B
      apply (ih _ _ _ _ h).mpr
      rw [pull_push,← Legacy.push_eq]
      exact k _

def query (a b : T) : F := qVal (.imp (membership a 0) (membership b 0))
def Valid (a b : T) := ∀ ρ, a.den ρ ⊑ b.den ρ

theorem query_iff (a b : T) (ν : Numbers) (σ : Sets) :
    (query a b).holds ν σ ↔ a.den (pull σ) ⊑ b.den (pull σ) := by
  rw [query,qVal_iff]
  apply forall_congr'
  intro v
  rw [Formula.holds,membership_iff _ _ _ _ v rfl,membership_iff _ _ _ _ v rfl]

theorem open_iff (a b : T) (ν : Numbers) :
    (∀ σ, (query a b).holds ν σ) ↔ Valid a b := by
  constructor
  · intro h ρ
    have e : pull (fun i => extendSet (ρ i)) = ρ := by
      funext i v
      exact propext (extend_iff _ _)
    have k := (query_iff ..).mp (h (fun i => extendSet (ρ i)))
    rwa [e] at k
  · exact fun h σ => (query_iff ..).mpr (h _)

theorem upper {a b : T} (ha : a.scopedAt 0) (hb : b.scopedAt 0) :
    TrueInNat (query a b) ↔ Valid a b := by
  unfold TrueInNat
  rw [query_iff]
  constructor
  · intro h ρ
    have w : ∀ i, i < 0 → ρ i = pull (fun _ => empty) i := by intros; omega
    rw [T.den,T.den,T.closed_eval ha w,T.closed_eval hb w]
    exact h
  · exact fun h => h _

theorem close_in (p : Formula) (h : ∀ ν σ, p.holds ν σ) (ν : Numbers) (σ : Sets) :
    p.close.holds ν σ := by
  have nums (n : Nat) (ν σ) : (p.introNums n).holds ν σ := by
    induction n generalizing ν with
    | zero => exact h _ _
    | succ n ih => exact fun _ => ih _
  have sets (n : Nat) (σ) : ((p.introNums (p.width false)).introSets n).holds ν σ := by
    induction n generalizing σ with
    | zero => exact nums _ _ _
    | succ n ih => exact fun _ => ih _
  exact sets _ _

theorem close_width (p : Formula) (sets : Bool) : p.close.width sets = 0 := by
  have w (p : Formula) (n) : (p.introNums n).width sets =
      if sets then p.width sets else p.width sets - n := by
    induction n with
    | zero => cases sets <;> simp [Formula.introNums]
    | succ n ih => rw [Formula.introNums,Formula.width,ih]; cases sets <;> simp [Nat.sub_sub]
  have u (p : Formula) (n) : (p.introSets n).width sets =
      if sets then p.width sets - n else p.width sets := by
    induction n with
    | zero => cases sets <;> simp [Formula.introSets]
    | succ n ih => rw [Formula.introSets,Formula.width,ih]; cases sets <;> simp [Nat.sub_sub]
  rw [Formula.close,u,w]; cases sets <;> simp

/-- Universal closure also covers inclusion problems with free type variables. -/
def sentence (a b : T) := (query a b).close

theorem sentence_iff (a b : T) : TrueInNat (sentence a b) ↔ Valid a b := by
  constructor
  · intro h
    exact (open_iff a b (fun _ => 0)).mp fun σ => Formula.close_out _ _ _ _ _ h
  · exact fun h => close_in _ (fun ν => (open_iff ..).mpr h) _ _

end ProofSTT.Foundation.Upper
