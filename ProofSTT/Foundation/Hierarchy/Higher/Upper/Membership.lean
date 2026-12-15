import ProofSTT.Foundation.Hierarchy.Higher.Upper.Environment

/-! Every ranked membership test has a finite-type arithmetic formula.
There is no bound fixed in advance on the ranks used by the term. -/
namespace ProofSTT.Foundation.Hierarchy.Higher.Reverse
open Ty

def member {Γ} (s : Names Γ) : (i : Nat) → Point Γ i → Term → Form Γ .prop
  | _, _, .bot => .absurd
  | 0, q, .lit v => .equal q (.num (Algebra.Upper.value v))
  | _+1, _, .lit _ => .absurd
  | i, q, .var n => .app (s n i) q
  | i, q, .join a b => .disj (member s i q a) (member s i q b)
  | i, q, .meet a b => .conj (member s i q a) (member s i q b)
  | i, q, .neg a => .neg (member s i q a)
  | i, q, .prod a b => someAt i (someAt i
      (.conj (.equal q.up.up (pairAt i (.var (.next .here)) (.var .here)))
        (.conj (member s.up.up i (.var (.next .here)) a) (member s.up.up i (.var .here) b))))
  | 0, q, .arr a b =>
      .conj (callableF q)
        (each 0 (.implies (member s.up 0 (.var .here) a)
          (.conj (.neg (errorF q.up (.var .here)))
            (each 0 (.implies (resultF q.up.up (.var (.next .here)) (.var .here))
              (member s.up.up 0 (.var .here) b))))))
  | _+1, _, .arr _ _ => .absurd
  | i, q, .iUnion j a b => someAt j (.conj (member s.up j (.var .here) a)
      (member (s.withPoint j) i q.up b))
  | i, q, .all j b => .every (predKind j) (member (s.withType j) i q.up b)
  | 0, _, .box _ => .absurd
  | i+1, q, .box a => .equal q (leafF (good i)
      (.lam (shape i) (member s.up i (.var .here) a)))
termination_by structural _ _ t => t

variable {Γ : List Kind} {s : Names Γ} {ν : Values Γ} {ρ : Assignment} {i : Nat}

theorem equal_iff {p q : Point Γ i} {x y : Domain i}
    (l : p.value ν = encode i x) (r : q.value ν = encode i y) :
    (Form.equal p q).value ν ↔ x = y := by
  rw [Form.value,l,r]
  exact ⟨encode_inj i,congrArg (encode i)⟩

theorem member_iff (t : Term) (h : Assigns s ν ρ)
    {q : Point Γ i} {z : Domain i} (v : q.value ν = encode i z) :
    (member s i q t).value ν ↔ Term.eval ρ i t z := by
  induction t generalizing Γ i ρ with
  | bot => rfl
  | lit t =>
    cases i with
    | zero => exact equal_iff (i := 0) v (y := t) (q := .num (Algebra.Upper.value t)) rfl
    | succ => rfl
  | var n =>
    rw [member,Form.value,v,Term.eval_var,← h n i]; rfl
  | neg _ ih => rw [member,Form.neg_iff,ih h v,Term.eval_neg]
  | meet _ _ l r => rw [member,Form.conj_iff,l h v,r h v,Term.eval_meet]
  | join _ _ l r => rw [member,Form.disj_iff,l h v,r h v,Term.eval_join]
  | prod a b l r =>
    rw [member,someAt_iff,Term.eval_prod]
    apply exists_congr
    intro x; rw [someAt_iff]
    apply exists_congr
    intro y
    rw [Form.conj_iff,Form.conj_iff]
    let ξ : Values (shape i :: shape i :: Γ) := extendEnv (extendEnv ν (encode i x)) (encode i y)
    have hx : (Form.var (.next .here)).value ξ = encode i x := rfl
    have hy : (Form.var .here).value ξ = encode i y := rfl
    have p : q.up.up.value ξ = encode i z := by simp only [ξ,Form.value_up,v]
    have k := (h.up (encode i x)).up (encode i y)
    exact and_congr (equal_iff p (pairAt_value _ hx hy)) (and_congr (l k hx) (r k hy))
  | iUnion j a b l r =>
    rw [member,someAt_iff,Term.eval_iUnion]
    refine exists_congr fun x => ?_
    rw [Form.conj_iff]
    exact and_congr (l (h.up (encode j x)) (q := .var .here) (z := x) rfl)
      (r (h.withPoint x) ((Form.value_up ..).trans v))
  | all j b ih =>
    rw [member,Form.value,Term.eval_all]
    constructor
    · intro k X
      have m := (ih (h.withType (extend X)) ((Form.value_up ..).trans v)).mp (k _)
      rwa [recover] at m
    · exact fun k P => (ih (h.withType P) ((Form.value_up ..).trans v)).mpr (k _)
  | box a ih =>
    cases i with
    | zero => rfl
    | succ i =>
      let p := Form.lam (shape i) (member s.up i (.var .here) a)
      have e : restrict (p.value ν) = Term.eval ρ i a := by
        funext x; apply propext
        exact ih (h.up (encode i x)) (q := .var .here) (z := x) rfl
      have k := leafF_value ν (good i) p (good_value ..)
      rw [e] at k
      exact equal_iff v k
  | arr a b l r =>
    cases i with
    | succ => rfl
    | zero =>
      rw [member,Form.conj_iff,callableF_iff _ (F := z) v,each_iff]
      apply and_congr_right
      intro c
      refine forall_congr' fun x => ?_
      let ξ : Values (.num::Γ) := extendEnv (a := .num) ν (encode 0 x)
      have hx : (Form.var .here).value ξ = encode 0 x := rfl
      have hq : q.up.value ξ = encode 0 z := (Form.value_up ..).trans v
      rw [Form.value,l (h.up (encode 0 x)) hx,Form.conj_iff,Form.neg_iff,
        errorF_iff ξ (F := z) (X := x) hq hx,each_iff]
      apply imp_congr_right
      intro _
      apply and_congr_right
      intro _
      refine forall_congr' fun y => ?_
      let σ : Values (.num::.num::Γ) := extendEnv (a := .num) ξ (encode 0 y)
      have hy : (Form.var .here).value σ = encode 0 y := rfl
      have hx' : (Form.var (.next .here)).value σ = encode 0 x := rfl
      have hq' : q.up.up.value σ = encode 0 z := (Form.value_up ..).trans hq
      rw [Form.value,resultF_iff σ (F := z) (X := x) (Y := y) hq' hx' hy,
        r ((h.up (encode 0 x)).up (encode 0 y)) hy]

end ProofSTT.Foundation.Hierarchy.Higher.Reverse
