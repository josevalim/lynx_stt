import ProofSTT.Foundation.Hierarchy.Rank.Numeric.Carrier

/-! A rank-preserving translation removing closure and atom literals and
all ordinary arrows. Rank-zero products operate on numerical codes,
whereas higher products already have the required tree semantics. -/
namespace ProofSTT.Foundation.Hierarchy.Rank.Numeric
open Term Ty

def numeral : Nat → Term
  | 0 => truth
  | n+1 => .prod truth (numeral n)

theorem numeral_valid (Γ) (m) : (numeral m).valid Γ 0 := by
  induction m with
  | zero => rfl
  | succ _ h => exact Bool.and_eq_true_iff.mpr ⟨rfl,h⟩

theorem eval_numeral (ρ : Assignment) (m) :
    eval ρ 0 (numeral m) = one (Algebra.T.encode m) := by
  induction m with
  | zero => rfl
  | succ _ h => rw [numeral,eval_prod,eval_truth,h,product_one]; rfl

def translate (i : Nat) : Term → Term
  | .bot => .bot
  | .lit v => numeral (Algebra.Upper.value v)
  | .var l => .var l
  | .neg t => .meet (carrier i) (.neg (translate i t))
  | .join a b => .join (translate i a) (translate i b)
  | .meet a b => .meet (translate i a) (translate i b)
  | .prod a b =>
    match i with
    | 0 => binary (.prod (.var 0) (.var 1)) (translate 0 a) (translate 0 b)
    | i+1 => .prod (translate (i+1) a) (translate (i+1) b)
  | .arr a b => binary (.arr (.var 0) (.var 1)) (translate 0 a) (translate 0 b)
  | .iUnion j a b => .iUnion j (translate j a) (translate i b)
  | .all j b => restricted j (translate i b)
  | .box a => .box (translate (i-1) a)

variable {Γ : Scope} {i j : Nat} {t : Term}

theorem translate_valid (s : t.valid Γ i) : (translate i t).valid Γ i := by
  induction t generalizing i Γ <;> simp only [valid,Bool.and_eq_true,beq_iff_eq] at s
  case bot => rfl
  case lit => subst i; exact numeral_valid ..
  case var => simpa [translate,valid] using s
  case neg _ p => exact Bool.and_eq_true_iff.mpr ⟨carrier_valid _ _,p s⟩
  case join _ _ l r | meet _ _ l r => exact Bool.and_eq_true_iff.mpr ⟨l s.1,r s.2⟩
  case prod a b l r =>
    cases i with
    | zero => exact binary_valid _ (l s.1) (r s.2)
    | succ i => exact Bool.and_eq_true_iff.mpr ⟨l s.1,r s.2⟩
  case arr a b l r =>
    obtain ⟨⟨rfl,m⟩,q⟩ := s
    exact binary_valid _ (l m) (r q)
  case iUnion j _ _ l r => exact Bool.and_eq_true_iff.mpr ⟨l s.1,r s.2⟩
  case all _ _ p => exact restricted_valid (p s)
  case box _ p => cases i with
    | zero => contradiction
    | succ i => exact valid_box (p s)

theorem push_inter (F : SetAt j → SetAt i) (x : Domain i) :
    (∀ X, pushSet (F X) x) ↔ pushSet (i := i) (fun v => ∀ X, F X v) x := by
  constructor
  · intro h
    obtain ⟨v,_,rfl⟩ := h empty
    exact ⟨v,fun X => (at_name ..).mp (h X),rfl⟩
  · rintro ⟨v,h,rfl⟩ X; exact ⟨v,h X,rfl⟩

theorem translate_eval (s : t.valid Γ i) (ρ : Assignment) :
    eval (convert ρ) i (translate i t) = pushSet (eval ρ i t) := by
  induction t generalizing i Γ ρ <;> simp only [valid,Bool.and_eq_true,beq_iff_eq] at s
  case bot => exact push_empty.symm
  case lit v => subst i; exact (eval_numeral _ _).trans (push_one (i := 0) v).symm
  case var => rfl
  case neg t p =>
    rw [translate,Rank.eval_and,Rank.eval_not,eval_carrier,p s]
    exact push_neg _
  case join _ _ l r => rw [translate,Rank.eval_or,l s.1,r s.2,push_join]; rfl
  case meet _ _ l r => rw [translate,Rank.eval_and,l s.1,r s.2,push_meet]; rfl
  case prod a b l r =>
    cases i with
    | zero => exact product_code _ _ _ (l s.1 ρ) (r s.2 ρ)
    | succ i =>
      rw [translate,eval_prod,l s.1,r s.2]
      exact push_prod _ _
  case arr a b l r =>
    obtain ⟨⟨rfl,m⟩,q⟩ := s
    exact arrow_code _ _ _ (l m ρ) (r q ρ)
  case iUnion j a b l r =>
    have e (x : Domain j) : eval (add (one (name j x)) (convert ρ)) i (translate i b) =
        pushSet (eval (add (one x) ρ) i b) := by
      rw [← r s.2,convert_add,push_one]
    funext z; apply propext
    rw [translate,Term.eval_iUnion,l s.1]
    constructor
    · rintro ⟨_,⟨x,m,rfl⟩,h⟩
      rw [e] at h
      obtain ⟨y,q,rfl⟩ := h
      exact ⟨y,⟨x,m,q⟩,rfl⟩
    · rintro ⟨y,⟨x,m,q⟩,rfl⟩
      exact ⟨_,⟨x,m,rfl⟩,by rw [e]; exact ⟨y,q,rfl⟩⟩
  case all j b p =>
    funext z; apply propext
    rw [translate,eval_restricted]
    simp only [← convert_add,p s]
    exact push_inter (fun X => eval (add X ρ) i b) z
  case box a p =>
    cases i with
    | zero => contradiction
    | succ i =>
      change eval (convert ρ) (i+1) (.box (translate i a)) = _
      rw [eval_box,p s,eval_box,push_box]

end ProofSTT.Foundation.Hierarchy.Rank.Numeric
