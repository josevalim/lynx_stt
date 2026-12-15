import ProofSTT.Foundation.Hierarchy.Rank.Numeric.Translate

/-! No runtime test, function arrow or literal other than [] is needed
for the image. All quotes of this fragment have numerical serials. -/
namespace ProofSTT.Foundation.Hierarchy.Rank.Numeric
open Term Ty
open Truth (Serial)

def data : Term → Bool
  | .bot | .lit .nil | .var _ => true
  | .neg t | .box t | .all _ t => data t
  | .join a b | .meet a b | .prod a b | .iUnion _ a b => data a && data b
  | _ => false

variable {i n : Nat} {t a b : Term}

theorem serial (h : data t) : ∃ m, Serial (code t) m := by
  induction t with
  | bot => exact Serial.wrapped _ ⟨_,.nil⟩
  | lit v => cases v <;> first | contradiction | exact Serial.wrapped _ ⟨_,.nil⟩
  | var i => exact Serial.wrapped _ (Serial.numeral i)
  | neg _ ih | box _ ih => exact Serial.wrapped _ (ih h)
  | arr _ _ _ _ => contradiction
  | all j _ ih => exact Serial.wrapped _ (Serial.wrapped j (ih h))
  | join _ _ l r | meet _ _ l r | prod _ _ l r =>
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨_,u⟩ := l p
    obtain ⟨_,v⟩ := r q
    exact Serial.wrapped _ ⟨_,.pair u v⟩
  | iUnion j _ _ l r =>
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨_,u⟩ := l p
    obtain ⟨_,v⟩ := r q
    exact Serial.wrapped _ (Serial.wrapped j ⟨_,.pair u v⟩)

theorem data_base {t : T} (h : t.minimal) : data (base t) := by
  induction t <;> simp only [base,T.minimal,data,Bool.and_eq_true] at h ⊢
  case lit v => cases v <;> first | rfl | contradiction
  all_goals first | rfl | contradiction | (rename_i l r; exact ⟨l h.1,r h.2⟩) |
    (rename_i p; exact p h)

theorem data_rename (t : Term) (r) : data (t.rename r) = data t := by
  induction t generalizing r <;> simp [data,Term.rename, *]

theorem data_bind (h : data t) {s} (k : ∀ i, data (s i)) : data (t.bind s) := by
  have lift {s} (k : ∀ i, data (s i)) (i) : data (liftSub s i) := by
    cases i
    · rfl
    · simp [liftSub,push,Term.up,data_rename,k]
  induction t generalizing s <;> simp only [data,Term.bind,Bool.and_eq_true] at h ⊢
  case iUnion _ _ _ l r => exact ⟨l h.1 k,r h.2 (lift k)⟩
  case all _ _ p => exact p h (lift k)
  all_goals first | rfl | contradiction | assumption | exact k _ |
    (rename_i l r; exact ⟨l h.1 k,r h.2 k⟩) | (rename_i p; exact p h k)

theorem bounded_bind (h : t.bounded n) {s} (k : ∀ i, (s i).bounded n) :
    (t.bind s).bounded n := by
  have lift {s : Nat → Term} (k : ∀ i, (s i).bounded n) (i) : (liftSub s i).bounded n := by
    cases i
    · rfl
    · simp [liftSub,push,Term.up,bounded_rename,k]
  induction t generalizing s <;> simp only [bounded,Term.bind,Bool.and_eq_true] at h ⊢
  case iUnion _ _ _ l r => exact ⟨⟨h.1.1,l h.1.2 k⟩,r h.2 (lift k)⟩
  case all _ _ p => exact ⟨h.1,p h.2 (lift k)⟩
  all_goals first | rfl | assumption | exact k _ |
    (rename_i l r; exact ⟨l h.1 k,r h.2 k⟩) | (rename_i p; exact p h k)

theorem data_binary (t : T) (l : data a) (r : data b) : data (binary t a b) := by
  apply data_bind (data_base (template_minimal t))
  intro i; match i with | 0 => exact l | 1 => exact r | _+2 => rfl

theorem bounded_binary (t : T) (l : a.bounded n) (r : b.bounded n) :
    (binary t a b).bounded n := by
  apply bounded_bind (base_bounded _ _)
  intro i; match i with | 0 => exact l | 1 => exact r | _+2 => rfl

theorem data_carrier (i) : data (carrier i) := by
  induction i with
  | zero => exact data_binary T.top (a := .bot) (b := .bot) rfl rfl
  | succ i p =>
    simp [carrier,mu,layer,power,ex,select,inc,notP,diff,squash,truth,top,data,
      Term.up,data_rename,p]

theorem bounded_carrier (h : i ≤ n) : (carrier i).bounded n := by
  induction i with
  | zero => exact bounded_binary T.top (a := .bot) (b := .bot) rfl rfl
  | succ i p =>
    have u := Nat.le_of_succ_le h
    simp [carrier,mu,layer,power,ex,select,inc,notP,diff,squash,truth,top,bounded,
      Term.up,bounded_rename,h,u,p u]

theorem data_translate (t : Term) (i : Nat) : data (translate i t) := by
  induction t generalizing i <;> simp only [translate]
  case lit v =>
    generalize Algebra.Upper.value v = m
    induction m with
    | zero => rfl
    | succ _ h => exact Bool.and_eq_true_iff.mpr ⟨rfl,h⟩
  case neg _ p => exact Bool.and_eq_true_iff.mpr ⟨data_carrier _,p _⟩
  case prod a b l r =>
    cases i with
    | zero => exact data_binary _ (l _) (r _)
    | succ => exact Bool.and_eq_true_iff.mpr ⟨l _,r _⟩
  case arr a b l r => exact data_binary _ (l _) (r _)
  case all _ _ p =>
    simp [restricted,select,inc,notP,diff,squash,truth,top,data,Term.up,data_rename,data_carrier,p]
  all_goals first | rfl | (rename_i l r; exact Bool.and_eq_true_iff.mpr ⟨l _,r _⟩) |
    (rename_i p; exact p _)

theorem bounded_translate (h : t.bounded n) (m : i ≤ n) : (translate i t).bounded n := by
  induction t generalizing i <;>
    simp only [translate,bounded,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  case lit v =>
    generalize Algebra.Upper.value v = l
    induction l with
    | zero => rfl
    | succ _ h => exact Bool.and_eq_true_iff.mpr ⟨rfl,h⟩
  case neg _ p => exact ⟨bounded_carrier m,p h m⟩
  case prod a b l r =>
    cases i with
    | zero => exact bounded_binary _ (l h.1 m) (r h.2 m)
    | succ => exact Bool.and_eq_true_iff.mpr ⟨l h.1 m,r h.2 m⟩
  case arr a b l r => exact bounded_binary _ (l h.1 (Nat.zero_le _)) (r h.2 (Nat.zero_le _))
  case all j t p =>
    simp [restricted,select,inc,notP,diff,squash,truth,top,bounded,Term.up,bounded_rename,
      h.1,bounded_carrier h.1,p h.2 m]
  case iUnion j a b l r => exact ⟨⟨h.1.1,l h.1.2 h.1.1⟩,r h.2 m⟩
  case box _ p => exact p h (Nat.le_trans (Nat.sub_le ..) m)
  all_goals first | rfl | (rename_i l r; exact ⟨l h.1 m,r h.2 m⟩)

end ProofSTT.Foundation.Hierarchy.Rank.Numeric
