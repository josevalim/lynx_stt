import ProofSTT.Foundation.Hierarchy.Rank.Numeric.Fragment

/-!
Project the coded denotation onto unary numerals. Given the number n,
an arithmetic formula computes the runtime code of the value for n
and tests it in the first set parameter. No code of a higher value is
ever required to be a number.
-/
namespace ProofSTT.Foundation.Hierarchy.Rank.Numeric
open Term Ty
open Algebra.Upper (nv F conj conj_iff existsN existsN_iff)
open Truth.Numbers (isNumeral valNum numeral_iff)

def isMember : F := existsN (conj isNumeral (.mem (nv 0) 0))

theorem isMember_iff (ρ : Model) (n) (w : Val) :
    (body isMember).den (push (one (Algebra.T.encode n)) ρ) w ↔
      ρ 0 (Algebra.T.encode (valNum n)) := by
  rw [body_iff,isMember,existsN_iff]
  let ν := Algebra.push n (fun _ => 0)
  have e (m : Nat) : isNumeral.holds (Algebra.push m ν) (sets ρ) ↔ m = valNum n :=
    numeral_iff _ _
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨p,q⟩ := (conj_iff ..).mp h
    cases (e m).mp p
    exact q
  · exact fun h => ⟨valNum n,(conj_iff ..).mpr ⟨(e _).mpr rfl,h⟩⟩

def arguments (t : Term) : Nat → Term
  | 0 => .var 0
  | 1 => t.up
  | _ => .bot

def read (t : Term) := (base (body isMember)).bind (arguments t)
def restrictToNat (t : Term) := refineBy 0 (base Truth.nums) (read t)
def numbers (t : Term) := restrictToNat (translate 0 t)

variable {Γ : Scope} {t : Term} {n : Nat}

theorem read_valid (s : t.valid Γ 0) : (read t).valid (0::Γ) 0 := by
  apply valid_bind (base_valid (body_closed isMember))
  intro j i h
  match j with
  | 0 => have e : i = 0 := (Option.some.inj h).symm; subst i; exact valid_here _ _
  | 1 => have e : i = 0 := (Option.some.inj h).symm; subst i; exact valid_up s _
  | _+2 => rfl

theorem read_bounded (b : t.bounded n) : (read t).bounded n := by
  apply bounded_bind (base_bounded _ _)
  intro j
  match j with
  | 0 | _+2 => rfl
  | 1 => rw [arguments,Term.up,bounded_rename]; exact b

theorem read_data (h : data t) : data (read t) := by
  apply data_bind (data_base (body_minimal isMember))
  intro j
  match j with
  | 0 | _+2 => rfl
  | 1 => rw [arguments,Term.up,data_rename]; exact h

theorem numbers_valid (s : t.valid Γ 0) : (numbers t).valid Γ 0 :=
  Bool.and_eq_true_iff.mpr ⟨valid_append (Γ := []) (base_valid Truth.nums_closed) Γ,
    valid_select (read_valid (translate_valid s)) (valid_here Γ 0)⟩

theorem numbers_bounded (b : t.bounded n) : (numbers t).bounded n := by
  have d := read_bounded (bounded_translate b (Nat.zero_le _))
  simp [numbers,restrictToNat,refineBy,select,truth,Term.up,Term.rename,bounded,base_bounded,d]

theorem numbers_data (t : Term) : data (numbers t) := by
  have d := read_data (data_translate t 0)
  have a := data_base Truth.nums_minimal
  simp [numbers,restrictToNat,refineBy,select,truth,Term.up,Term.rename,data,d,a]

theorem read_iff (ρ : Assignment) (t : Term) (n : Nat) :
    holds (add (i := 0) (one (Algebra.T.encode n)) ρ) (read t) ↔
      eval ρ 0 t (Algebra.T.encode (valNum n)) := by
  let σ := add (i := 0) (one (Algebra.T.encode n)) ρ
  let ν : Model := push (eval ρ 0 t) (fun _ => empty)
  have e : ground (fun i j => eval σ j (arguments t i)) = push (one (Algebra.T.encode n)) ν := by
    funext l
    match l with
    | 0 => exact add_here (i := 0) _ ρ
    | 1 => exact eval_up ρ 0 t (j := 0) (one (Algebra.T.encode n))
    | _+2 => rfl
  rw [holds,read,eval_bind,base_eval,e]
  exact isMember_iff ν n _

theorem numbers_iff (s : t.valid Γ 0) (ρ : Assignment) (n : Nat) :
    eval (convert ρ) 0 (numbers t) (Algebra.T.encode n) ↔ eval ρ 0 t (Algebra.T.encode n) := by
  rw [numbers,restrictToNat,eval_refine,base_eval,Truth.nums_den,read_iff,translate_eval s]
  exact (and_iff_right ⟨n,rfl⟩).trans (at_name _ _)

theorem closed_iff (s : t.valid [] 0) (ρ : Assignment) (n : Nat) :
    eval ρ 0 (numbers t) (Algebra.T.encode n) ↔ eval ρ 0 t (Algebra.T.encode n) := by
  rw [Term.closed (numbers_valid s) ρ (convert ρ)]
  exact numbers_iff s ρ n

end ProofSTT.Foundation.Hierarchy.Rank.Numeric
