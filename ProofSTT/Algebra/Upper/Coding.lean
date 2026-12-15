import ProofSTT.Machine

/-!
Arithmetization of the value domain. Encoding Unicode scalar values with
the surrogate interval removed gives a bijective string numbering. Hence
the grammar for atoms can quantify over *all* natural numbers.
-/
namespace ProofSTT.Algebra.Upper

def radix : Nat := 1114112 - 2048

def digit (c : Char) := if c.toNat < 55296 then c.toNat else c.toNat - 2048

theorem digit_bound (c : Char) : digit c < radix := by
  have v : c.toNat.isValidChar := c.valid
  unfold Nat.isValidChar at v
  unfold digit radix
  split <;> omega

theorem digit_inj {c d : Char} (h : digit c = digit d) : c = d := by
  have v : c.toNat.isValidChar := c.valid
  have w : d.toNat.isValidChar := d.valid
  have e : c.toNat = d.toNat := by
    unfold Nat.isValidChar at v w
    unfold digit at h
    split at h <;> split at h <;> omega
  exact (Char.ofNat_toNat c).symm.trans ((congrArg Char.ofNat e).trans (Char.ofNat_toNat d))

theorem digit_onto {n : Nat} (h : n < radix) : ∃ c, digit c = n := by
  let k := if n < 55296 then n else n + 2048
  have v : k.isValidChar := by
    unfold radix at h
    unfold k Nat.isValidChar
    split <;> omega
  let c := Char.ofNatAux k v
  have e : c.toNat = k := rfl
  refine ⟨c,?_⟩
  unfold digit
  rw [e]
  unfold k
  split <;> (try split) <;> omega

def stringDigits : List Char → Nat
  | [] => 0
  | c::cs => (digit c + radix * stringDigits cs).succ

def string (s : String) := stringDigits s.toList

theorem string_inj {s t : String} (h : string s = string t) : s = t := by
  have inj (xs ys) : stringDigits xs = stringDigits ys → xs = ys := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp [stringDigits]
    | cons x xs ih =>
      cases ys with
      | nil => simp [stringDigits]
      | cons y ys =>
        simp only [stringDigits,Nat.succ.injEq]
        intro e
        have k := congrArg (· % radix) e
        simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (digit_bound _)] at k
        have l := congrArg (· / radix) e
        have pos : 0 < radix := by decide
        simp only [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (digit_bound _),Nat.zero_add] at l
        rw [digit_inj k,ih ys l]
  simpa only [String.ofList_toList] using congrArg String.ofList (inj s.toList t.toList h)

theorem string_onto (n : Nat) : ∃ s, string s = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact ⟨"",rfl⟩
    | succ n =>
      obtain ⟨c,hc⟩ := digit_onto (Nat.mod_lt n (show 0 < radix by decide))
      obtain ⟨s,hs⟩ := ih (n / radix) (Nat.lt_succ_of_le (Nat.div_le_self _ _))
      refine ⟨String.ofList (c::s.toList),?_⟩
      unfold string at *
      rw [String.toList_ofList,stringDigits,hc,hs,Nat.mod_add_div]

/-- An injective polynomial, so the target needs only addition and
multiplication. No surjectivity is required for pairs. -/
def pack (x y : Nat) := (x+y)*(x+y)+x

@[simp] theorem pack_eq {x y u v : Nat} : pack x y = pack u v ↔ x = u ∧ y = v := by
  have strict (a b c d : Nat) (h : a+b < c+d) : pack a b < pack c d := by
    have l := Nat.mul_self_le_mul_self (show a+b+1 ≤ c+d from h)
    rw [Nat.succ_mul,Nat.mul_succ] at l
    unfold pack
    omega
  constructor
  · intro h
    have e : x+y = u+v := by
      rcases Nat.lt_trichotomy (x+y) (u+v) with l | k | l
      · exact False.elim (Nat.ne_of_lt (strict _ _ _ _ l) h)
      · exact k
      · exact False.elim (Nat.ne_of_lt (strict _ _ _ _ l) h.symm)
    unfold pack at h
    rw [e] at h
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

def expr : Expr → Nat
  | .var i => pack 0 i
  | .atom a => pack 1 (string a)
  | .nil => pack 2 0
  | .cons a b => pack 3 (pack (expr a) (expr b))
  | .lam b => pack 4 (expr b)
  | .app a b => pack 5 (pack (expr a) (expr b))
  | .ifNil a b c => pack 6 (pack (expr a) (pack (expr b) (expr c)))
  | .recList a b => pack 7 (pack (expr a) (expr b))

mutual
def value : Val → Nat
  | .atom a => pack 0 (string a)
  | .nil => pack 1 0
  | .cons x y => pack 2 (pack (value x) (value y))
  | .closure b σ => pack 3 (pack (expr b) (env σ))
  | .recList z b σ => pack 4 (pack (value z) (pack (expr b) (env σ)))

def env : Env → Nat
  | [] => pack 0 0
  | x::xs => pack 1 (pack (value x) (env xs))
end

@[simp] theorem string_eq {s t} : string s = string t ↔ s = t :=
  ⟨string_inj,congrArg _⟩

@[simp] theorem expr_eq (a b) : expr a = expr b ↔ a = b := by
  induction a generalizing b <;> cases b <;> simp [expr, *]

@[simp] theorem value_eq (x y) : value x = value y ↔ x = y := by
  revert y
  induction x using Val.rec (motive_2 := fun vs => ∀ ws, env vs = env ws ↔ vs = ws)
  all_goals
    intro w
    cases w <;> simp [value,env, *]

@[simp] theorem env_eq (xs ys) : env xs = env ys ↔ xs = ys := by
  induction xs generalizing ys <;> cases ys <;> simp [env, *]

end ProofSTT.Algebra.Upper
