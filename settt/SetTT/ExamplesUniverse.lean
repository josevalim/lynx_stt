import SetTT.Examples

/-!
# Examples: universes, polymorphism, type families, large elimination
-/

namespace SetTT.Examples
open SetTT

/- The argument that formers ignore. -/
def u : Tm := .atom "_"

/-- The code of a type: an untrusted helper; the kernel checks codes with `wfCode`. -/
def quote : Ty → Tm
  | .univ k => .code (.univ k) u u
  | .any => .code .any u u
  | .empty => .code .empty u u
  | .atom s => .code (.atom s) u u
  | .atoms => .code .atoms u u
  | .int => .code .int u u
  | .prod A B => .code .prod (quote A) (quote B)
  | .or A B => .code .or (quote A) (quote B)
  | .and A B => .code .and (quote A) (quote B)
  | .not A => .code .not (quote A) u
  | .arr A B => .code .arr (quote A) (lam (quote B))
  | .all A B => .code .all (quote A) (lam (quote B))
  | .ex A B => .code .ex (quote A) (lam (quote B))
  | .eq a b => .code .eq (lam a.shift) (lam b.shift)
  | .lt a b => .code .lt (lam a.shift) (lam b.shift)
  | .sing a => .code .sing (lam a.shift) u
  | .tvar n => .code (.tvar n) u u
  | .mu A => .code .mu (quote A) u
  | .lfp A => .code .lfp (quote A) u
  | .univL a => .code .univV a u
  | .el t => t
  | .allT _ | .exT _ | .holds _ | .ext _ _ => u

/-! ## The hierarchy -/

/-- `nat : U₀`, as a value. -/
def natC : Tm := quote nat


/-- The type of the polymorphic identity, `Π (A : U₀). A → A`. -/
def idTy : Ty := .arr (.univ 0) (.arr (.el (.var 0)) (.el (.var 1)))

/-! ## Polymorphism -/

def idTm : Tm := lam (lam (.var 0))
def idD : D := .lam (.univ 0) (.lam (.el (.var 0)) (.var 0))

/- `id nat zero : nat`. -/
def idNatD : D := .unfoldEl (.app (.app idD (.code natC 0)) (.foldEl (.atom "zero") natC))

/-- Parametricity at work: `∀ (A : U₀) (x : A). id A x = x`. -/
def idParamTy : Ty := .all (.univ 0) (.all (.el (.var 0)) (.eq (.app (.app idTm (.var 1)) (.var 0)) (.var 0)))
def idParamD : D :=
  .allIntro (.univ 0) (.allIntro (.el (.var 0)) (.conv (.app (.app idD (.var 1)) (.var 0)) (.var 0)))

/-! ## Type families -/

/-- `List A = μX. nil ∨ {A, X}`, a type for any `A`. -/
def listTy (A : Tm) : Ty := .mu (.or (.atom "nil") (.prod (.el A) (.tvar 0)))

/-- `List : U₀ → U₀`, a function computing codes. -/
def listC : Tm := lam (quote (listTy (.var 0)))
def listD : D := .lam (.univ 0) (.code (quote (listTy (.var 0))) 0)


/-- `length : Π (A : U₀). List A → nat`, by recursion on the list. -/
def lengthTm : Tm :=
  lam (.fix (.case (.var 1) (.atom "nil") zero (.pair (.atom "succ") (.app (.var 0) (.snd (.var 1))))))
def lengthD : D :=
  .lam (.univ 0) (.fix (listTy (.var 0)) nat
    (.case 1 (.atom "nil")
      (.atom "zero")
      (.pair (.atom "succ") (.app (.var 0)
        (.refineIntro (.lt (.var 0) (.var 2)) (.snd (.var 1) (.el (.var 2)) (listTy (.var 2))) (.ltSnd (.var 1)))))
      nat))

/-- `length nat [zero, zero] = 2`. -/
def twoZeros : Tm := .pair zero (.pair zero (.atom "nil"))
def two : Tm := .pair (.atom "succ") (.pair (.atom "succ") zero)
def lengthTwoD : D :=
  .conv (.app (.app lengthD (.code natC 0))
    (.sub (.pair (.atom "zero") (.pair (.atom "zero") (.atom "nil"))) (listTy natC))) two

/-! ## Large elimination -/

/-- A type computed by cases: `T b = case b of true -> nat; _ -> atoms`. -/
def typeOfC : Tm := lam (.case (.var 0) (.atom "true") natC (quote .atoms))
def typeOfD : D := .lam bool (.case 0 (.atom "true") (.code natC 0) (.code (quote .atoms) 0) (.univ 0))

/-- A dependent function whose result type is computed from its argument:
`pick : Π (b : bool). T b`, with `pick true = zero` and `pick false = none`. -/
def pickD : D :=
  .lam bool (.case 0 (.atom "true")
    (.elConv (.foldEl (.atom "zero") natC) (.app typeOfC (.var 0)))
    (.elConv (.foldEl (.atom "none") (quote .atoms)) (.app typeOfC (.var 0)))
    (.el (.app typeOfC (.var 0))))

/-- `pick true = zero`: the kernel computes with the argument of a dependent function. -/
def pickTrueD : D := .conv (.app pickD (.atom "true")) zero

/-- `∀ (A : U₀). length A nil = zero`. -/
def lengthNilTy : Ty := .all (.univ 0) (.eq (.app (.app lengthTm (.var 0)) (.atom "nil")) zero)
def lengthNilD : D :=
  .allIntro (.univ 0) (.conv (.app (.app lengthD (.var 0)) (.sub (.atom "nil") (listTy (.var 0)))) zero)

/-! ## Dependent pairs and indexed families -/

/-- Pointed types, `Σ (A : U₀). A`: pairs of a type and one of its elements. Dependent pairs are
the union over `x : A` of `{x} × B x`. -/
def pointedTy : Ty := .ex (.univ 0) (.prod (.sing (.var 0)) (.el (.var 0)))
def pointedNatD : D :=
  .exIntro (.univ 0) (.prod (.sing (.var 0)) (.el (.var 0))) (.code natC 0)
    (.pair (.sing (.code natC 0)) (.foldEl (.atom "zero") natC))

/-- Vectors are lists refined by their length: `Vec A n = {l : List A | length A l = n}`. -/
def vecTy (A n : Tm) : Ty :=
  (listTy A).refine (.eq (.app (.app lengthTm A.shift) (.var 0)) n.shift)

/-- `[] : Vec nat 0` and `[zero] : Vec nat 1`. -/
def vecNilD : D :=
  .refineIntro (.eq (.app (.app lengthTm natC) (.var 0)) zero) (.sub (.atom "nil") (listTy natC))
    (.conv (.app (.app lengthD (.code natC 0)) (.sub (.atom "nil") (listTy natC))) zero)
def one : Tm := .pair (.atom "succ") zero
def vecOneD : D :=
  .refineIntro (.eq (.app (.app lengthTm natC) (.var 0)) one)
    (.sub (.pair (.atom "zero") (.atom "nil")) (listTy natC))
    (.conv (.app (.app lengthD (.code natC 0)) (.sub (.pair (.atom "zero") (.atom "nil")) (listTy natC))) one)

/-! ## Checking in the Lean kernel -/

theorem nat_code : infer [] (.code natC 0) = some (natC, .univ 0) := by decide
/-- `U₀ : U₁`, -/
theorem univ_code : check [] (.code (quote (.univ 0)) 1) (.univ 1) = true := by decide
/-- but not `U₀ : U₀`. -/
theorem univ_not_code : infer [] (.code (quote (.univ 0)) 0) = none := by decide
/-- `Π (A : U₀). A → A` is a code of `U₁`, -/
theorem idTy_code : check [] (.code (quote idTy) 1) (.univ 1) = true := by decide
/-- but not of `U₀`: universes are predicative. -/
theorem idTy_not_code : infer [] (.code (quote idTy) 0) = none := by decide

theorem id_ok : check [] idD idTy = true := by decide
theorem idNat_ok : check [] idNatD nat = true := by decide
theorem idParam_ok : check [] idParamD idParamTy = true := by decide
theorem list_ok : check [] listD (.arr (.univ 0) (.univ 0)) = true := by decide
theorem listNat_ok : check [] (.app listD (.code natC 0)) (.univ 0) = true := by decide
theorem length_ok : check [] lengthD (.arr (.univ 0) (.arr (listTy (.var 0)) nat)) = true := by decide
theorem lengthTwo_ok :
    check [] lengthTwoD (.eq (.app (.app lengthTm natC) twoZeros) two) = true := by decide
theorem lengthNil_ok : check [] lengthNilD lengthNilTy = true := by decide
theorem typeOf_ok : check [] typeOfD (.arr bool (.univ 0)) = true := by decide
theorem pick_ok : check [] pickD (.arr bool (.el (.app typeOfC (.var 0)))) = true := by decide
theorem pointedNat_ok : check [] pointedNatD pointedTy = true := by decide
theorem vecNil_ok : check [] vecNilD (vecTy natC zero) = true := by decide
theorem vecOne_ok : check [] vecOneD (vecTy natC one) = true := by decide
/-- The kernel rejects a vector of length one as a vector of length zero. -/
theorem vecOne_not_nil : check [] vecOneD (vecTy natC zero) = false := by decide
theorem pickTrue_ok : (infer [] pickTrueD).isSome = true := by decide

end SetTT.Examples
