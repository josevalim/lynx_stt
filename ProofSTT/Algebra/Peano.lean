import ProofSTT.Algebra.Arithmetic

/-!
The four recursion equations of arithmetic plus the two separation
properties of zero and successor. These are ordinary closed inclusion
proofs. The symbolic rule has no numerical operations or arithmetic laws.
-/
namespace ProofSTT.Algebra.Arithmetic.Peano

def zero_ne : Formula :=
  .allNum (.imp (.eq .zero (.succ (.var 0))) .falsum)

def injective : Formula :=
  let n := Num.var 1
  let m := Num.var 0
  .allNum (.allNum (.imp (.eq (.succ n) (.succ m)) (.eq n m)))

def zero_add : Formula := .allNum (.eq (.add .zero (.var 0)) (.var 0))
def zero_mul : Formula := .allNum (.eq (.mul .zero (.var 0)) .zero)
def succ_add : Formula :=
  let n := Num.var 1
  let m := Num.var 0
  .allNum (.allNum (.eq (.add (.succ n) m) (.succ (.add n m))))

def succ_mul : Formula :=
  let n := Num.var 1
  let m := Num.var 0
  .allNum (.allNum (.eq (.mul (.succ n) m) (.add m (.mul n m))))

def nil_nonempty : List Rule := [.trans T.nil.single,.literal .nil,.left,.refl]

def zero_ne_cert : Certificate :=
  let s := T.succ (.var 0)
  let p := T.inc .nil .bot
  ⟨T.top,translate zero_ne,
    [.allR,.intro,.intro,.trans (.meet p (.neg p)),.both,.reflect .nil .bot,
      .cut .nil s,.read,.bool 48,.cut .nil (.neg s),.apart,.bool 64] ++ nil_nonempty ++ [.bool 10]⟩

def cancel (b : T) : List Rule :=
  [.component .nil false] ++ nil_nonempty ++
    [.trans (T.succ b),.read,.bool 96,.prod,.bool 8,.refl]

def injective_cert : Certificate :=
  let n := T.var 1
  let m := T.var 0
  ⟨T.top,translate injective,
    [.allR,.intro,.allR,.intro,.intro,.both,.reflect n m] ++ cancel m ++
    [.reflect m n] ++ cancel n⟩

def add (a b : Pattern) := Pattern.run Program.add (.pair a b)
def mul (a b : Pattern) := Pattern.run Program.mul (.pair a b)
def succ (a : Pattern) := Pattern.pair .nil a

def zero_add_cert : Certificate :=
  let m := Pattern.var 0
  ⟨T.top,translate zero_add,[.allR,.intro,.reduce 5 (add .nil m) m,.bool 32]⟩

def zero_mul_cert : Certificate :=
  let m := Pattern.var 0
  ⟨T.top,translate zero_mul,[.allR,.intro,.reduce 5 (mul .nil m) .nil,.bool 32]⟩

def succ_add_cert : Certificate :=
  let n := Pattern.var 1
  let m := Pattern.var 0
  ⟨T.top,translate succ_add,
    [.allR,.intro,.allR,.intro,.reduce 12 (add (succ n) m) (succ (add n m)),.bool 64,.bool 64]⟩

def succ_mul_cert : Certificate :=
  let n := Pattern.var 1
  let m := Pattern.var 0
  ⟨T.top,translate succ_mul,
    [.allR,.intro,.allR,.intro,.reduce 12 (mul (succ n) m) (add m (mul n m)),.bool 64,.bool 64]⟩

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem zero_ne_checked : zero_ne_cert.check = true := by decide +kernel
theorem injective_checked : injective_cert.check = true := by decide +kernel
theorem zero_add_checked : zero_add_cert.check = true := by decide +kernel
theorem zero_mul_checked : zero_mul_cert.check = true := by decide +kernel
theorem succ_add_checked : succ_add_cert.check = true := by decide +kernel
theorem succ_mul_checked : succ_mul_cert.check = true := by decide +kernel

/-- Recover the standard multiplication equation by checking the stream. -/
theorem multiplication : ∀ n m : Nat, (n+1)*m = m + n*m :=
  (reduction succ_mul (fun _ => Ty.empty)).mp (Certificate.sound succ_mul_checked _)

end ProofSTT.Algebra.Arithmetic.Peano
