import ProofSTT.Foundation.Hierarchy.Tarski.Substitution

/-! Codes for dependent families. Application followed by decoding
computes the substituted type by a checked equation. Existential
packaging stores the type and a term whose type is recovered from it. -/
namespace ProofSTT.Foundation.Hierarchy.Tarski
open Term

namespace E

def classify (i j : Nat) (a b : E) := lam i (j+1) a (.code b)
def display (i j : Nat) (f x : E) := el j (app i (j+1) f x)
def packages (i : Nat) := sigma (i+1) i (.univ i) (.el i (.var 0))
def pack (i : Nat) (a x : E) := pair (i+1) i (.code a) x

end E

namespace Has
variable {Γ : Telescope} {i j : Nat} {a b x t p : E}

def classify (w : Γ.Ok) (s : Γ.Form i a) (h : Family Γ i j b) :
    Has Γ (max i (j+1) + 1) (.classify i j a b) (.pi i (j+1) a (.univ j)) :=
  .lam (.code (w.snoc s) h)

def classifyBeta (h : Family Γ i j b) (u : Has Γ i x a) :
    Proves Γ (.eq j (.display i j (.classify i j a b) x) (b.inst x)) := by
  let d : Has (.snoc Γ i a) (j+1) (.code b) (.univ j) :=
    .code (u.valid.1.snoc u.valid.2.2) h
  have s : Γ.Form j (b.inst x) := by
    unfold Telescope.Form; rw [E.compile_inst]
    exact valid_inst h u.valid.2.1
  exact trans (decodeEq (beta d u)) (.decode u.valid.1 s)

def classifyIn (h : Family Γ i j b) (u : Has Γ i x a) (v : Has Γ j t (b.inst x)) :
    Has Γ j t (.display i j (.classify i j a b) x) :=
  v.conv (classifyBeta h u).symm

def classifyOut (h : Family Γ i j b) (u : Has Γ i x a)
    (v : Has Γ j t (.display i j (.classify i j a b) x)) : Has Γ j t (b.inst x) :=
  v.conv (classifyBeta h u)

def pack (u : Has Γ i x a) : Has Γ (max (i+1) i) (.pack i a x) (.packages i) :=
  .pair (b := .el i (.var 0)) (valid_decode (valid_here ..)) (.code u.valid.1 u.valid.2.2)
    (u.conv (.symm (.decode u.valid.1 u.valid.2.2)))

def typeOf (u : Has Γ (max (i+1) i) p (.packages i)) :
    Has Γ (i+1) (.fst (i+1) i p) (.univ i) :=
  .fst (valid_universe _ _) (valid_decode (valid_here ..)) u

def get (u : Has Γ (max (i+1) i) p (.packages i)) :
    Has Γ i (.snd (i+1) i p) (.el i (.fst (i+1) i p)) :=
  .snd (valid_universe _ _) (valid_decode (valid_here ..)) u

def getType (u : Has Γ i x a) :
    Proves Γ (.eq i (.el i (.fst (i+1) i (.pack i a x))) a) :=
  let v : Has Γ (i+1) (.code a) (.univ i) := .code u.valid.1 u.valid.2.2
  (decodeEq (betaFst v u)).trans (.decode u.valid.1 u.valid.2.2)

def unpack (u : Has Γ i x a) : Has Γ i (.snd (i+1) i (.pack i a x)) a :=
  u.pack.get.conv u.getType

def getValue (u : Has Γ i x a) : Proves Γ (.eq i (.snd (i+1) i (.pack i a x)) x) :=
  .betaSnd (.code u.valid.1 u.valid.2.2) u

end Has
end ProofSTT.Foundation.Hierarchy.Tarski
