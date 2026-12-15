import STT.ZFSound
import STT.Parity

/-!
# Checkable foundations

Every theorem of ZFC, and of simple type theory with infinity, has a derivation that the
executable checker accepts.
-/

namespace STT

theorem ZF.Pf.checkable {φ : ZF.Fm} (h : ZF.Pf 0 [] φ) : ∃ d : Deriv, d.check [] [] (.sub .any φ.tr) = true := by
  have := Prov.checkable (ZF.Pf.translate h); exact this

theorem TST.Pf.checkable {φ : TST.Fm} (h : TST.Pf [] [] φ) : ∃ d : Deriv, d.check [] [] (.sub .any φ.tr) = true := by
  have := Prov.checkable (TST.Pf.translate h); exact this

end STT
