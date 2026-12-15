import ProofSTT.Algebra.Derivation

/-! Export an open theorem by universally binding every remaining free
set variable. Vacuous binders above gaps in the index sequence are harmless. -/
namespace ProofSTT.Algebra
open T Ty

namespace T

def width : T → Nat
  | .var i => i + 1
  | .join a b | .meet a b | .prod a b | .arr a b => max a.width b.width
  | .neg a => a.width
  | .all b => b.width - 1
  | _ => 0

theorem scope_iff (a : T) (n) : a.scopedAt n ↔ a.width ≤ n := by
  induction a generalizing n <;> simp [width,scopedAt,Nat.max_le, *] <;> omega

def generalize (a : T) : Nat → T
  | 0 => a
  | n+1 => .all (a.generalize n)

theorem scope_generalize (a : T) (n m : Nat) :
    (a.generalize n).scopedAt m = a.scopedAt (m+n) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [generalize,scopedAt,ih,show m+1+n=m+n.succ by omega]

theorem generalized_closed (a : T) : (a.generalize a.width).scopedAt 0 := by
  rw [scope_generalize,Nat.zero_add,scope_iff]; exact Nat.le_refl _

theorem generalize_iff (a : T) (n : Nat) (x : Val) :
    (∀ ρ, (a.generalize n).den ρ x) ↔ ∀ ρ, a.den ρ x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih]
    constructor
    · intro h ρ
      have e : push (ρ 0) (fun i => ρ (i+1)) = ρ := by funext i; cases i <;> rfl
      simpa only [e] using (den_all _ _ _).mp (h (fun i => ρ (i+1))) (ρ 0)
    · exact fun h _ _ => h _

end T

namespace D
variable {p : T}

def generalize (d : D [] top p) : (n : Nat) → D [] top (p.generalize n)
  | 0 => d
  | n+1 => allR (generalize d n)

def exportAll (d : D [] top p) := (d.generalize p.width).certificate

theorem export_checked (d : D [] top p) : d.exportAll.check = true :=
  (d.generalize p.width).checked rfl (T.generalized_closed _)

theorem export_valid (d : D [] top p) (x : Val) : ∀ ρ, p.den ρ x :=
  (T.generalize_iff _ _ _).mp (fun ρ => Certificate.sound d.export_checked ρ x (fun u => u))

end D
end ProofSTT.Algebra
