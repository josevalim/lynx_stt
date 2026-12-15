import ProofSTT.Foundation.Hierarchy.Proof.Naturality
import ProofSTT.Foundation.Hierarchy.Recursion

/-! Compile positive occurrences into proofs, preserving the rank on
each variable even if it is replaced by a rank-polymorphic term like ⊥.
A boxed operand must be independent of the changing variable. -/
namespace ProofSTT.Foundation.Hierarchy
open Term

variable {Γ Ξ : Scope} {Δ : Context} {i j k n : Nat} {a b x y : Term}

theorem Term.valid_under_at (h : a.valid (j::Γ) i) (k) : a.under.valid (j::k::Γ) i := by
  apply valid_rename h
  rintro (_|n) _ p <;> exact p

namespace Derivation

def allMono (p : Derivation (j::Γ) (liftCtx Δ) i a b) :
    Derivation Γ Δ i (.all j a) (.all j b) :=
  allR (allL (valid_under_at p.src j) (valid_here ..) (p.convert (here a).symm rfl))

private abbrev Direction (Γ : Scope) (Δ : Context) (i : Nat) (p : Bool) (x y : Term) :=
  Derivation Γ Δ i (if p then x else y) (if p then y else x)

private def Fits (Ξ Γ : Scope) (r : Nat → Term) :=
  ∀ n j, Ξ[n]? = some j → (r n).valid Γ j

variable {r s : Nat → Term}

private theorem Fits.lift (v : Fits Ξ Γ r) (j) : Fits (j::Ξ) (j::Γ) (liftSub r) := by
  rintro (_|n) l u
  · have e : j = l := Option.some.inj u
    subst l; exact valid_here ..
  · exact valid_up (v n l u) j

private theorem next_index (e : ∀ m, m ≠ n → r m = s m) :
    ∀ m, m ≠ n+1 → liftSub r m = liftSub s m := by
  rintro (_|m) h
  · rfl
  · exact congrArg Term.up (e _ (fun k => h (congrArg Nat.succ k)))

private theorem const_bind (h : independent n a) (e : ∀ m, m ≠ n → r m = s m) :
    a.bind r = a.bind s := by
  induction a generalizing n r s <;> simp only [independent,Bool.and_eq_true,Term.bind] at h ⊢
  case var => exact e _ (bne_iff_ne.mp h)
  case iUnion _ _ _ l m => rw [l h.1 e,m h.2 (next_index e)]
  case all _ _ m => rw [m h (next_index e)]
  all_goals first | rfl | (rename_i l m; rw [l h.1 e,m h.2 e]) | (rename_i m; rw [m h e])

private theorem next_hyp (h : Δ[k]? = some ⟨i,r n,s n⟩) :
    (liftCtx Δ)[k]? = some ⟨i,liftSub r (n+1),liftSub s (n+1)⟩ := by
  simp [liftCtx,List.getElem?_map,h,liftSub,push,Claim.up]

private theorem next_value (a : Term) (j : Nat) (h : Δ[k]? = some ⟨i,r n,s n⟩) :
    (extend Δ j a)[k+2]? = some ⟨i,liftSub r (n+1),liftSub s (n+1)⟩ := next_hyp h

private def vary (t : Term) {Γ Ξ : Scope} {Δ : Context} {r s : Nat → Term}
    {i j k n : Nat} {p : Bool} (w : Scoped Γ Δ) (v : t.valid Ξ j) (h : t.variance n p)
    (l : Fits Ξ Γ r) (m : Fits Ξ Γ s) (e : ∀ d, d ≠ n → r d = s d)
    (level : Ξ[n]? = some i) (u : Δ[k]? = some ⟨i,r n,s n⟩) :
    Direction Γ Δ j p (t.bind r) (t.bind s) := by
  cases t with
  | bot | lit => cases p <;> exact refl w (valid_bind v l)
  | var d =>
    by_cases q : d = n
    · subst d
      have z : i = j := Option.some.inj (level.symm.trans (beq_iff_eq.mp v))
      subst j
      simp [variance] at h; subst p
      exact hyp w k u
    · simp only [Term.bind,e d q]
      cases p <;> exact refl w (valid_bind v m)
  | box a =>
    have eq := const_bind (a := a) h e
    simp only [Term.bind,eq]
    cases p <;> exact refl w (valid_bind v m)
  | neg a =>
    let d := vary a (p := !p) w v h l m e level u
    cases p <;> exact neg d
  | join a b =>
    simp only [variance,valid,Bool.and_eq_true] at h v
    let x := vary a w v.1 h.1 l m e level u
    let y := vary b w v.2 h.2 l m e level u
    cases p <;> exact casesOnJoin (x.inl y.dst) (y.inr x.dst)
  | meet a b =>
    simp only [variance,valid,Bool.and_eq_true] at h v
    let x := vary a w v.1 h.1 l m e level u
    let y := vary b w v.2 h.2 l m e level u
    cases p <;> exact both (x.left y.src) (y.right x.src)
  | prod a b =>
    simp only [variance,valid,Bool.and_eq_true] at h v
    let x := vary a w v.1 h.1 l m e level u
    let y := vary b w v.2 h.2 l m e level u
    cases p <;> exact prod x y
  | arr a b =>
    simp only [variance,valid,Bool.and_eq_true,beq_iff_eq] at h v
    obtain ⟨⟨rfl,va⟩,vb⟩ := v
    let x := vary a w va h.1 l m e level u
    let y := vary b w vb h.2 l m e level u
    cases p <;> exact arr x y
  | all d b =>
    let y := vary b (p := p) (n := n+1) (w.lift d) v h (l.lift d) (m.lift d)
      (next_index e) level (next_hyp u)
    cases p <;> exact allMono y
  | iUnion d a b =>
    simp only [variance,valid,Bool.and_eq_true] at h v
    let x := vary a w v.1 h.1 l m e level u
    let y := vary b (n := n+1) (w.extend x.src) v.2 h.2 (l.lift d) (m.lift d)
      (next_index e) level (next_value _ _ u)
    cases p <;> exact unionMono x y
termination_by structural t

private theorem Fits.plug (h : a.valid Γ i) : Fits (i::Γ) Γ (push a Term.var) := by
  rintro (_|n) l u
  · have e : i = l := Option.some.inj u
    subst l; exact h
  · exact beq_iff_eq.mpr u

def mono (h : b.valid (i::Γ) j) (p : b.positive) (d : Derivation Γ Δ i x y) :
    Derivation Γ Δ j (b.inst x) (b.inst y) :=
  cut d (vary b (n := 0) (p := true) (k := 0) (i := i)
    (d.ctx.cons d.src d.dst) h p (Fits.plug d.src) (Fits.plug d.dst)
    (by rintro (_|n) k; exact (k rfl).elim; rfl) rfl rfl)

def increasing (w : Scoped Γ Δ) (h : b.valid (i::Γ) i) (p : b.positive) :
    Proof Γ Δ (Term.increasing i b) := by
  let r := Term.var ∘ Nat.succ
  let s := Term.var ∘ T.liftRen Nat.succ
  have l : Fits (i::Γ) (i::i::Γ) r := fun _ _ z => beq_iff_eq.mpr z
  have m : Fits (i::Γ) (i::i::Γ) s := by rintro (_|n) _ z <;> exact beq_iff_eq.mpr z
  let v := (w.lift i).lift i
  let x := valid_up (valid_here Γ i) i
  let y := valid_here (i::Γ) i
  let q := v.cons (a := truth) rfl (valid_inc x y)
  let d : Proof _ _ (inc i (.var 1) (.var 0)) := hyp q 0
  let u := vary b (n := 0) (p := true) (k := 0) (i := i) (q.cons x y) h p l m
    (by rintro (_|n) k; exact (k rfl).elim; rfl) rfl rfl
  have a : b.bind r = b.up := by rw [← bind_rename,bind_id]; rfl
  have z : b.bind s = b.under := by rw [← bind_rename,bind_id]; rfl
  exact generalize (generalize (introH (reflect (d.read.cut (u.convert a z)))))

end Derivation
end ProofSTT.Foundation.Hierarchy
