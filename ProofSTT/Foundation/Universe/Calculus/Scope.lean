import ProofSTT.Foundation.Universe.Calculus.Formation

/-! Source scope is stronger than scope of the translation. A
proof-valued expression may compile to a closed constant. -/
namespace ProofSTT.Foundation.Universe.Calculus
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Check (levels declarations)
open Sorts (hasSort productAt lambdaAt applyAt imax motiveAt)

namespace E

theorem rename_comp (a : E) (r s : Nat → Nat) :
    (a.rename r).rename s = a.rename (s ∘ r) := by
  have eq (r s : Nat → Nat) : T.liftRen s ∘ T.liftRen r = T.liftRen (s ∘ r) := by
    funext i; cases i <;> rfl
  induction a generalizing r s <;> simp [rename, *, Omega.Term.rename_comp]

theorem bind_rename (a : E) (r : Nat → Nat) (s : Nat → E) :
    (a.rename r).bind s = a.bind (s ∘ r) := by
  have eq (r : Nat → Nat) (s : Nat → E) : liftSub s ∘ T.liftRen r = liftSub (s ∘ r) := by
    funext i; cases i <;> rfl
  induction a generalizing r s <;> simp [bind,rename, *, Omega.Term.bind_rename]
  rfl

theorem rename_bind (a : E) (s : Nat → E) (r : Nat → Nat) :
    (a.bind s).rename r = a.bind (fun i => (s i).rename r) := by
  have eq (s : Nat → E) (r : Nat → Nat) :
      (fun i => (liftSub s i).rename (T.liftRen r)) = liftSub (fun i => (s i).rename r) := by
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      change (s i).shift.rename (T.liftRen r) = ((s i).rename r).shift
      rw [shift,rename_comp,rename_comp]; rfl
  induction a generalizing r s <;> simp [bind,rename, *, Omega.Term.rename_bind]
  congr 2
  funext i
  exact (term_rename ..).symm

@[simp] theorem bind_id (a : E) : a.bind E.var = a := by
  have eq : liftSub E.var = E.var := by funext i; cases i <;> rfl
  have e : term ∘ E.var = Term.var := rfl
  induction a <;> simp [bind, *]

theorem bind_shift (a : E) (s : Nat → E) : a.shift.bind (liftSub s) = (a.bind s).shift := by
  rw [shift,rename_bind,bind_rename]; rfl

theorem bind_comp (a : E) (r s : Nat → E) :
    (a.bind r).bind s = a.bind (fun i => (r i).bind s) := by
  have eq (r s : Nat → E) :
      (fun i => (liftSub r i).bind (liftSub s)) = liftSub (fun i => (r i).bind s) := by
    funext i; cases i with
    | zero => rfl
    | succ j => exact bind_shift (r j) s
  induction a generalizing r s <;> simp [bind, *, Omega.Term.bind_comp]
  congr 2
  funext i
  exact (term_bind ..).symm

@[simp] theorem inst_shift (a b : E) : a.shift.inst b = a := by
  rw [shift,inst,bind_rename]; exact bind_id a

variable {a b : E} {n m : Nat}

theorem scoped_rename (h : a.scopedAt n) {r : Nat → Nat} (e : ∀ i, i < n → r i < m) :
    (a.rename r).scopedAt m := by
  have k {r : Nat → Nat} {n m} (e : ∀ i, i < n → r i < m) :
      ∀ i, i < n+1 → T.liftRen r i < m+1 := by
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (e _ (Nat.lt_of_succ_lt_succ hi))
  induction a generalizing n m r <;>
    simp only [scopedAt,rename,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  case classOf d c t => exact ⟨d h.1 e,c h.2.1 e,t h.2.2 e⟩
  case core => exact Omega.Term.valid_rename h e
  case var => exact e _ h
  all_goals first | rfl | (try constructor) <;> solve_by_elim [And.left, And.right]

theorem scoped_shift (h : a.scopedAt n) : a.shift.scopedAt (n+1) :=
  scoped_rename h (fun _ => Nat.succ_lt_succ)

theorem scoped_bind (h : a.scopedAt n) {s : Nat → E} (e : ∀ i, i < n → (s i).scopedAt m) :
    (a.bind s).scopedAt m := by
  have k {s : Nat → E} {n m} (e : ∀ i, i < n → (s i).scopedAt m) :
      ∀ i, i < n+1 → (liftSub s i).scopedAt (m+1) := by
    intro i hi
    cases i with
    | zero => simp [liftSub,Foundation.push,scopedAt]
    | succ i => exact scoped_shift (e _ (Nat.lt_of_succ_lt_succ hi))
  induction a generalizing n m s <;>
    simp only [scopedAt,bind,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  case classOf d c t => exact ⟨d h.1 e,c h.2.1 e,t h.2.2 e⟩
  case core => exact Omega.Term.valid_bind h (fun i l => typed_scope (e i l))
  case var => exact e _ h
  all_goals first | rfl | (try constructor) <;> solve_by_elim [And.left, And.right]

theorem scoped_inst (h : b.scopedAt (n+1)) (e : a.scopedAt n) : (b.inst a).scopedAt n := by
  apply scoped_bind h
  intro i hi
  cases i with
  | zero => exact e
  | succ i => simpa [Foundation.push,scopedAt] using Nat.lt_of_succ_lt_succ hi

theorem weaken (h : a.scopedAt n) (k : n ≤ m) : a.scopedAt m := by
  induction a generalizing n m <;> simp only [scopedAt,Bool.and_eq_true,decide_eq_true_eq] at *
  case classOf d c t => exact ⟨d h.1 k,c h.2.1 k,t h.2.2 k⟩
  case core => exact Omega.Term.weaken h k
  case var => omega
  all_goals first | rfl | (try constructor) <;> solve_by_elim [And.left, And.right, Nat.succ_le_succ]

theorem scoped_motive {p x : E} (s : b.scopedAt (n+2)) (e : x.scopedAt n) (k : p.scopedAt n) :
    (b.motive x p).scopedAt n := scoped_inst (scoped_inst s (scoped_shift k)) e

end E

def Judgment.validAt (n : Nat) : Judgment → Prop
  | .form a _ => a.scopedAt n
  | .typed t a => t.scopedAt n ∧ a.scopedAt n
  | .convert t s => t.scopedAt n ∧ s.scopedAt n
  | .constant a t => a.scopedAt n ∧ t.scopedAt (n+1)
  | .respects a r t => a.scopedAt n ∧ r.scopedAt n ∧ t.scopedAt (n+1)

def Valid : List E → Prop
  | [] => True
  | a::Γ => a.scopedAt Γ.length ∧ Valid Γ

theorem Lookup.scoped {Γ : List E} {i a} (l : Lookup Γ i a) (d : Valid Γ) :
    i < Γ.length ∧ a.scopedAt Γ.length := by
  induction l with
  | here => exact ⟨Nat.zero_lt_succ _,E.scoped_shift d.1⟩
  | there _ ih =>
    obtain ⟨s,t⟩ := ih d.2
    exact ⟨Nat.succ_lt_succ s,E.scoped_shift t⟩

private theorem andOf {a b : Bool} (k : a ∧ b) : a && b = true := by
  simp [k.1,k.2]

theorem Deriv.scoped {h Γ s} (d : Deriv h Γ s) (w : Valid Γ) :
    s.validAt Γ.length := by
  induction d <;> simp only [Judgment.validAt,List.length_cons] at *
  case coreForm p => exact p.body
  case coreValue _ q p => exact ⟨q.sub.src,p w⟩
  case coreEq p => exact ⟨p.fst.read.src,p.fst.read.dst⟩
  case var l => simpa [E.scopedAt] using l.scoped w
  case product u v | sigma u v => exact andOf ⟨u w,v ⟨u w,w⟩⟩
  case lam u v d =>
    have e := u w
    have l := v ⟨e,w⟩
    have k := d ⟨e,w⟩
    simp [E.scopedAt,e,l,k.1]
  case app u v r d =>
    exact ⟨andOf ⟨(r w).1,(d w).1⟩,E.scoped_inst (v ⟨u w,w⟩) (d w).1⟩
  case pair u v l r =>
    exact ⟨andOf ⟨(l w).1,(r w).1⟩,andOf ⟨u w,v ⟨u w,w⟩⟩⟩
  case fst u _ d => exact ⟨(d w).1,u w⟩
  case snd u v d => exact ⟨(d w).1,E.scoped_inst (v ⟨u w,w⟩) (d w).1⟩
  case equality u v => exact andOf ⟨(u w).1,(v w).1⟩
  case intro u v _ => exact ⟨rfl,andOf ⟨(u w).1,(v w).1⟩⟩
  case J s _ _ _ _ _ _ v _ e d =>
    exact ⟨(d w).1,E.scoped_motive s (v w).1 (e w).1⟩
  case convert u v _ => exact ⟨(u w).1,v w⟩
  case witness u _ => exact ⟨rfl,u w⟩
  case proofs d _ q => exact ⟨d w,(q ⟨d w,w⟩).1⟩
  case factor d q => exact ⟨d w,(q ⟨d w,w⟩).2⟩
  case collapse s _ _ _ _ _ d _ e _ c =>
    exact ⟨andOf (c w),E.scoped_inst s (e w).1⟩
  case quot d e => exact andOf ⟨d w,e w⟩
  case classOf d e u => simp [E.scopedAt,d w,e w,(u w).1]
  case identify u v e => simp [E.scopedAt,(u w).1,(v w).1,(u w).2,(e w).2]
  case respect s _ _ _ d e => exact ⟨d w,e w,s⟩
  case descend s _ _ _ _ _ _ d _ _ p u _ =>
    exact ⟨andOf ⟨(p w).1,(u ⟨d w,w⟩).1⟩,E.scoped_inst s (p w).1⟩
  case quotientBeta s _ _ _ _ d e u _ =>
    exact ⟨andOf ⟨andOf ⟨d w,andOf ⟨e w,(u w).1⟩⟩,s⟩,E.scoped_inst s (u w).1⟩
  case expand s => exact ⟨s,E.typed_scope s⟩
  case identical s => exact ⟨s,s⟩
  case under k s _ e =>
    obtain ⟨l,r⟩ := e ⟨s,w⟩
    cases k <;> simp [Binding.wrap,E.scopedAt,s,l,r]
  case refl d => exact ⟨(d w).1,(d w).1⟩
  case symm d => exact (d w).symm
  case trans d e => exact ⟨(d w).1,(e w).2⟩
  case congr s _ e => exact ⟨E.scoped_inst s (e w).1,E.scoped_inst s (e w).2⟩
  case beta u _ d e =>
    have k := (d ⟨u w,w⟩).1
    exact ⟨andOf ⟨andOf ⟨u w,k⟩,(e w).1⟩,E.scoped_inst k (e w).1⟩
  case eta u _ d => simp [E.scopedAt,u w,(d w).1,E.scoped_shift (d w).1]
  case ext _ _ d e _ | irrel _ d e | reflect d e _ => exact ⟨(d w).1,(e w).1⟩
  case betaL u v | betaR u v => simp [E.scopedAt,(u w).1,(v w).1]
  case pairEta _ _ d => simp [E.scopedAt,(d w).1]
  case collapseBeta u c => exact ⟨andOf (c w),E.scoped_inst (c w).2 (u w).1⟩
  case name e => exact ⟨e w,rfl⟩
  case read e => exact (e w).1
  all_goals first | rfl | exact ⟨rfl,rfl⟩ | (rename_i e; exact e w)

end ProofSTT.Foundation.Universe.Calculus
