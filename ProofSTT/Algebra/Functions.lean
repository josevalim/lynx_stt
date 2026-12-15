import ProofSTT.Algebra.Guarded
import ProofSTT.Algebra.Tableau

/-!
Deriving contracts for closure literals. An annotation is a finite hint.
Erasing the hint must give the exact program in the conclusion. Every use
of subtyping, including the base and step of a fold, is a separate premise.
-/
namespace ProofSTT.Algebra
open Ty

/-- A deterministic extension may supply extra terminating calls. It must
still support every forward step of the expression and call semantics. -/
structure Realizes (R : Behavior) (run : Nat → Cmd → Option Val) : Prop where
  mono {n m c v} : n ≤ m → run n c = some v → run m c = some v
  layer {n c v} : Cmd.layer (run n) c = some v → run (n+1) c = some v
  calls {f x y} : R.returns f x y ↔ ∃ n, run n (.call f x) = some y

def Compatible (R : Behavior) : Prop := ∃ run, Realizes R run

theorem runtime_compatible : Compatible runtime := ⟨Cmd.run,(fun h => Cmd.mono h),id,Iff.rfl⟩

theorem T.interp_listOf (R : Behavior) (ρ : Model) (a : T) :
    (listOf a).interp R ρ = lists (a.interp R ρ) := by
  funext v
  apply propext
  rw [listOf,interp_mu]
  have h (X : SetV) : (listBody a).interp R (push X ρ) = (listOp (a.interp R ρ)).step X := by
    change one Val.nil ⋓ pair (a.up.interp R (push X ρ)) X = _
    rw [interp_up]
    funext w
    cases w <;> rfl
  simp only [h]
  rfl

inductive Annotation where
  | var (index : Nat)
  | atom (name : String)
  | nil
  | cons (head tail : Annotation)
  | lam (domain : T) (body : Annotation)
  | app (fn arg : Annotation)
  | ifNil (test yes no : Annotation)
  | select (test : Annotation) (onNil : Bool) (taken : Annotation) (skipped : Expr)
  | recList (elem result : T) (base step : Annotation)
  | cast (term : Annotation) (target : T)
  deriving Repr

namespace Annotation
def erase : Annotation → Expr
  | .var i => .var i
  | .atom s => .atom s
  | .nil => .nil
  | .cons h t => .cons h.erase t.erase
  | .lam _ b => .lam b.erase
  | .app f x => .app f.erase x.erase
  | .ifNil t y n => .ifNil t.erase y.erase n.erase
  | .select t c e f => .ifNil t.erase (if c then e.erase else f) (if c then f else e.erase)
  | .recList _ _ z s => .recList z.erase s.erase
  | .cast e _ => e.erase

/-- Type variables in annotations use the surrounding inclusion's context.
The separate list Γ describes the program's term variables. -/
def infer (Γ : List T) : Annotation → Option (T × Context)
  | .var i => do return (← Γ[i]?, [])
  | .atom a => some (.atom a, [])
  | .nil => some (.nil, [])
  | .cons h t => do
    let (a,p) ← h.infer Γ
    let (b,q) ← t.infer Γ
    return (.prod a b,p ++ q)
  | .lam a b => do
    let (t,p) ← b.infer (a::Γ)
    return (.arr a t,p)
  | .app f x => do
    let (.arr a b,p) ← f.infer Γ | none
    let (c,q) ← x.infer Γ
    return (b,(c,a)::(p ++ q))
  | .ifNil t y n => do
    let (_,p) ← t.infer Γ
    let (a,q) ← y.infer Γ
    let (b,r) ← n.infer Γ
    return (.join a b,p ++ q ++ r)
  | .select t c e _ => do
    let (a,p) ← t.infer Γ
    let (b,q) ← e.infer Γ
    return (b,(a,if c then .nil else .neg .nil)::(p ++ q))
  | .recList a b z s => do
    let (u,p) ← z.infer Γ
    let (v,q) ← s.infer (b::a::a.listOf::Γ)
    return (.arr a.listOf b,(u,b)::(v,b)::(p ++ q))
  | .cast e a => do
    let (t,p) ← e.infer Γ
    return (a,(t,a)::p)

variable {R : Behavior} {ρ : Model} {run : Nat → Cmd → Option Val}

def Satisfies (R : Behavior) (ρ : Model) (Γ : List T) (σ : Env) : Prop :=
  ∀ (i : Nat) (a : T), Γ[i]? = some a → ∃ v : Val, σ[i]? = some v ∧ a.interp R ρ v

theorem Satisfies.extend {Γ : List T} {σ : Env} {v : Val} {a : T}
    (m : Satisfies R ρ Γ σ) (h : a.interp R ρ v) : Satisfies R ρ (a::Γ) (v::σ) := by
  intro i t eq
  cases i with
  | zero => simp at eq; subst t; exact ⟨v,rfl,h⟩
  | succ i => exact m _ _ eq

private theorem combine (p q : Context) :
    ValidIn R ρ (p ++ q) ↔ ValidIn R ρ p ∧ ValidIn R ρ q := by
  simp [ValidIn,or_imp,forall_and]

private theorem require (a b : T) (p : Context) :
    ValidIn R ρ ((a,b)::p) ↔ a.interp R ρ ⊑ b.interp R ρ ∧ ValidIn R ρ p := by
  simp [ValidIn]

private def Produces (run : Nat → Cmd → Option Val) (σ : Env) (e : Expr) (A : SetV) :=
  ∃ v, (∃ n, run n (.eval σ e) = some v) ∧ A v

private theorem fold_sound (M : Realizes R run) {z : Val} {s : Expr} {σ : Env} {A B : SetV}
    (hz : B z)
    (step : ∀ x xs r, A x → lists A xs → B r → Produces run (r::x::xs::σ) s B) :
    R.arrow (lists A) B (.recList z s σ) := by
  refine lists.induction
    (P := fun xs => ∃ v, R.returns (.recList z s σ) xs v ∧ B v)
    ⟨z,M.calls.mpr ⟨1,M.layer rfl⟩,hz⟩ ?_
  rintro x xs ax ts ⟨r,rn,pr⟩
  obtain ⟨n,k⟩ := M.calls.mp rn
  obtain ⟨v,⟨m,h⟩,pv⟩ := step x xs r ax ts pr
  refine ⟨v,M.calls.mpr ⟨max n m + 1,M.layer ?_⟩,pv⟩
  simp [Cmd.layer,M.mono (Nat.le_max_left n m) k,M.mono (Nat.le_max_right n m) h]

theorem infer_sound (M : Realizes R run) {Γ : List T} {σ : Env} {e : Annotation} {t : T}
    {p : Context} (typed : e.infer Γ = some (t,p)) (m : Satisfies R ρ Γ σ) (h : ValidIn R ρ p) :
    ∃ v, (∃ n, run n (.eval σ e.erase) = some v) ∧ t.interp R ρ v := by
  induction e generalizing Γ σ t p <;>
    simp only [infer,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,
      Prod.mk.injEq,Prod.exists] at typed
  case var i =>
    obtain ⟨a,k,rfl,rfl⟩ := typed
    obtain ⟨v,r,s⟩ := m i a k
    exact ⟨v,⟨1,M.layer r⟩,s⟩
  case nil =>
    obtain ⟨rfl,rfl⟩ := typed
    exact ⟨.nil,⟨1,M.layer rfl⟩,rfl⟩
  case atom a =>
    obtain ⟨rfl,rfl⟩ := typed
    exact ⟨.atom a,⟨1,M.layer rfl⟩,rfl⟩
  case cons _ _ ih it =>
    obtain ⟨_,_,u,_,_,w,rfl,rfl⟩ := typed
    rw [combine] at h
    obtain ⟨x,⟨n,k⟩,ax⟩ := ih u m h.1
    obtain ⟨y,⟨l,r⟩,by'⟩ := it w m h.2
    refine ⟨.cons x y,⟨max n l + 1,M.layer ?_⟩,ax,by'⟩
    simp [erase,Cmd.layer,M.mono (Nat.le_max_left n l) k,M.mono (Nat.le_max_right n l) r]
  case lam a b ib =>
    obtain ⟨_,_,u,rfl,rfl⟩ := typed
    refine ⟨.closure b.erase σ,⟨1,M.layer rfl⟩,fun x ax => ?_⟩
    obtain ⟨v,⟨n,k⟩,s⟩ := ib u (m.extend ax) h
    exact ⟨v,M.calls.mpr ⟨n+1,M.layer k⟩,s⟩
  case app f x i j =>
    obtain ⟨_,_,u,w⟩ := typed
    split at w <;> try contradiction
    rename_i eq
    cases eq
    simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq,Prod.exists] at w
    obtain ⟨_,_,v,rfl,rfl⟩ := w
    rw [require,combine] at h
    obtain ⟨g,⟨n,k⟩,s⟩ := i u m h.2.1
    obtain ⟨a,⟨l,r⟩,p⟩ := j v m h.2.2
    obtain ⟨y,q,hy⟩ := s a (h.1 _ p)
    obtain ⟨d,o⟩ := M.calls.mp q
    let N := n+l+d
    refine ⟨y,⟨N+1,M.layer ?_⟩,hy⟩
    simp [erase,Cmd.layer,M.mono (show n ≤ N by omega) k,M.mono (show l ≤ N by omega) r,
      M.mono (show d ≤ N by omega) o]
  case ifNil _ _ _ it iy ino =>
    obtain ⟨_,_,k,_,_,u,_,_,w,rfl,rfl⟩ := typed
    rw [combine,combine] at h
    obtain ⟨x,⟨n,r⟩,_⟩ := it k m h.1.1
    by_cases c : Cmd.isNil x = true
    · obtain ⟨y,⟨l,p⟩,v⟩ := iy u m h.1.2
      refine ⟨y,⟨max n l + 1,M.layer ?_⟩,.inl v⟩
      simp [erase,Cmd.layer,M.mono (Nat.le_max_left n l) r,c,M.mono (Nat.le_max_right n l) p]
    · obtain ⟨y,⟨l,p⟩,v⟩ := ino w m h.2
      refine ⟨y,⟨max n l + 1,M.layer ?_⟩,.inr v⟩
      simp [erase,Cmd.layer,M.mono (Nat.le_max_left n l) r,c,M.mono (Nat.le_max_right n l) p]
  case select _ c e f it ie =>
    obtain ⟨_,_,u,_,_,w,rfl,rfl⟩ := typed
    rw [require,combine] at h
    obtain ⟨x,⟨n,k⟩,s⟩ := it u m h.2.1
    have test : Cmd.isNil x = c := by
      have ax := h.1 x s
      cases c <;> cases x <;> first | rfl | contradiction | exact (ax rfl).elim
    obtain ⟨y,⟨l,r⟩,v⟩ := ie w m h.2.2
    refine ⟨y,⟨max n l + 1,M.layer ?_⟩,v⟩
    cases c <;>
      simp [erase,Cmd.layer,M.mono (Nat.le_max_left n l) k,test,M.mono (Nat.le_max_right n l) r]
  case recList a b z s iz is =>
    obtain ⟨_,_,u,_,_,w,rfl,rfl⟩ := typed
    rw [require,require,combine] at h
    obtain ⟨v,⟨n,k⟩,p⟩ := iz u m h.2.2.1
    refine ⟨.recList v s.erase σ,⟨n+1,M.layer ?_⟩,?_⟩
    · simp [erase,Cmd.layer,k]
    · change R.arrow (a.listOf.interp R ρ) (b.interp R ρ) _
      rw [T.interp_listOf]
      apply fold_sound M (h.1 v p)
      intro x xs r ax ts br
      rw [← T.interp_listOf] at ts
      obtain ⟨y,res,py⟩ := is w (((m.extend ts).extend ax).extend br) h.2.2.2
      exact ⟨y,res,h.2.1 y py⟩
  case cast _ _ i =>
    obtain ⟨_,_,u,rfl,rfl⟩ := typed
    rw [require] at h
    obtain ⟨x,k,s⟩ := i u m h.2
    exact ⟨x,k,h.1 x s⟩

theorem contract_sound (comp : Compatible R) {a b : T} {e : Annotation} {p : Context}
    (typed : e.infer [a] = some (b,p)) (h : ValidIn R ρ p) :
    (T.lam e.erase).interp R ρ ⊑ (T.arr a b).interp R ρ := by
  obtain ⟨run,M⟩ := comp
  rintro _ rfl x ax
  have empty : Satisfies R ρ [] [] := by simp [Satisfies]
  obtain ⟨v,⟨n,k⟩,s⟩ := infer_sound M typed (empty.extend ax) h
  exact ⟨v,M.calls.mpr ⟨n+1,M.layer k⟩,s⟩

end Annotation
end ProofSTT.Algebra
