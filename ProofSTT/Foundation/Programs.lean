import ProofSTT.Foundation.Goals
import ProofSTT.Foundation.Recursive

/-!
Certificates for total programs. An annotation erases to actual machine
code. Inference computes a type and residual inclusion goals. In the
structural recursor the motive is an object-language type under one value
binder. The result on the tail is available at that very index.
-/
namespace ProofSTT.Foundation
open Ty

theorem T.den_listOf (ρ : Model) (a : T) : a.listOf.den ρ = lists (a.den ρ) := by
  funext v
  apply propext
  rw [T.listOf,T.den_mu]
  have h (X : VTy) : (listBody a).den (push X ρ) = (listOp (a.den ρ)).step X := by
    change one Val.nil ⋓ pair (eval ordinary (push X ρ) a.up) X = _
    rw [eval_up]
    funext w; cases w <;> rfl
  simp only [h]; rfl

/-- Inside the step, 0 names the head and 1 the tail. -/
def T.consAt (b : T) := b.under.under.inst (.prod (.var 0) (.var 1))

theorem T.den_consAt (ρ : Model) (b : T) (x xs : Val) :
    b.consAt.den (push (one x) (push (one xs) ρ)) = b.den (push (one (.cons x xs)) ρ) := by
  rw [consAt,den_inst,den,eval_under,eval_under]
  change eval ordinary (push (pair (one x) (one xs)) ρ) b = _
  rw [pair_one]

inductive Plan where
  | var (index : Nat)
  | nil
  | atom (name : String)
  | cons (head tail : Plan)
  | lam (domain : T) (body : Plan)
  | app (fn arg : Plan) (result : T)
  | applyDep (fn arg : Plan) (family : T)
  | ifNil (test yes no : Plan)
  | recList (element motive : T) (base step : Plan)
  | ascribe (body : Plan) (target : T)
  deriving Repr

namespace Plan

def erase : Plan → Expr
  | .var n => .var n
  | .nil => .nil
  | .atom a => .atom a
  | .cons x y => .cons x.erase y.erase
  | .lam _ b => .lam b.erase
  | .app f x _ | .applyDep f x _ => .app f.erase x.erase
  | .ifNil t y n => .ifNil t.erase y.erase n.erase
  | .recList _ _ z s => .recList z.erase s.erase
  | .ascribe b _ => b.erase

def infer (Γ : Context) (ts : List T) : Plan → T × List Goal
  | .var i =>
    match ts[i]? with
    | some a => (a,[])
    | none => (.bot,[⟨Γ,.truth,.bot⟩])
  | .nil => (.nil,[])
  | .atom a => (.atom a,[])
  | .cons x y =>
    let (a,p) := infer Γ ts x
    let (b,q) := infer Γ ts y
    (.prod a b,p ++ q)
  | .lam a body =>
    let (b,p) := infer (extend Γ a) (.var 0 :: ts.map T.up) body
    (.pi a b,p)
  | .app f x b =>
    let (c,p) := infer Γ ts f
    let (a,q) := infer Γ ts x
    (b,⟨Γ,c,.total a b⟩ :: (p ++ q))
  | .applyDep f x b =>
    let (c,p) := infer Γ ts f
    let (a,q) := infer Γ ts x
    (b.inst a,⟨Γ,c,.pi a b⟩ :: ⟨Γ,.truth,a.single⟩ :: (p ++ q))
  | .ifNil t y n =>
    let (a,p) := infer Γ ts t
    let (b,q) := infer ((a,.nil)::Γ) ts y
    let (c,r) := infer ((a,.neg .nil)::Γ) ts n
    (.join b c,⟨Γ,.truth,a.single⟩ :: (p ++ q ++ r))
  | .recList a b z s =>
    let (u,p) := infer Γ ts z
    let Δ := extend (extend Γ a.listOf) a.up
    let (v,q) := infer Δ (b.up :: .var 0 :: .var 1 :: (ts.map T.up).map T.up) s
    (.pi a.listOf b,⟨Γ,u,b.inst .nil⟩ :: ⟨Δ,v,b.consAt⟩ :: (p ++ q))
  | .ascribe body t =>
    let (a,p) := infer Γ ts body
    (t,⟨Γ,a,t⟩ :: p)

inductive Environment (ρ : Model) : List T → Env → Prop where
  | nil : Environment ρ [] []
  | cons {t ts x xs} : t.den ρ x → Environment ρ ts xs → Environment ρ (t::ts) (x::xs)

variable {ρ : Model} {ts : List T} {σ : Env}

theorem Environment.lift (e : Environment ρ ts σ) (X : VTy) :
    Environment (push X ρ) (ts.map T.up) σ := by
  induction e with
  | nil => exact .nil
  | cons h _ i => exact .cons (by rwa [T.den,T.eval_up]) i

theorem Environment.literals (ρ : Model) (σ : Env) : Environment ρ (σ.map T.lit) σ := by
  induction σ with
  | nil => exact .nil
  | cons _ _ i => exact .cons rfl i

theorem Environment.lookup (e : Environment ρ ts σ) {i : Nat} {t : T} (h : ts[i]? = some t) :
    ∃ x, σ[i]? = some x ∧ t.den ρ x := by
  induction e generalizing i with
  | nil => simp at h
  | cons m _ ih =>
    cases i with
    | zero => cases h; exact ⟨_,rfl,m⟩
    | succ i => exact ih h

def Ready (gs : List Goal) := ∀ g ∈ gs, g.Valid ordinary

@[simp] theorem ready_append {gs hs} : Ready (gs ++ hs) ↔ Ready gs ∧ Ready hs := by
  simp [Ready]; grind
@[simp] theorem ready_cons {g gs} : Ready (g::gs) ↔ g.Valid ordinary ∧ Ready gs := by
  simp [Ready]

private theorem combine {σ : Env} {x y : Expr} {A B : VTy}
    (i : (Cmd.eval σ x).Has A) (j : (Cmd.eval σ y).Has B) :
    (Cmd.eval σ (.cons x y)).Has (pair A B) := by
  obtain ⟨x,⟨n,h⟩,a⟩ := i
  obtain ⟨y,⟨m,k⟩,b⟩ := j
  refine ⟨.cons x y,⟨max n m + 1,?_⟩,a,b⟩
  simp [Cmd.run,Cmd.layer,Cmd.mono (Nat.le_max_left n m) h,Cmd.mono (Nat.le_max_right n m) k]

private theorem invoke {σ : Env} {a b : Expr} {f x : Val} {C : VTy}
    (i : (Cmd.eval σ a).Runs f) (j : (Cmd.eval σ b).Runs x)
    (k : (Cmd.call f x).Has C) : (Cmd.eval σ (.app a b)).Has C := by
  obtain ⟨n,h⟩ := i
  obtain ⟨m,p⟩ := j
  obtain ⟨y,⟨l,r⟩,w⟩ := k
  let N := n+m+l
  refine ⟨y,⟨N+1,?_⟩,w⟩
  simp [Cmd.run,Cmd.layer,Cmd.mono (show n ≤ N by omega) h,Cmd.mono (show m ≤ N by omega) p,
    Cmd.mono (show l ≤ N by omega) r]

private theorem branch {σ : Env} {t y n : Expr} {x : Val} {C : VTy}
    (i : (Cmd.eval σ t).Runs x)
    (j : (Cmd.eval σ (if Cmd.isNil x then y else n)).Has C) :
    (Cmd.eval σ (.ifNil t y n)).Has C := by
  obtain ⟨l,h⟩ := i
  obtain ⟨v,⟨m,r⟩,c⟩ := j
  refine ⟨v,⟨max l m + 1,?_⟩,c⟩
  simp [Cmd.run,Cmd.layer,Cmd.mono (Nat.le_max_left l m) h,Cmd.mono (Nat.le_max_right l m) r]

private theorem recur {σ : Env} {z : Val} {b : Expr} {A : VTy} {P : Val → VTy}
    (hz : P .nil z)
    (step : ∀ x xs r, A x → lists A xs → P xs r →
      (Cmd.eval (r :: x :: xs :: σ) b).Has (P (.cons x xs))) :
    dep (lists A) P (.recList z b σ) := by
  refine ⟨trivial, lists.induction
    (P := fun xs => (Cmd.call (.recList z b σ) xs).Has (P xs)) ⟨z,⟨1,rfl⟩,hz⟩ ?_⟩
  rintro x xs ax ts ⟨r,⟨n,rn⟩,pr⟩
  obtain ⟨v,⟨m,vm⟩,pv⟩ := step x xs r ax ts pr
  refine ⟨v,⟨max n m + 1,?_⟩,pv⟩
  simp [Cmd.run,Cmd.layer,Cmd.mono (Nat.le_max_left n m) rn,Cmd.mono (Nat.le_max_right n m) vm]

theorem sound (p : Plan) {Γ : Context} (goals : Ready (p.infer Γ ts).2)
    (c : Satisfies ordinary ρ Γ) (env : Environment ρ ts σ) :
    (Cmd.eval σ p.erase).Has ((p.infer Γ ts).1.den ρ) := by
  induction p generalizing Γ ts σ ρ <;> simp only [infer,erase,ready_cons,ready_append] at goals ⊢
  case var i =>
    cases h : ts[i]? with
    | none =>
      simp only [h,ready_cons] at goals
      exact False.elim (Goal.fact goals.1 c)
    | some t =>
      obtain ⟨v,u,m⟩ := env.lookup h
      exact ⟨v,⟨1,u⟩,m⟩
  case nil => exact ⟨.nil,⟨1,rfl⟩,rfl⟩
  case atom a => exact ⟨.atom a,⟨1,rfl⟩,rfl⟩
  case cons _ _ i j => exact combine (i goals.1 c env) (j goals.2 c env)
  case lam a b ih =>
    refine ⟨.closure b.erase σ,⟨1,rfl⟩,T.lambda_intro _ _ _ _ _ ?_⟩
    exact fun x k => ih goals (c.extend k) (.cons rfl (env.lift _))
  case app f x b i j =>
    obtain ⟨v,u,m⟩ := i goals.2.1 c env
    obtain ⟨w,r,k⟩ := j goals.2.2 c env
    exact invoke u r (((T.total_iff ..).mp (goals.1 _ c v m)).2 w k)
  case applyDep f x b i j =>
    obtain ⟨v,u,m⟩ := i goals.2.2.1 c env
    obtain ⟨w,r,k⟩ := j goals.2.2.2 c env
    obtain ⟨t,h⟩ := (T.holds_single ..).mp (Goal.fact goals.2.1 c)
    change T.eval ordinary ρ _ w at k
    have e : w = t := (iff_of_eq (congrFun h _)).mp k
    subst t
    apply invoke u r
    rw [T.den_inst,show (x.infer Γ ts).1.den ρ = one w from h]
    exact T.pi_elim _ _ _ _ (goals.1 _ c v m) k
  case ifNil t y n i j l =>
    obtain ⟨x,r,k⟩ := i goals.2.1.1 c env
    obtain ⟨u,h⟩ := (T.holds_single ..).mp (Goal.fact goals.1 c)
    change T.eval ordinary ρ _ x at k
    have e : x = u := (iff_of_eq (congrFun h _)).mp k
    subst u
    apply branch r
    by_cases q : x = .nil
    · subst x
      exact (j goals.2.1.2 (c.cons (by rw [h]; exact Ty.refl _)) env).weaken (fun _ m => .inl m)
    · have a : Cmd.isNil x = false := by cases x <;> first | rfl | contradiction
      simp only [a,Bool.false_eq_true,↓reduceIte]
      apply (l goals.2.2 (c.cons ?_) env).weaken (fun _ m => .inr m)
      rw [h]; exact (T.one_sub ..).mpr q
  case recList a b z s i j =>
    obtain ⟨v,⟨n,h⟩,k⟩ := i goals.2.2.1 c env
    refine ⟨.recList v s.erase σ,⟨n+1,by simp [Cmd.run,Cmd.layer,h]⟩,?_⟩
    rw [T.den_pi,T.den_listOf]
    have base := goals.1 ρ c v k
    change (b.inst .nil).den ρ v at base
    rw [T.den_inst] at base
    apply recur base
    intro x xs r ax ls pr
    have ct := c.extend (a := a.listOf) (v := xs) (by rwa [← T.den,T.den_listOf])
    have ch := ct.extend (a := a.up) (v := x) (by rwa [T.eval_up])
    have matched := Environment.cons (t := b.up) (x := r)
      (by rw [T.den,T.eval_up]; exact pr)
      (Environment.cons (ρ := push (one x) (push (one xs) ρ)) (t := .var 0) (x := x) rfl
        (Environment.cons (ρ := push (one x) (push (one xs) ρ)) (t := .var 1) (x := xs) rfl ((env.lift (one xs)).lift (one x))))
    have out := (j goals.2.2.2 ch matched).weaken (goals.2.1 _ ch)
    rwa [← T.den_consAt ρ b x xs]
  case ascribe _ _ ih => exact (ih goals.2 c env).weaken (goals.1 _ c)

end Plan
end ProofSTT.Foundation
