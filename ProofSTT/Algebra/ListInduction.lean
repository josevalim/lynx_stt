import ProofSTT.Algebra.Comprehension

/-!
Derive list induction for a formula P with an element variable. Turn P
into an invariant by comprehension, apply leastness, and convert the
result back into a universally quantified proposition. The resulting
stream uses the same primitive inclusion instructions as all other proofs.
-/
namespace ProofSTT.Algebra
open T

namespace T

theorem rename_fixed {a : T} {n : Nat} {r : Nat → Nat} (h : a.scopedAt n)
    (e : ∀ i, i < n → r i = i) : a.rename r = a := by
  induction a generalizing n r <;>
    simp only [scopedAt,rename,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  case var i => exact congrArg T.var (e i h)
  case all a ih =>
    refine congrArg T.all (ih h ?_)
    intro i p
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (e i (Nat.lt_of_succ_lt_succ p))
  all_goals first | rfl | congr 1 <;> solve_by_elim [And.left, And.right]

theorem closed_up {a : T} (h : a.scopedAt 0) : a.up = a :=
  rename_fixed h (by simp)

theorem scoped_collect {a : T} {n : Nat} (h : a.scopedAt (n+1)) :
    a.collect.scopedAt n := by
  simp [collect,someVal,top,ex,bounded,single,inc,scopedAt,up,rename,h]

theorem closed_variance {a : T} {n : Nat} (h : a.scopedAt n) (pol : Bool) :
    a.variance n pol := by
  induction a generalizing n pol <;>
    simp only [scopedAt,variance,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  case var i => simp [Nat.ne_of_lt h]
  all_goals first | rfl | (try constructor) <;> solve_by_elim [And.left, And.right]

theorem list_positive (a : T) (ca : a.scopedAt 0) : a.listBody.positive := by
  simp [listBody,positive,variance,closed_up ca,closed_variance ca]

end T

namespace D
variable {Γ : Context} {p t a b c d : T}

def pair (u : D Γ a b) (v : D Γ c d) : D Γ (.prod a c) (.prod b d) :=
  two .prod u v rfl

def single_pair (u : D Γ top a.single) (v : D Γ top b.single) :
    D Γ top (T.prod a b).single := two (.paired a b) u v (by simp [Rule.step])

def single_nil : D Γ top T.nil.single := close (.literal .nil) rfl

def bindFst (u : D ((top,bounded a)::liftCtx Γ) (.prod (.var 0) b.up) c.up) :
    D Γ (.prod a b) c := one .bindFst u rfl

def bindSnd (u : D ((top,bounded b)::liftCtx Γ) (.prod a.up (.var 0)) c.up) :
    D Γ (.prod a b) c := one .bindSnd u rfl

def induction (b I : T) (h : b.positive)
    (u : D Γ (b.inst (.meet b.mu I)) I) : D Γ b.mu I :=
  ⟨_,Script.induction_proves h u.proves⟩

def fold (b : T) (h : b.positive) (d : D Γ a (b.inst b.mu)) : D Γ a b.mu :=
  one (.fold b) d (by simp [Rule.step,h])

def atValue (u : D Γ top (every a p)) (s : D Γ top t.single) (m : D Γ t a) :
    D Γ top (p.inst t) := by
  have v := u.specialize t
  change D Γ top (imp (.meet t.single (inc t (a.up.inst t))) (p.inst t)) at v
  rw [inst_up] at v
  exact mp v (s.both m.reflect)

def entails (h : p.uniform) (s : D Γ top t.single)
    (m : D Γ t p.collect) : D Γ top (p.inst t) :=
  m.reflect.trans (collect_out h s)

def intoCollect (h : p.uniform) (s : D Γ top t.single)
    (d : D Γ top (p.inst t)) : D Γ t p.collect :=
  (d.trans (collect_in h s)).read

def everyOfInvariant (h : p.uniform) (cl : p.scopedAt 1) (m : D Γ a p.collect) :
    D Γ top (every a p) := by
  refine cut m (allR (introH (b := bounded a) rfl ?_))
  let Δ := (top,bounded a)::liftCtx ((a,p.collect)::Γ)
  let x := T.var 0
  have t : D Δ top (bounded a) := hyp 0
  have v : D Δ a.up p.collect.up := hyp 1
  rw [closed_up (scoped_collect cl)] at v
  have k := entails h t.projectL (t.projectR.read.trans v)
  have f : p.under = p := by
    refine rename_fixed cl ?_
    intro i hi
    have e : i = 0 := by omega
    subst i
    rfl
  have e := here p
  rw [f] at e
  rw [e] at k
  exact k

/-- At the step, variable zero is the head and variable one the tail.
The first hypothesis is P(tail). The next two give the head and tail
bounds. Remaining hypotheses include the original context lifted twice. -/
def listCtx (Γ : Context) (a p : T) : Context :=
  (top,p.inst (.var 1)) ::
  (top,bounded a) ::
  (top,(bounded (.meet a.listOf p.collect)).up) ::
  liftCtx (liftCtx Γ)

def listInduction (a p : T) (ca : a.scopedAt 0) (cp : p.scopedAt 1) (hp : p.uniform)
    (base : D Γ top (p.inst .nil))
    (step : D (listCtx Γ a p) top (p.inst (.prod (.var 0) (.var 1)))) :
    D Γ top (every a.listOf p) := by
  apply everyOfInvariant hp cp
  have pos := list_positive a ca
  refine induction a.listBody p.collect pos ?_
  change D Γ (.join .nil (.prod (a.up.inst _) (.meet a.listOf p.collect))) p.collect
  rw [inst_up]
  refine casesOnJoin (intoCollect hp single_nil base) (bindSnd ?_)
  rw [closed_up ca,closed_up (scoped_collect cp)]
  apply bindFst
  rw [closed_up (scoped_collect cp)]
  let Δ := (top,bounded a)::liftCtx ((top,bounded (.meet a.listOf p.collect))::liftCtx Γ)
  have ht : D Δ top (bounded (.meet a.listOf p.collect)).up := hyp 1
  have tl := ht.projectR.read
  change D Δ (.var 1) (.meet a.listOf.up.up p.collect.up.up) at tl
  simp only [closed_up (scoped_collect cp)] at tl
  let ih := entails hp ht.projectL tl.projectR
  refine cut ih (intoCollect hp ?_ step)
  exact single_pair (projectL (hyp (a := top) (b := bounded a) 1))
    (projectL (hyp (a := top) (b := (bounded (.meet a.listOf p.collect)).up) 2))

end D
end ProofSTT.Algebra
