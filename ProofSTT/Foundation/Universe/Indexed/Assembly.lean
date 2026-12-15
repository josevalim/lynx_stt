import ProofSTT.Foundation.Universe.Indexed.Scope
import ProofSTT.Foundation.Universe.Sorts.Proof.Products

/-!
Verified assembly of a proof stream from an arbitrary number of
constructor proofs. The motive and all branches are finite syntax.
-/
namespace ProofSTT.Foundation.Universe.Indexed
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u



open Check (FamilyRule)
open Sequent

variable {Γ : Omega.Check.Context} {n i j : Nat} {d : Decl} {a x f t p : Term}
  {bs : List Branch} {k : Constructor}

structure Proofs (goals : List Omega.Check.Goal) where
  code : List Rule
  checked : replay code goals

def Proofs.nil : Proofs [] := ⟨[],rfl⟩

def Proofs.cons {gs : List Omega.Check.Goal} (u : Fact n Γ p) (ps : Proofs gs) :
    Proofs (Check.fact n Γ p :: gs) :=
  ⟨u.code ++ ps.code,by rw [Check.fact,u.continueWith]; exact ps.checked⟩

def Proofs.forEach {goal : Constructor → Term} (ks : List Constructor)
    (steps : ∀ k ∈ ks, Fact n Γ (goal k)) :
    Proofs (ks.map (fun k => Check.fact n Γ (goal k))) :=
  match ks with
  | [] => .nil
  | k::ks => .cons (steps k List.mem_cons_self)
      (forEach ks fun x m => steps x (List.mem_cons_of_mem k m))

/-- The compiler never has to trust that a declaration was admitted
in another session. Every generated proof includes its evidence. -/
structure Signature (n : Nat) (Γ : Omega.Check.Context) (a : Term) (d : Decl) where
  scope : d.valid n
  evidence : Fact n Γ (d.spec a)

namespace Signature

def compile (u : Signature n Γ a d) (r : FamilyRule) (v : r.valid d n)
    (s : (r.title d a).valid n) (ps : Proofs (r.goals d n Γ)) : Fact n Γ (r.title d a) :=
  let gs := Proofs.cons u.evidence ps
  ⟨Rule.indexed d a r :: gs.code,by
    have ok := u.evidence.ctx.goal (a := truth) rfl s
    simp only [replay,ok,Rule.step,FamilyRule.step,u.scope,v,Bool.and_self,ite_true,
      Check.claim,and_self,eq_self, List.append_nil]
    exact gs.checked⟩

def form (u : Signature n Γ a d) : Fact n Γ (named a d.all) :=
  u.compile .form rfl (by
    simp [FamilyRule.title,u.evidence.snd.fst.domain,Decl.valid_all u.scope]) .nil

def fiber (u : Signature n Γ a d) (p : Fact n Γ (typed x d.indices)) :
    Fact n Γ (named a (d.atIndex x)) :=
  u.compile (.fiber x) rfl (by
    simp [FamilyRule.title,u.form.domain,Decl.valid_fiber u.scope p.sub.src]) (.cons p .nil)

def intro (u : Signature n Γ a d) (m : k ∈ d.constructors) (v : Fact n Γ (typed x k.fields))
    (w : Fact n Γ (typed f ((k.kids d.all).inst x))) :
    Fact n Γ (typed (k.nodeAt x f) (d.atIndex (k.result.inst x))) :=
  u.compile (.intro k x f) (decide_eq_true m) (by
    simp [FamilyRule.title,Constructor.valid_node u.scope m v.sub.src w.sub.src,
      Decl.valid_fiber u.scope (Omega.Term.valid_inst (Decl.constructor_scope u.scope m).2.1 v.sub.src)])
      (.cons v (.cons w .nil))

def forget (u : Signature n Γ a d) (p : Fact n Γ (typed t (d.atIndex x))) :
    Fact n Γ (typed t d.all) :=
  u.compile (.forget t x) rfl (by simp [FamilyRule.title,p.sub.src,u.form.body]) (.cons p .nil)

def induction (u : Signature n Γ a d) (s : p.valid (n+1))
    (ps : ∀ k ∈ d.constructors, Fact n Γ (d.caseGoal p k)) : Fact n Γ (every d.all p) :=
  u.compile (.induct p) s (by simp [FamilyRule.title,u.form.body,s])
    (Proofs.forEach (goal := d.caseGoal p) _ ps)

def compute (u : Signature n Γ a d) (s : p.valid (n+1)) (l : d.complete n bs)
    (ps : ∀ k ∈ d.constructors, Fact n Γ (d.stepGoal p bs k))
    (v : Fact n Γ (typed t d.all)) : Fact n Γ (typed (d.run bs t) (p.inst t)) :=
  u.compile (.compute p bs t) (Bool.and_eq_true_iff.mpr ⟨s,l⟩) (by
    simp [FamilyRule.title,Decl.valid_run u.scope l v.sub.src,Omega.Term.valid_inst s v.sub.src])
    (.cons v (Proofs.forEach (goal := d.stepGoal p bs) _ ps))

def function (u : Signature n Γ a d) (s : p.valid (n+1)) (l : d.complete n bs)
    (ps : ∀ k ∈ d.constructors, Fact n Γ (d.stepGoal p bs k)) :
    Fact n Γ (typed (d.recursor bs) (piTy d.all p)) :=
  u.compile (.function p bs) (Bool.and_eq_true_iff.mpr ⟨s,l⟩) (by
    simp [FamilyRule.title,Decl.valid_recursor u.scope l,u.form.body,s])
    (Proofs.forEach (goal := d.stepGoal p bs) _ ps)

def beta (u : Signature n Γ a d) (s : p.valid (n+1)) (l : d.complete n bs)
    (ps : ∀ k ∈ d.constructors, Fact n Γ (d.stepGoal p bs k))
    (m : k ∈ d.constructors) (v : Fact n Γ (typed x k.fields))
    (w : Fact n Γ (typed f ((k.kids d.all).inst x))) :
    Fact n Γ (eqv (d.run bs (k.nodeAt x f)) (d.computeRHS bs k x f)) :=
  u.compile (.beta p bs k x f) (by simp [FamilyRule.valid,s,l,m]) (by
    have z := Constructor.valid_node u.scope m v.sub.src w.sub.src
    simp [FamilyRule.title,Decl.valid_run u.scope l z,Decl.valid_rhs u.scope l m v.sub.src w.sub.src])
    (.cons v (.cons w (Proofs.forEach (goal := d.stepGoal p bs) _ ps)))

theorem inst_fiber (u x : Term) :
    (Term.fiber u.up (.var 0)).inst x = Term.fiber u x := by
  let s := Foundation.push x Term.var
  change collect (inc (.prod ((Term.var 0).up.bind (Term.liftSub s)) (.var 0))
    (u.up.up.bind (Term.liftSub s))) = _
  rw [Term.bind_up,Term.bind_up]
  change collect (inc (.prod x.up (.var 0)) (u.up.inst x).up) = _
  rw [Term.inst_up]
  rfl

/-- Recover nameability of the graph from the typed function. The
ordinary graph β rule now relates application and the raw recursion. -/
def applyRun (u : Signature n Γ a d) (s : p.valid (n+1)) (l : d.complete n bs)
    (ps : ∀ k ∈ d.constructors, Fact n Γ (d.stepGoal p bs k))
    (v : Fact n Γ (typed t d.all)) :
    Fact n Γ (eqv (app (d.recursor bs) t) (d.run bs t)) := by
  let m := u.function s l ps
  let b := Term.fiber (wGraph d.labels d.ports (d.action bs)).up (.var 0)
  have size : Fact n Γ (small (sumTy d.all b)) :=
    squashIntro (m.fst.term (refl m.ctx m.sub.src))
  let r := piBeta size v
  unfold b at r
  rw [inst_fiber] at r
  exact r

end Signature
end ProofSTT.Foundation.Universe.Indexed
