import ProofSTT.Algebra.Static.Quotation

/-!
Separation on closed inputs. A compiler is given the two actual source
syntax trees, not a precomputed truth value. Its output is a pair of static
syntax trees. No relation definable by a closed type can be such a compiler.
This includes every closure of the value machine with this interface.
-/
namespace ProofSTT.Algebra.Static.Gap
open Ty Limits Builder

def input (a b : T) := Val.cons (quote a) (quote b)
def output (a b : Form) := Val.cons (Coding.form a) (Coding.form b)

private theorem restore (ρ : Model) {r : T} (h : r.scopedAt 0) (x y : Val) :
    r.den (push (one y) (push (one x) ρ)) = r.den ρ := T.closed_eval h (by intros; omega) _

def diagonal (r : T) (h : r.scopedAt 0) : T :=
  (collect fun x => Builder.some fun y =>
    Builder.and (incl (Builder.pair x y) (literal Quotation.Build.relation Quotation.Build.relation_closed))
      (incl (Builder.pair y x) (literal r h))).closed

theorem diagonal_iff (ρ : Model) {r : T} (h : r.scopedAt 0) (t : T) :
    (diagonal r h).den ρ (quote t) ↔ r.den ρ (input (name t) t) := by
  simp only [diagonal,closed_den,collect_den,some_den,and_den,incl_den,pair_den,
    literal_den,level_den,Nat.reduceAdd,Nat.reduceSub,Nat.reduceLT,ite_true,push,
    T.pair_one,T.one_sub,Quotation.Build.represents,exists_eq_left]
  rw [restore ρ h]
  rfl

theorem disagrees_at (ρ : Model) {r : T} (h : r.scopedAt 0) :
    let b := T.neg (diagonal r h)
    Upper.ValidInclusion (name b) b ↔ ¬ r.den ρ (input (name b) b) := by
  let t := T.neg (diagonal r h)
  have ht : t.scopedAt 0 := closed_scope _
  dsimp only
  have e : t.den ρ (quote t) ↔ ¬ r.den ρ (input (name t) t) :=
    not_congr (diagonal_iff ρ h t)
  rw [← e]
  constructor
  · intro p
    have k := p ρ
    rwa [name_den,T.one_sub] at k
  · intro p σ
    have same : t.den σ = t.den ρ := T.closed_eval ht (by intros; omega) _
    rw [name_den,T.one_sub,same]
    exact p

theorem disagrees (ρ : Model) {r : T} (h : r.scopedAt 0) :
    ∃ a b, a.scopedAt 0 ∧ b.scopedAt 0 ∧
      (Upper.ValidInclusion a b ↔ ¬ r.den ρ (input a b)) :=
  let t := T.neg (diagonal r h)
  ⟨name t,t,name_closed _,closed_scope _,disagrees_at ρ h⟩

def compose (r : T) (h : r.scopedAt 0) : T :=
  (collect fun x => Builder.some fun w =>
    Builder.and (incl (Builder.pair x w) (literal r h))
      (incl w (literal Internal.relation Internal.relation_closed))).closed

theorem compose_iff (ρ : Model) {r : T} (h : r.scopedAt 0) (x : Val) :
    (compose r h).den ρ x ↔ ∃ w, r.den ρ (.cons x w) ∧ Internal.relation.den ρ w := by
  simp only [compose,closed_den,collect_den,some_den,and_den,incl_den,pair_den,
    literal_den,level_den,Nat.reduceAdd,Nat.reduceSub,Nat.reduceLT,ite_true,push,
    T.pair_one,T.one_sub,restore ρ h,restore ρ Internal.relation_closed]

/-- At the constructed input, the existence of even one successful target
answer has the opposite truth value from the source inclusion. This variant
also allows non-deterministic compilers. -/
theorem witness (ρ : Model) {r : T} (h : r.scopedAt 0) :
    ∃ a b, a.scopedAt 0 ∧ b.scopedAt 0 ∧
      (Upper.ValidInclusion a b ↔
        ¬ ∃ w, r.den ρ (.cons (input a b) w) ∧ Internal.relation.den ρ w) := by
  obtain ⟨a,b,u,v,k⟩ := disagrees ρ (r := compose r h) (closed_scope _)
  exact ⟨a,b,u,v,k.trans (not_congr (compose_iff ρ h _))⟩

/-- A reduction must produce one pair of target expressions at every
closed input. No scope or positivity restriction is imposed on the output.
Remaining free variables of the target are set to the empty set. -/
def Reduction (G : SetV) :=
  ∀ a b, a.scopedAt 0 → b.scopedAt 0 → ∃ u v,
    (∀ w, G (.cons (input a b) w) ↔ w = output u v) ∧
    (Upper.ValidInclusion a b ↔ Coding.Valid u v)

theorem no_reduction (ρ : Model) {r : T} (h : r.scopedAt 0) : ¬ Reduction (r.den ρ) := by
  intro f
  obtain ⟨a,b,u,v,k⟩ := witness ρ h
  obtain ⟨x,y,out,p⟩ := f a b u v
  simp only [out,exists_eq_left,output,Internal.represents,p] at k
  exact (fun n => n (k.mpr n)) (fun q => k.mp q q)

def machine (f : Expr) : T :=
  (collect fun z => Builder.some fun x => Builder.some fun y =>
    Builder.and (Builder.eq z (Builder.pair x y))
      (incl (literal (.lam f) rfl) (Builder.arrow x y))).closed

theorem machine_iff (ρ : Model) (f : Expr) (x y : Val) :
    (machine f).den ρ (.cons x y) ↔ (Cmd.call (.closure f []) x).Runs y := by
  simp only [machine,closed_den,collect_den,some_den,and_den,eq_den,incl_den,pair_den,arrow_den,
    level_den,Nat.reduceAdd,Nat.reduceSub,Nat.reduceLT,ite_true,push,
    T.pair_one,one_inj]
  change (∃ i j, Val.cons x y = .cons i j ∧
    one (.closure f []) ⊑ contract (one i) (one j)) ↔ _
  constructor
  · rintro ⟨i,j,e,k⟩
    cases e
    obtain ⟨z,m,rfl⟩ := k _ rfl x rfl
    exact m
  · intro h
    refine ⟨x,y,rfl,?_⟩
    rintro _ rfl _ rfl
    exact ⟨y,h,rfl⟩

/-- A concrete class of candidate compilers with no representability
hypothesis. Correctness is required only on pairs of closed expressions. -/
theorem no_machine_compiler (f : Expr) :
    ¬ ∀ a b : T, a.scopedAt 0 → b.scopedAt 0 → ∃ u v,
      (Cmd.call (.closure f []) (input a b)).Runs (output u v) ∧
      (Upper.ValidInclusion a b ↔ Coding.Valid u v) := by
  intro p
  let ρ : Model := fun _ => empty
  apply no_reduction ρ (r := machine f) (closed_scope _)
  intro a b ha hb
  obtain ⟨u,v,h,k⟩ := p a b ha hb
  refine ⟨u,v,?_,k⟩
  intro w
  rw [machine_iff]
  exact ⟨fun m => Cmd.deterministic m h,by rintro rfl; exact h⟩

end ProofSTT.Algebra.Static.Gap
