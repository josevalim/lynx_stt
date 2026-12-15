import ProofSTT.Foundation.Universe.W.Fan

/-! A closed term for the countable fan, including its whole graph. -/
namespace ProofSTT.Foundation.Universe.W.Fan

open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
universe u

def tag := Term.lit (.atom "branch")
def shape := Term.join truth tag
def arity := select (inc (.var 0) tag) numbers
def tree := wType shape arity

def start := Term.prod truth (.box .bot)
def successor := Term.prod tag (lam numbers (.var 1))
def nextRow := Term.prod (.prod truth (.var 1)) successor
def more := Term.join (.prod truth start)
  (.iUnion top (.iUnion (Term.fiber (.var 1) (.var 0)) nextRow))
def series := mu more
def term := Term.prod tag (.box series)

theorem tree_valid : tree.valid 0 := by decide +kernel
theorem more_positive : more.positive := by decide +kernel
theorem term_valid : term.valid 0 := by decide +kernel

variable (ρ : Env.{u}) (x y : Obj.{u})

theorem shape_eq : eval ρ shape = labels := rfl
theorem arity_eq : family ρ arity = slots := by
  funext a z
  simp only [family,arity,eval_select,holds_inc,eval_var,push,one_le,eval_numbers]
  rfl

theorem tree_eq : eval ρ tree = Forest := by
  rw [tree,eval_wType,shape_eq,arity_eq]

theorem start_eq : eval ρ start = one leaf := by
  rw [start,eval_prod,eval_box,eval_bot,boxed IsSmall.bot.witness,eval_truth,product_one]; rfl

theorem repeat_eq :
    eval (push (one x) ρ) (sumTy numbers (.var 1)) = rows (fun _ => x) := by
  rw [eval_sum,eval_numbers]
  apply Ty.ext
  · intro z k
    obtain ⟨_,_,rfl,⟨i,rfl⟩,rfl⟩ := sums_iff.mp k
    exact ⟨i,rfl⟩
  · rintro _ ⟨i,rfl⟩; exact sums_at.mpr ⟨num_in i,rfl⟩

theorem successor_eq :
    eval (push (one x) ρ) successor = one (branch (fun _ => x)) := by
  rw [successor,eval_prod,lam,eval_box,repeat_eq,boxed (rows_small _).witness,tag,
    eval_lit,product_one]; rfl

theorem more_iff (X : Subset.{u}) :
    eval (push X ρ) more x ↔ x = node (num 0) leaf ∨
      ∃ i t, X (node i t) ∧ x = node (node (num 0) i) (branch (fun _ => t)) := by
  rw [more,eval_join,eval_prod,eval_truth,start_eq,product_one]
  have e (i t) : eval (push (one i) (push X ρ)) (Term.fiber (.var 1) (.var 0)) t ↔
      X (node i t) := eval_fiber _ _ _ rfl
  simp only [join,eval_union,eval_top,any,true_and,e,nextRow,eval_prod,
    eval_truth,eval_var,push,successor_eq,product_one,one]
  rfl

theorem series_eq : eval ρ series = rows finite := by
  apply Ty.ext
  · apply mu_least
    intro z h
    rcases (more_iff ..).mp h with d|⟨i,t,⟨n,k⟩,rfl⟩
    · exact ⟨0,d⟩
    · obtain ⟨rfl,rfl⟩ := node_eq.mp k
      exact ⟨n+1,rfl⟩
  · rintro _ ⟨n,rfl⟩
    apply (eval_mu ..).mpr
    intro X c
    induction n with
    | zero => exact c _ ((more_iff ..).mpr (.inl rfl))
    | succ i ih => exact c _ ((more_iff ..).mpr (.inr ⟨_,_,ih,rfl⟩))

theorem term_eq : eval ρ term = one fan := by
  rw [term,eval_prod,eval_box,series_eq,boxed (rows_small _).witness,tag,eval_lit,product_one]
  rfl

theorem typed : eval ρ term ⊑ eval ρ tree := by
  rw [tree_eq,term_eq,one_le]; exact fan_in

theorem escapes (n) : ¬eval ρ term ⊑ approx n := by
  rw [term_eq,one_le]; exact no_finite n

end ProofSTT.Foundation.Universe.W.Fan
