import ProofSTT.Foundation.Hierarchy.Truth.Code
import ProofSTT.Foundation.Arithmetic

/-!
Serialize finite trees built from [] and pairs, including the codes of
the minimal fragment. Both directions use the same definable relation.
The graph of the serialization algorithm is itself a positive recursive
type in the minimal fragment.
-/
namespace ProofSTT.Foundation
open Ty

theorem T.variance_free {t : T} {n} (s : t.scopedAt n) (p : Bool) : t.variance n p := by
  induction t generalizing n p <;>
    simp only [scopedAt,variance,Bool.and_eq_true,decide_eq_true_eq] at s ⊢
  case var i => simp [Nat.ne_of_lt s]
  all_goals first | rfl | (try constructor) <;> solve_by_elim [And.left,And.right]

namespace Hierarchy.Truth
open Algebra.Upper (pack pack_eq tuple nv)
open Algebra.Arithmetic (Num Subst NumbersMatch)

inductive Serial : Val → Nat → Prop where
  | nil : Serial .nil 0
  | pair {x y i j} : Serial x i → Serial y j → Serial (.cons x y) (pack i j + 1)

namespace Serial

theorem unique {v i j} (p : Serial v i) (q : Serial v j) : i = j := by
  induction p generalizing j with
  | nil => cases q; rfl
  | pair a b l r =>
    cases q with
    | pair u v => rw [l u,r v]

theorem injective {v w i} (p : Serial v i) (q : Serial w i) : v = w := by
  induction p generalizing w with
  | nil => cases q; rfl
  | @pair x y i j a b l r =>
    generalize h : pack i j + 1 = k at q
    cases q with
    | nil => contradiction
    | pair u v =>
      obtain ⟨rfl,rfl⟩ := pack_eq.mp (Nat.succ.inj h)
      rw [l u,r v]

theorem numeral (n : Nat) : ∃ k, Serial (T.encode n) k := by
  induction n with
  | zero => exact ⟨_,.nil⟩
  | succ n ih => obtain ⟨_,p⟩ := ih; exact ⟨_,.pair .nil p⟩

theorem wrapped (tag : Nat) {x : Val} (k : ∃ n, Serial x n) : ∃ n, Serial (unary tag x) n := by
  obtain ⟨_,p⟩ := numeral tag
  obtain ⟨_,q⟩ := k
  exact ⟨_,.pair p q⟩

theorem of_minimal {t : T} (h : t.minimal) : ∃ n, Serial (code t) n := by
  induction t with
  | bot => exact wrapped _ ⟨_,.nil⟩
  | lit v => cases v <;> first | contradiction | exact wrapped _ ⟨_,.nil⟩
  | var i => exact wrapped _ (numeral i)
  | neg _ ih | all _ ih => exact wrapped _ (ih h)
  | arr _ _ _ _ => contradiction
  | join _ _ l r | meet _ _ l r | prod _ _ l r | iUnion _ _ l r =>
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨_,u⟩ := l p
    obtain ⟨_,v⟩ := r q
    exact wrapped _ ⟨_,.pair u v⟩

end Serial

namespace Serialization

def args : Subst
  | 0 => (Algebra.T.var 0).second
  | _+1 => (Algebra.T.var 1).second

theorem bare (n) : (args n).bare := by cases n <;> rfl
theorem args_scope (n) : (args n).scopedAt 2 := by cases n <;> rfl

def count : Num := .succ (tuple (nv 1) (nv 0))
def next := Upper.erase (count.compile args)
def entry (x : Val) (n : Nat) := Val.cons x (Algebra.T.encode n)
def combine := T.prod (.prod (T.fst (.var 1)) (T.fst (.var 0))) next
def body := T.join (.prod .nil .nil) (.iUnion (.var 0) (.iUnion (.var 1) combine))
def relation := body.mu

theorem combine_scoped : combine.scopedAt 2 :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Upper.erase_scope (count.scoped args_scope)⟩

theorem positive : body.positive := by
  exact Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
    ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,T.variance_free combine_scoped true⟩⟩⟩

theorem closed : relation.scopedAt 0 := by
  apply T.scoped_mu
  exact Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
    ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,T.weaken combine_scoped (by decide)⟩⟩⟩

theorem minimal : relation.minimal := by
  have v : next.minimal := Upper.minimal (count.bare bare)
  have w : combine.minimal := Bool.and_eq_true_iff.mpr ⟨rfl,v⟩
  have u : body.minimal := Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
    ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,w⟩⟩⟩
  simp [relation,T.mu,T.guard,T.whenTrue,T.top,T.up,T.rename,T.inc,T.diff,T.notP,
    T.squash,T.truth,T.nil,T.minimal,u]

def ctx (ρ : Model) (x y : Val) : Model := push (one y) (push (one x) ρ)

theorem next_den (ρ : Model) (x y : Val) (i j : Nat) :
    next.den (ctx ρ (entry x i) (entry y j)) = one (Algebra.T.encode (pack i j + 1)) := by
  let ν := fun k : Nat => if k = 0 then j else i
  have h : NumbersMatch (ctx ρ (entry x i) (entry y j)) ν args := by
    intro n; cases n with
    | zero => exact Algebra.Program.proj_snd (t := .var 0) (a := y) rfl
    | succ n => exact Algebra.Program.proj_snd (t := .var 1) (a := x) rfl
  rw [next,T.den,Upper.erase_den _ _ (count.bare bare),count.correct h]
  rfl

theorem combine_den (ρ : Model) (x y : Val) (i j : Nat) :
    combine.den (ctx ρ (entry x i) (entry y j)) = one (entry (.cons x y) (pack i j + 1)) := by
  let σ := ctx ρ (entry x i) (entry y j)
  have l : (T.fst (.var 1)).den σ = one x := T.fst_beta _ (Y := Algebra.T.encode i) rfl
  have r : (T.fst (.var 0)).den σ = one y := T.fst_beta _ (Y := Algebra.T.encode j) rfl
  change pair (pair ((T.fst (.var 1)).den σ) ((T.fst (.var 0)).den σ)) (next.den (ctx _ _ _)) = _
  rw [l,r,next_den,T.pair_one,T.pair_one]; rfl

theorem layer (ρ : Model) (X : VTy) (v : Val) :
    body.den (push X ρ) v ↔ v = entry .nil 0 ∨
      ∃ x, X x ∧ ∃ y, X y ∧ combine.den (ctx (push X ρ) x y) v := by
  rw [body,T.den,T.eval_join]
  have z : T.eval ordinary (push X ρ) (.prod .nil .nil) = one (entry .nil 0) := T.pair_one ..
  rw [z]; rfl

def spec : VTy := fun v => ∃ x n, v = entry x n ∧ Serial x n

theorem exact_graph (ρ : Model) : relation.den ρ = spec := by
  apply Ty.ext
  · intro v m
    apply (T.den_mu ρ body v).mp m spec
    intro z h
    rcases (layer ..).mp h with rfl|⟨_,⟨x,i,rfl,p⟩,_,⟨y,j,rfl,q⟩,u⟩
    · exact ⟨_,_,rfl,.nil⟩
    · rw [combine_den] at u
      exact ⟨_,_,u,.pair p q⟩
  · rintro _ ⟨x,n,rfl,p⟩
    rw [relation,T.den_mu]
    intro X h
    induction p with
    | nil => exact h _ ((layer ..).mpr (.inl rfl))
    | @pair x y i j p q l r =>
      apply h
      rw [layer]
      exact .inr ⟨_,l,_,r,by rw [combine_den]; rfl⟩

theorem entry_iff (ρ : Model) (v : Val) (n : Nat) :
    relation.den ρ (entry v n) ↔ Serial v n := by
  rw [exact_graph]
  constructor
  · rintro ⟨x,m,e,k⟩
    obtain ⟨rfl,t⟩ := Val.cons.inj e
    exact (Algebra.Vector.injective t).symm ▸ k
  · exact fun h => ⟨_,_,rfl,h⟩

end Serialization
end Hierarchy.Truth
end ProofSTT.Foundation
