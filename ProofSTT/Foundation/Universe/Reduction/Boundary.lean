import ProofSTT.Foundation.Universe.Reduction.Eliminate

/-!
Arbitrary permutations of collection names extend through pairs.
Even the singleton of the empty collection has no expression in
the smaller grammar. This is compatible with the validity theorem.
-/
namespace ProofSTT.Foundation.Universe.Reduction
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Reduction (plain base)
universe u

noncomputable def act (f : Endo.{u}) : Shape.{u} → Obj.{u}
  | .leaf v h => atom v h
  | .pair a b => node (act f a) (act f b)
  | .family _ s => f (group (name ∘ s))

theorem act_congr (f : Endo.{u}) {a b} (e : Shape.same a b) : act f a = act f b := by
  induction a generalizing b with
  | leaf => cases b <;> try contradiction
            exact name_eq.mpr e
  | pair a w p q =>
    cases b <;> try contradiction
    exact node_eq.mpr ⟨p e.1,q e.2⟩
  | family I s =>
    cases b with
    | family J t =>
      have h := name_eq.mpr e
      rw [name_family,name_family] at h
      exact congrArg f h
    | _ => contradiction

noncomputable def extend (f : Endo.{u}) (x) := act f (rep x)

theorem extend_name (f : Endo.{u}) (s) : extend f (name s) = act f s :=
  act_congr f (rep_name _)

theorem extend_pair (f : Endo.{u}) (x y) :
    extend f (node x y) = node (extend f x) (extend f y) := extend_name _ _

theorem extend_group (f : Endo.{u}) {I} (g : I → Obj.{u}) :
    extend f (group g) = f (group g) := by
  rw [group,extend_name,act]
  have e : name ∘ (rep ∘ g) = g := funext fun _ => name_rep _
  rw [e]; rfl

theorem extend_code (f : Endo.{u}) {x} (h : codes x) : extend f x = f x := by
  obtain ⟨_,_,g,_,rfl⟩ := h; exact extend_group f g

theorem extend_runtime (f : Endo.{u}) (v : Val) :
    extend f (runtime v) = runtime v := by
  cases v with
  | cons a b => rw [runtime,extend_pair,extend_runtime f a,extend_runtime f b]
  | _ => exact extend_name f _

theorem extend_symmetry (f : Endo.{u}) (h : ∀ x, codes x → codes (f x))
    (k : ∀ x, f (f x) = x) : Symmetry (extend f) := by
  have inv (x : Obj.{u}) : extend f (extend f x) = x := by
    induction x using structural with
    | l v t => rw [atom_runtime,extend_runtime,extend_runtime]
    | p a b l r => rw [extend_pair,extend_pair,l,r]
    | g I g =>
      rw [extend_group,extend_code f (h _ ⟨_,isGroup _⟩),k]
  exact ⟨fun _ _ e => by simpa only [inv] using congrArg (extend f) e,
    fun x => ⟨_,inv x⟩,extend_runtime f,extend_pair f⟩

open Classical in
noncomputable def swap (x y : Obj.{u}) : Endo.{u} := fun z =>
  if z = x then y else if z = y then x else z

theorem swap_symmetry {x y : Obj.{u}} (p : codes x) (q : codes y) :
    Symmetry (extend (swap x y)) := by
  apply extend_symmetry
  · intro z k; unfold swap; split <;> first | assumption | split <;> assumption
  · intro z
    by_cases h : z = x
    · subst z; by_cases e : y = x <;> simp [swap,e]
    · by_cases e : z = y
      · subst z; simp [swap,h]
      · simp [swap,h,e]

theorem no_single_code {x : Obj.{u}} (p : codes x) {t : Term} (h : plain t) :
    eval emptyEnv t ≠ one x := by
  let k := (IsSmall.point x).witness
  have q : codes (IsSmall.point x).code := ⟨_,k⟩
  intro d
  have e := symmetry (swap_symmetry p q) emptyEnv h
  rw [adjust_empty,d] at e
  have v : extend (swap x (IsSmall.point x).code) x = x := (congrFun e x).mpr rfl
  rw [extend_code _ p] at v
  exact no_containment k (by simpa only [one,swap,ite_true] using v)

theorem no_box {t : Term} (h : plain t) :
    eval emptyEnv.{u} t ≠ eval emptyEnv (.box .bot) := by
  rw [eval_box,eval_bot,boxed IsSmall.bot.witness]
  exact no_single_code ⟨_,IsSmall.bot.witness⟩ h

end ProofSTT.Foundation.Universe.Reduction
