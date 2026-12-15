import ProofSTT.Foundation.Omega.Ladder
import ProofSTT.Foundation.Hierarchy.Rank.Code

/-!
A single subset of the limit domain can tabulate the semantics of
every finite-rank expression. Entries are triples of a mixed stack, a
runtime syntax tree, and a result. Only a stack entry has to be boxed,
and each such entry comes from a finite rank.
-/
namespace ProofSTT.Foundation.Omega
open Ty Term
open Hierarchy (Domain SetAt)
open Hierarchy.Rank (parse code)
open Hierarchy.Truth (unary binary)

def start := runtime Val.nil
def cons {i} (X : SetAt i) (e : Obj) := Obj.pair (.box i X) e

def lookup : Obj → Env
  | .pair x e => push (contents x) (lookup e)
  | _ => emptyEnv

theorem lookup_start : lookup start = emptyEnv := rfl
theorem lookup_cons {i} (X : SetAt i) (e : Obj) :
    lookup (cons X e) = push (spread X) (lookup e) := rfl

inductive Stack : Obj → Prop where
  | start : Stack start
  | cons {i} {e} (X : SetAt i) : Stack e → Stack (cons X e)

def get (R : Subset) (e : Obj) (c : Val) : Subset := fun x => R (.pair e (.pair (runtime c) x))

def semantic : Subset := fun v =>
  ∃ e c x, v = .pair e (.pair (runtime c) x) ∧ eval (lookup e) (translate (parse c)) x

theorem semantic_get (e c) : get semantic e c = eval (lookup e) (translate (parse c)) := by
  funext x; apply propext
  constructor
  · rintro ⟨e',c',x',h,k⟩
    obtain ⟨rfl,q⟩ := Obj.pair.inj h
    obtain ⟨m,rfl⟩ := Obj.pair.inj q
    rwa [runtime_inj m]
  · exact fun h => ⟨e,c,x,rfl,h⟩

def Initial (R : Subset) := ∀ c, get R start (unary 2 c) = empty

def Basic (R : Subset) (e : Obj) :=
  get R e (unary 0 .nil) = empty ∧
  (∀ c, get R e (unary 1 c) = one (runtime c) ∧
    get R e (unary 3 c) = ∼ₜ get R e c ∧ get R e (unary 10 c) = boxes (get R e c)) ∧
  ∀ c d, get R e (binary 5 c d) = get R e c ⋓ get R e d ∧
    get R e (binary 6 c d) = get R e c ⋒ get R e d ∧
    get R e (binary 7 c d) = product (get R e c) (get R e d) ∧
    get R e (binary 8 c d) = arrow (get R e c) (get R e d)

def Variables (R : Subset) (e : Obj) (j : Nat) :=
  ∀ X : SetAt j, get R (cons X e) (unary 2 .nil) = spread X ∧
    ∀ c, get R (cons X e) (unary 2 (.cons .nil c)) = get R e (unary 2 c)

def Binders (R : Subset) (e : Obj) (j : Nat) :=
  (∀ c, get R e (binary 4 (T.encode j) c) =
    fun x => ∀ X : SetAt j, get R (cons X e) c x) ∧
  ∀ c d, get R e (binary 9 (T.encode j) (.cons c d)) =
    fun x => ∃ v : Domain j, get R e c (embed j v) ∧ get R (cons (i := j) (one v) e) d x

structure Correct (R : Subset) : Prop where
  init : Initial R
  basic : ∀ e, Basic R e
  vars : ∀ e j, Variables R e j
  binders : ∀ e j, Binders R e j

theorem exists_correct : Correct semantic := by
  constructor
  · intro c; rw [semantic_get]; rfl
  · intro e; refine ⟨?_,?_,?_⟩
    · rw [semantic_get]; rfl
    · intro c; simp only [semantic_get]; exact ⟨rfl,rfl,rfl⟩
    · intro c d; simp only [semantic_get]; exact ⟨rfl,rfl,rfl,rfl⟩
  · intro e j X; constructor
    · rw [semantic_get,lookup_cons]; rfl
    · intro c; rw [semantic_get,lookup_cons,semantic_get]; rfl
  · intro e j; constructor
    · intro c
      simp only [semantic_get,lookup_cons,binary,unary,parse,Hierarchy.Truth.index_encode,translate]
      exact funext fun _ => propext (eval_forSets (region_eq _ _) ..)
    · intro c d
      simp only [semantic_get,lookup_cons,binary,unary,parse,Hierarchy.Truth.index_encode,translate]
      exact funext fun _ => propext (eval_forValues (region_eq _ _) ..)

variable {R : Subset} (w : Correct R)
include w

theorem Correct.variable {e} (s : Stack e) (l : Nat) :
    get R e (unary 2 (T.encode l)) = lookup e l := by
  induction s generalizing l with
  | start => exact w.init _
  | @cons i e X _ ih =>
    cases l with
    | zero => exact (w.vars e i X).1
    | succ l => exact ((w.vars e i X).2 _).trans (ih l)

/-- Agreement simultaneously at every output rank. Even raw terms
with unbound variables use the same empty default as the finite semantics. -/
theorem Correct.agrees (t : Hierarchy.Term) {e} (st : Stack e) :
    get R e (code t) = eval (lookup e) (translate t) := by
  induction t generalizing e with
  | bot => exact (w.basic e).1
  | lit v => exact ((w.basic e).2.1 v).1
  | var l => exact w.variable st l
  | neg a ih => rw [code,((w.basic e).2.1 _).2.1,ih st]; rfl
  | box a ih => rw [code,((w.basic e).2.1 _).2.2,ih st]; rfl
  | join a b l r => rw [code,((w.basic e).2.2 _ _).1,l st,r st]; rfl
  | meet a b l r => rw [code,((w.basic e).2.2 _ _).2.1,l st,r st]; rfl
  | prod a b l r => rw [code,((w.basic e).2.2 _ _).2.2.1,l st,r st]; rfl
  | arr a b l r => rw [code,((w.basic e).2.2 _ _).2.2.2,l st,r st]; rfl
  | all j b ih =>
    rw [code,(w.binders e j).1,translate]
    funext x; apply propext
    rw [eval_forSets (region_eq _ _)]
    apply forall_congr'; intro X
    rw [ih (.cons X st),lookup_cons]
  | iUnion j a b l r =>
    rw [code,(w.binders e j).2,l st,translate]
    funext x; apply propext
    rw [eval_forValues (region_eq _ _)]
    apply exists_congr; intro v
    rw [r (.cons (i := j) (one v) st),lookup_cons]

end ProofSTT.Foundation.Omega
