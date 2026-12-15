import ProofSTT.Foundation.Universe.Limit.Translate
import ProofSTT.Foundation.Omega.Ceiling

/-!
Each entry of a finite stack can name an arbitrary subset of Ω, even
one crossing all finite ranks. Outside the represented stacks, lookup
has an innocuous default so equations can range over all objects.
-/
namespace ProofSTT.Foundation.Universe.Limit
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Hierarchy (Domain SetAt Tier)
universe u

noncomputable section

def start := runtime.{u} Val.nil
def codeOf (X : Omega.Subset) := (follows.{u} send X).code
def cons (X : Omega.Subset) (s : Obj.{u}) := node (codeOf X) s

inductive Stack : Obj.{u} → Prop
  | start : Stack start
  | cons {s} (X : Omega.Subset) : Stack s → Stack (cons X s)

def Pair (s : Obj.{u}) (p : Obj.{u} × Obj.{u}) := s = node p.1 p.2
open Classical in
def parts (s : Obj.{u}) : Obj.{u} × Obj.{u} :=
  if h : ∃ p, Pair s p then Classical.choose h else (start,start)

theorem parts_pair (x y : Obj.{u}) : parts (node x y) = (x,y) := by
  have t : ∃ p, Pair (node x y) p := ⟨(x,y),rfl⟩
  rw [parts,dite_eq_left t]
  have e := node_eq.mp (Classical.choose_spec t)
  exact Prod.ext e.1.symm e.2.symm

theorem parts_start : parts.{u} start = (start,start) := by
  unfold parts; apply dite_eq_right
  rintro ⟨_,e⟩; exact atom_node e

def lookup (s : Obj.{u}) : Omega.Env
  | 0 => lower (contents (parts s).1)
  | n+1 => lookup (parts s).2 n

theorem lookup_start : lookup.{u} start = Omega.emptyEnv := by
  funext i; induction i with
  | zero =>
    rw [lookup,parts_start]
    exact congrArg lower (contents_atom .nil trivial)
  | succ i ih => rw [lookup,parts_start]; exact ih

theorem lookup_cons (X) (s : Obj.{u}) :
    lookup (cons X s) = Foundation.push X (lookup s) := by
  funext i; cases i with
  | zero =>
    rw [lookup,cons,parts_pair]
    change lower (contents (codeOf X)) = X
    rw [codeOf,IsSmall.decode]; exact lower_lift _
  | succ i => rw [lookup,cons,parts_pair]; rfl

theorem code_boxes (X) : boxes.{u} (lift X) (codeOf X) := (follows _ _).witness
theorem lift_one (x) : lift.{u} (one x) = one (send x) := by
  funext z; simp [lift,follow,one]

theorem powers {x : Obj.{u}} : power carrier x ↔ ∃ X, x = codeOf X := by
  constructor
  · rintro ⟨A,h,k⟩
    have d : lift (lower A) = A := (lift_lower A).trans
      (Ty.ext (fun _ m => m.2) (fun _ m => ⟨h _ m,m⟩))
    exact ⟨lower A,box_unique k ((congrFun (congrArg boxes d) _).mp (code_boxes _))⟩
  · rintro ⟨X,rfl⟩; exact ⟨_,lift_into X,code_boxes X⟩

def parse (c : Val) := Omega.Ceiling.eraseRank (Hierarchy.Rank.parse c)
def code (t : Term) := Hierarchy.Rank.code (Omega.Ceiling.raw t)
@[simp] theorem parse_code (t) : parse (code t) = t := by simp [parse,code]

def get (R : Subset.{u}) (e : Obj.{u}) (c : Val) :=
  fun x => R (node e (node (runtime c) x))

def semantic : Subset.{u} := fun v =>
  ∃ e c x, v = node e (node (runtime c) x) ∧ lift (Term.eval (lookup e) (parse c)) x

theorem semantic_get (e : Obj.{u}) (c) :
    get semantic e c = lift (Term.eval (lookup e) (parse c)) := by
  funext x; apply propext
  constructor
  · rintro ⟨e',c',x',p,k⟩
    obtain ⟨rfl,q⟩ := node_eq.mp p
    obtain ⟨m,rfl⟩ := node_eq.mp q
    rwa [runtime_inj m]
  · exact fun h => ⟨e,c,x,rfl,h⟩

end
end ProofSTT.Foundation.Universe.Limit
