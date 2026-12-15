import ProofSTT.Foundation.Universe.Strata.Domain

/-!
For a least universe, trim away names with elements outside the
finite pair closure of runtime leaves and names. The trimmed part
is closed and still contains the seeds at every canonical stage.
-/
namespace ProofSTT.Foundation.Universe.Strata
open Ty
universe u

variable {A U V : Subset.{u}} {x y : Obj.{u}}

inductive Hull (U : Subset.{u}) : Subset.{u} where
  | leaf (a : Val) (h : Omega.leaf a) : Hull U (atom a h)
  | name {z : Obj.{u}} (p : U z) : Hull U z
  | pair {x y : Obj.{u}} (l : Hull U x) (r : Hull U y) : Hull U (node x y)

theorem Hull.runtime (U : Subset.{u}) (v : Val) : Hull U (Universe.runtime v) := by
  cases v with
  | cons a b => exact .pair (runtime U a) (runtime U b)
  | _ => exact .leaf _ _

theorem Hull.unpack (c : Closed U) (t : Hull U (node x y)) : Hull U x ∧ Hull U y := by
  generalize e : node x y = z at t
  cases t with
  | leaf => exact (node_atom e).elim
  | name p =>
    obtain ⟨_,h⟩ := c.names _ p
    exact (box_node (e.symm ▸ h)).elim
  | pair l r => obtain ⟨rfl,rfl⟩ := node_eq.mp e; exact ⟨l,r⟩

theorem Hull.recognize (t : Hull U x) (p : codes x) : U x := by
  obtain ⟨_,h⟩ := p
  cases t with
  | leaf => exact (box_atom h).elim
  | pair => exact (box_node h).elim
  | name a => exact a

theorem Hull.inside (c : Closed U) : Hull U ⊑ domain U := by
  intro z p
  induction p with
  | leaf v h => rw [atom_runtime]; exact all_runtime c _
  | name p => exact code c p
  | pair _ _ l r => exact paired c l r

theorem Hull.mono (e : U ⊑ V) : Hull U ⊑ Hull V := by
  intro z p
  induction p with
  | leaf v h => exact .leaf _ _
  | name p => exact .name (e _ p)
  | pair _ _ l r => exact .pair l r

def trim (U : Subset.{u}) : Subset.{u} := fun z => U z ∧ contents z ⊑ Hull U

theorem trim_iff : InU (trim U) A ↔ InU U A ∧ A ⊑ Hull U := by
  constructor
  · rintro ⟨_,p,h,t⟩; rw [contents_eq p] at t; exact ⟨⟨_,p,h⟩,t⟩
  · rintro ⟨⟨_,p,h⟩,t⟩; exact ⟨_,p,h,by rw [contents_eq p]; exact t⟩

theorem trimmed (c : Closed U) : Closed (trim U) where
  names := fun x h => c.names x h.1
  base := trim_iff.mpr ⟨c.base,by rintro _ ⟨v,_,rfl⟩; exact .runtime _ v⟩
  down h e := by
    obtain ⟨p,q⟩ := trim_iff.mp h
    exact trim_iff.mpr ⟨c.down p e,Ty.trans e q⟩
  prod h k := by
    obtain ⟨p,q⟩ := trim_iff.mp h
    obtain ⟨s,t⟩ := trim_iff.mp k
    exact trim_iff.mpr ⟨c.prod p s,by
      rintro _ ⟨x,y,rfl,l,r⟩; exact .pair (q _ l) (t _ r)⟩
  pow h := by
    have p := (trim_iff.mp h).1
    exact trim_iff.mpr ⟨c.pow p,fun x k => .name (c.lower p x k)⟩
  union h k := by
    have p := (trim_iff.mp h).1
    apply trim_iff.mpr
    refine ⟨c.union p (fun x t => (trim_iff.mp (k x t)).1),?_⟩
    rintro z ⟨x,a,m⟩; exact (trim_iff.mp (k x a)).2 _ m

theorem trim_domain (k : U ⊑ trim U) : domain U ⊑ Hull U :=
  fun _ t => (trim_iff.mp (InU.mono t k)).2 _ rfl

theorem Hereditary.hull (c : Hereditary U) : domain U ⊑ Hull U := by
  intro z p
  induction z using structural with
  | l a h => exact .leaf a h
  | p a b l r => exact .pair (l (c.unpack p).1) (r (c.unpack p).2)
  | g I f => exact .name (c.recognize p ⟨_,isGroup _⟩)

theorem generated {S : Subset.{u}} (p : S ⊑ codes)
    (h : ∀ x, S x → contents x ⊑ Hull (least S)) : Hereditary (least S) := by
  have c := least_closed p
  have t := least_le (trimmed c) (S := S) (fun x k => ⟨seed _ x k,h x k⟩)
  refine ⟨c,fun k => ?_,fun k q => Hull.recognize (trim_domain t _ k) q⟩
  obtain ⟨l,r⟩ := Hull.unpack c (trim_domain t _ k)
  exact ⟨Hull.inside c _ l,Hull.inside c _ r⟩

def successor (U : Subset.{u}) := least (U ⋓ boxes U)

theorem below_next (U : Subset.{u}) : U ⊑ successor U := fun _ h => seed _ _ (.inl h)

theorem Hereditary.successor (c : Hereditary U) : Hereditary (Strata.successor U) := by
  apply generated (fun _ k => k.elim (c.names _) (fun q => ⟨_,q⟩))
  rintro x (p|h)
  · exact Ty.trans (c.descend (code c.toClosed p))
      (Ty.trans c.hull (Hull.mono (below_next _)))
  · rw [contents_eq h]
    exact fun _ t => .name (below_next _ _ t)

theorem hereditary (i : Nat) : Hereditary.{u} (stage i) := by
  induction i with
  | zero => exact generated (S := Ty.empty) (fun _ k => k.elim) (fun _ k => k.elim)
  | succ i ih => exact ih.successor

end ProofSTT.Foundation.Universe.Strata
