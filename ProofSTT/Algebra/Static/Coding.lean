import ProofSTT.Algebra.Static.Enumeration
import ProofSTT.Algebra.Vector

/-!
Static values have finite tree codes in the richer algebra. The formation
and subvalue conditions below use only pairs, literal tests, implication
and quantification over values and sets. Relations on pairs provide names
for subsets of a finite support.
-/
namespace ProofSTT.Algebra.Static.Coding
open Ty

abbrev cell := Val.cons
abbrev tag (s : String) := cell (.atom s)
abbrev node (s : String) (x y : Val) := tag s (cell x y)
abbrev label (s : String) := T.encode (Upper.string s)
abbrev more (i o g : Val) := cell (cell i o) g

mutual
  def value : Value → Val
    | .nil => .nil
    | .observer => .atom "observer"
    | .atom a => tag "atom" (label a)
    | .pair x y => node "pair" (value x) (value y)
    | .graph g => tag "graph" (edges g)
  def point : Endpt → Val
    | .marker => .nil
    | .val x => cell .nil (value x)
  def edges : Edges → Val
    | .nil => .nil
    | .add i o g => more (point i) (point o) (edges g)
end

@[simp] theorem label_eq {x y : String} : label x = label y ↔ x = y :=
  ⟨fun h => Upper.string_inj (Vector.injective h),congrArg _⟩

mutual
  theorem value_inj {x y : Value} (h : value x = value y) : x = y := by
    cases x <;> cases y <;> simp [value,node,tag,cell] at h <;> try rfl
    · exact congrArg Value.atom h
    · rw [value_inj h.1,value_inj h.2]
    · exact congrArg Value.graph (edges_inj h)
  theorem point_inj {x y : Endpt} (h : point x = point y) : x = y := by
    cases x <;> cases y <;> simp [point,cell] at h <;> try rfl
    exact congrArg Endpt.val (value_inj h)
  theorem edges_inj {x y : Edges} (h : edges x = edges y) : x = y := by
    cases x <;> cases y <;> simp [edges,more,cell] at h <;> try rfl
    rw [point_inj h.1.1,point_inj h.1.2,edges_inj h.2]
end

@[simp] theorem value_eq {x y : Value} : value x = value y ↔ x = y :=
  ⟨value_inj,congrArg _⟩

def endpoint (S : SetV) (i : Val) := i = .nil ∨ ∃ x, i = cell .nil x ∧ S x
def chain (P : Val → Val → Prop) (g : Val) :=
  ∀ C : SetV, C .nil → (∀ i o t, P i o → C t → C (more i o t)) → C g

theorem chain_nil (P) : chain P .nil := fun _ h _ => h

theorem chain_more (P) (i o t) : chain P (more i o t) ↔ P i o ∧ chain P t := by
  constructor
  · intro h
    let C : SetV := fun x => x = .nil ∨ ∃ i o t, x = more i o t ∧ P i o ∧ chain P t
    have sound {x} (m : C x) : chain P x := by
      rcases m with rfl | ⟨a,b,c,rfl,p,q⟩
      · exact chain_nil _
      · exact fun _ n k => k _ _ _ p (q _ n k)
    have m := h C (.inl rfl) (fun a b c p q => .inr ⟨a,b,c,rfl,p,sound q⟩)
    rcases m with eq | ⟨a,b,c,eq,p,q⟩
    · contradiction
    · cases eq; exact ⟨p,q⟩
  · exact fun ⟨p,q⟩ _ n k => k _ _ _ p (q _ n k)

def domain (x : Val) :=
  ∀ S : SetV, S .nil → S (.atom "observer") →
    (∀ a, (∃ n, a = T.encode n) → S (tag "atom" a)) →
    (∀ a b, S a → S b → S (node "pair" a b)) →
    (∀ g, chain (fun i o => endpoint S i ∧ endpoint S o) g → S (tag "graph" g)) → S x

theorem endpoint_iff (S : SetV) (i : Endpt) :
    endpoint S (point i) ↔ ∀ x ∈ i.values, S (value x) := by
  cases i <;> simp [endpoint,point,cell,Endpt.values]

theorem chain_iff (S : SetV) (g : Edges) :
    chain (fun i o => endpoint S i ∧ endpoint S o) (edges g) ↔
      ∀ x ∈ g.values, S (value x) := by
  cases g with
  | nil => exact ⟨by simp [Edges.values],fun _ => chain_nil _⟩
  | add i o g =>
    rw [edges,chain_more,endpoint_iff,endpoint_iff,chain_iff]
    simp only [Edges.values,List.mem_append]
    constructor
    · exact fun ⟨⟨a,b⟩,c⟩ x h => h.elim (fun m => m.elim (a x) (b x)) (c x)
    · exact fun h => ⟨⟨fun x m => h x (.inl (.inl m)),fun x m => h x (.inl (.inr m))⟩,
        fun x m => h x (.inr m)⟩

theorem domain_value (v : Value) : domain (value v) := by
  induction k : rank v using Nat.strongRecOn generalizing v with
  | ind n ih =>
    intro S nil obs atom pair graph
    have small (x) (m : x ∈ children v) : S (value x) :=
      ih (rank x) (k ▸ smaller m) x rfl S nil obs atom pair graph
    cases v with
    | nil => exact nil
    | observer => exact obs
    | atom a => exact atom _ ⟨_,rfl⟩
    | pair x y => exact pair _ _ (small x (.head _)) (small y (.tail _ (.head _)))
    | graph g => exact graph _ ((chain_iff _ _).mpr small)

theorem domain_iff (x : Val) : domain x ↔ ∃ v, x = value v := by
  constructor
  · intro h
    let S : SetV := fun x => ∃ v, x = value v
    apply h S ⟨.nil,rfl⟩ ⟨.observer,rfl⟩
    · rintro _ ⟨n,rfl⟩
      obtain ⟨s,rfl⟩ := Upper.string_onto n
      exact ⟨.atom s,rfl⟩
    · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨.pair a b,rfl⟩
    · intro g p
      have ep {i} (m : endpoint S i) : ∃ e, i = point e := by
        rcases m with rfl|⟨_,rfl,x,rfl⟩
        · exact ⟨.marker,rfl⟩
        · exact ⟨.val x,rfl⟩
      have k : ∃ r, g = edges r := by
        apply p (fun y => ∃ r, y = edges r) ⟨.nil,rfl⟩
        rintro i o _ ⟨u,v⟩ ⟨r,rfl⟩
        obtain ⟨i,rfl⟩ := ep u
        obtain ⟨o,rfl⟩ := ep v
        exact ⟨.add i o r,rfl⟩
      obtain ⟨r,rfl⟩ := k
      exact ⟨.graph r,rfl⟩
  · rintro ⟨v,rfl⟩
    exact domain_value _

def stable (W : SetV) :=
  (∀ a b, W (node "pair" a b) → W a ∧ W b) ∧
  (∀ g, W (tag "graph" g) → chain (fun i o => endpoint W i ∧ endpoint W o) g)

def world (v : Val) (W : SetV) :=
  W v ∧ stable W ∧ ∀ S, S v → stable S → W ⊑ S

def within (s : List Value) : SetV := fun x => ∃ v ∈ s, x = value v

theorem within_iff (s : List Value) (x : Value) : within s (value x) ↔ x ∈ s := by
  simp [within]

theorem stable_iff (W : SetV) (h : ∀ x, W x → domain x) :
    stable W ↔ ∀ v, W (value v) → ∀ x ∈ children v, W (value x) := by
  constructor
  · rintro ⟨p,q⟩ v m x u
    cases v with
    | pair a b =>
      simp [children] at u
      rcases u with rfl | rfl
      · exact (p _ _ m).1
      · exact (p _ _ m).2
    | graph g => exact (chain_iff _ g).mp (q _ m) x u
    | _ => contradiction
  · intro f
    constructor
    · intro a b m
      obtain ⟨v,e⟩ := (domain_iff _).mp (h _ m)
      cases v <;> simp [value,node,tag,cell] at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨f (.pair ..) m _ (.head _),f (.pair ..) m _ (.tail _ (.head _))⟩
    · intro g m
      obtain ⟨v,e⟩ := (domain_iff _).mp (h _ m)
      cases v <;> simp [value,node,tag,cell] at e
      subst g
      exact (chain_iff _ _).mpr (f (.graph _) m)

theorem stable_below {W : SetV} (h : stable W) (v) (m : W (value v)) (n) :
    ∀ x ∈ hull n v, W (value x) := by
  induction n generalizing v with
  | zero => simp [hull,m]
  | succ n ih =>
    intro x u
    simp only [hull,List.mem_cons,List.mem_flatMap] at u
    rcases u with rfl | ⟨y,e,w⟩
    · exact m
    apply ih y _ x w
    cases v with
    | pair a b =>
      simp [children] at e
      rcases e with rfl | rfl
      · exact (h.1 _ _ m).1
      · exact (h.1 _ _ m).2
    | graph g => exact (chain_iff _ g).mp (h.2 _ m) y e
    | _ => contradiction

theorem concrete (v : Value) : world (value v) (within (support v)) := by
  refine ⟨(within_iff _ _).mpr (member _),?_,?_⟩
  · apply (stable_iff _ (by rintro _ ⟨u,_,rfl⟩; exact domain_value _)).mpr
    simp only [within_iff]
    exact closed _
  · rintro S h s _ ⟨x,m,rfl⟩
    exact stable_below s v h _ x (mem_support.mp m)

theorem world_eq {W : SetV} {v} (h : world (value v) W) : W = within (support v) :=
  Ty.ext (h.2.2 _ (concrete v).1 (concrete v).2.1) ((concrete v).2.2 _ h.1 h.2.1)

end ProofSTT.Algebra.Static.Coding
