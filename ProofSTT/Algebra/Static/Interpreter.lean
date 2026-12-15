import ProofSTT.Algebra.Static.Tables

/-!
A single collection of equations for evaluating static expressions.
It has at least one solution on all raw codes. Every solution gives the
same result on well-formed codes, including under recursive binders.
-/
namespace ProofSTT.Algebra.Static.Coding
open Ty

def form : Form → Val
  | .bot => .atom "bot"
  | .nil => .atom "nil"
  | .observer => .atom "observer"
  | .atom a => tag "atom" (label a)
  | .var n => tag "var" (T.encode n)
  | .neg a => tag "neg" (form a)
  | .meet a b => node "meet" (form a) (form b)
  | .join a b => node "join" (form a) (form b)
  | .prod a b => node "prod" (form a) (form b)
  | .arr a b => node "arr" (form a) (form b)
  | .all b => tag "all" (form b)
  | .least b => tag "least" (form b)
  | .guarded b => tag "guarded" (form b)

theorem form_eq (a b : Form) : form a = form b ↔ a = b := by
  induction a generalizing b <;> cases b <;> simp [form,node,tag,cell, *]

def productTest (A B : SetV) (v : Val) :=
  ∃ x y, v = node "pair" x y ∧ A x ∧ B y

def edgeTest (A B : SetV) (i o : Val) :=
  endpoint A i → ∃ y, o = next y ∧ B y

def arrowTest (A B : SetV) (v : Val) :=
  ∃ g, v = tag "graph" g ∧ chain (edgeTest A B) g

def test (D : SetV) (e t : Val) : SetV := fun v => D (cell e (cell t v))
def body (D : SetV) (e b i : Val) := test D (cell i e) b

def equations (W R D : SetV) :=
  (∀ e v, ¬ test D e (.atom "bot") v) ∧
  (∀ e v, test D e (.atom "nil") v ↔ v = .nil) ∧
  (∀ e v, test D e (.atom "observer") v ↔ v = .atom "observer") ∧
  (∀ e v a, test D e (tag "atom" a) v ↔ v = tag "atom" a) ∧
  (∀ v i, ¬ test D .nil (tag "var" i) v) ∧
  (∀ e v i, test D (cell i e) (tag "var" .nil) v ↔ row R i v) ∧
  (∀ e v i j, test D (cell i e) (tag "var" (next j)) v ↔ test D e (tag "var" j) v) ∧
  (∀ e v a, test D e (tag "neg" a) v ↔ ¬ test D e a v) ∧
  (∀ e v a b, test D e (node "meet" a b) v ↔ test D e a v ∧ test D e b v) ∧
  (∀ e v a b, test D e (node "join" a b) v ↔ test D e a v ∨ test D e b v) ∧
  (∀ e v a b, test D e (node "prod" a b) v ↔ productTest (test D e a) (test D e b) v) ∧
  (∀ e v a b, test D e (node "arr" a b) v ↔ arrowTest (test D e a) (test D e b) v) ∧
  (∀ e v b, test D e (tag "all" b) v ↔ ∀ i, body D e b i v) ∧
  (∀ e v b, test D e (tag "least" b) v ↔ prefixed W R (body D e b) v) ∧
  (∀ e v b, test D e (tag "guarded" b) v ↔ approximate W R (body D e b) v)

private def lookup (R : SetV) : Val → Val → SetV
  | .cons i _, .nil => row R i
  | .cons _ e, .cons .nil j => lookup R e j
  | _, _ => empty

private def run (W R : SetV) : Val → Val → SetV
  | .atom "nil", _ => one .nil
  | .atom "observer", _ => one (.atom "observer")
  | .cons (.atom "atom") a, _ => one (tag "atom" a)
  | .cons (.atom "var") i, e => lookup R e i
  | .cons (.atom "neg") a, e => ∼ₜ (run W R a e)
  | .cons (.atom "meet") (.cons a b), e => run W R a e ⋒ run W R b e
  | .cons (.atom "join") (.cons a b), e => run W R a e ⋓ run W R b e
  | .cons (.atom "prod") (.cons a b), e => productTest (run W R a e) (run W R b e)
  | .cons (.atom "arr") (.cons a b), e => arrowTest (run W R a e) (run W R b e)
  | .cons (.atom "all") b, e => fun v => ∀ i, run W R b (cell i e) v
  | .cons (.atom "least") b, e => prefixed W R (fun i => run W R b (cell i e))
  | .cons (.atom "guarded") b, e => approximate W R (fun i => run W R b (cell i e))
  | _, _ => empty

private def full (W R : SetV) : SetV
  | .cons e (.cons t v) => run W R t e v
  | _ => False

theorem solved (W R : SetV) : ∃ D, equations W R D := by
  refine ⟨full W R,?_⟩
  unfold equations
  repeat' apply And.intro
  all_goals intros
  all_goals first | rfl | exact fun h => h

variable {s : List Value} {v : Value} {A B : SetV} {X Y : SetD}
def Correct (s : List Value) (A : SetV) (X : SetD) :=
  ∀ x ∈ s, A (value x) ↔ X x

theorem product_iff (a : Correct s A X) (b : Correct s B Y)
    (u : ∀ x ∈ children v, x ∈ s) :
    productTest A B (value v) ↔ product X Y v := by
  cases v <;> simp [productTest,product,value,node,tag,cell,and_assoc]
  exact and_congr (a _ (u _ (.head _))) (b _ (u _ (.tail _ (.head _))))

theorem edge_iff (a : Correct s A X) (b : Correct s B Y) (i o : Endpt)
    (h : ∀ x ∈ i.values ++ o.values, x ∈ s) :
    edgeTest A B (point i) (point o) ↔ (Graph.accepts X i.get → Graph.returns Y o.get) := by
  have l : endpoint A (point i) ↔ Graph.accepts X i.get := by
    cases i with
    | marker => simp [endpoint,point,Endpt.get,Graph.accepts]
    | val x =>
      rw [endpoint_iff]
      simpa [Endpt.values,Endpt.get,Graph.accepts] using
        a x (h x (List.mem_append.mpr (.inl (.head _))))
  have r : (∃ y, point o = next y ∧ B y) ↔ Graph.returns Y o.get := by
    cases o with
    | marker => simp [point,next,cell,Endpt.get,Graph.returns]
    | val x =>
      simpa [point,next,cell,Endpt.get,Graph.returns] using
        b x (h x (List.mem_append.mpr (.inr (.head _))))
  rw [edgeTest,l,r]

theorem graph_iff (a : Correct s A X) (b : Correct s B Y)
    (g : Edges) (u : ∀ x ∈ g.values, x ∈ s) :
    chain (edgeTest A B) (edges g) ↔ Graph.arrow X Y g.get := by
  cases g with
  | nil => exact ⟨fun _ => Graph.vacuous _ _,fun _ => chain_nil _⟩
  | add i o g =>
    rw [edges,chain_more,edge_iff a b _ _ (fun x m => u x (List.mem_append.mpr (.inl m))),
      graph_iff a b g (fun x m => u x (List.mem_append.mpr (.inr m)))]
    constructor
    · rintro ⟨f,k⟩ x y m
      rcases List.mem_cons.mp m with e|w
      · cases e; exact f
      · exact k _ _ w
    · exact fun h => ⟨h _ _ (.head _),fun _ _ m => h _ _ (.tail _ m)⟩

theorem arrow_iff (a : Correct s A X) (b : Correct s B Y)
    (u : ∀ x ∈ children v, x ∈ s) :
    arrowTest A B (value v) ↔ arrow X Y v := by
  cases v <;> simp [arrowTest,arrow,value,node,tag,cell]
  exact graph_iff a b _ u

variable {R D : SetV}

def Stack : Val → Prop
  | .nil => True
  | .cons _ e => Stack e
  | _ => False

theorem variable_iff {W} (d : equations W R D) (e : Val) (k : Stack e) (i : Nat) (x : Value) :
    test D e (form (.var i)) (value x) ↔ assignments R e i x := by
  obtain ⟨_,_,_,_,n,z,s,_⟩ := d
  induction i generalizing e with
  | zero =>
    cases e with
    | nil => exact ⟨fun h => (n _ _ h).elim,False.elim⟩
    | cons => exact z _ _ _
    | _ => contradiction
  | succ i ih =>
    cases e with
    | nil => exact ⟨fun h => (n _ _ h).elim,False.elim⟩
    | cons a e => exact (s e _ a (T.encode i)).trans (ih e k)
    | _ => contradiction

theorem correct (c : Closed s) (h : covers (within s) R) (d : equations (within s) R D)
    (e : Val) (k : Stack e) (t : Form) :
    Correct s (test D e (form t)) (t.den (assignments R e)) := by
  obtain ⟨bot,nil,obs,atom,_,_,_,neg,meet,join,prod,arr,all,least,guarded⟩ := id d
  induction t generalizing e with
  | bot => exact fun _ _ => ⟨fun m => (bot _ _ m).elim,False.elim⟩
  | nil => exact fun _ _ => (nil _ _).trans (value_eq (y := .nil))
  | observer => exact fun _ _ => (obs _ _).trans (value_eq (y := .observer))
  | atom a => exact fun _ _ => (atom _ _ _).trans (value_eq (y := .atom a))
  | var i => exact fun x _ => variable_iff d e k i x
  | neg a i => exact fun x m => (neg _ _ _).trans (not_congr (i e k x m))
  | meet a b i j => exact fun x m => (meet _ _ _ _).trans (and_congr (i e k x m) (j e k x m))
  | join a b i j => exact fun x m => (join _ _ _ _).trans (or_congr (i e k x m) (j e k x m))
  | prod a b i j => exact fun x m => (prod _ _ _ _).trans (product_iff (i e k) (j e k) (c x m))
  | arr a b i j => exact fun x m => (arr _ _ _ _).trans (arrow_iff (i e k) (j e k) (c x m))
  | all b i | least b i | guarded b i =>
    have u : Matches s R (body D e (form b)) (assignments R e) b :=
      fun j => i (cell j e) k
    intro x m
    first
      | exact (all e _ _).trans (forall_test c h u m)
      | exact (least e _ _).trans (pre_test c h u m)
      | exact (guarded e _ _).trans (approximation_test c h u m)

def recognizes (a b : Val) :=
  ∀ v, domain v → ∀ W, world v W → ∀ R, covers W R → ∀ D, equations W R D →
    test D .nil a v → test D .nil b v

abbrev Valid (a b : Form) := a.den (fun _ => empty) ⊑ b.den (fun _ => empty)

theorem recognizes_iff (a b : Form) : recognizes (form a) (form b) ↔ Valid a b := by
  constructor
  · intro h x m
    let W := within (support x)
    obtain ⟨D,d⟩ := solved W rows
    have r := correct (closed x) (rows_cover _) d .nil trivial
    exact (r b _ (member x)).mp (h _ (domain_value x) W (concrete x) rows
      (rows_cover _) D d ((r a _ (member x)).mpr m))
  · intro h v m W w R r D d
    obtain ⟨x,rfl⟩ := (domain_iff _).mp m
    have e := world_eq w
    subst W
    have p := correct (closed x) r d .nil trivial
    exact fun q => (p b _ (member x)).mpr (h x ((p a _ (member x)).mp q))

end ProofSTT.Algebra.Static.Coding
