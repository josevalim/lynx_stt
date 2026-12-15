import ProofSTT.Algebra.Static.Recursion

/-!
Executable membership in the quantified static algebra. The environment
must supply a membership algorithm for each free variable. Closed terms can
use the empty assignment. Type binders enumerate all colorings of the finite
support of the observed value, not a preselected finite universe.
-/
namespace ProofSTT.Algebra.Static
open Ty

abbrev Bits := Value → Bool
abbrev Input := Nat → Bits

def lift (f : Bits) : SetD := fun x => f x = true
def model (e : Input) : Assignment := fun i => lift (e i)

def subsets : List Value → List (List Value)
  | [] => [[]]
  | x :: xs =>
    let ss := subsets xs
    ss ++ ss.map (x :: ·)

def bits (l : List Value) : Bits := fun v => decide (v ∈ l)

theorem cover (A : SetD) (s : List Value) : ∃ l ∈ subsets s, On s A (lift (bits l)) := by
  classical
  have sub (s : List Value) : s.filter (fun x => decide (A x)) ∈ subsets s := by
    induction s with
    | nil => exact List.mem_singleton_self _
    | cons x s ih =>
      by_cases h : A x
      · rw [List.filter_cons_of_pos (by simpa using h),subsets]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
      · rw [List.filter_cons_of_neg (by simpa using h),subsets]
        exact List.mem_append_left _ ih
  refine ⟨_,sub s,?_⟩
  intro x m
  simp [lift,bits,m]

theorem model_push (f : Bits) (e : Input) : model (push f e) = push (lift f) (model e) := by
  funext i
  cases i <;> rfl

theorem all_iff (ρ : Assignment) (t : Form) (v : Value) :
    t.all.den ρ v ↔ ∀ l ∈ subsets (support v), t.den (push (lift (bits l)) ρ) v := by
  constructor
  · exact fun h l _ => h _
  · intro h A
    obtain ⟨l,m,u⟩ := cover A (support v)
    have e : Agree (support v) ρ ρ := fun _ _ _ => Iff.rfl
    exact (local_at t v (e.extend u)).mpr (h _ m)

theorem least_iff (ρ : Assignment) (t : Form) (v : Value) :
    t.least.den ρ v ↔ ∀ l ∈ subsets (support v),
      (∀ x ∈ support v, t.den (push (lift (bits l)) ρ) x → lift (bits l) x) → lift (bits l) v := by
  have e : Agree (support v) ρ ρ := fun _ _ _ => Iff.rfl
  constructor
  · intro h l _ k
    let B : SetD := fun x => x ∈ support v → lift (bits l) x
    have eq : On (support v) B (lift (bits l)) := fun _ m => ⟨fun f => f m,fun a _ => a⟩
    apply h B _ (member v)
    intro x h m
    exact k x m ((locality t (closed v) (e.extend eq) x m).mp h)
  · intro h A k
    obtain ⟨l,m,u⟩ := cover A (support v)
    apply (u _ (member v)).mpr
    apply h l m
    intro x p a
    exact (u _ p).mp (k _ ((locality t (closed v) (e.extend u) x p).mpr a))

def arrowTest (f g : Bits) (v : Value) : Bool :=
  match v with
  | .graph r => r.get.all fun (i,o) =>
    !(i.map f).getD true || (o.map g).getD false
  | _ => false

theorem arrowTest_iff (f g : Bits) (v : Value) :
    arrowTest f g v ↔ arrow (lift f) (lift g) v := by
  cases v <;> try exact ⟨by intro h; contradiction,False.elim⟩
  rename_i r
  simp only [arrowTest,arrow,Graph.arrow,List.all_eq_true]
  constructor
  · intro h i o m
    have k := h (i,o) m
    cases i <;> cases o <;> simp [lift,Graph.accepts,Graph.returns] at k ⊢ <;> grind
  · rintro h ⟨i,o⟩ m
    have k := h i o m
    cases i <;> cases o <;> simp [lift,Graph.accepts,Graph.returns] at k ⊢ <;> grind

def Form.test (e : Input) : Form → Bits
  | .bot => fun _ => false
  | .nil => fun x => decide (x = .nil)
  | .observer => fun x => decide (x = .observer)
  | .atom a => fun x => decide (x = .atom a)
  | .var i => e i
  | .join a b => fun v => a.test e v || b.test e v
  | .meet a b => fun v => a.test e v && b.test e v
  | .neg a => fun v => !(a.test e v)
  | .prod a b => fun v => match v with
    | .pair x y => a.test e x && b.test e y
    | _ => false
  | .arr a b => arrowTest (a.test e) (b.test e)
  | .all b => fun v => (subsets (support v)).all fun l => b.test (push (bits l) e) v
  | .least b => fun v =>
    let s := support v
    (subsets s).all fun l =>
      !(s.all fun x => !(b.test (push (bits l) e) x) || bits l x) || bits l v
  | .guarded b => fun v => iter (fun f => b.test (push f e)) (fun _ => false) (rank v + 1) v

theorem bool_imp (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

theorem test_iff (t : Form) (e : Input) (v : Value) : t.test e v ↔ t.den (model e) v := by
  induction t generalizing e v with
  | bot | nil | observer | atom => simp [Form.test,Form.den,Form.eval,empty,one]
  | var => rfl
  | join a b i j | meet a b i j =>
    simp [Form.test,Form.den,Form.eval,Ty.join,Ty.meet,i,j]
  | neg a i => simp [Form.test,Form.den,Form.eval,Ty.neg,← i]
  | prod a b i j => cases v <;> simp [Form.test,Form.den,Form.eval,product,i,j]
  | arr a b i j =>
    have u : lift (a.test e) = a.den (model e) := funext fun _ => propext (i ..)
    have w : lift (b.test e) = b.den (model e) := funext fun _ => propext (j ..)
    rw [Form.test,arrowTest_iff,u,w]; rfl
  | all b i => simp only [Form.test,List.all_eq_true,all_iff,i,model_push]
  | least b i => simp only [Form.test,List.all_eq_true,bool_imp,least_iff,i,model_push,lift]
  | guarded b i =>
    have eq (n : Nat) :
        lift (iter (fun f => b.test (push f e)) (fun _ => false) n) =
        iter (step (model e) b) empty n := by
      induction n with
      | zero => funext v; simp [lift,iter,empty]
      | succ n ih =>
        rw [iter,iter,← ih]
        funext x
        apply propext
        simp only [lift,i,model_push,step]
    exact iff_of_eq (congrFun (eq (rank v+1)) v)

def Form.member (t : Form) (v : Value) := t.test (fun _ _ => false) v

theorem member_iff (t : Form) (v : Value) :
    t.member v ↔ t.den (fun _ => empty) v := by
  rw [Form.member,test_iff]
  have e : model (fun _ _ => false) = (fun _ => empty) := by
    funext i x; simp [model,lift,empty]
  rw [e]

def counterexample (a b : Form) (v : Value) : Bool := a.member v && !(b.member v)

theorem inclusion_iff (a b : Form) :
    a.den (fun _ => empty) ⊑ b.den (fun _ => empty) ↔ ∀ v, counterexample a b v = false := by
  simp [counterexample,sub,← member_iff]

end ProofSTT.Algebra.Static
