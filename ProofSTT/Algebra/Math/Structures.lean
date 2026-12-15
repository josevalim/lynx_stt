import ProofSTT.Algebra.Math.Language

/-!
Quantification over structures on arbitrary subsets of the naturals. Binary
operations are represented by their graphs. Only graph entries on the
carrier matter, so a presentation may use any ambient set of numbers.
-/
namespace ProofSTT.Algebra.Math.Structures
open Arithmetic Upper

abbrev SetN := Ty Nat
def op (R : SetN) (a b c : Nat) := R (pack a (pack b c))
def bind (C : Nat) (p : F) := Formula.allNum (.imp (.mem (nv 0) C) p)
def witness (C : Nat) (p : F) := existsN (conj (.mem (nv 0) C) p)

theorem bind_iff (C : Nat) (p : F) (ν : Numbers) (σ : Sets) :
    (bind C p).holds ν σ ↔ ∀ x, σ C x → p.holds (push x ν) σ := Iff.rfl
theorem witness_iff (C : Nat) (p : F) (ν : Numbers) (σ : Sets) :
    (witness C p).holds ν σ ↔ ∃ x, σ C x ∧ p.holds (push x ν) σ := by
  simp only [witness,existsN_iff,conj_iff,Formula.holds,nv,Num.value,push]

def Function (C R : SetN) :=
  (∀ a, C a → ∀ b, C b → ∃ c, C c ∧ op R a b c) ∧
  (∀ a, C a → ∀ b, C b → ∀ c, C c → ∀ d, C d → op R a b c → op R a b d → c = d)

def Monoid (C R : SetN) (e : Nat) :=
  Function C R ∧ C e ∧
  (∀ a, C a → op R e a a ∧ op R a e a) ∧
  (∀ x, C x → ∀ y, C y → ∀ z, C z → ∀ u, C u → ∀ v, C v → ∀ w, C w →
    op R x y u → op R y z v → op R u z w → op R x v w)

def Group (C R : SetN) (e : Nat) :=
  Monoid C R e ∧ (∀ a, C a → ∃ b, C b ∧ op R a b e ∧ op R b a e)

def Comm (C R : SetN) :=
  ∀ a, C a → ∀ b, C b → ∀ c, C c → op R a b c → op R b a c

def Distrib (C A M : SetN) :=
  ∀ a, C a → ∀ b, C b → ∀ c, C c → ∀ d, C d → ∀ u, C u → ∀ v, C v → ∀ w, C w →
    op A b c d →
    (op M a b u → op M a c v → op M a d w → op A u v w) ∧
    (op M b a u → op M c a v → op M d a w → op A u v w)

def Ring (C A M : SetN) (z e : Nat) :=
  Group C A z ∧ Comm C A ∧ Monoid C M e ∧ Distrib C A M

def Field (C A M : SetN) (z e : Nat) :=
  Ring C A M z e ∧ Comm C M ∧ z ≠ e ∧
  (∀ a, C a → a ≠ z → ∃ b, C b ∧ op M b a e)

def functionF (c r : Nat) : F :=
  conj (bind c (bind c (witness c (op2 r (nv 2) (nv 1) (nv 0)))))
    (bind c (bind c (bind c (bind c
      (.imp (op2 r (nv 3) (nv 2) (nv 1))
        (.imp (op2 r (nv 3) (nv 2) (nv 0)) (.eq (nv 1) (nv 0))))))))

def monoidF (c r i : Nat) : F :=
  let x := nv 5
  let y := nv 4
  let z := nv 3
  let u := nv 2
  let v := nv 1
  let w := nv 0
  let e := nv (i+1)
  conj (functionF c r) (conj (.mem (nv i) c)
    (conj (bind c (conj (op2 r e w w) (op2 r w e w)))
      (bind c (bind c (bind c (bind c (bind c (bind c
        (.imp (op2 r x y u) (.imp (op2 r y z v) (.imp (op2 r u z w) (op2 r x v w))))))))))))

def groupF (c r i : Nat) : F :=
  let e := nv (i+2)
  conj (monoidF c r i) (bind c (witness c
    (conj (op2 r (nv 1) (nv 0) e) (op2 r (nv 0) (nv 1) e))))

def commF (c r : Nat) : F :=
  bind c (bind c (bind c (.imp (op2 r (nv 2) (nv 1) (nv 0)) (op2 r (nv 1) (nv 2) (nv 0)))))

def distribF (carrier plus times : Nat) : F :=
  let a := nv 6
  let b := nv 5
  let c := nv 4
  let d := nv 3
  let u := nv 2
  let v := nv 1
  let w := nv 0
  let out := op2 plus u v w
  bind carrier (bind carrier (bind carrier (bind carrier (bind carrier (bind carrier (bind carrier
    (.imp (op2 plus b c d)
     (conj (.imp (op2 times a b u) (.imp (op2 times a c v) (.imp (op2 times a d w) out)))
           (.imp (op2 times b a u) (.imp (op2 times c a v) (.imp (op2 times d a w) out)))))))))))

-- Bind carrier, addition, multiplication, then zero and one.
def ringF : F := conj (groupF 2 1 1)
  (conj (commF 2 1) (conj (monoidF 2 0 0) (distribF 2 1 0)))

def fieldF : F := conj ringF (conj (commF 2 0) (conj (neg (.eq (nv 1) (nv 0)))
  (bind 2 (.imp (neg (.eq (nv 0) (nv 2))) (witness 2 (op2 0 (nv 0) (nv 1) (nv 2)))))))

theorem function_iff (ν : Numbers) (σ : Sets) (c r : Nat) :
    (functionF c r).holds ν σ ↔ Function (σ c) (σ r) := by
  simp only [functionF,Function,conj_iff,bind_iff,witness_iff,Formula.holds,
    op2_iff,nv,Num.value,push,op]

theorem monoid_iff (ν : Numbers) (σ : Sets) (c r i : Nat) :
    (monoidF c r i).holds ν σ ↔ Monoid (σ c) (σ r) (ν i) := by
  simp only [monoidF,Monoid,function_iff,conj_iff,bind_iff,Formula.holds,
    op2_iff,nv,Num.value,push,op]

theorem group_iff (ν : Numbers) (σ : Sets) (c r i : Nat) :
    (groupF c r i).holds ν σ ↔ Group (σ c) (σ r) (ν i) := by
  simp only [groupF,Group,monoid_iff,conj_iff,bind_iff,witness_iff,op2_iff,nv,Num.value,push,op]

theorem comm_iff (ν : Numbers) (σ : Sets) (c r : Nat) :
    (commF c r).holds ν σ ↔ Comm (σ c) (σ r) := by
  simp only [commF,Comm,bind_iff,Formula.holds,op2_iff,nv,Num.value,push,op]

theorem distrib_iff (ν : Numbers) (σ : Sets) (c a m : Nat) :
    (distribF c a m).holds ν σ ↔ Distrib (σ c) (σ a) (σ m) := by
  simp only [distribF,Distrib,bind_iff,conj_iff,Formula.holds,op2_iff,nv,Num.value,push,op]

theorem ring_iff (ν : Numbers) (σ : Sets) :
    ringF.holds ν σ ↔ Ring (σ 2) (σ 1) (σ 0) (ν 1) (ν 0) := by
  simp only [ringF,Ring,conj_iff,monoid_iff,group_iff,comm_iff,distrib_iff]

theorem field_iff (ν : Numbers) (σ : Sets) :
    fieldF.holds ν σ ↔ Field (σ 2) (σ 1) (σ 0) (ν 1) (ν 0) := by
  simp only [fieldF,Field,conj_iff,ring_iff,comm_iff,bind_iff,witness_iff,
    neg,Formula.holds,op2_iff,nv,Num.value,push,op,Ne]

theorem cancel {C R : SetN} {e : Nat} (h : Group C R e)
    (x : Nat) (hx : C x) (y : Nat) (hy : C y) (z : Nat) (hz : C z) (v : Nat) (hv : C v)
    (a : op R x y v) (b : op R x z v) : y = z := by
  obtain ⟨i,hi,_,k⟩ := h.2 x hx
  obtain ⟨⟨_,u⟩,he,id,assoc⟩ := h.1
  exact u i hi v hv y hy z hz
    (assoc i hi x hx y hy e he v hv y hy k a (id y hy).1)
    (assoc i hi x hx z hz e he v hv z hz k b (id z hz).1)

theorem times_zero {C A M : SetN} {z e : Nat} (h : Ring C A M z e)
    (a : Nat) (ha : C a) (v : Nat) (hv : C v) (k : op M a z v) : v = z := by
  have g := h.1
  have hz := g.1.2.1
  have id := g.1.2.2.1
  have vv := (h.2.2.2 a ha z hz z hz z hz v hv v hv v hv (id z hz).1).1 k k k
  exact cancel g v hv v hv z hz v hv vv (id v hv).2

theorem no_zero_divisors {C A M : SetN} {z e : Nat} (h : Field C A M z e)
    (a : Nat) (ha : C a) (b : Nat) (hb : C b) (k : op M a b z) : a = z ∨ b = z := by
  by_cases eq : a = z
  · exact .inl eq
  obtain ⟨i,hi,u⟩ := h.2.2.2 a ha eq
  obtain ⟨_,he,id,assoc⟩ := h.1.2.2.1
  have hz := h.1.1.1.2.1
  exact .inr (times_zero h.1 i hi b hb (assoc i hi a ha b hb e he z hz b hb u k (id b hb).1))

def cancellation : F :=
  .allSet (.allSet (.allNum (.imp (groupF 1 0 0)
    (bind 1 (bind 1 (bind 1 (bind 1
      (.imp (op2 0 (nv 3) (nv 2) (nv 0))
        (.imp (op2 0 (nv 3) (nv 1) (nv 0)) (.eq (nv 2) (nv 1)))))))))))

def ringLaw : F := .allSet (.allSet (.allSet (.allNum (.allNum (.imp ringF
  (bind 2 (bind 2 (.imp (op2 0 (nv 1) (nv 3) (nv 0)) (.eq (nv 0) (nv 3))))))))))

def fieldLaw : F := .allSet (.allSet (.allSet (.allNum (.allNum (.imp fieldF
  (bind 2 (bind 2 (.imp (op2 0 (nv 1) (nv 0) (nv 3))
    (disj (.eq (nv 1) (nv 3)) (.eq (nv 0) (nv 3)))))))))))

theorem cancellation_valid : Theorem cancellation := by
  rw [theorem_iff,TrueInNat]
  simp only [cancellation,Formula.holds,group_iff,bind_iff,op2_iff,nv,Num.value,push]
  exact fun _ _ _ => cancel

theorem ring_valid : Theorem ringLaw := by
  rw [theorem_iff,TrueInNat]
  simp only [ringLaw,Formula.holds,ring_iff,bind_iff,op2_iff,nv,Num.value,push]
  exact fun _ _ _ _ _ => times_zero

theorem field_valid : Theorem fieldLaw := by
  rw [theorem_iff,TrueInNat]
  simp only [fieldLaw,Formula.holds,field_iff,bind_iff,op2_iff,disj_iff,nv,Num.value,push]
  exact fun _ _ _ _ _ => no_zero_divisors

end ProofSTT.Algebra.Math.Structures

namespace ProofSTT.Algebra.Math.Structures.F₂
open Arithmetic Upper

def carrier : SetN := fun n => n = 0 ∨ n = 1
def graph (f : Nat → Nat → Nat) : SetN := fun n => ∃ a b, n = pack a (pack b (f a b))
def add (a b : Nat) := if a = b then 0 else 1
def mul (a b : Nat) := if a = 0 then 0 else b

theorem graph_iff (f : Nat → Nat → Nat) (a b c) : op (graph f) a b c ↔ c = f a b := by
  simp [op,graph]

theorem fun_of {f : Nat → Nat → Nat}
    (h : ∀ a b, carrier a → carrier b → carrier (f a b)) : Function carrier (graph f) := by
  simp only [Function,graph_iff]
  exact ⟨fun a u b v => ⟨_,h a b u v,rfl⟩,fun _ _ _ _ _ _ _ _ x y => x.trans y.symm⟩

theorem add_group : Group carrier (graph add) 0 := by
  refine ⟨⟨fun_of ?_,.inl rfl,?_,?_⟩,?_⟩
  · intro a b _ _
    unfold add
    split <;> simp [carrier]
  · simp only [carrier,graph_iff,add]; grind
  · simp only [carrier,graph_iff,add]; grind
  · intro a h
    exact ⟨a,h,(graph_iff ..).mpr (by simp [add]),(graph_iff ..).mpr (by simp [add])⟩

theorem mul_monoid : Monoid carrier (graph mul) 1 := by
  refine ⟨fun_of ?_,.inr rfl,?_,?_⟩
  · intro a b _ u
    unfold mul
    split <;> first | exact .inl rfl | exact u
  · simp only [carrier,graph_iff,mul]; grind
  · simp only [carrier,graph_iff,mul]; grind

theorem distribution : Distrib carrier (graph add) (graph mul) := by
  intro a ha b hb c hc d hd u hu v hv w hw h
  simp only [graph_iff] at h ⊢
  subst d
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    simp [add,mul] <;> grind

theorem model : Field carrier (graph add) (graph mul) 0 1 := by
  refine ⟨⟨add_group,?_,mul_monoid,distribution⟩,?_,by decide,?_⟩
  · simp only [Comm,graph_iff,carrier,add]; grind
  · simp only [Comm,graph_iff,carrier,mul]; grind
  · rintro a (rfl|rfl) h
    · contradiction
    · exact ⟨1,.inr rfl,(graph_iff ..).mpr rfl⟩

def existsField : F :=
  let someSet := fun p => neg (.allSet (neg p))
  someSet (someSet (someSet (existsN (existsN fieldF))))

theorem consistent : Theorem existsField := by
  rw [theorem_iff,TrueInNat]
  have e (p : F) (ν : Numbers) (σ : Sets) :
      (neg (.allSet (neg p))).holds ν σ ↔ ∃ A, p.holds ν (push A σ) := by
    simp [neg,Formula.holds]
  simp only [existsField,e,existsN_iff,field_iff,push]
  exact ⟨carrier,graph add,graph mul,0,1,model⟩

end ProofSTT.Algebra.Math.Structures.F₂
