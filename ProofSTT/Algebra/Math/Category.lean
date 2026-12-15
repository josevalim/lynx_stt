import ProofSTT.Algebra.Math.Structures

/-! Small categories with objects and morphisms represented by numbers.
H a b f means f : a → b. C f g h means f followed by g gives h. -/
namespace ProofSTT.Algebra.Math.Category
open Arithmetic Upper Structures

def UnitAt (O H C : SetN) (a e : Nat) : Prop :=
  op H a a e ∧ ∀ b, O b →
    (∀ f, op H a b f → op C e f f) ∧ (∀ g, op H b a g → op C g e g)

def Composition (O H C : SetN) :=
  ∀ a, O a → ∀ b, O b → ∀ c, O c →
    ∀ f, op H a b f → ∀ g, op H b c g →
    ∃ h, op H a c h ∧ op C f g h ∧ ∀ k, op H a c k → op C f g k → h = k

def Associative (O H C : SetN) :=
  ∀ a, O a → ∀ b, O b → ∀ c, O c → ∀ d, O d →
  ∀ f, op H a b f → ∀ g, op H b c g → ∀ h, op H c d h →
  ∀ u, op H a c u → ∀ v, op H b d v → ∀ w, op H a d w →
    op C f g u → op C g h v → op C u h w → op C f v w

def Laws (O H C : SetN) :=
  (∀ a, O a → ∃ e, UnitAt O H C a e) ∧ Composition O H C ∧ Associative O H C

def obj := bind 2
def hom (a b f : Nat) := op2 1 (nv a) (nv b) (nv f)
def comp (f g h : Nat) := op2 0 (nv f) (nv g) (nv h)
def arrow (a b : Nat) (p : F) := Formula.allNum (.imp (hom (a+1) (b+1) 0) p)
def unitF (a e : Nat) : F :=
  conj (hom a a e) (obj
    (conj (arrow (a+1) 0 (comp (e+2) 0 0)) (arrow 0 (a+1) (comp 0 (e+2) 0))))

def compositionF : F :=
  obj (obj (obj (arrow 2 1 (arrow 2 1
    (existsN (conj (hom 5 3 0) (conj (comp 2 1 0)
      (arrow 5 3 (.imp (comp 3 2 0) (.eq (nv 1) (nv 0)))))))))))

def assocF : F :=
  obj (obj (obj (obj (
    arrow 3 2 (arrow 3 2 (arrow 3 2
      (arrow 6 4 (arrow 6 4 (arrow 8 5
      (.imp (comp 5 4 2) (.imp (comp 4 3 1) (.imp (comp 2 3 0) (comp 5 1 0)))))))))))))

def lawsF : F :=
  conj (obj (existsN (unitF 1 0))) (conj compositionF assocF)

theorem hom_iff (ν : Numbers) (σ : Sets) (a b f : Nat) :
    (hom a b f).holds ν σ ↔ op (σ 1) (ν a) (ν b) (ν f) := op2_iff ..
theorem comp_iff (ν : Numbers) (σ : Sets) (f g h : Nat) :
    (comp f g h).holds ν σ ↔ op (σ 0) (ν f) (ν g) (ν h) := op2_iff ..
theorem arrow_iff (ν : Numbers) (σ : Sets) (a b : Nat) (p : F) :
    (arrow a b p).holds ν σ ↔ ∀ f, op (σ 1) (ν a) (ν b) f → p.holds (push f ν) σ := by
  simp only [arrow,Formula.holds,hom_iff,push]

theorem unit_iff (ν : Numbers) (σ : Sets) (a e : Nat) :
    (unitF a e).holds ν σ ↔ UnitAt (σ 2) (σ 1) (σ 0) (ν a) (ν e) := by
  simp only [unitF,UnitAt,conj_iff,obj,bind_iff,arrow_iff,hom_iff,comp_iff,push]

theorem composition_iff (ν : Numbers) (σ : Sets) :
    compositionF.holds ν σ ↔ Composition (σ 2) (σ 1) (σ 0) := by
  simp only [compositionF,Composition,obj,bind_iff,arrow_iff,existsN_iff,conj_iff,
    hom_iff,comp_iff,Formula.holds,nv,Num.value,push]

theorem assoc_iff (ν : Numbers) (σ : Sets) :
    assocF.holds ν σ ↔ Associative (σ 2) (σ 1) (σ 0) := by
  simp only [assocF,Associative,obj,bind_iff,arrow_iff,comp_iff,Formula.holds,push]

theorem laws_iff (ν : Numbers) (σ : Sets) :
    lawsF.holds ν σ ↔ Laws (σ 2) (σ 1) (σ 0) := by
  simp only [lawsF,Laws,obj,bind_iff,existsN_iff,conj_iff,unit_iff,composition_iff,assoc_iff,push]

theorem inverse_unique {O H C : SetN} (laws : Laws O H C) (a : Nat) (ha : O a)
    (b : Nat) (hb : O b) (i : Nat) (hi : UnitAt O H C a i)
    (j : Nat) (hj : UnitAt O H C b j)
    (f : Nat) (hf : op H a b f) (g : Nat) (hg : op H b a g) (h : Nat) (hh : op H b a h)
    (gf : op C g f j) (fh : op C f h i) : g = h := by
  have gh := laws.2.2 b hb a ha b hb a ha g hg f hf h hh j hj.1 i hi.1 h hh
    gf fh ((hj.2 a ha).1 h hh)
  obtain ⟨_,_,_,u⟩ := laws.2.1 b hb a ha a ha g hg i hi.1
  exact (u _ hg ((hi.2 b hb).2 g hg)).symm.trans (u _ hh gh)

-- A one-sided inverse on each side suffices.
def inverseF : F := .allSet (.allSet (.allSet (.imp lawsF
  (obj (obj (.allNum (.imp (unitF 2 0) (.allNum (.imp (unitF 2 0)
    (arrow 3 2 (arrow 3 4 (arrow 4 5
      (.imp (comp 1 2 3) (.imp (comp 2 0 4) (.eq (nv 1) (nv 0))))))))))))))))

theorem inverse_valid : Theorem inverseF := by
  rw [theorem_iff,TrueInNat]
  simp only [inverseF,Formula.holds,laws_iff,unit_iff,obj,bind_iff,arrow_iff,comp_iff,
    nv,Num.value,push]
  exact fun _ _ _ => inverse_unique

def discrete : SetN := fun n => ∃ a, n = pack a (pack a a)

theorem discrete_op (a b c : Nat) : op discrete a b c ↔ a = b ∧ b = c := by
  simp only [discrete,Structures.op,pack_eq]
  exact ⟨by rintro ⟨_,rfl,rfl,rfl⟩; exact ⟨rfl,rfl⟩,by rintro ⟨rfl,rfl⟩; exact ⟨_,rfl,rfl,rfl⟩⟩

theorem discrete_model (O : SetN) : Laws O discrete discrete := by
  simp only [Laws,UnitAt,Composition,Associative,discrete_op]
  refine ⟨fun a _ => ⟨a,?_⟩,?_,?_⟩
  · grind
  · intro a ha b hb c hc f hf g hg
    exact ⟨a,by grind⟩
  · grind

end ProofSTT.Algebra.Math.Category
