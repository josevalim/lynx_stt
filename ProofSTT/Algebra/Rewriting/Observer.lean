import ProofSTT.Algebra.Rewriting.Tape
import ProofSTT.Algebra.Static.Separation

/-!
The very same cut query recognizes an accepting computation at the
identity point. At that point all cuts can use the entire domain. A path
needs only finitely many witnesses, so a finite graph suffices whenever
the query holds there.
-/
namespace ProofSTT.Algebra.Rewriting
open Ty Static Static.Observer

theorem Test.same (p : Test) (ρ : Assignment) : E p.static ρ = p.static.den ρ := by
  induction p generalizing ρ with
  | atom | var | nil | bot => rfl
  | neg a i => exact congrArg Ty.neg (i ρ)
  | meet a b i j => exact congr (congrArg Ty.meet (i ρ)) (j ρ)
  | join a b i j => exact congr (congrArg Ty.join (i ρ)) (j ρ)
  | pair a b i j => exact congr (congrArg product (i ρ)) (j ρ)
  | all p i =>
    funext x
    apply propext
    exact forall_congr' fun X => iff_of_eq (congrFun (i (push X ρ)) x)

namespace Cuts

theorem all_cuts (M : System) (s g : Tree) :
    (∀ X : SetD, ∃ v, crosses M s g X v) ↔ Possible finite M s g := by
  constructor
  · intro h
    obtain ⟨v,k⟩ := h (From M s)
    rcases k with ⟨i,n⟩|⟨x,y,_,i,⟨a,p,r⟩,n⟩|⟨m,a,p,r⟩
    · exact (n ⟨v,i,.done⟩).elim
    · exact (n ⟨a,p,extend r i⟩).elim
    · exact ⟨a,v,p,r,m⟩
  · intro p X
    obtain ⟨_,_,u⟩ := complete p
    obtain ⟨v,_,_,m⟩ := u X
    exact ⟨v,m⟩

theorem at_observer (ρ : Assignment) (M : System) (s g : Tree) :
    atId (query M s g) ρ ↔ Possible finite M s g := by
  rw [← all_cuts]
  change ((empty : SetD) ⊑ empty ∧
    ∀ X, ¬ E (cut M s g).static (push X ρ) ⊑ empty) ↔ _
  rw [and_iff_right (Ty.refl _)]
  apply forall_congr'
  intro X
  rw [Test.same]
  have e (x) : (cut M s g).static.den (push X ρ) x ↔ crosses M s g X x :=
    (Test.static_iff ..).trans (cut_iff M s g X x)
  simp [sub,e,empty]

theorem finite_witness (ρ σ : Assignment) (M : System) (s g : Tree) :
    E identify ρ ⊑ E (query M s g) ρ ↔ ∃ v, (query M s g).den σ v := by
  rw [hybrid_identify,existence,← at_observer ρ]
  exact ⟨fun h => h _ rfl,by rintro h _ rfl; exact h⟩

end Cuts

def Tree.plain : Tree → Bool
  | .atom _ => false
  | .pair a b => a.plain && b.plain
  | _ => true

theorem Tree.shape_simple {p : Tree} (h : p.plain) {V : Nat → Test} {n}
    (k : ∀ i, simple n (V i).static) : simple n (p.shape V).static := by
  induction p with
  | atom => contradiction
  | nil => rfl
  | var i => exact k i
  | pair a b i j =>
    simp only [plain,Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨i h.1,j h.2⟩

theorem Tree.compile_simple {p : Tree} (h : p.plain) (n) : simple n p.compile.static := by
  unfold compile
  induction p.arity with
  | zero => exact shape_simple h (fun _ => rfl)
  | succ i ih =>
    refine Bool.and_eq_true_iff.mpr ⟨ih,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
    all_goals
      apply shape_simple h
      intro j
      by_cases e : i = j <;> simp [shade,e,Test.static,Test.top,simple]

def Plain (M : System) := ∀ p q, (p,q) ∈ M → p.plain ∧ q.plain

theorem step_simple {M : System} (h : Plain M) (n) : simple n (stepTest M).static := by
  induction M with
  | nil => rfl
  | cons r M i =>
    obtain ⟨a,b⟩ := r
    have e : (Tree.pair a b).plain := Bool.and_eq_true_iff.mpr (h a b (.head _))
    exact Bool.and_eq_true_iff.mpr ⟨Tree.compile_simple e n,i (fun p q m => h p q (.tail _ m))⟩

namespace Tape

theorem plain_num (n) : (num n).plain := by
  induction n <;> simp [num,Tree.plain, *]
theorem plain_tape (l) : (tape l).plain := by
  induction l <;> simp [tape,Tree.plain,plain_num, *]

theorem plain_machine (M : Machine) : Plain (compile M) := by
  intro p q u
  obtain ⟨i,_,m⟩ := List.mem_flatMap.mp u
  obtain ⟨s,a,b,d,r⟩ := i
  cases d <;> simp only [block,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at m
  all_goals first | (apply Or.elim m <;> rintro ⟨rfl,rfl⟩) | obtain ⟨rfl,rfl⟩ := m
  all_goals simp [frame,Tree.plain,plain_num]

/-- No atom or observer literal, no free variables, no recursive binder. -/
theorem anonymous (M : Machine) (c : Config) (halt : Nat) : simple 0 (graphs M c halt) := by
  have a : c.pattern.plain := by simp [Config.pattern,frame,Tree.plain,plain_num,plain_tape]
  have b : (final halt).plain := by simp [final,Tree.plain,plain_num]
  simp [graphs,Cuts.query,Cuts.cut,Test.static,simple,Tree.compile_simple a,
    Tree.compile_simple b,step_simple (plain_machine M)]

theorem positive (ρ : Assignment) (M : Machine) (c : Config) (halt : Nat) :
    E identify ρ ⊑ E (graphs M c halt) ρ ↔ Accepts M c halt :=
  (Cuts.finite_witness ρ ρ _ _ _).trans ((Cuts.existence ..).trans (possible_iff ..))

end Tape
end ProofSTT.Algebra.Rewriting
