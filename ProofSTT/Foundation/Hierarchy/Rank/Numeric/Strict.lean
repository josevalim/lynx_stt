import ProofSTT.Foundation.Hierarchy.Rank.Numeric.Numbers

/-!
Strict numerical separation at *every* finite rank. All input terms,
including arbitrary closure literals and nested arrows, are covered.
Even the witnessing set itself can be defined in the fragment with
[] as its only literal and without arrows.
-/
namespace ProofSTT.Foundation.Hierarchy.Rank.Numeric
open Term Ty
open Truth (Serial nums nums_den nums_closed nums_minimal)
open Truth.Serialization (relation entry_iff)

def readSerial (t : Term) := collect 0 (.iUnion 0 t.up
  (inc 0 (.prod (.var 1) (.var 0)) (base relation)))
def diagonal (n : Nat) := refineBy 0 (base nums)
  (.iUnion 0 (Rank.self n) (inc 0 (.prod (.var 0) (.var 1)) (base relation)))

variable {t : Term} {n : Nat}

theorem relation_valid (Γ) : (base relation).valid Γ 0 :=
  valid_append (Γ := []) (base_valid Truth.Serialization.closed) Γ

theorem readSerial_valid (s : t.valid [] 0) : (readSerial t).valid [] 0 :=
  valid_collect (Bool.and_eq_true_iff.mpr ⟨valid_up s _,
    valid_inc (a := .prod (.var 1) (.var 0)) (i := 0) (Γ := [0,0]) rfl (relation_valid _)⟩)

theorem readSerial_data (p : data t) : data (readSerial t) := by
  simp [readSerial,collect,refineBy,select,top,inc,notP,diff,squash,truth,data,
    Term.up,data_rename,p,data_base Truth.Serialization.minimal]

theorem readSerial_bounded (b : t.bounded n) : (readSerial t).bounded n := by
  simp [readSerial,collect,refineBy,select,top,inc,notP,diff,squash,truth,bounded,
    Term.up,bounded_rename,b,base_bounded]

theorem diagonal_valid (n) : (diagonal n).valid [] 0 :=
  Bool.and_eq_true_iff.mpr ⟨base_valid nums_closed,valid_select
    (Bool.and_eq_true_iff.mpr ⟨(Safe.self n).valid,valid_inc
      (a := .prod (.var 0) (.var 1)) (i := 0) (Γ := [0,0]) rfl (relation_valid _)⟩) (valid_here [] 0)⟩

theorem diagonal_bounded (n) : (diagonal n).bounded (n+1) := by
  simp [diagonal,refineBy,select,inc,notP,diff,squash,truth,Term.up,Term.rename,bounded,
    base_bounded,(Safe.self (Γ := []) n).bounded]

theorem readSerial_iff (ρ : Assignment) (t : Term) {v : Val} {m : Nat} (h : Serial v m) :
    eval ρ 0 (readSerial t) v ↔ eval ρ 0 t (Algebra.T.encode m) := by
  let σ := add (i := 0) (one v) ρ
  rw [readSerial,eval_collect,holds_some,eval_up]
  have e (w : Domain 0) : holds (add (one w) σ)
      (inc 0 (.prod (.var 1) (.var 0)) (base relation)) ↔
      ∃ k, w = Algebra.T.encode k ∧ Serial v k := by
    rw [holds_inc,eval_prod,eval_var,eval_var,add_here]
    change product (i := 0) (σ 0 0) (one w) ⊑ _ ↔ _
    rw [show σ 0 0 = one v from add_here ..,product_one,one_le,base_eval,
      Truth.Serialization.exact_graph]
    simp [Truth.Serialization.spec,Truth.Serialization.entry,node,and_assoc]
  constructor
  · rintro ⟨w,p,q⟩
    obtain ⟨k,rfl,u⟩ := (e w).mp q
    rwa [h.unique u]
  · exact fun p => ⟨_,p,(e _).mpr ⟨m,rfl,h⟩⟩

theorem diagonal_iff (ρ : Assignment) (n) {v : Val} {m : Nat} (h : Serial v m) :
    eval ρ 0 (diagonal n) (Algebra.T.encode m) ↔ eval ρ 0 (Rank.self n) v := by
  let σ := add (i := 0) (one (Algebra.T.encode m)) ρ
  rw [diagonal,eval_refine,base_eval,nums_den,holds_some]
  have eq (w : Domain 0) : holds (add (one w) σ)
      (inc 0 (.prod (.var 0) (.var 1)) (base relation)) ↔ Serial w m := by
    rw [holds_inc,eval_prod,eval_var,eval_var,add_here]
    change product (i := 0) (one w) (σ 0 0) ⊑ _ ↔ _
    rw [show σ 0 0 = one (Algebra.T.encode m) from add_here ..,product_one,one_le,base_eval]
    exact entry_iff _ _ _
  rw [Term.closed (Safe.self n).valid σ ρ]
  constructor
  · rintro ⟨_,x,p,q⟩
    exact (Serial.injective ((eq x).mp q) h) ▸ p
  · exact fun p => ⟨⟨m,rfl⟩,v,p,(eq v).mpr h⟩

theorem separates (ρ : Assignment) (n) (s : t.valid [] 0) (b : t.bounded n) :
    ¬∀ m, eval ρ 0 (diagonal n) (Algebra.T.encode m) ↔ eval ρ 0 t (Algebra.T.encode m) := by
  intro agree
  let d := Term.neg (readSerial (numbers t))
  have ok : d.valid [] 0 := readSerial_valid (numbers_valid s)
  have bd : d.bounded n := readSerial_bounded (numbers_bounded b)
  have p : data d := readSerial_data (numbers_data t)
  obtain ⟨m,h⟩ := serial p
  have wrong := (diagonal_iff ρ n h).trans (self_iff ρ n d ok bd)
  rw [Term.closed ok zero ρ] at wrong
  rw [show d = .neg (readSerial (numbers t)) from rfl,eval_neg,readSerial_iff _ _ h,closed_iff s] at wrong
  have e := (agree m).symm.trans wrong
  exact (fun u => u (e.mpr u)) (fun v => e.mp v v)

def Defines (n : Nat) (P : Ty Nat) := ∃ t : Term, t.valid [] 0 ∧ t.bounded n ∧
  ∀ m, eval zero 0 t (Algebra.T.encode m) ↔ P m

theorem minimal (n : Nat) (P : Ty Nat) : Defines n P ↔
    ∃ t : Term, t.valid [] 0 ∧ t.bounded n ∧ data t ∧
      ∀ m, eval zero 0 t (Algebra.T.encode m) ↔ P m := by
  constructor
  · rintro ⟨t,s,b,e⟩
    exact ⟨numbers t,numbers_valid s,numbers_bounded b,numbers_data _,
      fun m => (closed_iff s zero m).trans (e m)⟩
  · rintro ⟨t,s,b,_,e⟩; exact ⟨t,s,b,e⟩

def witness (n m : Nat) := eval zero 0 (diagonal n) (Algebra.T.encode m)

theorem strict (n : Nat) : Defines (n+1) (witness n) ∧ ¬Defines n (witness n) :=
  ⟨⟨diagonal n,diagonal_valid n,diagonal_bounded n,fun _ => Iff.rfl⟩,
    by rintro ⟨t,s,b,e⟩; exact separates zero n s b (fun m => (e m).symm)⟩

theorem monotone {n m} (h : n ≤ m) {P} (d : Defines n P) : Defines m P := by
  obtain ⟨t,s,b,e⟩ := d
  exact ⟨t,s,bounded_mono h t b,e⟩

theorem order_iff (n m : Nat) : (∀ P, Defines n P → Defines m P) ↔ n ≤ m := by
  refine ⟨fun h => ?_,fun h _ => monotone h⟩
  exact Nat.le_of_not_gt fun k => (strict m).2 (h _ (monotone k (strict m).1))

end ProofSTT.Foundation.Hierarchy.Rank.Numeric
