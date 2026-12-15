import ProofSTT.Foundation.Map.Transport

/-!
Length preservation by executable map for every pair of semantic
element types and every runtime numeral. The checker sees a finite
stream of ranked rules with three nested runtime certificates.
-/
namespace ProofSTT.Foundation.Hierarchy.Map
open Term Derivation Higher Higher.Peano Vectors
open RelationalMap (fn)

def result : Proof types ctx (every 0 numbers output) := by
  let d := Peano.induction lengthValid startVectors nextVectors
  let h := Recursor.openNumbers d
  let k := done (valid_vec (a := .var 3) rfl (valid_here ..))
    (valid_vec (a := .var 2) rfl (valid_here ..))
  exact universal (k.mp h)

def property (a b n : Term) :=
  inc 0 (.lit fn) (total (total a b) (total (vec 0 a n) (vec 0 b n)))

def statement :=
  everyType 0 (everyType 0 (every 0 numbers (property (.var 2) (.var 1) (.var 0))))

def proof : Proof [] [] statement := by
  let g : Proof [0,0] [] (everyType 0 (imp (matchesR 0) (every 0 numbers output))) :=
    generalize (Derivation.introH result)
  let t := Term.prod Term.top (.var 0)
  let v : t.valid [0,0] 0 := rfl
  let m := (g.instantiate v).mp (same (Scoped.nil _) v)
  exact generalize (generalize m)

theorem checked : proof.certificate.check := proof.accepted

theorem meaning (ρ : Assignment) (a b n : Term) {m : Nat}
    (e : eval ρ 0 n = Ty.one (Recursor.number m)) :
    holds ρ (property a b n) ↔
      ((eval ρ 0 a ⇛ eval ρ 0 b) ⇛
        (lists.vec (eval ρ 0 a) m ⇛ lists.vec (eval ρ 0 b) m)) fn := by
  rw [property,holds_inc,eval_total,eval_total,eval_total,Vectors.eval_vec e,
    Vectors.eval_vec e,Vectors.runtime,Vectors.runtime]
  exact one_le ..

theorem map_vectors (A B : VTy) (n : Nat) :
    ((A ⇛ B) ⇛ (lists.vec A n ⇛ lists.vec B n)) fn := by
  let ρ := add (i := 0) B (add (i := 0) A Hierarchy.zero)
  have f : holds Hierarchy.zero statement := Goal.fact proof.sound (by simp [Satisfies])
  rw [statement,holds_everyType] at f
  have g := f A
  rw [holds_everyType] at g
  have v := g B
  rw [holds_every] at v
  let u := v (Recursor.number n) (nats.mem _ n)
  have e : eval (Recursor.atNumber ρ n) 0 (.var 0) = Ty.one (Recursor.number n) := by
    simp [Recursor.atNumber]
  have k := (meaning _ (.var 2) (.var 1) _ e).mp u
  simpa only [Recursor.atNumber,ρ,eval_var,add_next,add_here] using k

theorem run {A B : VTy} {f : Val} (h : (A ⇛ B) f) :
    ∃ g, (Cmd.call fn f).Runs g ∧ ∀ n, (lists.vec A n ⇛ lists.vec B n) g := by
  obtain ⟨g,u,_⟩ := (map_vectors A B 0).2 f h
  exact ⟨g,u,fun n => ((map_vectors A B n).2 f h).result u⟩

def exampleProof : Examples.Checked := ⟨"mapLength",proof.certificate,checked⟩

end ProofSTT.Foundation.Hierarchy.Map
