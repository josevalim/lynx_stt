import ProofSTT.Foundation.Hierarchy.Higher.Proof.Deduction

/-!
Every open derivation also gives a closed theorem. First discharge
hypotheses, then abstract the free variables in de Bruijn order.
-/
namespace ProofSTT.Foundation.Hierarchy.Higher
namespace Deduction

def discharge {Γ} : Hypotheses Γ → Form Γ .prop → Form Γ .prop
  | [], p => p
  | q::qs, p => discharge qs (.implies q p)

def abstractVars : {Γ : List Kind} → Form Γ .prop → Form [] .prop
  | [], p => p
  | a::_, p => abstractVars (.every a p)

variable {Γ : List Kind} {ps : Hypotheses Γ} {p : Form Γ .prop}

def dischargeProof : {ps : Hypotheses Γ} → {p : Form Γ .prop} →
    Deduction ps p → Deduction [] (discharge ps p)
  | [], _, h => h
  | q::qs, p, h => @dischargeProof qs (.implies q p) (.intro h)

def abstractProof : {Γ : List Kind} → {p : Form Γ .prop} →
    Deduction [] p → Deduction [] (abstractVars p)
  | [], _, h => h
  | a::Γ, p, h => @abstractProof Γ (.every a p) (.allI (ps := []) h)

def close (d : Deduction ps p) : Deduction [] (abstractVars (discharge ps p)) :=
  abstractProof (dischargeProof d)

theorem abstract_iff :
    (abstractVars p).value emptyEnv ↔ ∀ ν : Values Γ, p.value ν := by
  induction Γ with
  | nil =>
    constructor
    · intro h ν
      have e : @ν = @emptyEnv := by funext a i; cases i
      exact Eq.mpr (congrArg (fun env : Values [] => p.value env) e) h
    · exact fun h => h emptyEnv
  | cons a Γ ih =>
    rw [abstractVars,ih]
    constructor
    · intro h ν
      let tail : Values Γ := fun x => ν (.next x)
      have e : @ν = @extendEnv Γ a tail (ν .here) := by
        funext b i; cases i <;> rfl
      exact Eq.mpr (congrArg (fun env : Values (a::Γ) => p.value env) e) (h tail (ν .here))
    · exact fun h ν x => h (extendEnv ν x)

theorem discharge_iff (ν : Values Γ) :
    (discharge ps p).value ν ↔ (∀ q ∈ ps, q.value ν) → p.value ν := by
  induction ps generalizing p with
  | nil => simp [discharge]
  | cons q qs ih =>
    rw [discharge,ih,Form.value]
    simp only [List.forall_mem_cons]
    constructor
    · exact fun h k => h k.2 k.1
    · exact fun h k l => h ⟨l,k⟩

theorem sound_open (d : Deduction ps p) (ν : Values Γ) (h : ∀ q ∈ ps, q.value ν) :
    p.value ν :=
  (discharge_iff ν).mp (abstract_iff.mp d.close.sound ν) h

end Deduction
end ProofSTT.Foundation.Hierarchy.Higher
