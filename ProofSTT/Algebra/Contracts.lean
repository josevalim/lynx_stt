import ProofSTT.Algebra.Kernel

/-!
Sample verified contracts. Terms use a separate de Bruijn context from
types. In the step of map, the result, head, tail and original list precede f.
-/
namespace ProofSTT.Algebra.Contracts
open T

def composition : Certificate :=
  let a := T.var 2
  let b := T.var 1
  let c := T.var 0
  let f := T.arr b c
  let g := T.arr a b
  let body := Annotation.lam g (.lam a (.app (.var 2) (.app (.var 1) (.var 0))))
  ⟨.lam body.erase,.all (.all (.all (.arr f (.arr g (.arr a c))))),
    [.allR,.allR,.allR,.program f body,.refl,.refl,.refl]⟩

def map : Certificate :=
  let a := T.var 1
  let b := T.var 0
  let f := T.arr a b
  let step := Annotation.cons (.app (.var 4) (.var 1)) (.var 0)
  let loop := Annotation.recList a b.listOf .nil step
  let body := Annotation.lam a.listOf (.app loop (.var 0))
  ⟨.lam body.erase,.all (.all (.arr f (.arr a.listOf b.listOf))),
    [.allR,.allR,.program f body,.refl,.refl,
     .fold b.listBody,.inl,.refl,.fold b.listBody,.inr,.refl,.refl]⟩

def duplicate : Certificate :=
  let a := T.var 0
  let body := Annotation.cons (.var 0) (.var 0)
  ⟨.lam body.erase,pi top (.prod a a),[.allR,.into,.left,.program a body,.refl]⟩

theorem composition_checked : composition.check = true := by decide +kernel
theorem map_checked : map.check = true := by decide +kernel
theorem duplicate_checked : duplicate.check = true := by decide +kernel

/-- The inferred type binds the input and output types of the function
independently. The output list contract holds for arbitrary value sets. -/
theorem map_total (A B : SetV) (f : Val) (hf : contract A B f) :
    ∃ g, (Cmd.call (.closure (.lam (.app (.recList .nil
      (.cons (.app (.var 4) (.var 1)) (.var 0))) (.var 0))) []) f).Runs g ∧
        contract (lists A) (lists B) g := by
  let ρ : Model := fun _ => Ty.empty
  have h := Certificate.sound map_checked ρ _ rfl A B f hf
  obtain ⟨g,k,m⟩ := h
  refine ⟨g,k,?_⟩
  let σ := push B (push A ρ)
  change contract ((T.var 1).listOf.den σ) ((T.var 0).listOf.den σ) g at m
  rw [Guarded.list_agrees,Guarded.list_agrees] at m
  exact m

end ProofSTT.Algebra.Contracts
