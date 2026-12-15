import ProofSTT.Foundation.Visibility.Compiler.Rules

/-! A closed type transforming a domain's syntax code into the
code of a plain type. Its graph is total and functional on codes.
Wide domains are exactly where this particular translation works. -/
namespace ProofSTT.Foundation.Boundary.Visibility.Compiler
open Ty T
open Point (idFn member singleton swap)
open Decision (blank Permitted Selected)
open Hierarchy.Truth (code parse unary binary index)

variable {a b t : T} {A B M : VTy} {ρ σ : Model} {v x y z f e : Val} {n k : Nat}
open Decision (bin tag product)

def contractCode (x : T) : T :=
  bin 6 (bin 8 x (.lit (code top)))
    (tag 3 (bin 9 x (.lit (code (.arr (.var 0) .bot)))))

def askCode (y : T) : T :=
  let check := bin 6 (.lit (code (.lit idFn))) (bin 6 (.lit (code singleton)) y)
  let pair := bin 7 check (.lit (code (.atom "")))
  let test := bin 6 (.lit (code funs)) (tag 3 (bin 8 pair (.lit (code .bot))))
  tag 3 (tag 4 (tag 3 (bin 6 (.lit (code (.var 0))) test)))

theorem contract_iff (h : a.den ρ = one (code t)) :
    (contractCode a).den ρ = one (code (totality t)) := by
  unfold den at *
  simp only [contractCode,tag,bin,product,eval_lit,h,pair_one]
  rfl

theorem ask_iff (h : a.den ρ = one (code t)) :
    (askCode a).den ρ = one (code (ask t)) := by
  unfold den at *
  simp only [askCode,tag,bin,product,eval_lit,h,pair_one]
  rfl

def relation : T :=
  .iUnion top (.iUnion top
    (whenTrue (process (contractCode (.var 1)) (.var 0)) (.prod (.var 1) (askCode (.var 0)))))

set_option maxRecDepth 8192 in
theorem relation_scoped : relation.scopedAt 0 := by decide

theorem relation_iff (ρ : Model) (t : T) (v) :
    relation.den ρ (.cons (code t) v) ↔ v = code (compile (totality t)) := by
  have prop : (process (contractCode (.var 1)) (.var 0)).Proposition := fun _ _ _ p => p.1
  simp only [relation,den,eval_iUnion,eval_top,any,true_and,when_prop _ _ _ _ _ prop,product,
    eval_var,push]
  constructor
  · rintro ⟨x,y,k,u,m⟩
    cases u
    have d := (process_iff (ρ := push (one y) (push (one (code t)) ρ))
      (b := .var 0) (t := totality t) (y := y) (contract_iff rfl) rfl).mp k
    subst y
    have e := ask_iff (ρ := push (one (code (member (totality t)))) (push (one (code t)) ρ))
      (a := .var 0) (t := member (totality t)) rfl
    unfold den at e
    rw [e] at m
    exact m
  · rintro rfl
    let y := code (member (totality t))
    let σ := push (one y) (push (one (code t)) ρ)
    refine ⟨code t,y,?_,rfl,?_⟩
    · exact (process_iff (ρ := σ) (t := totality t) (y := y)
        (contract_iff (a := .var 1) rfl) (b := .var 0) rfl).mpr rfl
    change (askCode (.var 0)).den σ _
    rw [ask_iff (t := member (totality t)) (by rfl)]
    rfl

end ProofSTT.Foundation.Boundary.Visibility.Compiler
