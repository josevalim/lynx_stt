import ProofSTT.Foundation.Visibility.Fixed

/-! A direct translation into expressions without indexed unions.
A fixed improper pair carries an identity test. This is a finite
machine value and has no observer-specific semantics. -/
namespace ProofSTT.Foundation.Boundary.Visibility.Compiler
open Ty T
open Point (idFn member singleton swap)

variable {a b t : T} {A B M : VTy} {ρ σ : Model} {v x y z f e : Val} {n k : Nat}

def probe (p : T) : T := input (.prod (.meet (.lit idFn) p) (.atom ""))
def ask (u : T) := ex (.meet (.var 0) (probe (.meet singleton u)))
def compile (a : T) := ask (member a)

theorem probe_iff (ρ : Model) (p : T) (v) :
    (probe p).den ρ v ↔ awake v ∧ p.den ρ idFn := by
  rw [probe,input_iff]
  constructor
  · rintro ⟨c,w,m,u⟩
    cases w <;> try contradiction
    obtain ⟨⟨rfl,k⟩,rfl⟩ := m
    exact ⟨⟨c,_,by decide,u⟩,k⟩
  · rintro ⟨⟨c,x,m,u⟩,k⟩
    exact ⟨c,.cons idFn (.atom ""),⟨⟨rfl,k⟩,rfl⟩,
      fun d => u (Behavior.test_order.mp (upper m idFn) _ d)⟩

theorem compile_iff (ρ : Model) (a : T) (v) :
    (compile a).den ρ v ↔ awake v ∧ a.den ρ v := by
  rw [compile,ask,den,eval_ex]
  change (∃ X, X v ∧ (probe _).den (push X ρ) v) ↔ _
  constructor
  · rintro ⟨X,p,m⟩
    obtain ⟨u,c,d⟩ := (probe_iff ..).mp m
    obtain ⟨x,rfl⟩ := (Point.one_iff (push X ρ)).mp c
    cases p
    exact ⟨u,(Point.member_iff ..).mp d⟩
  · rintro ⟨u,k⟩
    exact ⟨one v,rfl,(probe_iff ..).mpr ⟨u,(Point.one_iff ..).mpr ⟨_,rfl⟩,
      (Point.member_iff ..).mpr k⟩⟩

theorem plain_compile (a : T) : plain (compile a) := by
  simp [compile,ask,probe,input,ex,plain,fragment,funs,atom,Point.singleton,Point.plain_member]

theorem scoped_compile (p : a.scopedAt k) : (compile a).scopedAt k := by
  simp [compile,ask,probe,input,ex,scopedAt,funs,atom,Point.singleton,Point.scoped_member p]

theorem wide (h : Wide (a.den ρ)) : (compile (total a b)).den ρ = (total a b).den ρ := by
  funext f; apply propext
  rw [compile_iff]
  exact ⟨And.right,fun p => ⟨required h p,p⟩⟩

end ProofSTT.Foundation.Boundary.Visibility.Compiler
