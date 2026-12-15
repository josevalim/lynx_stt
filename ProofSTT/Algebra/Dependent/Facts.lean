import ProofSTT.Algebra.Dependent.Execution

/-!
Four derived implications about images and singleton sets. The replay
instruction checks the entire conclusion and requires a proof of the
corresponding premise. No type constructor or external oracle is added.
-/
namespace ProofSTT.Algebra.Dependent
open Ty T

inductive Fact where
  | capture (env : List T) (body : Expr)
  | evaluate (env : List T) (body : Term) (arg : T)
  | invoke (fn arg result : T)
  | unpack (p domain family : T)
  deriving Repr

namespace Fact

def premise : Fact → T
  | .capture ts _ => named ts
  | .evaluate ts b x => .meet (named (x::ts)) (single (b.out (x::ts)))
  | .invoke f x a => .meet (single f) (.meet (single x) (inc f (.arr x a)))
  | .unpack p a b => typed p (sum a b)

def claim : Fact → T
  | .capture ts b => single (T.close ts b)
  | .evaluate ts b x => inc (T.close ts b.erase) (.arr x (b.out (x::ts)))
  | .invoke f x a => typed (call f x) a
  | .unpack p a b => .meet (typed (fst p) a)
      (.meet (typed (snd p) (b.inst (fst p))) (eqv p (tuple (fst p) (snd p))))

theorem sound (R : Behavior) (comp : Compatible R) (ρ : Model) (f : Fact) (v : Val) :
    f.premise.interp R ρ v → f.claim.interp R ρ v := by
  intro h
  cases f with
  | capture ts b =>
    obtain ⟨σ,k⟩ := (named_iff ..).mp h
    exact (interp_single ..).mpr ⟨_,k.close _⟩
  | evaluate ts b x =>
    obtain ⟨σ,n⟩ := (named_iff ..).mp h.1
    obtain ⟨w,e⟩ := (interp_single ..).mp h.2
    have output : (b.out (x::ts)).interp R ρ w := by rw [e]; rfl
    obtain ⟨run,M⟩ := comp
    obtain ⟨d,k⟩ := execute M n output
    apply (interp_inc ..).mpr
    cases n with
    | @cons _ y _ σ hx p =>
      rw [p.close,one_sub]
      intro z m
      change x.interp R ρ z at m
      rw [hx] at m
      cases m
      exact ⟨w,M.calls.mpr ⟨d+1,M.layer k⟩,output⟩
  | invoke f x a =>
    obtain ⟨g,u⟩ := (interp_single ..).mp h.1
    obtain ⟨t,s⟩ := (interp_single ..).mp h.2.1
    have k : f.interp R ρ ⊑ R.arrow (x.interp R ρ) (a.interp R ρ) :=
      (interp_inc ..).mp h.2.2
    obtain ⟨y,r,m⟩ := k g (by rw [u]; rfl) t (by rw [s]; rfl)
    apply (typed_iff ..).mpr
    refine ⟨y,?_,m⟩
    funext w
    apply propext
    rw [interp_call,u,s]
    constructor
    · rintro ⟨_,_,rfl,rfl,p⟩
      exact R.unique p r
    · rintro rfl
      exact ⟨_,_,rfl,rfl,r⟩
  | unpack p a b =>
    obtain ⟨z,k,m⟩ := (typed_iff ..).mp h
    obtain ⟨x,y,rfl,u,w⟩ := (sum_iff ..).mp m
    have l : (fst p).interp R ρ = one x := by
      funext t; apply propext; simp [fst_iff,k,one,pack]
    have r : (snd p).interp R ρ = one y := by
      funext t; apply propext; simp [snd_iff,k,one,pack]
    have e : (tuple (fst p) (snd p)).interp R ρ = p.interp R ρ := by
      change Algebra.pair ((fst p).interp R ρ) (Algebra.pair ((snd p).interp R ρ) (one .nil)) = _
      rw [l,r,tuple_one,k]
    have q : (b.inst (fst p)).interp R ρ y := by rw [interp_inst,l]; exact w
    exact ⟨(typed_iff ..).mpr ⟨_,l,u⟩,(typed_iff ..).mpr ⟨_,r,q⟩,
      (interp_inc ..).mpr (by rw [e]; exact Ty.refl _),
      (interp_inc ..).mpr (by rw [e]; exact Ty.refl _)⟩

end Fact
end ProofSTT.Algebra.Dependent
