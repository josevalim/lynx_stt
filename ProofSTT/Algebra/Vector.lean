import ProofSTT.Algebra.Declarations

/-! Indexed induction. The recursive set consists of pairs of an index and
a payload. Its fiber at n is exactly the existing runtime type of vectors. -/
namespace ProofSTT.Algebra.Vector
open Ty

def body (a : T) : T :=
  .join (.prod .nil .nil)
    (T.someVal T.top
      (.prod (T.succ (.var 0)) (.prod a.up.up (T.fiber (.var 1) (.var 0)))))

def vec (a n : T) : T := (body a).mu.fiber n

def Step (A R : SetV) : SetV := fun v =>
  v = .cons .nil .nil ∨
    ∃ n h t, v = .cons (.cons .nil n) (.cons h t) ∧ A h ∧ R (.cons n t)

theorem step (ρ : Model) (a : T) (R : SetV) :
    (body a).den (push R ρ) = Step (a.den ρ) R := by
  have zero : (T.prod .nil .nil).den (push R ρ) = one (.cons .nil .nil) :=
    T.pair_one _ _
  have ext (n : Val) (v : Val) :
      (T.prod (T.succ (.var 0)) (.prod a.up.up (T.fiber (.var 1) (.var 0)))).den
        (push (one n) (push R ρ)) v ↔
      ∃ h t, v = .cons (.cons .nil n) (.cons h t) ∧ a.den ρ h ∧ R (.cons n t) := by
    let m := push (one n) (push R ρ)
    change pair (pair (one .nil) (one n))
      (pair (a.up.up.den m) ((T.fiber (.var 1) (.var 0)).den m)) v ↔ _
    rw [T.pair_one]
    have w : a.up.up.den m = a.den ρ := by simp only [m,T.den_up]
    rw [w]
    cases v <;> try simp [pair]
    rename_i i y
    cases y <;> try simp
    rename_i h t
    rw [T.den_fiber _ _ _ _ (x := n) rfl]
    exact ⟨fun ⟨e,k⟩ => ⟨_,_,⟨e,⟨rfl,rfl⟩⟩,k⟩,
      by rintro ⟨_,_,⟨e,⟨rfl,rfl⟩⟩,k⟩; exact ⟨e,k⟩⟩
  funext v
  simp only [body,T.den_join,zero,T.den_someVal,ext,T.den_top,any,true_and,Step,one]

def indexed (A : SetV) : SetV := fun p =>
  ∃ n xs, p = .cons (T.encode n) xs ∧ lists.vec A n xs

theorem closed (A : SetV) : Step A (indexed A) ⊑ indexed A := by
  rintro _ (rfl | ⟨_,h,t,rfl,k,⟨n,xs,e,q⟩⟩)
  · exact ⟨0,_,rfl,rfl⟩
  · obtain ⟨rfl,rfl⟩ := Val.cons.inj e
    exact ⟨n+1,_,rfl,k,q⟩

theorem indexed_eq (ρ : Model) (a : T) :
    (body a).mu.den ρ = indexed (a.den ρ) := by
  apply Ty.ext
  · intro p h
    rw [T.den_mu] at h
    apply h
    rw [step]
    exact closed _
  · rintro _ ⟨n,xs,rfl,k⟩
    rw [T.den_mu]
    intro R c
    rw [step] at c
    induction n generalizing xs with
    | zero =>
      change xs = Val.nil at k
      subst xs
      exact c _ (.inl rfl)
    | succ n ih =>
      cases xs <;> try contradiction
      exact c _ (.inr ⟨_,_,_,rfl,k.1,ih _ k.2⟩)

theorem injective {m n} (e : T.encode m = T.encode n) : m = n := by
  induction m generalizing n with
  | zero => cases n <;> first | rfl | contradiction
  | succ m ih =>
    cases n with
    | zero => contradiction
    | succ n => exact congrArg Nat.succ (ih (Val.cons.inj e).2)

theorem correct (ρ : Model) (a : T) (n : Nat) :
    (vec a (T.numeral n)).den ρ = lists.vec (a.den ρ) n := by
  funext v
  apply propext
  rw [vec,T.den_fiber _ _ _ _ (T.numeral_den _ _),indexed_eq]
  constructor
  · rintro ⟨m,xs,e,k⟩
    obtain ⟨h,rfl⟩ := Val.cons.inj e
    exact (injective h).symm ▸ k
  · exact fun k => ⟨n,_,rfl,k⟩

theorem head (ρ : Model) (a : T) (n : Nat) :
    (vec a (T.numeral (n+1))).first.den ρ ⊑ a.den ρ := by
  intro x h
  rw [T.den_first,correct] at h
  obtain ⟨_,m⟩ := h
  exact m.1

theorem positive : (body (.var 0)).positive = true := by decide

end ProofSTT.Algebra.Vector
