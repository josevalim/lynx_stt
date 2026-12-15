import ProofSTT.Foundation.Universe.Indexed.Length

/-!
The vector declaration has the intended inhabitants at every length.
In particular, the induction theorem is not vacuous, and a forged
index cannot be repaired by changing the proof stream.
-/
namespace ProofSTT.Foundation.Universe.Indexed.Vectors
open Ty
open Omega (Term typed)
open Omega.Term (truth top inc eqv single every)
open Universe.Examples
universe u

variable {ρ : Env.{u}} {x₀ i v w f g : Obj.{u}} {k : Constructor} {x₁ : Term}

noncomputable section

def line (v : Obj.{u}) := (IsSmall.point (node (num 0) v)).code

theorem call (v : Obj.{u}) : applyTo (line v) (num 0) = one v := by
  funext t
  simp [line,applyTo,fiber,one]

theorem line_eq {w : Obj.{u}} : line v = line w ↔ v = w := by
  constructor
  · intro h
    apply one_inj
    rw [← call v,← call w,h]
  · exact congrArg line

def store : List Nat → Obj.{u}
  | [] => node (mark zero (num 0) (num 0)) IsSmall.bot.code
  | y::ys => node (mark next (num (ys.length+1)) (node (num ys.length) (num y))) (line (store ys))

theorem inject : Function.Injective store.{u} := by
  intro xs
  induction xs with
  | nil =>
    rintro (_|⟨b,bs⟩) h
    · rfl
    · exact (distinct (show zero.tag ≠ next.tag by decide) h).elim
  | cons a xs ih =>
    rintro (_|⟨b,bs⟩) h
    · exact (distinct (show next.tag ≠ zero.tag by decide) h).elim
    · obtain ⟨_,m,w⟩ := injective.mp h
      rw [num_eq.mp (node_eq.mp m).2,ih (line_eq.mp w)]

theorem stored_at (ρ : Env.{u}) (xs : List Nat) (t : Term) :
    eval ρ (indexedBy t) (store xs) ↔ eval ρ t (num xs.length) := by
  rw [indexedBy,eval_prod,eval_prod,eval_top]
  cases xs <;> exact index_at _

theorem slot (ρ : Env.{u}) (i v x) :
    condition ρ next.request (node i v) x = one i := by
  change eval _ (projL (.var 1)) = _
  apply proj_left
  rfl

theorem nil_maps (B : Obj.{u} → Subset.{u}) : maps Ty.empty B IsSmall.bot.code := by
  refine ⟨⟨_,fun _ k => False.elim k,IsSmall.bot.witness⟩,?_⟩
  exact fun _ e => e.elim

theorem cons_maps {B : Obj.{u} → Subset.{u}} (p : B (num 0) v) :
    maps (one (num 0)) B (line v) := by
  refine ⟨⟨_,?_,(IsSmall.point _).witness⟩,?_⟩
  · rintro _ rfl; exact sums_at.mpr ⟨rfl,p⟩
  · rintro _ rfl; exact ⟨_,call v⟩

theorem stored (ρ : Env.{u}) (xs : List Nat) : eval ρ vec.all (store xs) := by
  induction xs with
  | nil =>
    apply introduction valid_vec (k := zero) List.mem_cons_self (v := num 0) rfl rfl
    rw [family,Constructor.kids,eval_args]
    exact nil_maps _
  | cons a xs ih =>
    have e : eval ρ next.fields (node (num xs.length) (num a)) := by
      rw [show next.fields = sumTy numbers numbers from rfl,eval_sum,eval_numbers]
      apply sums_at.mpr
      exact ⟨num_in _,by rw [family,eval_numbers]; exact num_in _⟩
    apply introduction valid_vec (k := next) (by simp [vec]) e
      ((congrFun (next_result ρ _ _) _).mpr rfl)
    rw [family,Constructor.kids,eval_args]
    apply cons_maps
    refine ⟨ih,?_⟩
    rw [condition,stored_at]
    exact (congrFun (slot ρ _ _ _) _).mpr rfl

theorem all_stored (h : eval ρ vec.all v) : ∃ xs, v = store xs := by
  rw [Decl.all,eval_data] at h
  apply Indexed.induction _ h
  intro l f m z ih
  obtain ⟨k,w,v,q,i,r,rfl⟩ := (eval_labels ..).mp m
  rw [← local_kids valid_vec w,family,Constructor.kids,eval_args] at z
  rcases List.mem_cons.mp w with e|w
  · subst k
    have vi : v = num 0 := q
    have ii : i = num 0 := r
    have ef : f = IsSmall.bot.code := maps.ext z (nil_maps _) (fun _ m => False.elim m)
    exact ⟨[],by rw [vi,ii,ef]; rfl⟩
  · have e := List.mem_singleton.mp w
    subst k
    rw [show next.fields = sumTy numbers numbers from rfl,eval_sum,eval_numbers] at q
    obtain ⟨j,o,rfl,_,a⟩ := sums_iff.mp q
    rw [family,eval_numbers] at a
    obtain ⟨b,rfl⟩ := a
    obtain ⟨y,e⟩ := z.2 (num 0) rfl
    have u : applyTo f (num 0) y := (congrFun e _).mpr rfl
    obtain ⟨xs,rfl⟩ := ih _ _ u
    have k := (z.result u).2
    have ef : f = line (store xs) :=
      maps.ext z (cons_maps k) (fun _ p => by
        have h : _ = num 0 := p
        rw [h,e,call])
    have req := k.2
    rw [condition,stored_at] at req
    have nj : num xs.length = j := (congrFun (slot ρ _ _ _) _).mp req
    have ii : i = node (runtime .nil) j := (congrFun (next_result ρ _ _) i).mp r
    exact ⟨b::xs,by rw [ii,← nj,ef]; rfl⟩

theorem exact_at (ρ : Env.{u}) (t : Term) (i : Nat) (e : eval ρ t = one (num i)) (v) :
    eval ρ (vec.atIndex t) v ↔ ∃ xs : List Nat, xs.length = i ∧ v = store xs := by
  constructor
  · intro m
    obtain ⟨xs,rfl⟩ := all_stored (ρ := ρ) (v := v) m.1
    exact ⟨xs,num_eq.mp ((congrFun e _).mp ((stored_at ..).mp m.2)),rfl⟩
  · rintro ⟨xs,rfl,rfl⟩
    exact ⟨stored ρ xs,(stored_at ..).mpr ((congrFun e _).mpr rfl)⟩

theorem cons_checked : consIntro.check := by
  have c := List.all_eq_true.mp accepted _ (examples.get_mem ⟨5,by decide⟩)
  exact c

theorem one_index (ρ : Env.{u}) : eval ρ lengthOne = one (num 1) := by
  rw [lengthOne,eval_inst,packet,eval_prod,eval_truth,product_one]
  exact next_result ..

theorem no_zero (ρ : Env.{u}) : ¬holds ρ (typed singleton (vec.atIndex truth)) := by
  intro h
  have pos : holds ρ (typed singleton (vec.atIndex lengthOne)) :=
    Certificate.sound cons_checked ρ ground (num 0) rfl
  obtain ⟨t,e,m⟩ := holds_typed.mp pos
  obtain ⟨s,a,b⟩ := holds_typed.mp h
  have ts := one_inj (e.symm.trans a)
  subst s
  have z : num.{u} 1 = num 0 := disjoint (admitted ρ) valid_vec m b (one_index ρ) rfl
  exact Nat.one_ne_zero (num_eq.mp z)

theorem reject (rs : List Rule) :
    (theoremOf (typed singleton (vec.atIndex truth)) rs).check = false := by
  apply Bool.eq_false_iff.mpr
  intro c
  exact no_zero emptyEnv.{0} (Certificate.sound c _ ground (num 0) rfl)

theorem one_result (ρ : Env.{u}) :
    eval ρ (vec.run branches singleton) = one (num 1) := by
  have pos : holds ρ (typed singleton (vec.atIndex lengthOne)) :=
    Certificate.sound cons_checked ρ ground (num 0) rfl
  exact ((holds_eqv ..).mp (length_at pos ((holds_single ..).mpr ⟨_,one_index ρ⟩))).trans
    (one_index ρ)

end
end ProofSTT.Foundation.Universe.Indexed.Vectors
