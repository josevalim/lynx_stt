import ProofSTT.Foundation.Universe.Closed

/-!
The least closed collection containing a seed, and its finite iteration.
A nested chain of n small universes exists exactly when the first n
canonical stages are small. One host lift always supplies another step.
-/
namespace ProofSTT.Foundation.Universe

open Ty
universe u

def least (S : Subset.{u}) : Subset.{u} :=
  fun x => ∀ U, Closed U → S ⊑ U → U x

variable {S U V A : Subset.{u}}

theorem seed (S : Subset.{u}) : S ⊑ least S := fun x a _ _ s => s x a
theorem least_le (c : Closed U) (s : S ⊑ U) : least S ⊑ U := fun _ h => h _ c s

theorem inU_least (s : S ⊑ codes) :
    InU (least S) A ↔ ∀ U, Closed U → S ⊑ U → InU U A := by
  refine ⟨fun p _ c h => p.mono (least_le c h),fun p => ?_⟩
  have t := (p _ codes_closed s).small
  exact ⟨_,t.witness,fun U c h => (p U c h).named t.witness⟩

theorem least_closed (s : S ⊑ codes) : Closed (least S) where
  names := least_le codes_closed s
  base := (inU_least s).mpr (fun _ c _ => c.base)
  down p q := (inU_least s).mpr (fun _ c h => c.down (p.mono (least_le c h)) q)
  prod p q := (inU_least s).mpr (fun _ c h =>
    c.prod (p.mono (least_le c h)) (q.mono (least_le c h)))
  pow p := (inU_least s).mpr (fun _ c h => c.pow (p.mono (least_le c h)))
  union p q := (inU_least s).mpr (fun _ c h =>
    c.union (p.mono (least_le c h)) (fun x a => (q x a).mono (least_le c h)))

def stage : Nat → Subset.{u}
  | 0 => least Ty.empty
  | i+1 => least (stage i ⋓ boxes (stage i))

theorem stage_closed (i : Nat) : Closed.{u} (stage i) := by
  induction i with
  | zero => exact least_closed (fun _ a => a.elim)
  | succ i ih =>
    apply least_closed
    exact fun _ h => h.elim (ih.names _) (fun b => ⟨_,b⟩)

theorem stage_sub (i : Nat) : stage.{u} i ⊑ stage (i+1) :=
  fun x h => seed _ x (.inl h)

theorem cumulative {i j : Nat} (h : i ≤ j) : stage.{u} i ⊑ stage j := by
  induction h with
  | refl => exact Ty.refl _
  | step h ih => exact Ty.trans ih (stage_sub _)

theorem stage_in {i : Nat} (h : IsSmall.{u} (stage i)) : InU.{u} (stage (i+1)) (stage i) :=
  ⟨_,h.witness,seed _ _ (.inr h.witness)⟩

theorem stage_above {i j} (h : IsSmall.{u} (stage i)) (e : i < j) : InU.{u} (stage j) (stage i) :=
  (stage_in h).mono (cumulative e)

theorem stage_strict {i j} (h : IsSmall.{u} (stage i)) (e : i < j) : ¬stage.{u} j ⊑ stage i :=
  fun k => no_containment h.witness (k _ ((stage_above h e).named h.witness))

theorem stabilizes {i} (h : ¬IsSmall.{u} (stage i)) : stage.{u} (i+1) = stage i := by
  apply Ty.ext _ (stage_sub _)
  apply least_le (stage_closed _)
  rw [unboxed h]
  exact fun _ t => t.elim id False.elim

/-- U is closed and can host a chain of n smaller closed universes. -/
def Room (U : Subset.{u}) : Nat → Prop
  | 0 => Closed U
  | n+1 => Closed U ∧ ∃ V, V ⊑ U ∧ InU U V ∧ Room V n

abbrev Supports (n : Nat) := Room.{u} codes n

theorem Room.closed {n} (p : Room U n) : Closed U := by
  cases n
  · exact p
  · exact p.1

theorem Room.bound {n} (p : Room U n) : stage n ⊑ U := by
  induction n generalizing U with
  | zero => exact least_le p.closed (fun _ h => h.elim)
  | succ i ih =>
    obtain ⟨c,V,e,h,k⟩ := p
    have m := ih k
    apply least_le c
    exact fun _ b => b.elim (Ty.trans m e _) (fun q => (c.down h m).named q)

theorem Room.raised {n} (p : Room U n) : Room (higherSet U) n := by
  induction n generalizing U with
  | zero => exact p.closed.higher
  | succ i ih =>
    obtain ⟨c,V,e,h,k⟩ := p
    exact ⟨c.higher,_,higher_mono e,higher_inU h,ih k⟩

theorem Room.name {n} (p : Room U (n+1)) : InU U (stage n) := by
  obtain ⟨c,_,_,h,k⟩ := p
  exact c.down h k.bound

theorem small_stages {i j} (h : IsSmall.{u} (stage j)) (k : i ≤ j) :
    IsSmall.{u} (stage i) := h.sub (cumulative k)

theorem stage_room {i} (h : IsSmall.{u} (stage i)) : Room.{u} (stage i) i := by
  induction i with
  | zero => exact stage_closed 0
  | succ i ih =>
    have t := h.sub (stage_sub i)
    exact ⟨stage_closed _,_,stage_sub i,stage_in t,ih t⟩

theorem room_succ_iff {n} (c : Closed U) :
    Room U (n+1) ↔ InU U (stage n) ∧ stage n ⊑ U :=
  ⟨fun h => ⟨h.name,Ty.trans (stage_sub _) h.bound⟩,
    fun h => ⟨c,_,h.2,h.1,stage_room h.1.small⟩⟩

theorem supports_iff {n} : Supports.{u} (n+1) ↔ IsSmall.{u} (stage n) :=
  ⟨fun h => h.name.small,fun h => ⟨codes_closed,_,(stage_closed _).names,
    inU_codes.mpr h,stage_room h⟩⟩

theorem Supports.up {n} (h : Supports.{u} n) : Supports.{u+1} (n+1) :=
  ⟨codes_closed,_,higher_codes,inU_codes.mpr (higher_small _),h.raised⟩

theorem ground : Supports.{u} 0 := codes_closed
theorem first : Supports.{u+1} 1 := ground.up
theorem second : Supports.{u+2} 2 := first.up
theorem third : Supports.{u+3} 3 := second.up

end ProofSTT.Foundation.Universe
