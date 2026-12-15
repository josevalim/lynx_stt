import ProofSTT.Foundation.Trace.Regions

/-! If a point can be recognized by a closure on the union of the
tested domains, it can serve as one branch of a finite table. No
constraint is needed on that recognizer outside the union. -/
namespace ProofSTT.Foundation.Trace
open Ty Execution
open T (encode)

variable {f g x y z p : Val} {r : Result} {i o : Option Val} {A B C : VTy}
variable {S : Family} {xs : Inputs} {G : Graph Val} {n : Nat}

def Distinguishes (A : VTy) (x p : Val) :=
  ∀ y, A y → ∃ z, (Cmd.call p y).Runs z ∧ (z = .nil ↔ y = x)

def Separated (A : VTy) := ∀ x, A x → ∃ p, Distinguishes A x p

theorem Distinguishes.select_yes (k : Distinguishes A x p) (e : A x) :
    observes (select p f g) x o ↔ observes f x o := by
  obtain ⟨z,t,h⟩ := k _ e
  rw [select_seen t,ite_eq_left (h.mpr rfl)]

theorem Distinguishes.select_no (k : Distinguishes A x p) (e : A y) (m : y ≠ x) :
    observes (select p f g) y o ↔ observes g y o := by
  obtain ⟨z,t,h⟩ := k _ e
  rw [select_seen t,ite_eq_right (fun e => m (h.mp e))]

/-- A finite collection of required successes, with their tested domains. -/
abbrev Requests := List (VTy × Option Val × Nat)

def correct (S : Family) (xs : Inputs) (rs : Requests) :=
  ∀ A i n, (A,i,n) ∈ rs → A ∈ S ∧ xs[n]? = some i

structure Serves (S : Family) (xs : Inputs) (rs : Requests) (p : Val) : Prop where
  funs : callable p
  support : ∃ ys : List Val, ∀ x, active S x → ∀ o, observes p x o → x ∈ ys
  safe : ∀ A ∈ S, ordinary A (allowed xs A) p
  gives : ∀ A i n, (A,i,n) ∈ rs → Graph.accepts A i → ∃ x, A x ∧ (Cmd.call p x).Runs (encode n)

theorem Rich.serve (h : Rich S) (d : Separated (active S))
    {rs : Requests} (ok : correct S xs rs) : ∃ p, Serves S xs rs p := by
  induction rs with
  | nil =>
    refine ⟨forever,trivial,⟨[],?_⟩,?_,by simp⟩
    · exact fun x _ o k => False.elim (never_seen (forever_diverges x) k)
    · intro A _
      exact (pointwise ..).mpr ⟨trivial,fun x o _ k =>
        False.elim (never_seen (forever_diverges x) k)⟩
  | cons req rs ih =>
    obtain ⟨A,i,n⟩ := req
    obtain ⟨a,t⟩ := ok _ _ _ (.head _)
    obtain ⟨g,u⟩ := ih (fun _ _ _ m => ok _ _ _ (.tail _ m))
    by_cases acc : Graph.accepts A i
    · obtain ⟨ys,s⟩ := u.support
      obtain ⟨x,⟨c,m⟩,fresh⟩ := h A a i acc ys
      have ax : active S x := ⟨A,a,c⟩
      obtain ⟨p,k⟩ := d x ax
      let f := reply (some (encode n))
      refine ⟨select p f g,trivial,⟨x::ys,?_⟩,?_,?_⟩
      · intro y b o z
        by_cases e : y = x
        · exact List.mem_cons.mpr (.inl e)
        exact .tail _ (s y b o ((k.select_no b e).mp z))
      · intro B b
        apply (pointwise ..).mpr
        refine ⟨trivial,fun y o r z => ?_⟩
        by_cases e : y = x
        · subst y
          cases (seen_iff (reply_runs _ _)).mp ((k.select_yes ax).mp z)
          exact ⟨n,i,t,m B b r,rfl⟩
        exact ((pointwise ..).mp (u.safe B b)).2 _ _ r ((k.select_no ⟨B,b,r⟩ e).mp z)
      · intro B j l w r
        rcases List.mem_cons.mp w with e|w
        · cases e
          exact ⟨x,c,(k.select_yes (o := some (encode n)) ax).mpr (reply_runs _ _)⟩
        obtain ⟨y,b,q⟩ := u.gives _ _ _ w r
        have v : active S y := ⟨B,(ok _ _ _ (.tail _ w)).1,b⟩
        have neq : y ≠ x := fun e => fresh (e ▸ s y v (some (encode l)) q)
        exact ⟨y,b,(k.select_no (o := some (encode l)) v neq).mpr q⟩
    · refine ⟨g,u.funs,u.support,u.safe,?_⟩
      intro B j l w r
      rcases List.mem_cons.mp w with e|w
      · cases e; contradiction
      exact u.gives _ _ _ w r

def requests (S : Family) (xs : Inputs) : Requests :=
  S.flatMap fun A => xs.zipIdx.map fun (i,n) => (A,i,n)

theorem requested : (A,i,n) ∈ requests S xs ↔ A ∈ S ∧ xs[n]? = some i := by
  simp [requests,List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨_,u,_,_,p,rfl,rfl,rfl⟩; exact ⟨u,p⟩
  · rintro ⟨u,p⟩; exact ⟨A,u,i,n,p,rfl,rfl,rfl⟩

theorem Rich.routable (h : Rich S) (d : Separated (active S)) : Routable S := by
  intro xs
  obtain ⟨f,k⟩ := h.serve d (rs := requests S xs) (xs := xs) (fun _ _ _ => requested.mp)
  exact ⟨f,k.funs,fun A a => ⟨k.safe A a,fun _ _ r => k.gives _ _ _ (requested.mpr ⟨a,r⟩)⟩⟩

theorem separated_iff (h : Separated (active S)) : Reverse S ↔ Rich S :=
  ⟨fun k => k.routable.rich,fun k => (k.routable h).reverse⟩

end ProofSTT.Foundation.Trace
