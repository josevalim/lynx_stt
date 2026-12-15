import ProofSTT.Foundation.Universe.Sorts.Proof.Levels

/-! No variable introduced by the fixed point, the dispatch or the
graph of recursive calls can capture an external parameter. -/
namespace ProofSTT.Foundation.Universe.Indexed
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u


variable {ρ : Env.{u}} {x y a b c p q t r s f g z : Term} {v w l i j o m F G : Obj.{u}}
  {d : Decl} {k k' : Constructor} {bs : List Branch} {n : Nat} {u₀ : Term}
open Omega.Term (valid_bind valid_mu valid_up valid_rename valid_inst)

theorem Decl.constructor_scope (h : d.valid n) (m : k ∈ d.constructors) :
    k.fields.valid n ∧ k.result.valid (n+1) ∧ k.arity.valid (n+1) ∧ k.request.valid (n+2) := by
  have v := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2 k m
  simpa [Constructor.valid,and_assoc] using v

theorem Decl.branch (h : d.complete n bs) (m : k ∈ d.constructors) :
    ∃ b ∈ bs, b.tag = k.tag ∧ chooseBranch bs k.tag = b.rhs ∧ b.rhs.valid (n+3) := by
  obtain ⟨e,g⟩ := Bool.and_eq_true_iff.mp h
  have s : k.tag ∈ bs.map Branch.tag := by
    rw [of_decide_eq_true e]
    exact List.mem_map.mpr ⟨k,m,rfl⟩
  unfold chooseBranch
  cases v : bs.find? (fun b => b.tag == k.tag) with
  | none =>
    obtain ⟨b,w,t⟩ := List.mem_map.mp s
    have := List.find?_eq_none.mp v b w
    simp [t] at this
  | some b =>
    have u := List.mem_of_find?_eq_some v
    exact ⟨b,u,by simpa using List.find?_some v,rfl,List.all_eq_true.mp g b u⟩

theorem alternatives_valid {ks : List Constructor} {g : Constructor → Term}
    (h : ∀ k ∈ ks, (g k).valid n) : (alternatives g ks).valid n := by
  unfold alternatives
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.foldr_cons]
    exact Bool.and_eq_true_iff.mpr ⟨h k List.mem_cons_self,ih (fun _ m => h _ (List.mem_cons_of_mem _ m))⟩

theorem dispatch_valid {ks : List Constructor} {g : Constructor → Term}
    (s : x.valid n) (h : ∀ k ∈ ks, (g k).valid n) : (dispatch x g ks).valid n := by
  apply alternatives_valid
  intro k m
  simp [tagOf,projL,projR,collect,refineBy,tagTy,top,Term.valid,s,h k m]

theorem replace_valid {slot : Nat} (h : t.valid n) : (t.bind (replaceField slot)).valid n := by
  apply valid_bind h
  intro i w
  rw [replaceField]
  split
  · subst i
    simp [fieldOf,projR,collect,refineBy,top,Term.valid,w]
  · exact decide_eq_true w

theorem Decl.valid_labels (h : d.valid n) : d.labels.valid n := by
  apply alternatives_valid
  intro k m
  obtain ⟨a,b,_⟩ := Decl.constructor_scope h m
  simp [Constructor.space,Constructor.label,tagTy,Term.valid,a,b]

theorem Decl.valid_ports (h : d.valid n) : d.ports.valid (n+1) := by
  apply dispatch_valid (by simp [Term.valid])
  exact fun _ m => replace_valid (Decl.constructor_scope h m).2.2.1

theorem Decl.valid_filter (h : d.valid n) : d.filter.valid (n+2) := by
  apply dispatch_valid (by simp [Term.valid])
  intro k m
  have e := replace_valid (slot := 1) (Decl.constructor_scope h m).2.2.2
  simp [indexedBy,top,Term.valid,e]

theorem Decl.valid_action (h : d.complete n bs) : (d.action bs).valid (n+3) := by
  apply dispatch_valid (by simp [Term.valid])
  intro k m
  obtain ⟨b,_,_,e,w⟩ := Decl.branch h m
  apply replace_valid
  rwa [e]

theorem data_valid (ha : a.valid n) (hb : b.valid (n+1)) (hc : c.valid (n+2)) :
    (data a b c).valid n := by
  have e : (under2 c).valid (n+3) := by
    apply valid_rename hc
    rintro (_|_|i) t
    · exact Nat.zero_lt_succ _
    · exact Nat.succ_lt_succ (Nat.zero_lt_succ _)
    · exact Nat.succ_lt_succ t
  apply valid_mu
  simp [layerTy,Term.valid,ha,under_valid hb,e]

theorem Decl.valid_all (h : d.valid n) : d.all.valid n :=
  data_valid (Decl.valid_labels h) (Decl.valid_ports h) (Decl.valid_filter h)

theorem Decl.valid_fiber (h : d.valid n) (e : x.valid n) : (d.atIndex x).valid n := by
  simp [Decl.atIndex,Decl.valid_all h,indexedBy,Term.valid,e,top]

theorem Decl.valid_run (h : d.valid n) (s : d.complete n bs) (k : t.valid n) :
    (d.run bs t).valid n :=
  rec_valid (Decl.valid_labels h) (Decl.valid_ports h) (Decl.valid_action s) k

theorem Decl.valid_recursor (h : d.valid n) (s : d.complete n bs) :
    (d.recursor bs).valid n := by
  have e := valid_up (graph_valid (Decl.valid_labels h) (Decl.valid_ports h) (Decl.valid_action s))
  unfold Decl.recursor foldFn
  rw [Scope.valid_lam]
  exact Bool.and_eq_true_iff.mpr ⟨Decl.valid_all h, fiber_valid e (by simp [Term.valid])⟩

theorem Constructor.valid_node (h : d.valid n) (m : k ∈ d.constructors)
    (u : x.valid n) (v : f.valid n) : (k.nodeAt x f).valid n := by
  have s : k.label.valid (n+1) := by
    simp [Constructor.label,tagTy,Term.valid,(Decl.constructor_scope h m).2.1]
  exact Bool.and_eq_true_iff.mpr ⟨valid_inst s u,v⟩

theorem Decl.valid_rhs (h : d.valid n) (s : d.complete n bs)
    (m : k ∈ d.constructors) (u : x.valid n) (v : f.valid n) :
    (d.computeRHS bs k x f).valid n := by
  obtain ⟨b,_,_,e,w⟩ := Decl.branch s m
  rw [Decl.computeRHS,e,plug]
  apply valid_bind w
  rintro (_|_|_|i) a
  · simp only [Foundation.push,Scope.valid_lam,Bool.and_eq_true]
    exact ⟨valid_inst (Decl.constructor_scope h m).2.2.1 u,
      fiber_valid (valid_up (graph_valid (Decl.valid_labels h) (Decl.valid_ports h)
        (Decl.valid_action s))) (app_valid (valid_up v) (by simp [Term.valid]))⟩
  · exact v
  · exact u
  · exact decide_eq_true (by omega)

end ProofSTT.Foundation.Universe.Indexed
