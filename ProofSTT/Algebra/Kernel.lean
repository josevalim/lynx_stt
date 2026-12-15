import ProofSTT.Algebra.Dependent.Facts
import ProofSTT.Algebra.Symbolic
import ProofSTT.Algebra.Reduction

/-! A proof is a prefix stream of instructions. Only the checker constructs
subgoals. Each premise and conclusion is an inclusion under inclusions. -/
namespace ProofSTT.Algebra
open Ty

structure Goal where
  ctx : Context
  lhs : T
  rhs : T
  deriving Repr

def Goal.ValidIn (R : Behavior) (g : Goal) : Prop :=
  ∀ ρ, Algebra.ValidIn R ρ g.ctx → g.lhs.interp R ρ ⊑ g.rhs.interp R ρ

abbrev Goal.Valid := Goal.ValidIn runtime

inductive Rule where
  | refl
  | conv
  | schema (lhs rhs : T) (args : List T)
  | apart
  | prodApart (first : Bool)
  | overlap
  | partition
  | hyp (index : Nat)
  | bool (fuel : Nat)
  | cut (a b : T)
  | trans (mid : T)
  | left
  | right
  | both
  | inl
  | inr
  | casesOf
  | neg
  | exclude
  | distribute
  | element
  | bindFst
  | bindSnd
  | component (other : T) (first : Bool)
  | prod
  | arr
  | allR
  | allL (arg : T)
  | exR (arg : T)
  | exL
  | into
  | intro
  | reflect (a b : T)
  | read
  | fold (body : T)
  | unroll (body : T)
  | fact (schema : Dependent.Fact)
  | program (domain : T) (body : Annotation)
  | reduce (fuel : Nat) (lhs rhs : Pattern)
  | singletonOf (value : Pattern)
  | compute (fuel : Nat)
  | identity
  | literal (term : T)
  | paired (a b : T)
  | mono (template x y : T)
  | replace (template x y : T)
  deriving Repr

namespace Rule

/-- Simultaneous capture-avoiding instantiation of an independently proved
inclusion. The premise is checked without hypotheses, at arbitrary variables.
Unspecified variables default to the empty type. -/
def assign (args : List T) (i : Nat) : T := args[i]?.getD .bot

def inputs (Γ : Context) (is : List Nat) : List Goal :=
  is.eraseDups.map fun i => ⟨Γ,T.top,T.single (.var i)⟩

/-- 'into' introduces pointwise implication. 'intro' additionally makes a
uniform antecedent available throughout the proof, even under a binder. -/
def step (r : Rule) (g : Goal) : Option (List Goal) :=
  let ⟨Γ,a,b⟩ := g
  match r with
  | .refl => if a = b then some [] else none
  | .conv => if a.nf = b.nf then some [] else none
  | .schema x y args =>
    if a = x.bind (assign args) ∧ b = y.bind (assign args) then some [⟨[],x,y⟩] else none
  | .prodApart fst => match a,b with
    | .prod x y,.neg (.prod u v) =>
      if fst then some [⟨Γ,x,.neg u⟩] else some [⟨Γ,y,.neg v⟩]
    | _,_ => none
  | .apart => match b with
    | .neg t => if a.apart t then some [] else none
    | _ => none
  | .overlap => match a with
    | .meet (.arr x y) (.arr u v) => some [⟨Γ,.arr (.meet x u) (.meet y v),b⟩]
    | _ => none
  | .partition => match b with
    | .arr (.join x y) z => some [⟨Γ,a,.arr x z⟩,⟨Γ,a,.arr y z⟩]
    | _ => none
  | .hyp i => if Γ[i]? = some (a,b) then some [] else none
  | .bool n => if Tableau.prove n Γ a b then some [] else none
  | .cut c d => some [⟨Γ,c,d⟩,⟨(c,d)::Γ,a,b⟩]
  | .trans c => some [⟨Γ,a,c⟩,⟨Γ,c,b⟩]
  | .left => match a with
    | .meet x _ => some [⟨Γ,x,b⟩]
    | _ => none
  | .right => match a with
    | .meet _ y => some [⟨Γ,y,b⟩]
    | _ => none
  | .both => match b with
    | .meet x y => some [⟨Γ,a,x⟩,⟨Γ,a,y⟩]
    | _ => none
  | .inl => match b with
    | .join x _ => some [⟨Γ,a,x⟩]
    | _ => none
  | .inr => match b with
    | .join _ y => some [⟨Γ,a,y⟩]
    | _ => none
  | .casesOf => match a with
    | .join x y => some [⟨Γ,x,b⟩,⟨Γ,y,b⟩]
    | _ => none
  | .exclude => match a with
    | .neg x => some [⟨Γ,T.top,x⟩]
    | _ => none
  | .element => some [⟨(T.top,T.bounded a)::liftCtx Γ,.var 0,b.up⟩]
  | .bindFst => match a with
    | .prod x y =>
      some [⟨(T.top,T.bounded x)::liftCtx Γ,.prod (.var 0) y.up,b.up⟩]
    | _ => none
  | .component c f =>
    let pair := fun x y => if f then T.prod x y else T.prod y x
    some [⟨Γ,T.top,.neg (T.inc c .bot)⟩,⟨Γ,pair a c,pair b T.top⟩]
  | .bindSnd => match a with
    | .prod x y =>
      some [⟨(T.top,T.bounded y)::liftCtx Γ,.prod x.up (.var 0),b.up⟩]
    | _ => none
  | .distribute => match a with
    | .prod x (.join y z) => some [⟨Γ,.prod x y,b⟩,⟨Γ,.prod x z,b⟩]
    | _ => none
  | .neg => match a,b with
    | .neg x,.neg y => some [⟨Γ,y,x⟩]
    | _,_ => none
  | .prod => match a,b with
    | .prod x y,.prod u v => some [⟨Γ,x,u⟩,⟨Γ,y,v⟩]
    | _,_ => none
  | .arr => match a,b with
    | .arr x y,.arr u v => some [⟨Γ,u,x⟩,⟨Γ,y,v⟩]
    | _,_ => none
  | .allR => match b with
    | .all y => some [⟨liftCtx Γ,a.up,y⟩]
    | _ => none
  | .allL c => match a with
    | .all x => some [⟨Γ,x.inst c,b⟩]
    | _ => none
  | .exR c => match b with
    | .neg (.all (.neg y)) => some [⟨Γ,a,y.inst c⟩]
    | _ => none
  | .exL => match a with
    | .neg (.all (.neg x)) => some [⟨liftCtx Γ,x,b.up⟩]
    | _ => none
  | .into => match b with
    | .join (.neg x) y => some [⟨Γ,.meet a x,y⟩]
    | _ => none
  | .intro => match b with
    | .join (.neg x) y =>
      if x.uniform then some [⟨(T.top,x)::Γ,a,y⟩] else none
    | _ => none
  | .reflect x y =>
    if b = T.inc x y then some [⟨Γ,x,y⟩] else none
  | .read => some [⟨Γ,T.top,T.inc a b⟩]
  | .fold t =>
    if b = t.mu ∧ t.positive then some [⟨Γ,a,t.inst b⟩] else none
  | .unroll t =>
    if a = t.mu ∧ t.positive then some [⟨Γ,t.inst a,b⟩] else none
  | .fact f =>
    if b = f.claim then some [⟨Γ,T.top,f.premise⟩] else none
  | .program x body =>
    if a = .lam body.erase then
      match body.infer [x] with
      | none => none
      | some (y,p) => some (⟨Γ,.arr x y,b⟩ :: p.map fun (c,d) => ⟨Γ,c,d⟩)
    else none
  | .reduce n l t =>
    if b = T.eqv l.type t.type ∧ l.reduce n = t.reduce n then
      some (inputs Γ (l.indices ++ t.indices))
    else none
  | .singletonOf t =>
    if b = t.type.single then some (inputs Γ t.indices) else none
  | .compute n => match b with
    | .arr x y => if T.computes n a x y then some [] else none
    | _ => none
  | .identity => match b with
    | .arr x y => if a = T.lam (.var 0) then some [⟨Γ,x,y⟩] else none
    | _ => none
  | .literal t =>
    if b = t.single ∧ t.ground.isSome then some [] else none
  | .paired x y =>
    if b = (T.prod x y).single then some [⟨Γ,T.top,x.single⟩,⟨Γ,T.top,y.single⟩]
    else none
  | .mono t x y =>
    if a = t.inst x ∧ b = t.inst y ∧ t.positive then some [⟨Γ,x,y⟩] else none
  | .replace t x y =>
    if a = t.inst x ∧ b = t.inst y then some [⟨Γ,x,y⟩,⟨Γ,y,x⟩] else none

def Solved (R : Behavior) (s : Option (List Goal)) : Prop :=
  match s with
  | none => False
  | some gs => ∀ g ∈ gs, g.ValidIn R

variable {R : Behavior}

private theorem solved_one (g : Goal) : Solved R (some [g]) ↔ g.ValidIn R := by
  simp [Solved]

private theorem solved_two (g h : Goal) :
    Solved R (some [g,h]) ↔ g.ValidIn R ∧ h.ValidIn R := by
  simp [Solved]

private theorem solved_inputs {Γ : Context} {ρ : Model} {is : List Nat}
    (h : Solved R (some (inputs Γ is))) (e : ValidIn R ρ Γ) :
    ∀ i ∈ is, ∃ v, ρ i = one v := by
  intro i m
  have g : Goal.ValidIn R ⟨Γ,T.top,T.single (.var i)⟩ :=
    h _ (List.mem_map.mpr ⟨i,List.mem_eraseDups.mpr m,rfl⟩)
  exact (T.interp_single ρ (.var i) .nil R).mp (g ρ e _ (fun k => k))

/-- Every instruction preserves validity backwards. No assumption about the
checker generating a particular stream of instructions is used. -/
theorem step_sound (R : Behavior) (comp : Compatible R) (r : Rule) (g : Goal)
    (h : Solved R (step r g)) : g.ValidIn R := by
  obtain ⟨Γ,a,b⟩ := g
  intro ρ e
  change a.interp R ρ ⊑ b.interp R ρ
  change Algebra.ValidIn R ρ Γ at e
  cases r <;> simp only [step] at h
  case refl =>
    split at h <;> try contradiction
    subst b; exact Ty.refl _
  case conv =>
    split at h <;> try contradiction
    rename_i c
    rw [← T.nf_den R a,← T.nf_den R b,c]
    exact Ty.refl _
  case schema x y args =>
    split at h <;> try contradiction
    rename_i k
    obtain ⟨rfl,rfl⟩ := k
    simp only [T.interp,T.eval_bind]
    exact (solved_one _).mp h _ (by simp [ValidIn])
  case prodApart fst =>
    split at h <;> try contradiction
    cases fst <;> simp only [Bool.false_eq_true,ite_false,ite_true,solved_one] at h
    · intro v m n
      cases v <;> try contradiction
      exact h ρ e _ m.2 n.2
    · intro v m n
      cases v <;> try contradiction
      exact h ρ e _ m.1 n.1
  case apart =>
    split at h <;> try contradiction
    split at h <;> try contradiction
    exact T.apart_sound R ρ (by assumption)
  case overlap =>
    split at h <;> try contradiction
    intro f m
    apply (solved_one _).mp h ρ e f
    intro x w
    obtain ⟨y,i,u⟩ := m.1 x w.1
    obtain ⟨z,j,v⟩ := m.2 x w.2
    exact ⟨y,i,u,(R.unique j i) ▸ v⟩
  case partition =>
    split at h <;> try contradiction
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    exact fun f m x w => Or.elim w (p ρ e f m x) (q ρ e f m x)
  case hyp i =>
    split at h <;> try contradiction
    rename_i k
    exact e (a,b) (List.mem_of_getElem? k)
  case bool =>
    split at h <;> try contradiction
    exact Tableau.sound (by assumption) e
  case cut c d =>
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    exact q ρ (e.extend (p ρ e))
  case trans mid =>
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    exact Ty.trans (p ρ e) (q ρ e)
  case read =>
    exact (T.interp_inc ρ a b .nil R).mp ((solved_one _).mp h ρ e .nil (fun k => k))
  case reflect x y =>
    split at h <;> try contradiction
    subst b
    exact fun v _ => (T.interp_inc ρ x y v R).mpr ((solved_one _).mp h ρ e)
  case fold t =>
    split at h <;> try contradiction
    rename_i k
    obtain ⟨rfl,p⟩ := k
    exact Ty.trans ((solved_one _).mp h ρ e) (T.foldIn R ρ p)
  case unroll t =>
    split at h <;> try contradiction
    rename_i k
    obtain ⟨rfl,p⟩ := k
    exact Ty.trans (T.unrollIn R ρ p) ((solved_one _).mp h ρ e)
  case literal t =>
    split at h <;> try contradiction
    rename_i k
    obtain ⟨rfl,p⟩ := k
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp p
    exact fun v _ => (T.interp_single ρ t v R).mpr ⟨x,T.ground_sound R hx ρ⟩
  case paired x y =>
    split at h <;> try contradiction
    subst b
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    intro v _
    obtain ⟨u,i⟩ := (T.interp_single ρ x v R).mp (p ρ e v (fun k => k))
    obtain ⟨w,j⟩ := (T.interp_single ρ y v R).mp (q ρ e v (fun k => k))
    apply (T.interp_single ..).mpr
    refine ⟨.cons u w,?_⟩
    change pair (x.interp R ρ) (y.interp R ρ) = _
    rw [i,j,T.pair_one]
  case mono t x y =>
    split at h <;> try contradiction
    rename_i k
    obtain ⟨rfl,rfl,p⟩ := k
    rw [T.interp_inst,T.interp_inst]
    exact T.monoIn R p ρ ((solved_one _).mp h ρ e)
  case replace t x y =>
    split at h <;> try contradiction
    rename_i k
    obtain ⟨rfl,rfl⟩ := k
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    have eq : x.interp R ρ = y.interp R ρ := Ty.ext (p ρ e) (q ρ e)
    rw [T.interp_inst,T.interp_inst,eq]
    exact Ty.refl _

  case fact f =>
    split at h <;> try contradiction
    subst b
    exact fun v _ => f.sound R comp ρ v ((solved_one _).mp h ρ e v (fun k => k))
  case program x body =>
    split at h <;> try contradiction
    subst a
    split at h <;> try contradiction
    rename_i y p typed
    unfold Solved at h
    refine Ty.trans (Annotation.contract_sound comp typed ?_) (h _ (List.mem_cons_self ..) ρ e)
    rintro ⟨c,d⟩ m
    exact h ⟨Γ,c,d⟩ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(c,d),m,rfl⟩)) ρ e
  case reduce n l t =>
    split at h <;> try contradiction
    rename_i c
    obtain ⟨rfl,k⟩ := c
    have eq := Pattern.same R ρ (solved_inputs h e) k
    intro v _
    exact ⟨(T.interp_inc ..).mpr (by rw [eq]; exact Ty.refl _),
      (T.interp_inc ..).mpr (by rw [eq]; exact Ty.refl _)⟩
  case singletonOf t =>
    split at h <;> try contradiction
    subst b
    obtain ⟨ν,k⟩ := Pattern.choose_inputs ρ _ (solved_inputs h e)
    exact fun v _ => (T.interp_single ..).mpr ⟨_,t.exact_type R ρ ν k⟩
  case compute =>
    split at h <;> try contradiction
    split at h <;> try contradiction
    exact T.computes_sound R (by assumption) ρ
  case identity =>
    split at h <;> try contradiction
    split at h <;> try contradiction
    subst a
    rintro _ rfl x u
    exact ⟨x,R.includes ⟨2,rfl⟩,(solved_one _).mp h ρ e _ u⟩
  case intro =>
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i p
    intro v m
    apply (T.interp_imp ..).mpr
    intro n
    exact (solved_one _).mp h ρ (e.extend (fun w _ => T.uniform_sound R p ρ v w n)) v m
  case left =>
    split at h <;> try contradiction
    simp only [solved_one] at h
    exact fun v m => h ρ e v m.1
  case right =>
    split at h <;> try contradiction
    simp only [solved_one] at h
    exact fun v m => h ρ e v m.2
  case both =>
    split at h <;> try contradiction
    simp only [solved_two] at h
    exact fun v m => ⟨h.1 ρ e v m,h.2 ρ e v m⟩
  case inl =>
    split at h <;> try contradiction
    simp only [solved_one] at h
    exact fun v m => .inl (h ρ e v m)
  case inr =>
    split at h <;> try contradiction
    simp only [solved_one] at h
    exact fun v m => .inr (h ρ e v m)
  case casesOf =>
    split at h <;> try contradiction
    simp only [solved_two] at h
    exact fun v m => Or.elim m (h.1 ρ e v) (h.2 ρ e v)
  case exclude =>
    split at h <;> try contradiction
    simp only [solved_one] at h
    exact fun v m => False.elim (m (h ρ e v (fun k => k)))
  case element =>
    intro v m
    rw [← T.interp_up R b (one v) ρ]
    exact (solved_one _).mp h _ ((e.lift _).extend
      (fun _ _ => (T.interp_bounded ..).mpr ⟨v,rfl,m⟩)) v rfl
  case bindFst =>
    split at h <;> try contradiction
    rename_i c d
    simp only [solved_one] at h
    intro v m
    cases v <;> try contradiction
    rename_i x y
    have q : ValidIn R (push (one x) ρ) ((T.top,T.bounded c)::liftCtx Γ) :=
      (e.lift _).extend (fun w _ => (T.interp_bounded ..).mpr ⟨x,rfl,m.1⟩)
    have l : d.up.interp R (push (one x) ρ) y := by rw [T.interp_up]; exact m.2
    rw [← T.interp_up R b (one x) ρ]
    exact h _ q (.cons x y) ⟨rfl,l⟩
  case component c f =>
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    have w : ∃ v, c.interp R ρ v := by
      apply Classical.byContradiction
      intro k
      exact p ρ e .nil (fun u => u) ((T.interp_inc ..).mpr (fun v m => k ⟨v,m⟩))
    obtain ⟨v,k⟩ := w
    intro x m
    cases f with
    | true => exact (q ρ e (.cons x v) ⟨m,k⟩).1
    | false => exact (q ρ e (.cons v x) ⟨k,m⟩).2
  case bindSnd =>
    split at h <;> try contradiction
    rename_i c d
    simp only [solved_one] at h
    intro v m
    cases v <;> try contradiction
    rename_i x y
    have q : ValidIn R (push (one y) ρ) ((T.top,T.bounded d)::liftCtx Γ) :=
      (e.lift _).extend (fun w _ => (T.interp_bounded ..).mpr ⟨y,rfl,m.2⟩)
    have l : c.up.interp R (push (one y) ρ) x := by rw [T.interp_up]; exact m.1
    rw [← T.interp_up R b (one y) ρ]
    exact h _ q (.cons x y) ⟨l,rfl⟩
  case distribute =>
    split at h <;> try contradiction
    simp only [solved_two] at h
    intro v m
    cases v <;> try contradiction
    exact m.2.elim (fun l => h.1 ρ e _ ⟨m.1,l⟩) (fun r => h.2 ρ e _ ⟨m.1,r⟩)
  case neg =>
    split at h <;> try contradiction
    simp only [solved_one] at h
    exact fun v m n => m (h ρ e v n)
  case prod =>
    split at h <;> try contradiction
    simp only [solved_two] at h
    exact pair_sub (h.1 ρ e) (h.2 ρ e)
  case arr =>
    split at h <;> try contradiction
    simp only [solved_two] at h
    exact R.arrow_sub (h.1 ρ e) (h.2 ρ e)
  case allR =>
    split at h <;> try contradiction
    simp only [solved_one] at h
    intro v m A
    apply h _ (e.lift A) v
    simpa only [T.interp_up] using m
  case allL =>
    split at h <;> try contradiction
    simp only [solved_one] at h
    intro v m
    apply h ρ e v
    rw [T.interp_inst]
    exact m _
  case exR c =>
    split at h <;> try contradiction
    simp only [solved_one] at h
    intro v m
    apply (T.interp_ex ..).mpr
    refine ⟨c.interp R ρ,?_⟩
    have k := h ρ e v m
    simp only [T.interp_inst] at k
    exact k
  case exL =>
    split at h <;> try contradiction
    simp only [solved_one] at h
    intro v m
    obtain ⟨X,p⟩ := (T.interp_ex ..).mp m
    have k := h _ (e.lift X) v p
    simpa only [T.interp_up] using k
  case into =>
    split at h <;> try contradiction
    simp only [solved_one] at h
    exact fun v m => (T.interp_imp ..).mpr (fun n => h ρ e v ⟨m,n⟩)

end Rule

def replay : List Rule → List Goal → Bool
  | [], gs => gs.isEmpty
  | _::_, [] => false
  | r::rs, g::gs =>
    match r.step g with
    | none => false
    | some ps => replay rs (ps ++ gs)

theorem replay_sound_in (R : Behavior) (comp : Compatible R) {rs : List Rule} {gs : List Goal}
    (h : replay rs gs) :
    ∀ g ∈ gs, g.ValidIn R := by
  induction rs generalizing gs with
  | nil => simp [replay] at h; simp [h]
  | cons r rs ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      simp only [replay] at h
      split at h <;> try contradiction
      rename_i ps p
      have u := ih h
      intro c m
      rcases List.mem_cons.mp m with rfl | k
      · apply Rule.step_sound R comp r
        rw [p]
        exact fun _ t => u _ (List.mem_append_left _ t)
      · exact u _ (List.mem_append_right _ k)

theorem replay_sound {rs : List Rule} {gs : List Goal} (h : replay rs gs) :
    ∀ g ∈ gs, g.Valid := replay_sound_in runtime runtime_compatible h

structure Certificate where
  lhs : T
  rhs : T
  proof : List Rule
  deriving Repr

namespace Certificate
def check (c : Certificate) : Bool :=
  c.lhs.scopedAt 0 && c.rhs.scopedAt 0 && replay c.proof [⟨[],c.lhs,c.rhs⟩]

theorem sound_in (R : Behavior) (comp : Compatible R) {c : Certificate} (h : c.check) (ρ : Model) :
    c.lhs.interp R ρ ⊑ c.rhs.interp R ρ := by
  simp only [check,Bool.and_eq_true] at h
  exact replay_sound_in R comp h.2 _ (List.mem_singleton_self _) ρ (by simp [ValidIn])

theorem sound {c : Certificate} (h : c.check) (ρ : Model) :
    c.lhs.den ρ ⊑ c.rhs.den ρ := sound_in runtime runtime_compatible h ρ

theorem guarded_sound {c : Certificate} (h : c.check) (ρ : Model) :
    Guarded.G Guarded.observer ρ ⊑ Guarded.G (Guarded.checkAt c.lhs c.rhs) ρ :=
  (Guarded.translate_iff ..).mpr (sound h ρ)

theorem consistent (rs : List Rule) : check ⟨T.top,.bot,rs⟩ = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact sound h (fun _ => empty) .nil (fun k => k)

end Certificate
end ProofSTT.Algebra
