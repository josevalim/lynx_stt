import ProofSTT.Algebra.Terms

/-!
A first-order language of total functions over Val. Structural recursion is
on the first argument of an input pair and threads an arbitrary parameter.
The result of the recursive call is available to the step as data. Compiling
a program gives a *type of pairs*, not a new function or predicate primitive.
-/
namespace ProofSTT.Algebra
open Ty

inductive Program where
  | input
  | nil
  | atom (a : String)
  | first
  | second
  | pair (a b : Program)
  | thenDo (a b : Program)
  | ifNil (yes no : Program)
  | fold (base step : Program)
  deriving Repr, DecidableEq

namespace Program

def fst : Val → Val
  | .cons x _ => x
  | _ => .nil

def snd : Val → Val
  | .cons _ y => y
  | _ => .nil

def args (h t p r : Val) : Val := .cons h (.cons t (.cons p r))

def recursor (base step : Val → Val) : Val → Val
  | .cons (.cons h t) p =>
    step (args h t p (recursor base step (.cons t p)))
  | x => base x
termination_by x => sizeOf x
decreasing_by simp; omega

def run : Program → Val → Val
  | .input, x => x
  | .nil, _ => .nil
  | .atom a, _ => .atom a
  | .first, x => fst x
  | .second, x => snd x
  | .pair a b, x => .cons (run a x) (run b x)
  | .thenDo a b, x => run b (run a x)
  | .ifNil a b, x => if Cmd.isNil x then run a x else run b x
  | .fold a b, x => recursor (run a) (run b) x

def defaultNil (a : T) : T := .join a (.meet (T.inc a .bot) .nil)
def choose (p a b : T) : T := .join (.meet p a) (.meet (.neg p) b)
def x : T := .var 0
def tabulate (b : T) : T := T.sigma T.top b

def recursiveInput : T := .prod (.prod T.top T.top) T.top

def stepArgs : T :=
  let v := T.var 1
  .prod v.first.first (.prod v.first.second (.prod v.second x))

/-- The recursive relation is variable 0 of the body. Under tabulation
it is variable 1, then variable 2 under the existential for the result. -/
def body (z s : T) : T :=
  let test := T.inc x recursiveInput
  let next := T.prod x.first.second x.second
  let rhs := T.someVal (T.fiber (.var 1) next) (T.fiber s.up.up.up stepArgs)
  tabulate (choose test rhs (T.fiber z.up.up x))

def compile : Program → T
  | .input => tabulate x
  | .nil => tabulate .nil
  | .atom a => tabulate (.atom a)
  | .first => tabulate (defaultNil x.first)
  | .second => tabulate (defaultNil x.second)
  | .pair a b =>
    tabulate (.prod (T.fiber a.compile.up x) (T.fiber b.compile.up x))
  | .thenDo a b => tabulate (T.fiber b.compile.up (T.fiber a.compile.up x))
  | .ifNil a b => tabulate (choose (T.inc x .nil) (T.fiber a.compile.up x) (T.fiber b.compile.up x))
  | .fold z s => (body z.compile s.compile).mu

def Graph (f : Val → Val) : SetV
  | .cons x y => y = f x
  | _ => False

theorem den_tabulate (ρ : Model) (b : T) (v : Val) :
    (tabulate b).den ρ v ↔ ∃ x y, v = .cons x y ∧ b.den (push (one x) ρ) y := by
  simp only [tabulate,T.den_sigma,T.den_top,any,true_and]

theorem tabulate_eq (ρ : Model) (b : T) (f : Val → Val)
    (h : ∀ v, b.den (push (one v) ρ) = one (f v)) :
    (tabulate b).den ρ = Graph f := by
  funext v
  apply propext
  rw [den_tabulate]
  simp only [h,one]
  cases v <;> simp [Graph]

theorem fiber_graph {ρ : Model} {b t : T} {v : Val} {f : Val → Val}
    (h : b.den ρ = Graph f) (n : t.den ρ = one v) :
    (T.fiber b t).den ρ = one (f v) := by
  funext y
  apply propext
  rw [T.den_fiber _ _ _ _ n,h]
  rfl

theorem choose_iff {ρ : Model} {p a b : T} {v : Val} :
    (choose p a b).den ρ v ↔
      (p.den ρ v ∧ a.den ρ v) ∨ (¬ p.den ρ v ∧ b.den ρ v) := Iff.rfl

theorem proj_fst {ρ : Model} {t : T} {a b : Val} (h : t.den ρ = one (.cons a b)) :
    t.first.den ρ = one a := by
  funext v
  simp [T.den_first,h,one]

theorem proj_snd {ρ : Model} {t : T} {a b : Val} (h : t.den ρ = one (.cons a b)) :
    t.second.den ρ = one b := by
  funext v
  simp [T.den_second,h,one]

theorem default_first (ρ : Model) (v : Val) :
    (defaultNil x.first).den (push (one v) ρ) = one (fst v) := by
  funext y
  have n : T.nil.den (push (one v) ρ) = one .nil := rfl
  simp only [defaultNil,T.den_join,T.den_meet,T.den_inc,T.den_bot,n,Ty.sub,
    T.den_first,x,T.den_var,push,one,empty]
  cases v <;> simp [fst]

theorem default_second (ρ : Model) (v : Val) :
    (defaultNil x.second).den (push (one v) ρ) = one (snd v) := by
  funext y
  have n : T.nil.den (push (one v) ρ) = one .nil := rfl
  simp only [defaultNil,T.den_join,T.den_meet,T.den_inc,T.den_bot,n,Ty.sub,
    T.den_second,x,T.den_var,push,one,empty]
  cases v <;> simp [snd]

private theorem pair_eq {ρ : Model} {a b : T} {u v : Val}
    (h : a.den ρ = one u) (k : b.den ρ = one v) : (T.prod a b).den ρ = one (.cons u v) := by
  change Algebra.pair (a.den ρ) (b.den ρ) = _
  rw [h,k,T.pair_one]

private theorem stepArgs_den (ρ : Model) (h t p r : Val) :
    stepArgs.den (push (one r) (push (one (.cons (.cons h t) p)) ρ)) = one (args h t p r) :=
  pair_eq (proj_fst (proj_fst rfl))
    (pair_eq (proj_snd (proj_fst rfl)) (pair_eq (proj_snd rfl) rfl))

def Layer (base step : Val → Val) (R : SetV) : Val → Val → Prop
  | .cons (.cons h t) p, y => ∃ r, R (.cons (.cons t p) r) ∧ y = step (args h t p r)
  | v, y => y = base v

private theorem body_row {ρ : Model} {z s : T} {base step : Val → Val}
    (hz : z.den ρ = Graph base) (hs : s.den ρ = Graph step)
    (R : SetV) (v y : Val) :
    (body z s).den (push R ρ) (.cons v y) ↔ Layer base step R v y := by
  let m := push (one v) (push R ρ)
  have f : (T.fiber z.up.up x).den m = one (base v) :=
    fiber_graph (by simp only [m,T.den_up,hz]) rfl
  have input : x.den m = one v := rfl
  have test : (T.inc x recursiveInput).den m y ↔ recursiveInput.den m v := by
    rw [T.den_inc,input,T.one_sub]
  rw [body,den_tabulate]
  simp only [Val.cons.injEq]
  have elim (P : Val → Val → Prop) :
      (∃ x z, (v = x ∧ y = z) ∧ P x z) ↔ P v y :=
    ⟨by rintro ⟨_,_,⟨rfl,rfl⟩,u⟩; exact u,fun h => ⟨_,_,⟨rfl,rfl⟩,h⟩⟩
  rw [elim (fun i j => (choose _ _ _).den (push (one i) (push R ρ)) j)]
  rw [choose_iff,test,f]
  have k : recursiveInput.den m = Algebra.pair (Algebra.pair any any) any := by
    simp only [recursiveInput,T.den,T.eval]
    have u := T.den_top m
    unfold T.den at u
    rw [u]
  rw [k]
  clear k test input f
  clear m
  cases v <;> try simp [Algebra.pair,Layer,one]
  rename_i a p
  cases a <;> simp [any]
  rename_i h t
  let e := push (one (.cons (.cons h t) p)) (push R ρ)
  have arg : (T.prod x.first.second x.second).den e = one (.cons t p) :=
    pair_eq (proj_snd (proj_fst rfl)) (proj_snd rfl)
  apply exists_congr
  intro r
  have w : (s.up.up.up.fiber stepArgs).den (push (one r) e) = one (step (args h t p r)) :=
    fiber_graph (by simp only [e,T.den_up,hs]) (stepArgs_den _ _ _ _ _)
  rw [w,T.den_fiber _ _ _ _ arg]
  rfl

theorem fold_eq {ρ : Model} {z s : T} {base step : Val → Val}
    (hz : z.den ρ = Graph base) (hs : s.den ρ = Graph step) :
    (body z s).mu.den ρ = Graph (recursor base step) := by
  apply Ty.ext
  · intro v h
    apply (T.den_mu ..).mp h
    intro w k
    obtain ⟨x,y,rfl,_⟩ := (den_tabulate ..).mp k
    have m := (body_row hz hs _ x y).mp k
    change y = recursor base step x
    cases x with
    | cons a p =>
      cases a with
      | cons h t =>
        obtain ⟨r,k,e⟩ := m
        change r = recursor base step _ at k
        rw [recursor,e,k]
      | _ => rw [recursor] <;> first | exact m | simp
    | _ => rw [recursor] <;> first | exact m | simp
  · intro v h
    cases v <;> try contradiction
    rename_i x y
    change y = recursor base step x at h
    subst y
    rw [T.den_mu]
    intro R c
    suffices ∀ v, R (.cons v (recursor base step v)) from this x
    intro v
    induction v using (measure (fun v : Val => sizeOf v)).wf.induction with
    | h v ih =>
      apply c
      apply (body_row hz hs ..).mpr
      cases v with
      | cons a p =>
        cases a with
        | cons h t =>
          rw [recursor]
          exact ⟨_,ih (.cons t p) (by change sizeOf (Val.cons t p) < sizeOf (Val.cons (.cons h t) p); simp; omega),rfl⟩
        | _ => rw [recursor] <;> first | rfl | simp
      | _ => rw [recursor] <;> first | rfl | simp

theorem correct (p : Program) (ρ : Model) : p.compile.den ρ = Graph p.run := by
  induction p with
  | input | nil | atom => apply tabulate_eq; intro v; rfl
  | first => exact tabulate_eq ρ _ _ (default_first ρ)
  | second => exact tabulate_eq ρ _ _ (default_second ρ)
  | pair a b i j =>
    apply tabulate_eq
    intro v
    exact pair_eq (fiber_graph ((T.den_up ..).trans i) rfl)
      (fiber_graph ((T.den_up ..).trans j) rfl)
  | thenDo a b i j =>
    apply tabulate_eq
    intro v
    rw [run]
    exact fiber_graph ((T.den_up ..).trans j)
      (fiber_graph ((T.den_up ..).trans i) rfl)
  | ifNil a b i j =>
    apply tabulate_eq
    intro v
    have l : (a.compile.up.fiber x).den (push (one v) ρ) = one (a.run v) :=
      fiber_graph ((T.den_up ..).trans i) rfl
    have r : (b.compile.up.fiber x).den (push (one v) ρ) = one (b.run v) :=
      fiber_graph ((T.den_up ..).trans j) rfl
    funext w
    apply propext
    rw [choose_iff,T.den_inc,l,r,run]
    change (one v ⊑ one Val.nil ∧ _) ∨ (¬ one v ⊑ one Val.nil ∧ _) ↔ _
    cases v <;> simp [T.one_sub,one,Cmd.isNil]
  | fold a b i j =>
    rw [compile,fold_eq i j]
    have eq : (fold a b).run = recursor a.run b.run := funext fun _ => by rw [run]
    rw [eq]

theorem total (p : Program) (ρ : Model) (v w : Val) :
    p.compile.den ρ (.cons v w) ↔ w = p.run v := by
  rw [correct]
  rfl

/-- Substitution of an exact input computes the graph row. -/
theorem apply_eq (p : Program) {ρ : Model} {t : T} {v : Val}
    (h : t.den ρ = one v) : (p.compile.fiber t).den ρ = one (p.run v) :=
  fiber_graph (correct _ _) h

end Program
end ProofSTT.Algebra
