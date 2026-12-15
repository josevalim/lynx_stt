import ProofSTT.Algebra.Cantor

/-!
A stratified universe of descriptions inside the algebra. A stage consists
of a set of value codes and a relation on pairs. A code can name a singleton,
a Boolean operation, a product, an arrow, the previous universe or the lifting
of a previous code. The empty initial stage has no codes.

Decoding is specified by equations on proper subtrees. In particular negation
and the domain of an arrow do not require a monotone interpretation of the
decoder. Its existence is proved separately by structural recursion.
-/
namespace ProofSTT.Algebra.Universe
open Ty Cantor

def tag (s : String) (x : Val) := Val.cons (.atom s) x
def bin (s : String) (x y : Val) := tag s (.cons x y)
def wrap (s : String) (x : T) := T.prod (.atom s) x
def binary (s : String) (x y : T) := wrap s (.prod x y)

def body (prior : T) : T :=
  let x := T.var 0
  .join (.atom "U") (.join (wrap "lift" prior.up)
  (.join (wrap "one" T.top) (.join (wrap "neg" x)
  (.join (binary "join" x x) (.join (binary "prod" x x) (binary "arr" x x))))))

/-- The two arguments are expressions in the original environment. Within
the theory, variable 0 is the candidate decoding relation. -/
def theory (prior priorRel : T) : T :=
  let at₀ := T.fiber (.var 0)
  let x := T.var 0
  let at₁ := T.fiber (.var 1)
  let at₂ := T.fiber (.var 2)
  let y := T.var 1
  let unary := T.meet
    (T.eqv (at₁ (wrap "lift" x)) (T.fiber priorRel.up.up x))
    (.meet (T.eqv (at₁ (wrap "one" x)) x)
           (T.eqv (at₁ (wrap "neg" x)) (.neg (at₁ x))))
  let binaryLaws := T.meet
    (T.eqv (at₂ (binary "join" y x)) (.join (at₂ y) (at₂ x)))
    (.meet (T.eqv (at₂ (binary "prod" y x)) (.prod (at₂ y) (at₂ x)))
           (T.eqv (at₂ (binary "arr" y x)) (.arr (at₂ y) (at₂ x))))
  .meet (T.eqv (at₀ (.atom "U")) prior.up)
    (.meet (T.every T.top unary) (T.every T.top (T.every T.top binaryLaws)))

def relation (prior priorRel : T) : T := .all (T.imp (theory prior priorRel) (.var 0))

structure Stage where
  codes : T
  decoder : T

def Stage.next (s : Stage) : Stage :=
  ⟨(body s.codes).mu, relation s.codes s.decoder⟩

def stage : Nat → Stage
  | 0 => ⟨.bot,.bot⟩
  | n+1 => (stage n).next

def el (s : Stage) (code : T) := s.decoder.fiber code

def Laws (P D R : SetV) : Prop :=
  row R (.atom "U") = P ∧
  (∀ x, row R (tag "lift" x) = row D x ∧
        row R (tag "one" x) = one x ∧
        row R (tag "neg" x) = ∼ₜ (row R x)) ∧
  (∀ x y, row R (bin "join" x y) = row R x ⋓ row R y ∧
          row R (bin "prod" x y) = pair (row R x) (row R y) ∧
          row R (bin "arr" x y) = contract (row R x) (row R y))

def read (P D : SetV) : Val → SetV
  | .atom "U" => P
  | .cons (.atom "lift") x => row D x
  | .cons (.atom "one") x => one x
  | .cons (.atom "neg") x => ∼ₜ (read P D x)
  | .cons (.atom "join") (.cons x y) => read P D x ⋓ read P D y
  | .cons (.atom "prod") (.cons x y) => pair (read P D x) (read P D y)
  | .cons (.atom "arr") (.cons x y) => contract (read P D x) (read P D y)
  | _ => empty

theorem exists_decoder (P D : SetV) : Laws P D (graph (read P D)) := by
  simp only [Laws,row_graph,bin,tag]
  exact ⟨rfl,fun _ => ⟨rfl,rfl,rfl⟩,fun _ _ => ⟨rfl,rfl,rfl⟩⟩

private theorem fiber_eq (ρ : Model) (r c : T) {x : Val} (h : c.den ρ = one x) :
    (r.fiber c).den ρ = row (r.den ρ) x :=
  funext fun v => propext (T.den_fiber ρ r c v h)

private theorem wrap_den (ρ : Model) (s : String) (c : T) {x : Val} (h : c.den ρ = one x) :
    (wrap s c).den ρ = one (tag s x) := by
  change pair (one (.atom s)) (c.den ρ) = _
  rw [h,T.pair_one]
  rfl

private theorem binary_den (ρ : Model) (s : String) (c d : T) {x y : Val}
    (h : c.den ρ = one x) (k : d.den ρ = one y) :
    (binary s c d).den ρ = one (bin s x y) := by
  apply wrap_den
  change pair (c.den ρ) (d.den ρ) = _
  rw [h,k,T.pair_one]

theorem theory_iff (ρ : Model) (a b : T) (R : SetV) (v : Val) :
    (theory a b).den (push R ρ) v ↔ Laws (a.den ρ) (b.den ρ) R := by
  simp only [theory,T.den_meet,T.den_eqv,T.den_every,T.den_top,any,true_implies,T.den_up]
  apply and_congr
  · rw [fiber_eq _ _ _ (x := .atom "U") rfl]; rfl
  apply and_congr
  · apply forall_congr'
    intro x
    have h : (T.var 0).den (push (one x) (push R ρ)) = one x := rfl
    rw [fiber_eq _ _ _ (wrap_den _ _ _ h),fiber_eq _ _ _ h,T.den_up,T.den_up,
        fiber_eq _ _ _ (wrap_den _ _ _ h),fiber_eq _ _ _ (wrap_den _ _ _ h)]
    have k := fiber_eq _ (.var 1) _ h
    change (_ ∧ _ ∧ _ = ∼ₜ ((T.fiber (.var 1) (.var 0)).den (push (one x) (push R ρ)))) ↔ _
    rw [k]
    rfl
  · apply forall_congr'
    intro x
    apply forall_congr'
    intro y
    let m := push (one y) (push (one x) (push R ρ))
    have h : (T.var 1).den m = one x := rfl
    have k : (T.var 0).den m = one y := rfl
    rw [fiber_eq _ _ _ (binary_den _ _ _ _ h k),fiber_eq _ _ _ (binary_den _ _ _ _ h k),
        fiber_eq _ _ _ (binary_den _ _ _ _ h k)]
    let u := T.fiber (.var 2) (.var 1)
    let w := T.fiber (.var 2) (.var 0)
    change (_ = u.den m ⋓ w.den m ∧ _ = pair (u.den m) (w.den m) ∧
      _ = contract (u.den m) (w.den m)) ↔ _
    have hu : u.den m = row R x := fiber_eq _ _ _ h
    have hw : w.den m = row R y := fiber_eq _ _ _ k
    rw [hu,hw]
    rfl

theorem relation_iff (ρ : Model) (a b : T) (x y : Val) :
    (relation a b).den ρ (.cons x y) ↔ ∀ R, Laws (a.den ρ) (b.den ρ) R → row R x y := by
  simp only [relation,T.den_all,T.den_imp,theory_iff,T.den_var,push]
  rfl


inductive Code (P : SetV) : Val → Prop where
  | lower : Code P (.atom "U")
  | lift {x} : P x → Code P (tag "lift" x)
  | singleton (x) : Code P (tag "one" x)
  | neg {x} : Code P x → Code P (tag "neg" x)
  | join {x y} : Code P x → Code P y → Code P (bin "join" x y)
  | prod {x y} : Code P x → Code P y → Code P (bin "prod" x y)
  | arr {x y} : Code P x → Code P y → Code P (bin "arr" x y)

private theorem wrapped {s : String} {A X : SetV} (f : ∀ x, A x → X (tag s x)) :
    pair (one (.atom s)) A ⊑ X := by
  intro v m
  cases v <;> try contradiction
  obtain ⟨rfl,h⟩ := m
  exact f _ h

private theorem built {s : String} {A X : SetV} (f : ∀ x y, A x → A y → X (bin s x y)) :
    pair (one (.atom s)) (pair A A) ⊑ X := by
  apply wrapped
  intro v m
  cases v <;> try contradiction
  exact f _ _ m.1 m.2

private def step (P X : SetV) : SetV :=
  one (.atom "U") ⋓ pair (one (.atom "lift")) P ⋓ pair (one (.atom "one")) any ⋓
  pair (one (.atom "neg")) X ⋓ pair (one (.atom "join")) (pair X X) ⋓
  pair (one (.atom "prod")) (pair X X) ⋓ pair (one (.atom "arr")) (pair X X)

private theorem body_den (ρ : Model) (a : T) (X : SetV) :
    (body a).den (push X ρ) = step (a.den ρ) X := by
  have tt := T.den_top (push X ρ)
  have lift := T.den_up a X ρ
  simp only [body,wrap,binary,T.den,T.eval] at lift tt ⊢
  rw [lift,tt]
  rfl

private theorem code_closed (P : SetV) : step P (Code P) ⊑ Code P := by
  intro v h
  rcases h with e|l|o|n|j|p|a
  · exact (show v = .atom "U" from e).symm ▸ Code.lower
  · exact wrapped (fun _ => Code.lift) _ l
  · exact wrapped (fun x _ => Code.singleton x) _ o
  · exact wrapped (fun _ => Code.neg) _ n
  · exact built (fun _ _ => Code.join) _ j
  · exact built (fun _ _ => Code.prod) _ p
  · exact built (fun _ _ => Code.arr) _ a

theorem code_iff (ρ : Model) (s : Stage) (v : Val) :
    s.next.codes.den ρ v ↔ Code (s.codes.den ρ) v := by
  change (body s.codes).mu.den ρ v ↔ _
  rw [T.den_mu]
  simp only [body_den]
  constructor
  · exact fun h => h _ (code_closed _)
  · intro h X c
    induction h with
    | lower => exact c _ (.inl rfl)
    | lift hx => exact c _ (.inr (.inl ⟨rfl,hx⟩))
    | singleton => exact c _ (.inr (.inr (.inl ⟨rfl,trivial⟩)))
    | neg _ ih => exact c _ (.inr (.inr (.inr (.inl ⟨rfl,ih⟩))))
    | join _ _ i j => exact c _ (.inr (.inr (.inr (.inr (.inl ⟨rfl,i,j⟩)))))
    | prod _ _ i j => exact c _ (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl,i,j⟩))))))
    | arr _ _ i j => exact c _ (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl,i,j⟩))))))

theorem unique {P D R : SetV} (h : Laws P D R) {v : Val} (c : Code P v) :
    row R v = read P D v := by
  induction c with
  | lower => exact h.1
  | lift _ => exact (h.2.1 _).1
  | singleton _ => exact (h.2.1 _).2.1
  | neg _ i => rw [(h.2.1 _).2.2,i]; rfl
  | join _ _ i j => rw [(h.2.2 _ _).1,i,j]; rfl
  | prod _ _ i j => rw [(h.2.2 _ _).2.1,i,j]; rfl
  | arr _ _ i j => rw [(h.2.2 _ _).2.2,i,j]; rfl

theorem decode (ρ : Model) (s : Stage) {x : Val} (c : Code (s.codes.den ρ) x) :
    row (s.next.decoder.den ρ) x = read (s.codes.den ρ) (s.decoder.den ρ) x := by
  funext y
  apply propext
  change (relation s.codes s.decoder).den ρ (.cons x y) ↔ _
  rw [relation_iff]
  exact ⟨fun h => h _ (exists_decoder _ _),fun h R law => by rw [unique law c]; exact h⟩

theorem el_beta (ρ : Model) (s : Stage) {c : T} {x : Val}
    (h : c.den ρ = one x) (m : s.next.codes.den ρ x) :
    (el s.next c).den ρ = read (s.codes.den ρ) (s.decoder.den ρ) x :=
  (fiber_eq _ _ _ h).trans (decode _ _ ((code_iff ..).mp m))

theorem universe_beta (ρ : Model) (n : Nat) :
    (el (stage (n+1)) (.atom "U")).den ρ = (stage n).codes.den ρ :=
  el_beta ρ (stage n) rfl ((code_iff ..).mpr .lower)

theorem lift_beta (ρ : Model) (n : Nat) {c : T} {x : Val}
    (h : c.den ρ = one x) (m : (stage n).codes.den ρ x) :
    (el (stage (n+1)) (wrap "lift" c)).den ρ = (el (stage n) c).den ρ := by
  rw [stage,el_beta ρ _ (wrap_den _ _ _ h) ((code_iff ..).mpr (.lift m)),el,
    fiber_eq _ _ _ h]
  rfl

def higher : Nat → Val
  | 0 => .atom "U"
  | n+1 => tag "lift" (higher n)

theorem strict (ρ : Model) (n : Nat) :
    (stage (n+1)).codes.den ρ (higher n) ∧ ¬ (stage n).codes.den ρ (higher n) := by
  induction n with
  | zero => exact ⟨(code_iff ρ (stage 0) _).mpr .lower,fun h => h⟩
  | succ n ih =>
    refine ⟨(code_iff ρ (stage (n+1)) _).mpr (.lift ih.1),fun h => ?_⟩
    have e : Code ((stage n).codes.den ρ) (tag "lift" (higher n)) := (code_iff ..).mp h
    generalize k : tag "lift" (higher n) = v at e
    cases e <;> simp [bin,tag] at k
    subst_vars
    exact ih.2 (by assumption)

theorem incomplete (ρ : Model) (n : Nat) :
    ¬ ∀ A : SetV, ∃ c, (stage n).codes.den ρ c ∧ row ((stage n).decoder.den ρ) c = A :=
  no_complete_codes _ _

end ProofSTT.Algebra.Universe
