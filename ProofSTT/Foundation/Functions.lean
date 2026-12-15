import ProofSTT.Foundation.Logic

/-! None of these definitions adds a type constructor. The difference
with the indexed union of singleton divergence tests gives a total arrow.
Strictness refers to *successful* calls, including outside the input type. -/
namespace ProofSTT.Foundation.T
open Ty Execution

def funs := arr bot bot
def total (a b : T) := diff (arr a b) (iUnion a (.arr (.var 0) .bot))
def totality (a : T) := total a top

def returns (f x y : T) := inc f (total x y)
def failsAt (f x : T) := notP (inc f (.arr x top))
def divergesAt (f x : T) := inc f (.arr x .bot)
def refinement (a p : T) := iUnion a (whenTrue p (.var 0))
def collect (p : T) := refinement top p
def sigma (a b : T) := iUnion a (.prod (.var 0) b)

def image (f x : T) := collect (returns f.up x.up (.var 0))
def domain (f : T) := collect (squash (image f.up (.var 0)))
def range (f : T) := iUnion top (image f.up (.var 0))
def graphOn (f a : T) := sigma a (image f.up (.var 0))
def graph (f : T) := graphOn f top
def errors (f : T) := collect (failsAt f.up (.var 0))
def sameResults (f g : T) := eqv (graph f) (graph g)
def behavioral (f g : T) := andP (sameResults f g) (eqv (errors f) (errors g))
def strictDomain (a : T) := refinement funs (inc (domain (.var 0)) a.up)
def strictCodomain (b : T) := refinement funs (inc (range (.var 0)) b.up)
def success (a b : T) := meet (arr a b) (strictDomain a)
def strong (a b : T) := meet (arr a b) (strictCodomain b)
def implements (f a r : T) := andP (inc f (totality a)) (eqv (graphOn f a) r)

variable (ρ : Model) (a b : T) (v : Val)

@[simp] theorem den_funs : funs.den ρ = callable := ordinary.empty_domain _

theorem den_total : (total a b).den ρ = (a.den ρ ⇛ b.den ρ) :=
  ordinary.refine _ _

theorem total_iff : (total a b).den ρ v ↔ callable v ∧
    ∀ x, a.den ρ x → ∃ y, (Cmd.call v x).Runs y ∧ b.den ρ y := by
  rw [den_total]; rfl

theorem total_empty (b : T) : (total .bot b).den ρ = callable := by
  rw [den_total]
  exact Ty.ext (fun _ h => h.1) (fun _ h => ⟨h,fun _ e => False.elim e⟩)

theorem totality_iff : (totality a).den ρ v ↔ callable v ∧ a.den ρ ⊑ successfulDomain v := by
  simp [totality,total_iff,den,successfulDomain,Ty.sub,any]

theorem total_decomposition : (total a b).den ρ = (meet (arr a b) (totality a)).den ρ := by
  apply Ty.ext
  · intro f m
    have q := (total_iff ..).mp m
    exact ⟨ordinary.total_sub _ _ _ (by rwa [← den_total]),
      (totality_iff ..).mpr ⟨q.1,fun x k => let ⟨y,e,_⟩ := q.2 x k; ⟨y,e⟩⟩⟩
  · rintro f ⟨m,k⟩
    refine (total_iff ..).mpr ⟨m.1,fun x h => ?_⟩
    obtain ⟨y,e⟩ := ((totality_iff ..).mp k).2 x h
    exact ⟨_,e,(m.2 x h).2 y e⟩

theorem eval_refinement (op : Arrow) (p : T) :
    eval op ρ (refinement a p) v ↔ eval op ρ a v ∧ ∃ x, eval op (push (one v) ρ) p x := by
  simp [refinement,push,one]

theorem refine_iff (op : Arrow) {p : T} (h : p.Proposition) :
    eval op ρ (refinement a p) v ↔ eval op ρ a v ∧ holds op (push (one v) ρ) p := by
  rw [eval_refinement]
  apply and_congr_right
  intro _
  exact ⟨by rintro ⟨x,u⟩; cases h op _ x u; exact u,fun k => ⟨_,k⟩⟩

theorem collect_iff (op : Arrow) {p : T} (h : p.Proposition) :
    eval op ρ p.collect v ↔ holds op (push (one v) ρ) p :=
  (refine_iff ρ top v op h).trans (and_iff_right (fun k => k))

theorem eval_sigma (op : Arrow) :
    eval op ρ (sigma a b) v ↔ ∃ x y, v = .cons x y ∧ eval op ρ a x ∧
      eval op (push (one x) ρ) b y := by
  rw [sigma,eval_iUnion]
  cases v <;> simp [eval,pair,push,one,and_assoc] <;> grind

variable {f g x y : T} {F G X Y : Val}

theorem returns_iff (hf : f.den ρ = one F) (hx : x.den ρ = one X) (hy : y.den ρ = one Y) :
    holds ordinary ρ (returns f x y) ↔ (Cmd.call F X).Runs Y := by
  rw [returns,holds_inc,show eval ordinary ρ f = one F from hf,one_sub]
  change (total x y).den ρ F ↔ _
  rw [total_iff,hx,hy]
  constructor
  · rintro ⟨_,k⟩
    obtain ⟨_,u,rfl⟩ := k X rfl
    exact u
  · intro k
    exact ⟨ordinary.success_callable k,by rintro _ rfl; exact ⟨Y,k,rfl⟩⟩

theorem fails_iff (hf : f.den ρ = one F) (hx : x.den ρ = one X) :
    holds ordinary ρ (failsAt f x) ↔ Fails (.call F X) := by
  rw [failsAt,holds_not,holds_inc,show eval ordinary ρ f = one F from hf,one_sub]
  change ¬ ordinary (x.den ρ) (top.den ρ) F ↔ _
  rw [hx,show top.den ρ = any from eval_top ..]
  by_cases c : callable F
  · exact ordinary.fails c
  · have e : Fails (.call F X) := by
      cases F <;> first | exact ⟨1,rfl⟩ | exact (c trivial).elim
    exact ⟨fun _ => e,fun _ h => c h.1⟩

theorem diverges_iff (hf : f.den ρ = one F) (hx : x.den ρ = one X) :
    holds ordinary ρ (divergesAt f x) ↔ Diverges (.call F X) := by
  rw [divergesAt,holds_inc,show eval ordinary ρ f = one F from hf,one_sub]
  change ordinary (x.den ρ) empty F ↔ _
  rw [hx,ordinary.diverges]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have k := h 1
  cases F <;> first | trivial | contradiction

theorem image_iff (hf : f.den ρ = one F) (hx : x.den ρ = one X) :
    (image f x).den ρ v ↔ (Cmd.call F X).Runs v := by
  rw [den,image,returns,collect_iff _ _ _ (inc_prop _ _)]
  exact returns_iff _ ((eval_up ..).trans hf) ((eval_up ..).trans hx) rfl

theorem den_domain (hf : f.den ρ = one F) : f.domain.den ρ = successfulDomain F := by
  funext z; apply propext
  rw [den,domain,collect_iff _ _ _ (squash_prop _),holds_squash]
  exact exists_congr fun y => image_iff _ y ((eval_up ..).trans hf) rfl

theorem den_range (hf : f.den ρ = one F) : f.range.den ρ = successfulRange F := by
  funext z; apply propext
  rw [den,range,eval_iUnion]
  simp only [eval_top,any,true_and]
  exact exists_congr fun _ => image_iff _ _ ((eval_up ..).trans hf) rfl

theorem errors_iff (hf : f.den ρ = one F) : f.errors.den ρ v ↔ Fails (.call F v) := by
  rw [den,errors,failsAt,collect_iff _ _ _ (not_prop _)]
  exact fails_iff _ ((eval_up ..).trans hf) rfl

theorem graph_iff (hf : f.den ρ = one F) :
    (graphOn f a).den ρ v ↔ ∃ x y, v = .cons x y ∧ a.den ρ x ∧ (Cmd.call F x).Runs y := by
  rw [den,graphOn,eval_sigma]
  apply exists_congr
  intro z
  apply exists_congr
  intro w
  exact and_congr_right (fun _ => and_congr_right fun _ =>
    image_iff _ _ ((eval_up ..).trans hf) rfl)

theorem sameResults_iff (hf : f.den ρ = one F) (hg : g.den ρ = one G) :
    holds ordinary ρ (sameResults f g) ↔
      ∀ x y, (Cmd.call F x).Runs y ↔ (Cmd.call G x).Runs y := by
  rw [sameResults,holds_eqv]
  constructor
  · intro h x y
    have u := iff_of_eq (congrFun h (.cons x y))
    simpa [graph,graph_iff ρ top _ hf,graph_iff ρ top _ hg,any,and_assoc] using u
  · intro h
    funext w
    apply propext
    change (graphOn f top).den ρ w ↔ (graphOn g top).den ρ w
    rw [graph_iff _ _ _ hf,graph_iff _ _ _ hg]
    simp only [h]

theorem behavioral_iff (hf : f.den ρ = one F) (hg : g.den ρ = one G) :
    holds ordinary ρ (behavioral f g) ↔
      (∀ x y, (Cmd.call F x).Runs y ↔ (Cmd.call G x).Runs y) ∧
      (∀ x, Fails (.call F x) ↔ Fails (.call G x)) ∧
      (∀ x, Diverges (.call F x) ↔ Diverges (.call G x)) := by
  rw [behavioral,holds_and,sameResults_iff _ hf hg,holds_eqv]
  have h : eval ordinary ρ f.errors = eval ordinary ρ g.errors ↔
      ∀ x, Fails (.call F x) ↔ Fails (.call G x) := by
    constructor
    · intro k x; rw [← errors_iff ρ x hf,← errors_iff ρ x hg]; exact iff_of_eq (congrFun k x)
    · intro k; funext x; exact propext ((errors_iff ρ x hf).trans ((k x).trans (errors_iff ρ x hg).symm))
  rw [h]
  refine ⟨fun ⟨s,e⟩ => ⟨s,e,?_⟩, fun ⟨s,e,_⟩ => ⟨s,e⟩⟩
  intro x
  simp only [Execution.diverges_iff,e,s]

theorem strictDomain_iff :
    a.strictDomain.den ρ v ↔ callable v ∧ successfulDomain v ⊑ a.den ρ := by
  rw [den,strictDomain,refine_iff ρ _ _ _ (inc_prop _ _),holds_inc,eval_up]
  change funs.den ρ v ∧ (domain (.var 0)).den (push (one v) ρ) ⊑ a.den ρ ↔ _
  rw [den_domain _ (f := .var 0) (F := v) rfl,den_funs]

theorem strictCodomain_iff :
    b.strictCodomain.den ρ v ↔ callable v ∧ successfulRange v ⊑ b.den ρ := by
  rw [den,strictCodomain,refine_iff ρ _ _ _ (inc_prop _ _),holds_inc,eval_up]
  change funs.den ρ v ∧ (range (.var 0)).den (push (one v) ρ) ⊑ b.den ρ ↔ _
  rw [den_range _ (f := .var 0) (F := v) rfl,den_funs]

theorem den_meet : (meet a b).den ρ v ↔ a.den ρ v ∧ b.den ρ v := Iff.rfl

theorem success_iff : (success a b).den ρ v ↔
    ordinary (a.den ρ) (b.den ρ) v ∧ successfulDomain v ⊑ a.den ρ := by
  rw [success,den_meet,strictDomain_iff]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.1,h.2⟩⟩

theorem strong_iff : (strong a b).den ρ v ↔
    ordinary (a.den ρ) (b.den ρ) v ∧ successfulRange v ⊑ b.den ρ := by
  rw [strong,den_meet,strictCodomain_iff]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.1,h.2⟩⟩

theorem success_strong : (success a b).den ρ ⊑ (strong a b).den ρ := by
  intro f h
  obtain ⟨m,d⟩ := (success_iff ..).mp h
  refine (strong_iff ..).mpr ⟨m,?_⟩
  rintro y ⟨x,r⟩
  exact (m.2 x (d x ⟨y,r⟩)).2 y r

theorem exact_domain :
    (meet (success a b) a.totality).den ρ v ↔
      (total a b).den ρ v ∧ successfulDomain v = a.den ρ := by
  rw [den_meet,success_iff,total_decomposition,den_meet,totality_iff]
  exact ⟨fun ⟨⟨m,d⟩,c,e⟩ => ⟨⟨m,c,e⟩,Ty.ext d e⟩,
    fun ⟨⟨m,c,e⟩,q⟩ => ⟨⟨m,q ▸ Ty.refl _⟩,c,e⟩⟩

end ProofSTT.Foundation.T
