import ProofSTT.Foundation.Functions

/-!
Dependent pairs and functions, and the distinction between partial and
total sections. Function extensionality is stated for graphs restricted
to an input type. Closure literals retain intensional equality.
-/
namespace ProofSTT.Foundation.T
open Ty

def pi (a b : T) := meet funs (iInter a (total (.var 0) b))
def partialPi (a b : T) := meet funs (iInter a (.arr (.var 0) b))
def fst (p : T) := collect (existsV top (inc (.prod (.var 1) (.var 0)) p.up.up))
def snd (p : T) := collect (existsV top (inc (.prod (.var 0) (.var 1)) p.up.up))
def fiber (r x : T) := collect (inc (.prod x.up (.var 0)) r.up)
def agreeOn (a f g : T) := eqv (graphOn f a) (graphOn g a)

variable (ρ : Model) (a b : T) (v : Val)

theorem den_pi : (pi a b).den ρ = dep (a.den ρ) (fun x => b.den (push (one x) ρ)) := by
  funext f; apply propext
  rw [pi,den_meet,den_funs]
  change callable f ∧ eval ordinary ρ (iInter a _) f ↔ _
  rw [eval_iInter]
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,fun x m => ((total_iff ..).mp (h x m)).2 x rfl⟩
  · rintro ⟨k,h⟩
    refine ⟨k,fun x m => (total_iff ..).mpr ⟨k,?_⟩⟩
    rintro y (e : y = x); subst y; exact h x m

theorem partial_iff : (partialPi a b).den ρ v ↔ callable v ∧
    ∀ x, a.den ρ x → ¬ Execution.Fails (.call v x) ∧
      ∀ y, (Cmd.call v x).Runs y → b.den (push (one x) ρ) y := by
  rw [partialPi,den_meet,den_funs]
  change callable v ∧ eval ordinary ρ (iInter a _) v ↔ _
  rw [eval_iInter]
  constructor
  · exact fun ⟨k,h⟩ => ⟨k,fun x m => ((ordinary.one_iff ..).mp (h x m)).2⟩
  · exact fun ⟨k,h⟩ => ⟨k,fun x m => (ordinary.one_iff ..).mpr ⟨k,h x m⟩⟩

theorem pi_decomposition :
    (pi a b).den ρ = (meet (partialPi a b) a.totality).den ρ := by
  funext f; apply propext
  rw [den_pi,den_meet,partial_iff,totality_iff]
  constructor
  · rintro ⟨k,h⟩
    refine ⟨⟨k,fun x m => ⟨?_,fun _ r => (h x m).result r⟩⟩,k,?_⟩
    · obtain ⟨_,r,_⟩ := h x m
      exact Execution.success_no_error r
    · intro x m; obtain ⟨y,r,_⟩ := h x m; exact ⟨y,r⟩
  · rintro ⟨⟨k,h⟩,_,d⟩
    refine ⟨k,fun x m => ?_⟩
    obtain ⟨y,r⟩ := d x m
    exact ⟨_,r,(h x m).2 y r⟩

theorem pi_empty : (pi .bot b).den ρ = callable := by
  rw [den_pi]; exact Ty.ext (fun _ h => h.1) (fun _ h => ⟨h,fun _ e => False.elim e⟩)

theorem pi_constant : (pi a b.up).den ρ = (total a b).den ρ := by
  rw [den_pi,den_total]
  simp only [den,eval_up]; rfl

theorem sigma_constant : (sigma a b.up).den ρ = (prod a b).den ρ := by
  funext v; apply propext
  rw [den,eval_sigma]
  simp only [eval_up]
  cases v <;> simp [eval,pair,and_assoc]

theorem pi_intro (c : callable v)
    (h : ∀ x, a.den ρ x → (Cmd.call v x).Has (b.den (push (one x) ρ))) :
    (pi a b).den ρ v := by rw [den_pi]; exact ⟨c,h⟩

theorem pi_elim (h : (pi a b).den ρ v) {x : Val} (k : a.den ρ x) :
    (Cmd.call v x).Has (b.den (push (one x) ρ)) := by rw [den_pi] at h; exact h.2 x k

theorem pi_beta (e : Expr) (σ : Env) (x y : Val) :
    (Cmd.call (.closure e σ) x).Runs y ↔ (Cmd.eval (x::σ) e).Runs y := by
  constructor
  · rintro ⟨n,k⟩; cases n with
    | zero => contradiction
    | succ n => exact ⟨n,k⟩
  · rintro ⟨n,k⟩; exact ⟨n+1,k⟩

theorem lambda_intro (e : Expr) (σ : Env)
    (h : ∀ x, a.den ρ x → (Cmd.eval (x::σ) e).Has (b.den (push (one x) ρ))) :
    (pi a b).den ρ (.closure e σ) := by
  apply pi_intro ρ a b (.closure e σ) trivial
  intro x m
  obtain ⟨y,r,k⟩ := h x m
  exact ⟨y,(pi_beta ..).mpr r,k⟩

theorem sigma_iff : (sigma a b).den ρ v ↔ ∃ x y, v = .cons x y ∧
    a.den ρ x ∧ b.den (push (one x) ρ) y := eval_sigma ..

theorem sigma_intro {x y : Val} (h : a.den ρ x) (k : b.den (push (one x) ρ) y) :
    (sigma a b).den ρ (.cons x y) := (sigma_iff ..).mpr ⟨_,_,rfl,h,k⟩

theorem sigma_elim {P : VTy} (m : (sigma a b).den ρ v)
    (step : ∀ x y, a.den ρ x → b.den (push (one x) ρ) y → P (.cons x y)) : P v := by
  obtain ⟨x,y,rfl,h,k⟩ := (sigma_iff ..).mp m
  exact step x y h k

theorem pair_ext {x y u w : Val} : Val.cons x y = .cons u w ↔ x = u ∧ y = w := by simp

theorem projection_prop (p : T) (h : p.Proposition) : (existsV top p).Proposition :=
  exists_prop top p h

theorem fst_iff (p : T) : p.fst.den ρ v ↔ ∃ y, p.den ρ (.cons v y) := by
  rw [den,fst,collect_iff _ _ _ (projection_prop _ (inc_prop _ _)),holds_existsV]
  simp only [eval_top,any,true_and,holds_inc,eval_up]
  change (∃ y, pair (one v) (one y) ⊑ p.den ρ) ↔ _
  simp only [pair_one,one_sub]

theorem snd_iff (p : T) : p.snd.den ρ v ↔ ∃ x, p.den ρ (.cons x v) := by
  rw [den,snd,collect_iff _ _ _ (projection_prop _ (inc_prop _ _)),holds_existsV]
  simp only [eval_top,any,true_and,holds_inc,eval_up]
  change (∃ x, pair (one x) (one v) ⊑ p.den ρ) ↔ _
  simp only [pair_one,one_sub]

variable {f g x y p : T} {F G X Y : Val}

theorem fst_beta (h : p.den ρ = one (.cons X Y)) : p.fst.den ρ = one X := by
  funext w; simp [fst_iff,h,one]

theorem snd_beta (h : p.den ρ = one (.cons X Y)) : p.snd.den ρ = one Y := by
  funext w; simp [snd_iff,h,one]

theorem sigma_eta (h : p.den ρ = one v) (k : (sigma a b).den ρ v) :
    (prod p.fst p.snd).den ρ = p.den ρ := by
  obtain ⟨x,y,rfl,_⟩ := (sigma_iff ..).mp k
  change pair (p.fst.den ρ) (p.snd.den ρ) = _
  rw [fst_beta _ h,snd_beta _ h,pair_one,h]

theorem image_beta (e : Expr) (σ : Env) (hx : x.den ρ = one X) :
    (image (lam e σ) x).den ρ v ↔ (Cmd.eval (X::σ) e).Runs v :=
  (image_iff _ _ (F := .closure e σ) rfl hx).trans (pi_beta ..)

theorem application (hf : f.den ρ = one F) (hx : x.den ρ = one X)
    (d : (pi a b).den ρ F) (m : a.den ρ X) :
    ∃ y, (image f x).den ρ = one y ∧ (b.inst x).den ρ y := by
  obtain ⟨y,r,k⟩ := pi_elim _ _ _ _ d m
  refine ⟨y,?_,by rw [den_inst,hx]; exact k⟩
  funext z; apply propext
  rw [image_iff _ _ hf hx]
  exact ⟨fun p => Cmd.deterministic p r,by rintro rfl; exact r⟩

theorem fiber_iff (r : T) (hx : x.den ρ = one X) :
    (fiber r x).den ρ v ↔ r.den ρ (.cons X v) := by
  rw [den,fiber,collect_iff _ _ _ (inc_prop _ _),holds_inc,eval_up]
  change pair (eval ordinary _ x.up) (one v) ⊑ _ ↔ _
  rw [eval_up,show eval ordinary ρ x = one X from hx,pair_one,one_sub]

theorem transport (p : T) (e : holds ordinary ρ (eqv a b)) :
    (p.inst a).den ρ = (p.inst b).den ρ := by
  rw [den_inst,den_inst]
  have k : a.den ρ = b.den ρ := (holds_eqv ..).mp e
  rw [k]

theorem value_transport (hx : x.den ρ = one X) (hy : y.den ρ = one Y)
    (e : holds ordinary ρ (same x y)) :
    (a.inst x).den ρ = (a.inst y).den ρ := by
  have k := (holds_same _ _ hx hy).mp e
  rw [den_inst,den_inst,hx,hy,k]

theorem agree_iff (hf : f.den ρ = one F) (hg : g.den ρ = one G) :
    holds ordinary ρ (agreeOn a f g) ↔
      ∀ x, a.den ρ x → ∀ y, (Cmd.call F x).Runs y ↔ (Cmd.call G x).Runs y := by
  rw [agreeOn,holds_eqv]
  constructor
  · intro h x m y
    have e : (graphOn f a).den ρ (.cons x y) ↔ (graphOn g a).den ρ (.cons x y) :=
      iff_of_eq (congrFun h _)
    simpa [graph_iff ρ a _ hf,graph_iff ρ a _ hg,and_assoc,m] using e
  · intro h
    funext w; apply propext
    change (graphOn f a).den ρ w ↔ (graphOn g a).den ρ w
    rw [graph_iff _ _ _ hf,graph_iff _ _ _ hg]
    exact exists_congr fun x => exists_congr fun y =>
      and_congr_right fun _ => and_congr_right fun k => h x k y

theorem extensional (hf : f.den ρ = one F) (hg : g.den ρ = one G)
    (d : (pi a b).den ρ F) (_k : (pi a b).den ρ G) :
    holds ordinary ρ (agreeOn a f g) ↔
      ∀ x, a.den ρ x → ∃ y, (Cmd.call F x).Runs y ∧ (Cmd.call G x).Runs y := by
  rw [agree_iff _ _ hf hg]
  constructor
  · intro h x m
    obtain ⟨y,e,_⟩ := pi_elim _ _ _ _ d m
    exact ⟨_,e,(h x m y).mp e⟩
  · intro h x m y
    obtain ⟨z,l,r⟩ := h x m
    exact ⟨fun u => (Cmd.deterministic l u) ▸ r,fun u => (Cmd.deterministic r u) ▸ l⟩

theorem realizes (r : T) (hf : f.den ρ = one F) :
    holds ordinary ρ (implements f a r) ↔ callable F ∧ a.den ρ ⊑ successfulDomain F ∧
      ∀ w, r.den ρ w ↔ ∃ x y, w = .cons x y ∧ a.den ρ x ∧ (Cmd.call F x).Runs y := by
  rw [implements,holds_and,holds_inc,holds_eqv,show eval ordinary ρ f = one F from hf,one_sub]
  change a.totality.den ρ F ∧ (graphOn f a).den ρ = r.den ρ ↔ _
  rw [totality_iff, and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact ⟨fun h w => h ▸ (graph_iff ρ a w hf), fun k => funext fun w =>
    propext ((graph_iff ρ a w hf).trans (k w).symm)⟩

end ProofSTT.Foundation.T
