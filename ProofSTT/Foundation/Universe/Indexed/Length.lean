import ProofSTT.Foundation.Universe.Indexed.Vectors
import ProofSTT.Foundation.Universe.Indexed.Scope

/-! The length function really counts. Its output agrees with
the stored index on every vector, including under open assignments. -/
namespace ProofSTT.Foundation.Universe.Indexed.Vectors
open Ty
open Omega (Term typed)
open Omega.Term (truth top inc eqv single every)
open Universe.Examples
universe u

variable {ρ : Env.{u}} {x₀ i v w f g : Obj.{u}} {k : Constructor} {x₁ t : Term}

theorem valid_vec : vec.valid 0 := by decide +kernel

theorem signature_checked : (theoremOf (vec.spec names) signatureProof).check := by
  decide +kernel

theorem admitted (ρ : Env.{u}) : Admitted ρ vec names :=
  (spec_iff ..).mp (Certificate.sound signature_checked ρ ground (runtime .nil) rfl)

theorem index_at_node (ρ : Env.{u}) (k i v f) :
    family ρ (indexOf x) (node (mark k i v) f) = one i := by
  apply proj_left
  apply proj_left
  rfl

theorem next_result (ρ : Env.{u}) (i v) :
    family ρ next.result (node i v) = one (node (runtime .nil) i) := by
  unfold family
  change eval _ (.prod truth (projL x)) = _
  rw [eval_prod,eval_truth]
  exact (congrArg (product _) (proj_left (ρ := push (one (node i v)) ρ) (z := i) (v := v) (p := x) rfl)).trans (product_one ..)

theorem child_result (h : family ρ (next.kids vec.all) (node i v) f)
    (r : W.args (family ρ next.arity (node i v)) f (family ρ (indexOf x)) g) :
    applyTo g (runtime .nil) = one i := by
  obtain ⟨y,e⟩ := r.2 (runtime .nil) rfl
  obtain ⟨t,a,b⟩ := (r.result (x := runtime .nil) ((congrFun e y).mpr rfl)).2
  have z := h
  rw [family,Constructor.kids,eval_args] at z
  obtain ⟨l,_,u,_,j,F,_,rfl,_⟩ := casesAt valid_vec (o := t) (z.result a).2.1
  obtain ⟨_,_,p⟩ := index_required h a
  have s : condition ρ next.request (node i v) (runtime .nil) = one i := by
    change eval _ (projL (.var 1)) = _
    apply proj_left
    rfl
  have ji : j = i := (congrFun s _).mp p
  have yj : y = j := (congrFun (index_at_node ρ l j u F) _).mp b
  rw [e,yj,ji]

theorem length_step (ρ : Env.{u}) :
    Ready (eval ρ vec.labels) (family ρ vec.ports) (condition ρ vec.filter)
      (family ρ (indexOf x)) (body ρ (vec.action branches)) := by
  intro l f g m q r
  obtain ⟨k,w,v,h,i,t,rfl⟩ := (eval_labels ..).mp m
  rw [eval_action valid_vec w,index_at_node]
  rw [eval_ports valid_vec w] at r
  rw [← local_kids valid_vec w] at q
  refine ⟨i,?_,rfl⟩
  rcases List.mem_cons.mp w with e|w
  · subst k
    have e : i = runtime .nil := t
    rw [e]; rfl
  · have e := List.mem_singleton.mp w
    subst k
    rw [show next.fields = sumTy numbers numbers from rfl,eval_sum] at h
    obtain ⟨j,o,rfl,_⟩ := sums_iff.mp h
    have z : i = node (runtime .nil) j := (congrFun (next_result ρ j o) i).mp t
    let σ := push (one g) (push (one f) (push (one (node j o)) ρ))
    change eval σ (.prod truth (app x truth)) = _
    have a : eval σ (app x truth) = applyTo g (runtime .nil) := eval_app σ rfl rfl
    rw [eval_prod,eval_truth,a,child_result q r,z,product_one]

theorem length (h : holds ρ (typed x₁ vec.all)) :
    holds ρ (eqv (vec.run branches x₁) (indexOf x₁)) := by
  obtain ⟨t,e,m⟩ := holds_typed.mp h
  have full := total (fun l z => ((admitted ρ).ports valid_vec l z).small) (length_step ρ)
  have w := m
  rw [Decl.all,eval_data] at w
  obtain ⟨y,result,output⟩ := full t w
  obtain ⟨k,_,v,_,i,f,_,rfl,_⟩ := casesAt valid_vec m
  have yi : y = i := (congrFun (index_at_node ρ k i v f) y).mp output
  rw [holds_eqv,Decl.run,eval_wRec _ _ _ _ e,result,yi]
  exact (proj_left (proj_left e)).symm

theorem length_at (h : holds ρ (typed x₁ (vec.atIndex t))) (s : holds ρ (single t)) :
    holds ρ (eqv (vec.run branches x₁) t) := by
  have i := (holds_eqv ..).mp (atIndex_eq valid_vec h s)
  obtain ⟨v,e,q⟩ := holds_typed.mp h
  exact (holds_eqv ..).mpr (((holds_eqv ..).mp (length (holds_typed.mpr ⟨v,e,q.1⟩))).trans i)

/-- A single closed expression for the correctness statement. -/
def correct := every vec.all (eqv (vec.run branches x) (indexOf x))

theorem length_correct (ρ : Env.{u}) : holds ρ correct := by
  rw [correct,holds_every]
  intro y m
  apply length
  refine holds_typed.mpr ⟨y,rfl,?_⟩
  have v := eval_up ρ (one y) vec.all
  rw [noFree (Decl.valid_all valid_vec)] at v
  rwa [v]

end ProofSTT.Foundation.Universe.Indexed.Vectors
