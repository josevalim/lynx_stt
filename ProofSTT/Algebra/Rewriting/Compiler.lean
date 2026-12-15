import ProofSTT.Algebra.Rewriting.System
import ProofSTT.Algebra.Static.Gap

/-!
A concrete class of candidate compilers over syntax trees. Pattern matching
can inspect constructor tags, decompose or duplicate data, and perform
arbitrarily long computations. Acceptance and output are defined by reaching
a return state. Their graphs are denoted by closed types.
-/
namespace ProofSTT.Algebra.Rewriting
open Builder Static

def start (x : Val) := Val.cons (.atom "start") x
def finish (x : Val) := Val.cons (.atom "finish") x

def outputs (M : System) (x y : Val) := Reach runtimeData M (start x) (finish y)

def transition (M : System) : T := (stepTest M).type

theorem trans_closed (M : System) : (transition M).scopedAt 0 :=
  Test.scope _ _ (.inl (step_bound M))

theorem trans_iff (M : System) (ρ : Model) (x y : Val) :
    (transition M).den ρ (.cons x y) ↔ Step runtimeData M x y :=
  (Test.type_iff ..).trans (step_iff runtimeData M _ x y)

def accessible (M : System) (x y : Val) :=
  ∀ C : SetV, C y → (∀ a b, Step runtimeData M a b → C b → C a) → C x

theorem accessible_iff (M : System) (x y : Val) :
    accessible M x y ↔ Reach runtimeData M x y := by
  constructor
  · intro h
    exact h (fun u => Reach runtimeData M u y) .done (fun _ _ => Reach.more)
  · intro r C base step
    induction r with
    | done => exact base
    | more s _ ih => exact step _ _ s (ih base)

def graph (M : System) : T :=
  let step := literal (transition M) (trans_closed M)
  (collect fun z => Builder.some fun x => Builder.some fun y =>
    Builder.and (Builder.eq z (Builder.pair x y)) (all fun C =>
      imp (incl (Builder.pair (atom "finish") y) C)
        (imp (every fun a => every fun b =>
          imp (incl (Builder.pair a b) step) (imp (incl b C) (incl a C)))
          (incl (Builder.pair (atom "start") x) C)))).closed

theorem graph_closed (M : System) : (graph M).scopedAt 0 := closed_scope _

theorem graph_iff (M : System) (ρ : Model) (x y : Val) :
    (graph M).den ρ (.cons x y) ↔ outputs M x y := by
  simp only [graph,closed_den,collect_den,some_den,and_den,eq_den,incl_den,pair_den,atom_den,
    imp_den,every_den,all_den,literal_den,level_den,Nat.reduceAdd,Nat.reduceSub,
    Nat.reduceLT,ite_true,push,T.pair_one,one_inj,T.one_sub,trans_iff]
  change (∃ i j, Val.cons x y = .cons i j ∧ accessible M (start i) (finish j)) ↔ _
  constructor
  · rintro ⟨i,j,e,k⟩
    cases e
    exact (accessible_iff ..).mp k
  · exact fun h => ⟨x,y,rfl,(accessible_iff ..).mpr h⟩

theorem no_compiler (M : System) :
    ¬ ∀ a b : T, a.scopedAt 0 → b.scopedAt 0 → ∃ u v,
      (∀ w, outputs M (Gap.input a b) w ↔ w = Gap.output u v) ∧
      (Upper.ValidInclusion a b ↔ Coding.Valid u v) := by
  intro p
  apply Gap.no_reduction (fun _ => Ty.empty) (graph_closed M)
  intro a b ha hb
  obtain ⟨u,v,k,e⟩ := p a b ha hb
  exact ⟨u,v,fun w => (graph_iff ..).trans (k w),e⟩

end ProofSTT.Algebra.Rewriting
