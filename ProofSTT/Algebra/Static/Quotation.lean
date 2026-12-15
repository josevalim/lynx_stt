import ProofSTT.Algebra.Static.Internal
import ProofSTT.Algebra.Limits

/-!
The diagonal input for a proposed compiler must be an ordinary pair of
syntax trees. This relation constructs the first input, the syntax code of
the singleton naming the second, from the code of the second.
-/
namespace ProofSTT.Algebra.Static.Quotation
open Limits Coding

abbrev lit := tag "atom"
abbrev prod := node "prod"
abbrev unary (s : String) := prod (lit (.atom s))
abbrev binary (s : String) (x y : Val) := unary s (prod x y)

def num (x y : Val) :=
  ∀ N : SetV, row N .nil (.atom "nil") →
    (∀ a b, row N a b → row N (next a) (prod (.atom "nil") b)) → row N x y

def oneInput (Q : SetV) (s : String) :=
  ∀ x a, row Q x a → row Q (tag s x) (unary s a)
def twoInputs (Q : SetV) (s : String) :=
  ∀ x a y b, row Q x a → row Q y b → row Q (node s x y) (binary s a b)

def rules (Q : SetV) :=
  row Q (.atom "bottom") (lit (.atom "bottom")) ∧
  row Q (.atom "nil") (lit (.atom "nil")) ∧
  (∀ a, row Q (lit a) (unary "atom" (lit a))) ∧
  (∀ a, row Q (tag "lambda" a) (unary "lambda" (tag "lambda" a))) ∧
  (∀ a b, num a b → row Q (tag "var" a) (unary "var" b)) ∧
  oneInput Q "neg" ∧ oneInput Q "all" ∧
  twoInputs Q "join" ∧ twoInputs Q "meet" ∧ twoInputs Q "prod" ∧ twoInputs Q "arr"

def doubled (x y : Val) := ∀ Q, rules Q → row Q x y

private def unaryCode : Val → Val
  | .cons .nil x => prod (.atom "nil") (unaryCode x)
  | _ => .atom "nil"

private def double : Val → Val
  | .cons (.atom "atom") x => unary "atom" (lit x)
  | .cons (.atom "lambda") x => unary "lambda" (tag "lambda" x)
  | .cons (.atom "var") x => unary "var" (unaryCode x)
  | .cons (.atom "neg") x => unary "neg" (double x)
  | .cons (.atom "all") x => unary "all" (double x)
  | .cons (.atom "join") (.cons x y) => binary "join" (double x) (double y)
  | .cons (.atom "meet") (.cons x y) => binary "meet" (double x) (double y)
  | .cons (.atom "prod") (.cons x y) => binary "prod" (double x) (double y)
  | .cons (.atom "arr") (.cons x y) => binary "arr" (double x) (double y)
  | x => lit x

private def graph (f : Val → Val) : SetV
  | .cons x y => y = f x
  | _ => False

private theorem actual : rules (graph double) := by
  refine ⟨rfl,rfl,fun _ => rfl,fun _ => rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a b h
    have e : b = unaryCode a := h (graph unaryCode) rfl (by
      intro i j m
      change j = unaryCode i at m
      subst j
      rfl)
    rw [e]; rfl
  all_goals
    simp only [oneInput,twoInputs,row,graph]
    intros
    subst_vars
    rfl

theorem doubles (a : T) : doubled (quote a) (quote (name a)) := by
  intro Q k
  obtain ⟨b,n,t,l,v,g,u,j,m,p,r⟩ := k
  induction a with
  | bot => exact b
  | nil => exact n
  | atom => exact t _
  | lam => exact l _
  | var i =>
    apply v
    intro N z s
    induction i with
    | zero => exact z
    | succ i ih => exact s _ _ ih
  | neg _ ih => exact g _ _ ih
  | all _ ih => exact u _ _ ih
  | join _ _ x y => exact j _ _ _ _ x y
  | meet _ _ x y => exact m _ _ _ _ x y
  | prod _ _ x y => exact p _ _ _ _ x y
  | arr _ _ x y => exact r _ _ _ _ x y

theorem doubled_iff (a : T) (y) : doubled (quote a) y ↔ y = quote (name a) := by
  constructor
  · intro h
    have e : y = double (quote a) := h _ actual
    have f : quote (name a) = double (quote a) := doubles a _ actual
    exact e.trans f.symm
  · rintro rfl; exact doubles a

namespace Build
open Builder Internal

def litF := Internal.tag "atom"
def prodF := Internal.node "prod"
def unaryF (s : String) := prodF (litF (atom s))
def binaryF (s : String) (x y : Builder) := unaryF s (prodF x y)
def numF (x y : Builder) :=
  all fun N => imp (Internal.row N nil (atom "nil"))
    (imp (every fun a => every fun b => imp (Internal.row N a b)
      (Internal.row N (nxt a) (prodF (atom "nil") b))) (Internal.row N x y))

def oneF (Q : Builder) (s : String) :=
  every fun x => every fun a => imp (Internal.row Q x a)
    (Internal.row Q (Internal.tag s x) (unaryF s a))

def twoF (Q : Builder) (s : String) :=
  every fun x => every fun a => every fun y => every fun b =>
    imp (Internal.row Q x a) (imp (Internal.row Q y b)
      (Internal.row Q (Internal.node s x y) (binaryF s a b)))

local infixr:40 " ∧ₚ " => Builder.and
def rulesF (Q : Builder) :=
  Internal.row Q (atom "bottom") (litF (atom "bottom")) ∧ₚ
  Internal.row Q (atom "nil") (litF (atom "nil")) ∧ₚ
  (every fun a => Internal.row Q (litF a) (unaryF "atom" (litF a))) ∧ₚ
  (every fun a => Internal.row Q (Internal.tag "lambda" a)
    (unaryF "lambda" (Internal.tag "lambda" a))) ∧ₚ
  (every fun a => every fun b => imp (numF a b)
    (Internal.row Q (Internal.tag "var" a) (unaryF "var" b))) ∧ₚ
  oneF Q "neg" ∧ₚ oneF Q "all" ∧ₚ
  twoF Q "join" ∧ₚ twoF Q "meet" ∧ₚ twoF Q "prod" ∧ₚ twoF Q "arr"

def relation := (collect fun z =>
  Builder.some fun x => Builder.some fun y =>
    Builder.eq z (Builder.pair x y) ∧ₚ (all fun Q => imp (rulesF Q) (Internal.row Q x y))).closed

theorem relation_closed : relation.scopedAt 0 := closed_scope _

theorem meaning (ρ : Model) (a b : Val) :
    relation.den ρ (.cons a b) ↔ doubled a b := by
  simp only [relation,rulesF,oneF,twoF,numF,binaryF,unaryF,prodF,litF,Internal.row,
    Internal.node,Internal.tag,nxt,closed_den,collect_den,some_den,eq_den,and_den,
    imp_den,all_den,every_den,incl_den,atom_den,nil_den,pair_den,level_den,
    Nat.reduceAdd,Nat.reduceSub,Nat.reduceLT,ite_true,push,T.pair_one,one_inj,T.one_sub]
  change (∃ x y, Val.cons a b = .cons x y ∧ doubled x y) ↔ _
  constructor
  · rintro ⟨x,y,h,r⟩
    cases h
    exact r
  · exact fun h => ⟨_,_,rfl,h⟩

theorem represents (ρ : Model) (a : T) (b : Val) :
    relation.den ρ (.cons (quote a) b) ↔ b = quote (name a) :=
  (meaning ..).trans (doubled_iff a b)

end Build
end ProofSTT.Algebra.Static.Quotation
