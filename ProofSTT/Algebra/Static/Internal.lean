import ProofSTT.Algebra.Static.Interpreter
import ProofSTT.Algebra.Builder

/-!
One closed type of pairs of codes for valid static inclusions. This is
a uniform interpreter. Its size does not depend on either input type.
All the notation below elaborates to the eleven constructors of T.
-/
namespace ProofSTT.Algebra.Static.Internal
open Builder

local infixr:35 " ⇒ₚ " => Builder.imp
local infixr:40 " ∨ₚ " => Builder.or
local infixr:45 " ∧ₚ " => Builder.and
local infix:30 " ⇔ₚ " => Builder.iff
local infix:50 " ≐ " => Builder.eq
local infix:50 " ∈ₚ " => Builder.incl
local infixr:60 " ∷ₚ " => Builder.pair

def tag (s : String) (x : Builder) := atom s ∷ₚ x
def node (s : String) (x y : Builder) := tag s (x ∷ₚ y)
def nxt (x : Builder) := nil ∷ₚ x
def more (i o g : Builder) := (i ∷ₚ o) ∷ₚ g
def row (S x y : Builder) := x ∷ₚ y ∈ₚ S

def endpoint (S i : Builder) :=
  i ≐ nil ∨ₚ Builder.some fun x => i ≐ nxt x ∧ₚ x ∈ₚ S

def chain (P : Builder → Builder → Builder) (g : Builder) :=
  all fun C => nil ∈ₚ C ⇒ₚ
    (every fun i => every fun o => every fun t => P i o ⇒ₚ t ∈ₚ C ⇒ₚ more i o t ∈ₚ C) ⇒ₚ g ∈ₚ C

def points (S i o : Builder) := endpoint S i ∧ₚ endpoint S o

def domain (x : Builder) :=
  all fun S => nil ∈ₚ S ⇒ₚ atom "observer" ∈ₚ S ⇒ₚ
    (every fun a => a ∈ₚ nat ⇒ₚ tag "atom" a ∈ₚ S) ⇒ₚ
    (every fun a => every fun b => a ∈ₚ S ⇒ₚ b ∈ₚ S ⇒ₚ node "pair" a b ∈ₚ S) ⇒ₚ
    (every fun g => chain (points S) g ⇒ₚ tag "graph" g ∈ₚ S) ⇒ₚ x ∈ₚ S

def stable (W : Builder) :=
  (every fun a => every fun b => node "pair" a b ∈ₚ W ⇒ₚ a ∈ₚ W ∧ₚ b ∈ₚ W) ∧ₚ
  (every fun g => tag "graph" g ∈ₚ W ⇒ₚ chain (points W) g)

def world (v W : Builder) :=
  v ∈ₚ W ∧ₚ stable W ∧ₚ all fun S => v ∈ₚ S ⇒ₚ stable S ⇒ₚ W ∈ₚ S

def covers (W R : Builder) :=
  all fun X => Builder.some fun i => every fun v =>
    v ∈ₚ W ⇒ₚ (row R i v ⇔ₚ v ∈ₚ X)

def plus (a b c : Builder) :=
  all fun S => row S nil b ⇒ₚ
    (every fun i => every fun j => row S i j ⇒ₚ row S (nxt i) (nxt j)) ⇒ₚ row S a c

def weights (V P G : Builder) :=
  row V nil (nxt nil) ∧ₚ row V (atom "observer") (nxt nil) ∧ₚ
  (every fun a => a ∈ₚ nat ⇒ₚ row V (tag "atom" a) (nxt nil)) ∧ₚ
  (every fun a => every fun b => every fun m => every fun n => every fun k =>
    row V a m ⇒ₚ row V b n ⇒ₚ plus m n k ⇒ₚ row V (node "pair" a b) (nxt k)) ∧ₚ
  (every fun g => every fun n => row G g n ⇒ₚ row V (tag "graph" g) (nxt n)) ∧ₚ
  row P nil (nxt nil) ∧ₚ
  (every fun a => every fun n => row V a n ⇒ₚ row P (nxt a) (nxt n)) ∧ₚ
  row G nil (nxt nil) ∧ₚ
  (every fun i => every fun o => every fun g => every fun u => every fun v =>
    every fun n => every fun k => every fun l =>
      row P i u ⇒ₚ row P o v ⇒ₚ row G g n ⇒ₚ plus u v k ⇒ₚ plus k n l ⇒ₚ
        row G (more i o g) (nxt l))

def weight (x n : Builder) :=
  all fun V => all fun P => all fun G => weights V P G ⇒ₚ row V x n

def zero (W R i : Builder) := every fun y => y ∈ₚ W ⇒ₚ neg (row R i y)
def advance (W R : Builder) (F : Builder → Builder → Builder) (i j : Builder) :=
  every fun y => y ∈ₚ W ⇒ₚ (F i y ⇔ₚ row R j y)
def walk (W R : Builder) (F : Builder → Builder → Builder) (n i : Builder) :=
  all fun D =>
    (every fun j => zero W R j ⇒ₚ row D nil j) ⇒ₚ
    (every fun m => every fun j => every fun k =>
      row D m j ⇒ₚ advance W R F j k ⇒ₚ row D (nxt m) k) ⇒ₚ row D n i
def approximate (W R : Builder) (F : Builder → Builder → Builder) (v : Builder) :=
  every fun n => weight v n ⇒ₚ every fun i => walk W R F (nxt n) i ⇒ₚ row R i v
def prefixed (W R : Builder) (F : Builder → Builder → Builder) (v : Builder) :=
  every fun i => (every fun x => x ∈ₚ W ⇒ₚ F i x ⇒ₚ row R i x) ⇒ₚ row R i v

def productTest (A B : Builder → Builder) (v : Builder) :=
  Builder.some fun x => Builder.some fun y => v ≐ node "pair" x y ∧ₚ A x ∧ₚ B y

def edgeTest (A B : Builder → Builder) (i o : Builder) :=
  (i ≐ nil ∨ₚ Builder.some fun x => i ≐ nxt x ∧ₚ A x) ⇒ₚ
    Builder.some fun y => o ≐ nxt y ∧ₚ B y

def arrowTest (A B : Builder → Builder) (v : Builder) :=
  Builder.some fun g => v ≐ tag "graph" g ∧ₚ chain (edgeTest A B) g

def test (D e t v : Builder) := e ∷ₚ t ∷ₚ v ∈ₚ D
def body (D e b i : Builder) := test D (i ∷ₚ e) b

def equations (W R D : Builder) :=
  (every fun e => every fun v => neg (test D e (atom "bot") v)) ∧ₚ
  (every fun e => every fun v => test D e (atom "nil") v ⇔ₚ v ≐ nil) ∧ₚ
  (every fun e => every fun v => test D e (atom "observer") v ⇔ₚ v ≐ atom "observer") ∧ₚ
  (every fun e => every fun v => every fun a => test D e (tag "atom" a) v ⇔ₚ v ≐ tag "atom" a) ∧ₚ
  (every fun v => every fun i => neg (test D nil (tag "var" i) v)) ∧ₚ
  (every fun e => every fun v => every fun i =>
    test D (i ∷ₚ e) (tag "var" nil) v ⇔ₚ row R i v) ∧ₚ
  (every fun e => every fun v => every fun i => every fun j =>
    test D (i ∷ₚ e) (tag "var" (nxt j)) v ⇔ₚ test D e (tag "var" j) v) ∧ₚ
  (every fun e => every fun v => every fun a =>
    test D e (tag "neg" a) v ⇔ₚ neg (test D e a v)) ∧ₚ
  (every fun e => every fun v => every fun a => every fun b =>
    test D e (node "meet" a b) v ⇔ₚ test D e a v ∧ₚ test D e b v) ∧ₚ
  (every fun e => every fun v => every fun a => every fun b =>
    test D e (node "join" a b) v ⇔ₚ test D e a v ∨ₚ test D e b v) ∧ₚ
  (every fun e => every fun v => every fun a => every fun b =>
    test D e (node "prod" a b) v ⇔ₚ productTest (test D e a) (test D e b) v) ∧ₚ
  (every fun e => every fun v => every fun a => every fun b =>
    test D e (node "arr" a b) v ⇔ₚ arrowTest (test D e a) (test D e b) v) ∧ₚ
  (every fun e => every fun v => every fun b =>
    test D e (tag "all" b) v ⇔ₚ every fun i => body D e b i v) ∧ₚ
  (every fun e => every fun v => every fun b =>
    test D e (tag "least" b) v ⇔ₚ prefixed W R (body D e b) v) ∧ₚ
  (every fun e => every fun v => every fun b =>
    test D e (tag "guarded" b) v ⇔ₚ approximate W R (body D e b) v)

def recognizes (a b : Builder) :=
  every fun v => domain v ⇒ₚ all fun W => world v W ⇒ₚ all fun R => covers W R ⇒ₚ
    all fun D => equations W R D ⇒ₚ test D nil a v ⇒ₚ test D nil b v

def relation := (collect fun z =>
  Builder.some fun a => Builder.some fun b => z ≐ (a ∷ₚ b) ∧ₚ recognizes a b).closed

theorem relation_closed : relation.scopedAt 0 := closed_scope _

set_option maxHeartbeats 1800000 in
theorem meaning (ρ : Model) (a b : Val) :
    relation.den ρ (.cons a b) ↔ Coding.recognizes a b := by
  simp only [relation,recognizes,domain,stable,chain,points,world,covers,equations,productTest,
    arrowTest,edgeTest,endpoint,approximate,weight,weights,plus,walk,zero,advance,prefixed,body,
    test,tag,node,more,row,nxt,closed_den,collect_den,some_den,eq_den,and_den,or_den,neg_den,
    imp_den,iff_den,all_den,every_den,incl_den,atom_den,nil_den,pair_den,level_den,
    Nat.reduceAdd,Nat.reduceSub,Nat.reduceLT,ite_true,push,T.pair_one,one_inj,T.one_sub,nat_den]
  change (∃ x y, Val.cons a b = .cons x y ∧ Coding.recognizes x y) ↔ _
  constructor
  · rintro ⟨x,y,h,r⟩
    cases h
    exact r
  · exact fun h => ⟨_,_,rfl,h⟩

theorem represents (ρ : Model) (a b : Form) :
    relation.den ρ (.cons (Coding.form a) (Coding.form b)) ↔ Coding.Valid a b :=
  (meaning ..).trans (Coding.recognizes_iff a b)

end ProofSTT.Algebra.Static.Internal
