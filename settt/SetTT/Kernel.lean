import SetTT.Logic

/-!
# The kernel

Proofs and programs are explicit derivations `D`. The kernel `infer Γ d` checks a derivation
and returns the term it builds with its type, deciding the side conditions with algorithmic
subtyping (`subK`) and conversion (`convAlg`). It is sound: what it accepts holds in the model.

Proof terms carry their programs: a proof by induction is a recursive function, a proof by
cases is a `case` with occurrence typing, and the proof of a proposition is any value, as
propositions are proof-irrelevant.
-/

namespace SetTT

theorem Ty.isProp_subst (A : Ty) : ∀ (σ : Nat → Tm), (A.subst σ).isProp = A.isProp := by
  induction A with
  | or A B iha ihb | and A B iha ihb => intro σ; simp [Ty.subst, Ty.isProp, iha, ihb]
  | not A ih => intro σ; simp [Ty.subst, Ty.isProp, ih]
  | all A B _ ihb | ex A B _ ihb => intro σ; simp [Ty.subst, Ty.isProp, ihb]
  | allT A ih | exT A ih => intro σ; simp [Ty.subst, Ty.isProp, ih]
  | mu A _ => intro σ; simp [Ty.subst, Ty.isProp]
  | _ => intro σ; rfl

theorem Ty.isProp_shift (A : Ty) : A.shift.isProp = A.isProp := by
  rw [Ty.shift, Ty.rename_eq_subst, Ty.isProp_subst]

theorem Ty.isProp_inst (A : Ty) (a : Tm) : (A.inst a).isProp = A.isProp := Ty.isProp_subst A _

theorem Ty.isProp_trename (A : Ty) : ∀ (r : Nat → Nat), (A.trename r).isProp = A.isProp := by
  induction A with
  | or A B iha ihb | and A B iha ihb => intro r; simp [Ty.trename, Ty.isProp, iha, ihb]
  | not A ih => intro r; simp [Ty.trename, Ty.isProp, ih]
  | all A B _ ihb | ex A B _ ihb => intro r; simp [Ty.trename, Ty.isProp, ihb]
  | allT A ih | exT A ih => intro r; simp [Ty.trename, Ty.isProp, ih]
  | _ => intro r; rfl

/-- The type of the function itself in the body of a recursive function of type `Π x : A. B`. -/
def selfTy (A B : Ty) : Ty := .arr (A.shift.smaller 0) (B.rename (upr Nat.succ))

/-- The fuel of evaluating closed propositions. -/
def evalFuel : Nat := 1000

/-- Derivations. -/
inductive D where
  | var (i : Nat)
  | atom (a : String)
  | int (n : Int)
  | pair (d₁ d₂ : D)
  /-- First projection, of a type included in `A × B`. -/
  | fst (d : D) (A B : Ty)
  | snd (d : D) (A B : Ty)
  | lam (A : Ty) (d : D)
  /-- A recursive function of type `Π x : A. B`, recurring on smaller arguments. -/
  | fix (A B : Ty) (d : D)
  | app (df da : D)
  /-- Subsumption. -/
  | sub (d : D) (T : Ty)
  /-- Case analysis on variable `i` by test `t`, with occurrence typing, into type `C`. -/
  | case (i : Nat) (t : Test) (d₁ d₂ : D) (C : Ty)
  /-- In a context where variable `i` has an empty type (a dead branch), any term has any type. -/
  | absurd (i : Nat) (d : D) (C : Ty)
  /-- `let x = a in b`, where `x` has the type of `a` and its singleton. -/
  | tlet (da db : D)
  /-- `have h : P := a; b`: a proven proposition as a hypothesis. -/
  | haveP (dp db : D)
  /-- Proof irrelevance: any proof of a proposition makes it hold. -/
  | holds (d : D)
  | refl (d : D)
  | symm (d : D)
  | trans (d₁ d₂ : D)
  /-- `a = b` when they have the same normal form. -/
  | conv (d : D) (b : Tm)
  /-- A term of a type included in the atom `c` is equal to it. -/
  | atomEq (d : D) (c : String)
  /-- A pair is the pair of its projections. -/
  | eta (d : D)
  /-- Rewrite `P a` into `P b` with `a = b`. -/
  | rewrite (dh dp : D) (P : Ty)
  | ltFst (d : D)
  | ltSnd (d : D)
  /-- A total function into a proposition proves it for all arguments. -/
  | allArr (d : D)
  | allIntro (A : Ty) (d : D)
  | allElim (d da : D)
  | exIntro (A P : Ty) (da dp : D)
  | exElim (dh d : D) (Q : Ty)
  | refineIntro (P : Ty) (da dp : D)
  | refineElim (d : D)
  /-- Intersection introduction: the same term in two types. -/
  | andI (d₁ d₂ : D)
  | exfalso (d : D) (C : Ty)
  | sing (d : D)
  | ofSing (d : D)
  /-- Terms of disjoint types are different: no confusion follows from set-theoretic types. -/
  | neq (da db : D)
  /-- A well-formed code tree is a code of universe `j`. -/
  | code (t : Tm) (j : Nat)
  /-- A well-formed code tree is a code of the universe whose level is the term of `dl`. -/
  | codeL (t : Tm) (dl : D)
  /-- The code of the universe of level `ℓ` (the term of `dl`) is in the universe of level `ℓ + 1`. -/
  | codeUnivV (dl : D)
  /-- Cumulativity at levels given by terms, from a proof of `L ≤ L'`. -/
  | univLift (d : D) (L' : Tm) (dh : D)
  /-- The values of `el t` are those of the type `t` decodes to. -/
  | unfoldEl (d : D)
  | foldEl (d : D) (t : Tm)
  /-- Large elimination: `el t` is `el t'` when the codes `t` and `t'` convert. -/
  | elConv (d : D) (t' : Tm)
  /-- Projections of dependent pairs. -/
  | fstDep (d : D)
  | sndDep (d : D)
  | ltTrans (d₁ d₂ : D)
  | ltPairL (da db : D)
  | ltPairR (da db : D)
  /-- `{a, b} < {a', b'}` for atoms `a`, `a'` and `b < b'`. -/
  | ltPairCongr (da da' dh : D)
  /-- Recursion that decreases lexicographically in the measures computed by `dm₁` and `dm₂`. -/
  | fixM (A B : Ty) (dm₁ dm₂ d : D)
  /-- Mutual recursion: one body, checked against each of two arrows. -/
  | fix2 (A₁ B₁ A₂ B₂ : Ty) (d₁ d₂ : D)
  /-- A closed proposition, decided by evaluation. -/
  | decide (P : Ty)
  /-- Primitive operations. -/
  | prim (p : Prim) (da db : D)
  /-- Guards on equality: their outcome is an equation or a disequation. -/
  | eqvTrue (d : D)
  | eqvFalse (d : D)
  /-- Linear arithmetic: a certificate refuting the negation of the goal from the hypotheses. -/
  | linarith (P : Ty) (dl dr : D) (cert : List Nat)
  /-- The proposition that a type is inhabited. -/
  | holdsIntro (d : D)
  | holdsElim (dh d : D) (Q : Ty)
  /-- Inductive predicates: folding, unfolding, and rule induction into `Q`. -/
  | lfpFold (A : Ty) (d : D)
  | lfpUnfold (d : D)
  | lfpInd (d : D) (Q : Ty) (dstep : D)
  /-- Impredicative quantification over sets. -/
  | allTIntro (d : D)
  | allTElim (d : D) (T : Ty)
  | exTIntro (A T : Ty) (d : D)
  | exTElim (dh d : D) (Q : Ty)
  /-- Choice over the naturals: the least witness of a decidable predicate, by search. -/
  | find (dp dex : D)
  /-- Extensional equality: an equivalence, equality on data, with function extensionality and
  eta. -/
  | extRefl (d : D)
  | extSymm (d : D)
  | extTrans (d₁ d₂ : D)
  | extOfEq (d : D)
  | eqOfExt (d : D)
  | funext (df dg dh : D)
  | etaFun (df : D)
  /-- Casting a term along membership: from `a ∈ B` to `a : B`. -/
  | ofMem (d : D)

def infer : Ctx → D → Option (Tm × Ty)
  | Γ, .var i => (Γ.lookup i).map ((.var i, ·))
  | _, .atom a => some (.atom a, .atom a)
  | _, .int n => some (.int n, .int)
  | Γ, .pair d₁ d₂ => do
    let (a, A) ← infer Γ d₁
    let (b, B) ← infer Γ d₂
    pure (.pair a b, .prod A B)
  | Γ, .fst d A B => do
    let (a, T) ← infer Γ d
    if subK Γ T (.prod A B) then pure (.fst a, A) else none
  | Γ, .snd d A B => do
    let (a, T) ← infer Γ d
    if subK Γ T (.prod A B) then pure (.snd a, B) else none
  | Γ, .lam A d => do
    let (b, B) ← infer (A :: Γ) d
    pure (lam b, .arr A B)
  | Γ, .fix A B d => do
    let (b, T) ← infer (selfTy A B :: A :: Γ) d
    if subK (selfTy A B :: A :: Γ) T B.shift then pure (.fix b, .arr A B) else none
  | Γ, .app df da => do
    let (f, T) ← infer Γ df
    let (a, A') ← infer Γ da
    match T with
    | .arr A B => if subK Γ A' A then pure (.app f a, B.inst a) else none
    | _ => none
  | Γ, .sub d T => do
    let (e, U) ← infer Γ d
    if subK Γ U T then pure (e, T) else none
  | Γ, .case i t d₁ d₂ C => do
    let _ ← Γ.lookup i
    let (e₁, C₁) ← infer (Γ.refine i t.ty) d₁
    let (e₂, C₂) ← infer (Γ.refine i (.not t.ty)) d₂
    if subK (Γ.refine i t.ty) C₁ C && subK (Γ.refine i (.not t.ty)) C₂ C then
      pure (.case (.var i) t e₁ e₂, C)
    else none
  | Γ, .absurd i d C => do
    let A ← Γ.lookup i
    let (e, _) ← infer Γ d
    if subK Γ A .empty then pure (e, C) else none
  | Γ, .tlet da db => do
    let (a, A) ← infer Γ da
    let (b, C) ← infer (.and A (.sing a) :: Γ) db
    pure (tlet a b, C.inst a)
  | Γ, .haveP dp db => do
    let (a, P) ← infer Γ dp
    let (b, C) ← infer (P :: Γ) db
    if P.isProp then pure (tlet a b, C.inst a) else none
  | Γ, .holds d => do
    let (_, P) ← infer Γ d
    if P.isProp then pure (ok, P) else none
  | Γ, .refl d => do
    let (a, _) ← infer Γ d
    pure (ok, .eq a a)
  | Γ, .symm d => do
    let (_, T) ← infer Γ d
    match T with
    | .eq a b => pure (ok, .eq b a)
    | _ => none
  | Γ, .trans d₁ d₂ => do
    let (_, T₁) ← infer Γ d₁
    let (_, T₂) ← infer Γ d₂
    match T₁, T₂ with
    | .eq a b, .eq b' c => if b == b' then pure (ok, .eq a c) else none
    | _, _ => none
  | Γ, .conv d b => do
    let (a, _) ← infer Γ d
    if convAlg Γ a b then pure (ok, .eq a b) else none
  | Γ, .atomEq d c => do
    let (a, T) ← infer Γ d
    if subK Γ T (.atom c) then pure (ok, .eq a (.atom c)) else none
  | Γ, .eta d => do
    let (a, T) ← infer Γ d
    if subK Γ T (.prod .any .any) then pure (ok, .eq (.pair (.fst a) (.snd a)) a) else none
  | Γ, .rewrite dh dp P => do
    let (_, H) ← infer Γ dh
    let (e, T) ← infer Γ dp
    match H with
    | .eq a b => if T == P.inst a then pure (e, P.inst b) else none
    | _ => none
  | Γ, .ltFst d => do
    let (a, T) ← infer Γ d
    if subK Γ T (.prod .any .any) then pure (ok, .lt (.fst a) a) else none
  | Γ, .ltSnd d => do
    let (a, T) ← infer Γ d
    if subK Γ T (.prod .any .any) then pure (ok, .lt (.snd a) a) else none
  | Γ, .allArr d => do
    let (_, T) ← infer Γ d
    match T with
    | .arr A P => if P.isProp then pure (ok, .all A P) else none
    | _ => none
  | Γ, .allIntro A d => do
    let (_, P) ← infer (A :: Γ) d
    if P.isProp then pure (ok, .all A P) else none
  | Γ, .allElim d da => do
    let (e, T) ← infer Γ d
    let (a, A') ← infer Γ da
    match T with
    | .all A P => if subK Γ A' A then pure (e, P.inst a) else none
    | _ => none
  | Γ, .exIntro A P da dp => do
    let (a, A') ← infer Γ da
    let (e, T) ← infer Γ dp
    if subK Γ A' A && T == P.inst a then pure (e, .ex A P) else none
  | Γ, .exElim dh d Q => do
    let (_, H) ← infer Γ dh
    match H with
    | .ex A P => do
      let (_, T) ← infer (P :: A :: Γ) d
      if T == Q.shift.shift && Q.isProp then pure (ok, Q) else none
    | _ => none
  | Γ, .refineIntro P da dp => do
    let (a, A) ← infer Γ da
    let (_, T) ← infer Γ dp
    if T == P.inst a && P.isProp then pure (a, A.refine P) else none
  | Γ, .refineElim d => do
    let (a, T) ← infer Γ d
    match T with
    | .ex _ (.and (.sing (.var 0)) P) => if P.isProp then pure (ok, P.inst a) else none
    | _ => none
  | Γ, .andI d₁ d₂ => do
    let (e, A) ← infer Γ d₁
    let (e', B) ← infer Γ d₂
    if e == e' then pure (e, .and A B) else none
  | Γ, .exfalso d C => do
    let (_, T) ← infer Γ d
    if subK Γ T .empty then pure (ok, C) else none
  | Γ, .sing d => do
    let (a, _) ← infer Γ d
    pure (a, .sing a)
  | Γ, .ofSing d => do
    let (a, T) ← infer Γ d
    match T with
    | .sing b => pure (ok, .eq a b)
    | _ => none
  | Γ, .neq da db => do
    let (a, A) ← infer Γ da
    let (b, B) ← infer Γ db
    if subK Γ (.and A B) .empty then pure (ok, .not (.eq a b)) else none
  | Γ, .code t j => if wfCode codeFuel Γ 0 (.lit j) t then some (t, .univ j) else none
  | Γ, .codeL t dl => do
    let (L, T) ← infer Γ dl
    if subK Γ T lvlTy && wfCode codeFuel Γ 0 (.tm L) t then pure (t, .univL L) else none
  | Γ, .codeUnivV dl => do
    let (l, T) ← infer Γ dl
    if subK Γ T lvlTy then pure (.code .univV l (.atom "_"), .univL (.prim .add l (.int 1))) else none
  | Γ, .univLift d L' dh => do
    let (e, T) ← infer Γ d
    let (_, H) ← infer Γ dh
    match T with
    | .univL L => if H == .eq (.prim .le L L') (.atom "true") then pure (e, .univL L') else none
    | _ => none
  | Γ, .unfoldEl d => do
    let (e, T) ← infer Γ d
    match T with
    | .el t => (elDecode Γ t).map ((e, ·))
    | _ => none
  | Γ, .foldEl d t => do
    let (e, T) ← infer Γ d
    let T' ← elDecode Γ t
    if subK Γ T T' then pure (e, .el t) else none
  | Γ, .elConv d t' => do
    let (e, T) ← infer Γ d
    match T with
    | .el t => if convAlg Γ t t' then pure (e, .el t') else none
    | _ => none
  | Γ, .fstDep d => do
    let (p, T) ← infer Γ d
    match T with
    | .ex A (.prod (.sing (.var 0)) _) => pure (.fst p, A)
    | _ => none
  | Γ, .sndDep d => do
    let (p, T) ← infer Γ d
    match T with
    | .ex _ (.prod (.sing (.var 0)) B) => pure (.snd p, B.inst (.fst p))
    | _ => none
  | Γ, .ltTrans d₁ d₂ => do
    let (_, T₁) ← infer Γ d₁
    let (_, T₂) ← infer Γ d₂
    match T₁, T₂ with
    | .lt a b, .lt b' c => if b == b' then pure (ok, .lt a c) else none
    | _, _ => none
  | Γ, .ltPairL da db => do
    let (a, _) ← infer Γ da
    let (b, _) ← infer Γ db
    pure (ok, .lt a (.pair a b))
  | Γ, .ltPairR da db => do
    let (a, _) ← infer Γ da
    let (b, _) ← infer Γ db
    pure (ok, .lt b (.pair a b))
  | Γ, .ltPairCongr da da' dh => do
    let (a, A) ← infer Γ da
    let (a', A') ← infer Γ da'
    let (_, H) ← infer Γ dh
    match H with
    | .lt b b' => if subK Γ A .atoms && subK Γ A' .atoms then pure (ok, .lt (.pair a b) (.pair a' b')) else none
    | _ => none
  | Γ, .fixM A B dm₁ dm₂ d => do
    let (m₁, M₁) ← infer Γ dm₁
    let (m₂, M₂) ← infer Γ dm₂
    let (b, T) ← infer (selfM A B m₁ m₂ :: A :: Γ) d
    if subK Γ M₁ (.arr A .any) && subK Γ M₂ (.arr A .any) && subK (selfM A B m₁ m₂ :: A :: Γ) T B.shift then
      pure (.fix b, .arr A B)
    else none
  | Γ, .fix2 A₁ B₁ A₂ B₂ d₁ d₂ => do
    let (b₁, T₁) ← infer (self2 A₁ B₁ A₂ B₂ :: A₁ :: Γ) d₁
    let (b₂, T₂) ← infer (self2 A₁ B₁ A₂ B₂ :: A₂ :: Γ) d₂
    if b₁ == b₂ && subK (self2 A₁ B₁ A₂ B₂ :: A₁ :: Γ) T₁ B₁.shift &&
        subK (self2 A₁ B₁ A₂ B₂ :: A₂ :: Γ) T₂ B₂.shift then
      pure (.fix b₁, .and (.arr A₁ B₁) (.arr A₂ B₂))
    else none
  | _, .decide P => if evalProp evalFuel P == some true then some (ok, P) else none
  | Γ, .prim p da db => do
    let (a, A) ← infer Γ da
    let (b, B) ← infer Γ db
    match p with
    | .add | .sub | .mul => if subK Γ A .int && subK Γ B .int then pure (.prim p a b, .int) else none
    | .lt | .le => if subK Γ A .int && subK Γ B .int then pure (.prim p a b, boolTy) else none
    | .eqv => if subK Γ A dataTy && subK Γ B dataTy then pure (.prim p a b, boolTy) else none
  | Γ, .eqvTrue d => do
    let (_, T) ← infer Γ d
    match T with
    | .eq (.prim .eqv a b) (.atom "true") => pure (ok, .eq a b)
    | _ => none
  | Γ, .eqvFalse d => do
    let (_, T) ← infer Γ d
    match T with
    | .eq (.prim .eqv a b) (.atom "false") => pure (ok, .not (.eq a b))
    | _ => none
  | Γ, .linarith P dl dr cert => do
    let f ← factOf P
    let (l, L) ← infer Γ dl
    let (r, R) ← infer Γ dr
    if l == f.1 && r == f.2.1 && subK Γ L .int && subK Γ R .int &&
        certOK (((hyps Γ).filterMap factOf) ++ [(f.2.1, f.1, 1 - f.2.2)]) cert then
      pure (ok, P)
    else none
  | Γ, .holdsIntro d => do
    let (_, T) ← infer Γ d
    match T with
    | .el t => pure (ok, .holds t)
    | _ => none
  | Γ, .holdsElim dh d Q => do
    let (_, H) ← infer Γ dh
    match H with
    | .holds t => do
      let (_, T) ← infer (.el t :: Γ) d
      if T == Q.shift && Q.isProp then pure (ok, Q) else none
    | _ => none
  | Γ, .lfpFold A d => do
    let (e, T) ← infer Γ d
    if A.pol true 0 && (Ty.lfp A).tclosed 0 && subK Γ T (A.tsubst 0 (.lfp A)) then pure (e, .lfp A) else none
  | Γ, .lfpUnfold d => do
    let (e, T) ← infer Γ d
    match T with
    | .lfp A => if A.pol true 0 && (Ty.lfp A).tclosed 0 then pure (e, A.tsubst 0 (.lfp A)) else none
    | _ => none
  | Γ, .lfpInd d Q dstep => do
    let (e, T) ← infer Γ d
    match T with
    | .lfp A => do
      let (x, S) ← infer (A.tsubst 0 Q :: Γ) dstep
      if x == .var 0 && Q.tclosed 0 && subK (A.tsubst 0 Q :: Γ) S Q.shift then pure (e, Q) else none
    | _ => none
  | Γ, .allTIntro d => do
    let (e, A) ← infer (Γ.map Ty.tshift) d
    pure (e, .allT A)
  | Γ, .allTElim d T => do
    let (e, U) ← infer Γ d
    match U with
    | .allT A => if T.tclosed 0 then pure (e, A.tsubst 0 T) else none
    | _ => none
  | Γ, .exTIntro A T d => do
    let (e, U) ← infer Γ d
    if T.tclosed 0 && U == A.tsubst 0 T then pure (e, .exT A) else none
  | Γ, .exTElim dh d Q => do
    let (_, H) ← infer Γ dh
    match H with
    | .exT P => do
      let (_, U) ← infer (P :: Γ.map Ty.tshift) d
      if U == Q.tshift.shift && Q.isProp then pure (ok, Q) else none
    | _ => none
  | Γ, .find dp dex => do
    let (p, T) ← infer Γ dp
    let (_, H) ← infer Γ dex
    if subK Γ T (.arr natTy boolTy) && H == .ex natTy (.eq (.app p.shift (.var 0)) (.atom "true")) then
      pure (findTm p, natTy.refine (.eq (.app p.shift (.var 0)) (.atom "true")))
    else none
  | Γ, .extRefl d => do
    let (a, _) ← infer Γ d
    pure (ok, .ext a a)
  | Γ, .extSymm d => do
    let (_, T) ← infer Γ d
    match T with
    | .ext a b => pure (ok, .ext b a)
    | _ => none
  | Γ, .extTrans d₁ d₂ => do
    let (_, T₁) ← infer Γ d₁
    let (_, T₂) ← infer Γ d₂
    match T₁, T₂ with
    | .ext a b, .ext b' c => if b == b' then pure (ok, .ext a c) else none
    | _, _ => none
  | Γ, .extOfEq d => do
    let (_, T) ← infer Γ d
    match T with
    | .eq a b => pure (ok, .ext a b)
    | _ => none
  | Γ, .eqOfExt d => do
    let (_, T) ← infer Γ d
    match T with
    | .ext a b => pure (ok, .eq a b)
    | _ => none
  | Γ, .funext df dg dh => do
    let (f, F) ← infer Γ df
    let (g, G) ← infer Γ dg
    let (_, H) ← infer Γ dh
    if subK Γ F (.arr .empty .any) && subK Γ G (.arr .empty .any) &&
        H == .all .any (.ext (.app f.shift (.var 0)) (.app g.shift (.var 0))) then
      pure (ok, .ext f g)
    else none
  | Γ, .etaFun df => do
    let (f, F) ← infer Γ df
    if subK Γ F (.arr .empty .any) then pure (ok, .ext f (lam (.app f.shift (.var 0)))) else none
  | Γ, .ofMem d => do
    let (_, T) ← infer Γ d
    match T with
    | .ex B (.eq (.var 0) a') =>
      match a'.unshift? with
      | some a => if a.shift == a' then pure (a, B) else none
      | none => none
    | _ => none

/-- Check a derivation against a type. -/
def check (Γ : Ctx) (d : D) (A : Ty) : Bool :=
  match infer Γ d with
  | some (_, T) => subK Γ T A
  | none => false

/-! ## Soundness -/

theorem holds_of_has {Γ : Ctx} {e a b : Tm} (h : Has Γ e (.eq a b)) : Holds Γ (.eq a b) :=
  h.holds rfl

theorem Holds.neq {Γ : Ctx} {a b : Tm} {A B : Ty} (ha : Has Γ a A) (hb : Has Γ b B)
    (h : Sub Γ (.and A B) .empty) : Holds Γ (.not (.eq a b)) := fun ρ η hρ => by
  obtain ⟨v, ev, hv⟩ := ha ρ η hρ
  obtain ⟨w, ew, hw⟩ := hb ρ η hρ
  refine ⟨_, .atom _, fun ⟨x, y, ex, ey, hxy⟩ => ?_⟩
  cases ev.det ex
  cases ew.det ey
  exact h ρ η hρ v ⟨hv, den_closed B ρ η hρ.closed _ _ hw hxy.symm⟩

theorem infer_sound_neq {Γ : Ctx} {da db : D} {e : Tm} {A' : Ty}
    (iha : ∀ Γ e A, infer Γ da = some (e, A) → Has Γ e A)
    (ihb : ∀ Γ e A, infer Γ db = some (e, A) → Has Γ e A)
    (h : infer Γ (.neq da db) = some (e, A')) : Has Γ e A' := by
  simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨a, A⟩, h₁, ⟨b, B⟩, h₂, h⟩ := h
  split at h
  · cases h; rename_i hs; exact Holds.neq (iha _ _ _ h₁) (ihb _ _ _ h₂) (subK_sound hs)
  · cases h

theorem infer_sound : ∀ (d : D) (Γ : Ctx) (e : Tm) (A : Ty), infer Γ d = some (e, A) → Has Γ e A := by
  intro d
  induction d with
  | var i =>
    intro Γ e A h
    simp only [infer, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨A', hA, rfl, rfl⟩ := h
    exact Has.var hA
  | atom a => intro Γ e A h; simp only [infer, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact Has.atom Γ a
  | int n => intro Γ e A h; simp only [infer, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact Has.int Γ n
  | pair d₁ d₂ ih₁ ih₂ =>
    intro Γ e A h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨⟨a, A₁⟩, h₁, ⟨b, B₁⟩, h₂, h⟩ := h
    cases h
    exact Has.pair (ih₁ _ _ _ h₁) (ih₂ _ _ _ h₂)
  | fst d A B ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, T⟩, h₁, h⟩ := h
    split at h
    · cases h; rename_i hs; exact Has.fst ((ih _ _ _ h₁).sub (subK_sound hs))
    · cases h
  | snd d A B ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, T⟩, h₁, h⟩ := h
    split at h
    · cases h; rename_i hs; exact Has.snd ((ih _ _ _ h₁).sub (subK_sound hs))
    · cases h
  | lam A d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨⟨b, B⟩, h₁, h⟩ := h
    cases h
    exact Has.lam (ih _ _ _ h₁)
  | fix A B d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨b, T⟩, h₁, h⟩ := h
    split at h
    · cases h; rename_i hs; exact Has.fix ((ih _ _ _ h₁).sub (subK_sound hs))
    · cases h
  | app df da ihf iha =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨f, T⟩, h₁, ⟨a, A₁⟩, h₂, h⟩ := h
    dsimp only at h
    revert h₁
    split at h <;> intro h₁
    · split at h
      · cases h
        rename_i hs
        exact Has.app (ihf _ _ _ h₁) ((iha _ _ _ h₂).sub (subK_sound hs))
      · cases h
    · cases h
  | sub d T ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨e', U⟩, h₁, h⟩ := h
    split at h
    · cases h; rename_i hs; exact (ih _ _ _ h₁).sub (subK_sound hs)
    · cases h
  | case i t d₁ d₂ C ih₁ ih₂ =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨A, hA, ⟨e₁, C₁⟩, h₁, ⟨e₂, C₂⟩, h₂, h⟩ := h
    split at h
    · cases h
      rename_i hs
      simp only [Bool.and_eq_true] at hs
      exact Has.case hA ((ih₁ _ _ _ h₁).sub (subK_sound hs.1)) ((ih₂ _ _ _ h₂).sub (subK_sound hs.2))
    · cases h
  | absurd i d C _ =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨A, hA, _, _, h⟩ := h
    split at h
    · cases h; rename_i hs; exact Has.absurd (Good.absurd_of_lookup hA (subK_sound hs))
    · cases h
  | tlet da db iha ihb =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    simp only [Option.pure_def, Option.some.injEq] at h
    obtain ⟨⟨a, A⟩, h₁, ⟨b, C⟩, h₂, h⟩ := h
    cases h
    have ha := iha _ _ _ h₁
    exact Has.app (Has.lam (ihb _ _ _ h₂)) (Has.and ha ha.sing)
  | haveP dp db ihp ihb =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, P⟩, h₁, ⟨b, C⟩, h₂, h⟩ := h
    split at h
    · cases h
      exact Has.app (Has.lam (ihb _ _ _ h₂)) (ihp _ _ _ h₁)
    · cases h
  | holds d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, P⟩, h₁, h⟩ := h
    split at h
    · cases h; rename_i hp; exact (ih _ _ _ h₁).holds hp
    · cases h
  | refl d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨⟨a, _⟩, h₁, h⟩ := h
    cases h
    exact Holds.refl (ih _ _ _ h₁)
  | symm d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, T⟩, h₁, h⟩ := h
    dsimp only at h
    revert h₁
    split at h <;> intro h₁
    · cases h; exact (holds_of_has (ih _ _ _ h₁)).symm
    · cases h
  | trans d₁ d₂ ih₁ ih₂ =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, T₁⟩, h₁, ⟨_, T₂⟩, h₂, h⟩ := h
    dsimp only at h
    revert h₁ h₂
    split at h <;> intro h₁ h₂
    · split at h
      · cases h
        rename_i hb
        simp only [beq_iff_eq] at hb
        subst hb
        exact (holds_of_has (ih₁ _ _ _ h₁)).trans (holds_of_has (ih₂ _ _ _ h₂))
      · cases h
    · cases h
  | conv d b ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, _⟩, h₁, h⟩ := h
    split at h
    · cases h; rename_i hc; exact Holds.conv (ih _ _ _ h₁) (convAlg_sound hc)
    · cases h
  | atomEq d c ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, T⟩, h₁, h⟩ := h
    split at h
    · cases h
      rename_i hs
      have ha := (ih _ _ _ h₁).sub (subK_sound hs)
      intro ρ η hρ
      obtain ⟨v, ev, hv⟩ := ha ρ η hρ
      cases hv
      exact ⟨_, .atom _, _, _, ev, .atom c, Ext.refl _⟩
    · cases h
  | eta d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, T⟩, h₁, h⟩ := h
    split at h
    · cases h
      rename_i hs
      have ha := (ih _ _ _ h₁).sub (subK_sound hs)
      intro ρ η hρ
      obtain ⟨_, ev, v, w, rfl, _, _⟩ := ha ρ η hρ
      exact ⟨_, .atom _, .pair v w, .pair v w, .pair (.fst ev) (.snd ev), ev, Ext.refl _⟩
    · cases h
  | rewrite dh dp P ihh ihp =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, H⟩, h₁, ⟨e', T⟩, h₂, h⟩ := h
    dsimp only at h
    revert h₁
    split at h <;> intro h₁
    · split at h
      · cases h
        rename_i hc
        simp only [beq_iff_eq] at hc
        subst hc
        exact Has.rewrite (holds_of_has (ihh _ _ _ h₁)) (ihp _ _ _ h₂)
      · cases h
    · cases h
  | ltFst d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, T⟩, h₁, h⟩ := h
    split at h
    · cases h; rename_i hs; exact Holds.lt_fst ((ih _ _ _ h₁).sub (subK_sound hs))
    · cases h
  | ltSnd d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, T⟩, h₁, h⟩ := h
    split at h
    · cases h; rename_i hs; exact Holds.lt_snd ((ih _ _ _ h₁).sub (subK_sound hs))
    · cases h
  | allArr d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, T⟩, h₁, h⟩ := h
    dsimp only at h
    revert h₁
    split at h <;> intro h₁
    · split at h
      · cases h; rename_i hp; exact Holds.all_of_arr (ih _ _ _ h₁) hp
      · cases h
    · cases h
  | allIntro A d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, P⟩, h₁, h⟩ := h
    split at h
    · cases h; rename_i hp; exact Holds.all_intro ((ih _ _ _ h₁).holds hp) hp
    · cases h
  | allElim d da ih iha =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨e', T⟩, h₁, ⟨a, A₁⟩, h₂, h⟩ := h
    dsimp only at h
    revert h₁
    split at h <;> intro h₁
    · split at h
      · cases h
        rename_i hs
        exact Has.all_elim (ih _ _ _ h₁) ((iha _ _ _ h₂).sub (subK_sound hs))
      · cases h
    · cases h
  | exIntro A P da dp iha ihp =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, A₁⟩, h₁, ⟨e', T⟩, h₂, h⟩ := h
    split at h
    · cases h
      rename_i hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨hs, rfl⟩ := hs
      exact Has.ex_intro ((iha _ _ _ h₁).sub (subK_sound hs)) (ihp _ _ _ h₂)
    · cases h
  | exElim dh d Q ihh ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, H⟩, h₁, h⟩ := h
    dsimp only at h
    revert h₁
    split at h <;> intro h₁
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨_, T⟩, h₂, h⟩ := h
      split at h
      · cases h
        rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, hq⟩ := hc
        exact Holds.ex_elim (ihh _ _ _ h₁)
          ((ih _ _ _ h₂).holds (by simp [Ty.isProp_shift, hq])) hq
      · cases h
    · cases h
  | refineIntro P da dp iha ihp =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, A₁⟩, h₁, ⟨_, T⟩, h₂, h⟩ := h
    split at h
    · cases h
      rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, hp⟩ := hc
      exact Has.refine_intro (iha _ _ _ h₁) ((ihp _ _ _ h₂).holds (by simp [Ty.isProp_inst, hp])) hp
    · cases h
  | refineElim d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, T⟩, h₁, h⟩ := h
    dsimp only at h
    revert h₁
    split at h <;> intro h₁
    · split at h
      · cases h
        rename_i hc
        exact Holds.refine_elim (ih _ _ _ h₁) hc
      · cases h
    · cases h
  | andI d₁ d₂ ih₁ ih₂ =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨e₁, A₁⟩, h₁, ⟨e₂, A₂⟩, h₂, h⟩ := h
    split at h
    · cases h
      rename_i he
      simp only [beq_iff_eq] at he
      subst he
      exact Has.and (ih₁ _ _ _ h₁) (ih₂ _ _ _ h₂)
    · cases h
  | exfalso d C ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, T⟩, h₁, h⟩ := h
    split at h
    · cases h; rename_i hs; exact Has.empty ((ih _ _ _ h₁).sub (subK_sound hs))
    · cases h
  | sing d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨⟨a, _⟩, h₁, h⟩ := h
    cases h
    exact (ih _ _ _ h₁).sing
  | ofSing d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, T⟩, h₁, h⟩ := h
    dsimp only at h
    revert h₁
    split at h <;> intro h₁
    · cases h; exact Holds.of_sing (ih _ _ _ h₁)
    · cases h
  | neq da db iha ihb => intro Γ e A' h; exact infer_sound_neq iha ihb h
  | code t j =>
    intro Γ e A' h
    simp only [infer] at h
    split at h
    · cases h; rename_i hw; exact Has.code hw
    · cases h
  | codeL t dl ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨L, T⟩, h₁, h⟩ := h
    split at h
    · cases h; rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact Has.codeL hc.2 (LvEv.ofHas ((ih _ _ _ h₁).sub (subK_sound hc.1)))
    · cases h
  | codeUnivV dl ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨l, T⟩, h₁, h⟩ := h
    split at h
    · cases h; rename_i hc
      exact Has.codeUnivV ((ih _ _ _ h₁).sub (subK_sound hc)) rfl
    · cases h
  | univLift d L' dh ih ihh =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨e', T⟩, h₁, ⟨_, H⟩, h₂, h⟩ := h
    dsimp only at h
    revert h₁
    split at h <;> intro h₁
    · split at h
      · cases h; rename_i hH
        simp only [beq_iff_eq] at hH; subst hH
        exact (ih _ _ _ h₁).sub (Sub.univL_le (holds_of_has (ihh _ _ _ h₂)))
      · cases h
    · cases h
  | unfoldEl d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨e', T⟩, h₁, h⟩ := h
    dsimp only at h
    revert h₁
    split at h <;> intro h₁
    · obtain ⟨T', hT', he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact (ih _ _ _ h₁).sub fun ρ η hρ v hv => (elDecode_sound hT' hρ η v).mp hv
    · cases h
  | foldEl d t ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨e', T⟩, h₁, T', hT', h⟩ := h
    split at h
    · cases h; rename_i hc
      exact ((ih _ _ _ h₁).sub (subK_sound hc)).sub fun ρ η hρ v hv => (elDecode_sound hT' hρ η v).mpr hv
    · cases h
  | elConv d t' ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨e', T⟩, h₁, h⟩ := h
    dsimp only at h
    revert h₁
    split at h <;> intro h₁
    · split at h
      · cases h; rename_i hc; exact (ih _ _ _ h₁).sub (Sub.el_conv (convAlg_sound hc))
      · cases h
    · cases h
  | fstDep d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p, T⟩, h₁, h⟩ := h
    dsimp only at h
    revert h₁
    split at h <;> intro h₁
    · cases h; exact Has.fstDep (ih _ _ _ h₁)
    · cases h
  | sndDep d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p, T⟩, h₁, h⟩ := h
    dsimp only at h
    revert h₁
    split at h <;> intro h₁
    · simp only [Option.pure_def, Option.some.injEq] at h
      cases h; exact Has.sndDep (ih _ _ _ h₁)
    · cases h
  | ltTrans d₁ d₂ ih₁ ih₂ =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, T₁⟩, h₁, ⟨_, T₂⟩, h₂, h⟩ := h
    dsimp only at h
    revert h₁ h₂
    split at h <;> intro h₁ h₂
    · split at h
      · cases h; rename_i hb
        simp only [beq_iff_eq] at hb; subst hb
        exact Holds.lt_trans ((ih₁ _ _ _ h₁).holds rfl) ((ih₂ _ _ _ h₂).holds rfl)
      · cases h
    · cases h
  | ltPairL da db iha ihb | ltPairR da db iha ihb =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨⟨a, _⟩, h₁, ⟨b, _⟩, h₂, h⟩ := h
    cases h
    first
      | exact Holds.lt_pairL (iha _ _ _ h₁) (ihb _ _ _ h₂)
      | exact Holds.lt_pairR (iha _ _ _ h₁) (ihb _ _ _ h₂)
  | ltPairCongr da da' dh iha iha' ihh =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, A⟩, h₁, ⟨a', A''⟩, h₂, ⟨_, H⟩, h₃, h⟩ := h
    dsimp only at h
    revert h₃
    split at h <;> intro h₃
    · split at h
      · cases h; rename_i hc
        simp only [Bool.and_eq_true] at hc
        exact Holds.lt_pair_congr ((iha _ _ _ h₁).sub (subK_sound hc.1)) ((iha' _ _ _ h₂).sub (subK_sound hc.2))
          ((ihh _ _ _ h₃).holds rfl)
      · cases h
    · cases h
  | fixM A B dm₁ dm₂ d ih₁ ih₂ ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨m₁, M₁⟩, h₁, ⟨m₂, M₂⟩, h₂, ⟨b, T⟩, h₃, h⟩ := h
    split at h
    · cases h; rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact Has.fixM ((ih₁ _ _ _ h₁).sub (subK_sound hc.1.1)) ((ih₂ _ _ _ h₂).sub (subK_sound hc.1.2))
        ((ih _ _ _ h₃).sub (subK_sound hc.2))
    · cases h
  | fix2 A₁ B₁ A₂ B₂ d₁ d₂ ih₁ ih₂ =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨b₁, T₁⟩, h₁, ⟨b₂, T₂⟩, h₂, h⟩ := h
    split at h
    · cases h; rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, hs₁⟩, hs₂⟩ := hc
      exact Has.fix2 ((ih₁ _ _ _ h₁).sub (subK_sound hs₁)) ((ih₂ _ _ _ h₂).sub (subK_sound hs₂))
    · cases h
  | decide P =>
    intro Γ e A' h
    simp only [infer] at h
    split at h
    · cases h; rename_i hc; simp only [beq_iff_eq] at hc; exact Holds.decide hc
    · cases h
  | prim p da db iha ihb =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, A⟩, h₁, ⟨b, B⟩, h₂, h⟩ := h
    dsimp only at h
    cases p <;> simp only at h <;> split at h <;> (try cases h) <;> rename_i hc <;>
      simp only [Bool.and_eq_true] at hc
    · exact Has.prim_arith (.inl rfl) ((iha _ _ _ h₁).sub (subK_sound hc.1)) ((ihb _ _ _ h₂).sub (subK_sound hc.2))
    · exact Has.prim_arith (.inr (.inl rfl)) ((iha _ _ _ h₁).sub (subK_sound hc.1)) ((ihb _ _ _ h₂).sub (subK_sound hc.2))
    · exact Has.prim_arith (.inr (.inr rfl)) ((iha _ _ _ h₁).sub (subK_sound hc.1)) ((ihb _ _ _ h₂).sub (subK_sound hc.2))
    · exact Has.prim_cmp (.inl rfl) ((iha _ _ _ h₁).sub (subK_sound hc.1)) ((ihb _ _ _ h₂).sub (subK_sound hc.2))
    · exact Has.prim_cmp (.inr rfl) ((iha _ _ _ h₁).sub (subK_sound hc.1)) ((ihb _ _ _ h₂).sub (subK_sound hc.2))
    · exact Has.prim_eqv ((iha _ _ _ h₁).sub (subK_sound hc.1)) ((ihb _ _ _ h₂).sub (subK_sound hc.2))
  | eqvTrue d ih | eqvFalse d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, T⟩, h₁, h⟩ := h
    dsimp only at h
    revert h₁
    split at h <;> intro h₁
    · cases h
      first
        | exact Holds.eqv_true ((ih _ _ _ h₁).holds rfl)
        | exact Holds.eqv_false ((ih _ _ _ h₁).holds rfl)
    · cases h
  | linarith P dl dr cert ihl ihr =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨f, hf, ⟨l, L⟩, h₁, ⟨r, R⟩, h₂, h⟩ := h
    split at h
    · cases h; rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨rfl, rfl⟩, hL⟩, hR⟩, hcert⟩ := hc
      exact Holds.linarith hf ((ihl _ _ _ h₁).sub (subK_sound hL)) ((ihr _ _ _ h₂).sub (subK_sound hR)) cert hcert
    · cases h
  | holdsIntro d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, T⟩, h₁, h⟩ := h
    dsimp only at h
    revert h₁
    split at h <;> intro h₁
    · cases h; exact Holds.holds_of_el (ih _ _ _ h₁)
    · cases h
  | holdsElim dh d Q ihh ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, H⟩, h₁, h⟩ := h
    dsimp only at h
    revert h₁
    split at h <;> intro h₁
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨_, T⟩, h₂, h⟩ := h
      split at h
      · cases h; rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, hQ⟩ := hc
        exact Holds.holds_elim ((ihh _ _ _ h₁).holds rfl) ((ih _ _ _ h₂).holds (by simp [Ty.isProp_shift, hQ])) hQ
      · cases h
    · cases h
  | lfpFold A d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨e', T⟩, h₁, h⟩ := h
    split at h
    · cases h; rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact Has.lfp_fold hc.1.1 hc.1.2 ((ih _ _ _ h₁).sub (subK_sound hc.2))
    · cases h
  | lfpUnfold d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨e', T⟩, h₁, h⟩ := h
    dsimp only at h
    revert h₁
    split at h <;> intro h₁
    · split at h
      · cases h; rename_i hc
        simp only [Bool.and_eq_true] at hc
        exact Has.lfp_unfold hc.1 hc.2 (ih _ _ _ h₁)
      · cases h
    · cases h
  | lfpInd d Q dstep ih ihs =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨e', T⟩, h₁, h⟩ := h
    dsimp only at h
    revert h₁
    split at h <;> intro h₁
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨x, S⟩, h₂, h⟩ := h
      split at h
      · cases h; rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨rfl, hQ⟩, hS⟩ := hc
        exact (ih _ _ _ h₁).sub (Sub.lfp_ind hQ ((ihs _ _ _ h₂).sub (subK_sound hS)))
      · cases h
    · cases h
  | allTIntro d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨⟨e', A⟩, h₁, h⟩ := h
    cases h
    exact Has.allT_intro (ih _ _ _ h₁)
  | allTElim d T ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨e', U⟩, h₁, h⟩ := h
    dsimp only at h
    revert h₁
    split at h <;> intro h₁
    · split at h
      · cases h; rename_i hT; exact Has.allT_elim hT (ih _ _ _ h₁)
      · cases h
    · cases h
  | exTIntro A T d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨e', U⟩, h₁, h⟩ := h
    split at h
    · cases h; rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨hT, rfl⟩ := hc
      exact Has.exT_intro hT (ih _ _ _ h₁)
    · cases h
  | exTElim dh d Q ihh ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, H⟩, h₁, h⟩ := h
    dsimp only at h
    revert h₁
    split at h <;> intro h₁
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨_, U⟩, h₂, h⟩ := h
      split at h
      · cases h; rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, hQ⟩ := hc
        exact Holds.exT_elim (ihh _ _ _ h₁)
          ((ih _ _ _ h₂).holds (by simp [Ty.isProp_shift, Ty.tshift, Ty.isProp_trename, hQ])) hQ
      · cases h
    · cases h
  | extRefl d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨⟨a, _⟩, h₁, h⟩ := h
    cases h
    exact Holds.ext_refl (ih _ _ _ h₁)
  | extSymm d ih | extOfEq d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, T⟩, h₁, h⟩ := h
    dsimp only at h
    revert h₁
    split at h <;> intro h₁
    · cases h
      first
        | exact Holds.ext_symm ((ih _ _ _ h₁).holds rfl)
        | exact Holds.ext_of_eq ((ih _ _ _ h₁).holds rfl)
    · cases h
  | extTrans d₁ d₂ ih₁ ih₂ =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, T₁⟩, h₁, ⟨_, T₂⟩, h₂, h⟩ := h
    dsimp only at h
    revert h₁ h₂
    split at h <;> intro h₁ h₂
    · split at h
      · cases h; rename_i hb
        simp only [beq_iff_eq] at hb; subst hb
        exact Holds.ext_trans ((ih₁ _ _ _ h₁).holds rfl) ((ih₂ _ _ _ h₂).holds rfl)
      · cases h
    · cases h
  | eqOfExt d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, T⟩, h₁, h⟩ := h
    dsimp only at h
    revert h₁
    split at h <;> intro h₁
    · cases h; exact Holds.eq_of_ext ((ih _ _ _ h₁).holds rfl)
    · cases h
  | funext df dg dh ihf ihg ihh =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨f, F⟩, h₁, ⟨g, G⟩, h₂, ⟨_, H⟩, h₃, h⟩ := h
    split at h
    · cases h; rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨hF, hG⟩, rfl⟩ := hc
      exact Holds.funext ((ihf _ _ _ h₁).sub (subK_sound hF)) ((ihg _ _ _ h₂).sub (subK_sound hG))
        ((ihh _ _ _ h₃).holds rfl)
    · cases h
  | etaFun df ihf =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨f, F⟩, h₁, h⟩ := h
    split at h
    · cases h; rename_i hF
      exact Holds.eta_fun ((ihf _ _ _ h₁).sub (subK_sound hF))
    · cases h
  | ofMem d ih =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, T⟩, h₁, h⟩ := h
    dsimp only at h
    revert h₁
    split at h <;> intro h₁
    · split at h
      · split at h
        · cases h; rename_i hs
          simp only [beq_iff_eq] at hs; subst hs
          exact Has.of_mem ((ih _ _ _ h₁).holds rfl)
        · cases h
      · cases h
    · cases h
  | find dp dex ihp ihe =>
    intro Γ e A' h
    simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p, T⟩, h₁, ⟨_, H⟩, h₂, h⟩ := h
    split at h
    · cases h; rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨hT, rfl⟩ := hc
      exact Has.find ((ihp _ _ _ h₁).sub (subK_sound hT)) ((ihe _ _ _ h₂).holds rfl)
    · cases h

theorem check_sound {Γ : Ctx} {d : D} {A : Ty} (h : check Γ d A = true) : ∃ e, Has Γ e A := by
  simp only [check] at h
  split at h
  · rename_i e T he
    exact ⟨e, (infer_sound d Γ e T he).sub (subK_sound h)⟩
  · cases h

/-- What the kernel proves of a proposition in the empty context is true. -/
theorem check_true {d : D} {P : Ty} (h : check [] d P = true) (hP : P.isProp) :
    ∀ η, ClosedEnv η → ∀ v, den P (fun _ => .atom "") η v := by
  obtain ⟨e, he⟩ := check_sound h
  exact fun η hη => (holds_iff hP).mp (he.holds hP) _ η hη

/-- Consistency: the kernel proves nothing of the empty type. -/
theorem consistent (d : D) : check [] d .empty = false := by
  cases h : check [] d .empty
  · rfl
  · obtain ⟨e, he⟩ := check_sound h
    obtain ⟨_, _, hv⟩ := he (fun _ => .atom "") η₀ closedEnv_η₀
    exact hv.elim

end SetTT
