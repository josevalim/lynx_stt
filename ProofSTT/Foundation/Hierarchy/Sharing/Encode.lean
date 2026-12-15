import ProofSTT.Foundation.Hierarchy.Sharing.Table

/-! A lossless encoder for every ranked certificate, accepted or rejected. -/
namespace ProofSTT.Foundation.Hierarchy.Packed
namespace Write

def ord : (r : Order) → Write order r
  | .trans c => one Order.trans (term c)
  | .cut i x y => two (Order.cut i) (term x) (term y)
  | .split i x y => two (Order.split i) (term x) (term y)
  | .byCases x => one Order.byCases (term x)
  | .empty i x => one (Order.empty i) (term x)
  | .replace i t x y => three (Order.replace i) (term t) (term x) (term y)
  | .refl => atom Order.refl
  | .top => atom Order.top
  | .bot => atom Order.bot
  | .hyp i => atom (Order.hyp i)
  | .left => atom Order.left
  | .right => atom Order.right
  | .both => atom Order.both
  | .inl => atom Order.inl
  | .inr => atom Order.inr
  | .casesOf => atom Order.casesOf
  | .neg => atom Order.neg
  | .contra => atom Order.contra
  | .disjoint => atom Order.disjoint
  | .prod => atom Order.prod
  | .arr => atom Order.arr
  | .unique => atom Order.unique

def bind : (r : Binder) → Write binder r
  | .unionR x => one Binder.unionR (term x)
  | .interL x => one Binder.interL (term x)
  | .allL x => one Binder.allL (term x)
  | .exR x => one Binder.exR (term x)
  | .value => atom Binder.value
  | .unionL => atom Binder.unionL
  | .unionMono => atom Binder.unionMono
  | .interR => atom Binder.interR
  | .allR => atom Binder.allR
  | .exL => atom Binder.exL

def base : (r : Bridge) → Write bridge r
  | .boxed i x => one (Bridge.boxed i) (term x)
  | .paired i x y => two (Bridge.paired i) (term x) (term y)
  | .graph f x y => three Bridge.graph (term f) (term x) (term y)
  | .literal v => atom (Bridge.literal v)
  | .box => atom Bridge.box
  | .unbox => atom Bridge.unbox
  | .base c => atom (Bridge.base c)

def map : (r : MapRule) → Write function r
  | .intro d p t => three MapRule.intro (term d) (term p) (term t)
  | .apply d p f x => four MapRule.apply (term d) (term p) (term f) (term x)
  | .beta d t x => three MapRule.beta (term d) (term t) (term x)
  | .eta d p f => three MapRule.eta (term d) (term p) (term f)

def product : (r : PairRule) → Write pair r
  | .intro d p x y => four PairRule.intro (term d) (term p) (term x) (term y)
  | .elim d p t => three PairRule.elim (term d) (term p) (term t)
  | .beta x y => two PairRule.beta (term x) (term y)
  | .eta d p t => three PairRule.eta (term d) (term p) (term t)

def compute : (r : Calculation) → Write calculation r
  | .singleton p x => one (Calculation.singleton p) (term x)
  | .reduce a b via xs => one (Calculation.reduce a b via) (list term xs)

def step : (r : Rule) → Write rule r
  | .order r => one Rule.order (ord r)
  | .bind r => one Rule.bind (bind r)
  | .bridge r => one Rule.bridge (base r)
  | .map i j r => one (Rule.map i j) (map r)
  | .pair i j r => one (Rule.pair i j) (product r)
  | .calculate r => one Rule.calculate (compute r)

def cert (c : Certificate) : Write readRoot c :=
  three (Certificate.mk c.level) (term c.lhs) (term c.rhs) (list step c.proof)

end Write

def start : Table := { ok := by simp [readNodes] }

def pack (c : Certificate) : Packed :=
  let r := Write.cert c start
  ⟨r.dst.nodes,r.code⟩

theorem round_trip (c : Certificate) : (pack c).expand = some c := by
  let r := Write.cert c start
  change (do readRoot (← readNodes r.dst.nodes) r.code) = _
  rw [r.dst.ok]
  exact r.ok (.refl _)

theorem check_pack (c : Certificate) : (pack c).check = c.check := by
  simp [check,round_trip]

end ProofSTT.Foundation.Hierarchy.Packed
