# Design and scope

## The foundational choice

Fix a carrier D and write Ty D for predicates on D. The judgment x ∈ A means A x. An inclusion A ⊑ B is a proof that every member of A belongs to B. It preserves the underlying value. For example, a closure seen through either half of an intersection has the same code and environment. The two paths through a chain of inclusions agree by `Space.coherent`.

The carrier determines the meaning of complement. At the runtime carrier, the complement of a function type includes nonfunctions, closures which return a wrong answer and closures which fail to return on some required input. Complement at a carrier of graphs ranges over graphs. Complement at a carrier of mathematical functions ranges over mathematical functions. Changing carrier is a substantive operation that requires a justification.

For any A and B the inclusion test reduces to emptiness of A ∩ ¬B. This is a theorem for every predicate, including predicates whose membership is computationally inaccessible. It does not confer an algorithm for emptiness. The model uses classical propositions. In particular, the branch rule uses excluded middle.

## Three meanings of function

### Finite observations

The starting point is Duboc's [typing background](thesis-duboc/chapters/03_typingbg.tex), especially “The empty domain problem”, “Set-theoretic interpretation of static types” and “Subtyping as set inclusion”. [The static chapter](thesis-duboc/chapters/04_static.tex) also motivates contractive recursion and the treatment of intersections of arrows. The supplied [Lean reference](descr/BasicSubtypeSound.lean) and [function application proofs](descr/FunctionApply.lean) concern the Elixir implementation. They are outside the build and are unchanged.

`Graph D` represents a finite relation by a list of pairs. Edge order and duplicates do not affect arrow membership. The input marker is the universal probe, and the output marker denotes failure. Every observed edge whose input belongs to A or is the probe must return a real member of B. The empty graph satisfies every arrow. No existence of an edge follows from membership.

`Graph.arrow_sub` proves that A → B is below C → E exactly when C ⊑ A and B ⊑ E. A singleton error edge witnesses a domain violation. A singleton probe edge witnesses a codomain violation, even for an empty domain. This is the unary graph clause parameterized by D. The development does not construct Duboc's entire recursively nested domain or formalize the multi-arity, gradual or BDD algorithms.

### Executable closures

`Val` contains atoms, the empty list, cons cells, closures and list recursors. Here `Val.nil` is the empty list `[]`. The Elixir atom `nil` would be `Val.atom "nil"`. The primitive `ifNil` tests only for the empty list. This one carrier supports arbitrary Boolean combinations, lists of functions, functions consuming functions and self-application. A dependent arrow has the following meaning.

```text
f ∈ dep A B   iff   callable(f) and
                      for every x ∈ A, some y satisfies f x ⇓ y and y ∈ B(x)
```

The same y must satisfy all applicable postconditions, by determinism. The theorem `overload` turns an intersection of dependent arrows into one dependent arrow on the union of their domains with conditional postconditions. This also explains why two inconsistent results on an inhabited overlap cannot be implemented.

`Graph.samples_iff` and `arr_graph` give an exact bridge for ordinary arrows under a specified sampling policy. A real argument may be paired with an actual result. An error edge is available precisely when no result exists. Probe edges are separately constrained by the proposed codomain. Quantifying over **all** such finite samples enforces existence as well as result safety. An error observation is a semantic fact, never inferred from exhausting a finite budget. Samples depend on the codomain. The bridge does not preserve all graph inclusions in reverse. In particular, all empty-domain runtime arrows coincide, while graph arrows retain the codomain distinction through the probe.

[Transfer.lean](ProofSTT/Transfer.lean) isolates a useful direction of inference. If an intersection of graph arrows implies one target graph arrow, then every callable satisfying the corresponding runtime contracts satisfies the target runtime contract. The proof restricts to observations on real inputs so one sample can be used across several different codomains. For an empty intersection, callability is an explicit premise. The example `Graph.Test.combined` uses the graph checker on the two classes nil and non-nil. The resulting proof is a legal subsumption premise in `Typing`. This transfer theorem does not grant unrestricted transfer through complement.

### Mathematical functions

A `Space` packages an ambient carrier and its admissibility predicate. Its elements are members with proofs. The general dependent product uses actual members as arguments, so no result is required in a potentially empty fiber outside the domain. Different fibers can have different carriers and universe levels. The simpler `Ty.pi` gives a shared function carrier when all inputs have one ambient output carrier and a total ambient function is available.

`Realization.dep_iff` characterizes a dependent closure by callability and existence of a mathematical section that it realizes. `unique` uses determinism, `restrict` proves compatibility with domain narrowing, and `mapId` instantiates the construction. Extraction chooses witnesses noncomputably. The executable content is the original closure. Equality of raw closures is structural, while two different closures can realize the same section.

`Realization.not_surjective` constructs a mathematical section that no closure realizes. At input x the section returns a different atom if x applied to itself returns nil, and nil otherwise. This prevents treating the runtime carrier as if it contained its own full mathematical function space.

## Programs, proofs and recursion

`Cmd.run` is a call-by-value evaluator indexed by a depth budget. A successful answer persists at every larger budget. `Runs` means success at some depth, and `Has` requires a successful result satisfying a postcondition. A single unsuccessful run distinguishes neither divergence nor a stuck program. `Typing.sound` proves total correctness, with no global evaluation bound. The proof of `Programs.omega_no_result` separately covers **every** budget.

`Proof Γ p` is an indexed tree of natural-deduction rules. Hypotheses, elimination rules, quantification over values and predicates, existential witnesses, equality transport, Boolean membership, refinement and fixed-point induction are explicit constructors. The binders use Lean functions. `Proof.sound` interprets every constructor in any valid context. Its closed corollary excludes an inhabitant of `Proof [] absurd` relative to Lean. The subtyping and image rules accept semantic proof obligations checked by Lean. The full proof language therefore relies on Lean elaboration and is richer than the JSON fragment. `Typing.sub` consumes an inclusion proof, and `Typing.certify` turns termination and membership into an existential proposition.

Two recursion principles have different obligations.

* For monotone F, μF is the intersection of all predicates closed under F. The development proves folding, unfolding, leastness and induction. For a property P, the induction step is F(μF ∩ P) ⊑ P. This supports lists and index-dependent tree schemas.
* For a guarded operator, membership at x may consult recursive membership only at lower ranks. Well-founded recursion gives a unique fixed point, even when recursive occurrences are negative. The example of even-length lists uses negation on the tail and separately requires a proper list. On operators satisfying both conditions the constructions agree. Unguarded X = ¬X has no solution on a nonempty carrier.

`Schema` uses a least fixed point over index/tree pairs. The data are well-founded trees with a label-dependent set of child positions. Elimination into data uses structural recursion on the underlying tree, avoiding extraction of data from a propositional membership proof. The typed expression example evaluates a numeric expression to a natural and a flag expression to a Boolean. Its conditional is indexed by the result type. A numeric literal belongs to the complement of the flag type.

The universe of codes for level u lives at level u+1. Dependent function introduction, application, pairing, projections, equality elimination J and indexed tree elimination have checked computation laws. These are semantic constructions in Lean. There is no syntactic translation of all Lean declarations, normalization proof for a new dependent kernel, or claim to implement arbitrary inductive families, quotients or tactics independently.

## Decision procedures and certificates

`BExpr.check` examines every Boolean valuation of n atoms. It is complete for validity under all interpretations. A failed check can still describe a true inclusion in a particular model where atoms are correlated.

`Graph.check` decides Boolean combinations of n fixed graph arrows given a finite set of representative edges. Its correctness theorem requires `Covers`. Every possible edge must agree with some representative on all n tests. For each of the 2^n subsets of positive requirements, the algorithm takes the largest graph of representatives satisfying them. For the subset consisting of exactly the tests a graph passes, this construction preserves every failure too, since an offending edge has an equivalent representative. Thus every realizable truth vector is checked. The example covers infinitely many naturals with two representatives. Neither algorithm is intended as a production optimizer.

`Request.sound` proves the shared contract of the three certificate formats after decoding.

* `program` checks a derivation against a separate expression and type. `Deriv.reconstruct` yields a typing derivation for any model of the free type parameters and any matching environment. The CLI starts with an empty environment. Variables are zero-based, innermost first. In a list recursion step the first three variables are the recursive result, head and tail. A dependent Pi binds the argument singleton as type parameter zero in the body. Older parameters shift by one. The portable specialization rule supports syntactic singletons built from atoms, nil and cons. The portable list recursor uses a constant result type. Lean's full rule permits a dependent motive.
* `inclusion` checks explicit proofs of semantic subtyping, including contravariant domain reasoning and list induction. For Pi subtyping the codomain certificate is checked under the argument singleton, with the same binding convention as in program checking. Every successful certificate works for every interpretation of the parameters. The available rules are sufficient conditions. For instance, there is no complete search for inclusions between dependent programs.
* `equation` checks universally quantified natural-number identities by congruence, symmetry, transitivity, defining equations for addition and multiplication, and induction. An induction discards the ambient hypothesis, which could depend on the variable being changed. Only the step receives the induction hypothesis. The soundness proof uses the same semantic Peano operator as the natural-deduction proof.

The JSON examples are produced from the constructor definitions by Lean's JSON instances. The parser, generated machine code and system I/O are outside the proof of `Request.sound`. Input size and resource use are unbounded in this local prototype. For a trusted workflow, recheck the concrete certificate by reduction in Lean, as in `mapChecked` and `assoc_checked`. The axiom audit allows only Lean's standard propositional extensionality, choice and quotient soundness.

## Consequences for an Elixir implementation

`sub_encodes` reduces arbitrary propositions to unrestricted semantic inclusion. More concretely, `no_runtime_decider` rules out a total in-language procedure for even the query {f} ⊑ ({f} → {nil}) on all callable f. The proof builds a closure which feeds its argument to the proposed tester and reverses the nil answer. This is a theorem about the defined machine and the specified encoding of answers. It does not rule out decidability of the static Elixir fragment.

A practical integration could retain the existing static solver for its supported types, emit inclusion or program certificates for additional claims, and request proof terms for unresolved obligations. A translation would still need to relate actual Elixir evaluation, failures, effects and type descriptors to this model. No Elixir execution or compiler integration is assumed here.
