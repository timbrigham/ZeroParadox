# ZeroParadox Lean sources - manifest

This folder holds the Lean 4 formalization for the Zero Paradox framework.

This material grew out of a broader exploratory arc that is kept privately; only the rigorous, review-cleared Lean is surfaced here. The speculative interpretation behind it is deliberately not part of this repository.

The single best entry point is **`ZeroParadox/BottomCannotBe.lean`**: a machine-checked index that
gathers the established results about the bottom role (in its § ROLE: "⊥ is a position in a structure (a
carrier with its order, or a category); a partial order has at most one occupant, possibly none; a preorder
may have several; a category's are unique up to isomorphism" (a category's occupants being its initial
objects), since "in a category any two initial objects are isomorphic") across every layer and
organizes them by a classification schema. Within this repository the shorthand for it is "Bottom-Meta".
It declares no named theorem or definition of its own: it `#check`s already-proved results (the header
of its index, in `ZeroParadox/BottomCannotBe.lean`: "An INDEXED name is `#check`ed, so deleting or
renaming its declaration breaks this build; a name only inside a gloss [the `Statement:` or `Reading:`
comment beside an entry] is not."), and it adds anonymous `example`s that state supporting facts or
test the strength or scope of a reading; it is a curated map of what is established, not a source of
new named results.

**On the central claim (read this first).** The organizing thesis is that one structural role, the diagonal
fixed point (after Lawvere 1969 and Yanofsky 2003), recurs across several domains, and which point fills it is settled domain
by domain (read as a point the framework's step sends to itself and to nothing else, the Quine-atom role,
it is filled in well-founded set theory by nothing: `zfset_quine_role_unoccupied`, indexed in
`ZeroParadox/DieCannotBe.lean`); the faces proved are indexed
in `ZeroParadox/BottomCannotBe.lean`, `ZeroParadox/DiagonalFixedPoint.lean` and the
`ZeroParadox/**/*CannotBe.lean` indexes. What is **proved** is the *membership* and the *recurrence of
the slot structure*. The reading that the occupants of that role are *one object* is retired as
ill-typed (object equality across categories does not typecheck and is not invariant under equivalence; for the equivalence
principle see Ahrens and North, "Univalent foundations and the equivalence principle", arXiv:2202.01892,
§ 2, as `CLAIMS.md` cites it); what separates the members
is proved property by property (`seam_unique_among_named`, `ZeroParadox/Category/SeamUniqueness.lean`:
for a `ZPSemilattice` `L` with `HasNoTop L`, the `ModuleCat ℂ` object `fD_functor.obj 0` is a zero object; the Kleisli object `fC_functor.obj 0`, the
point set `{0}` of `Q₂` in `TopCat`, and `forkZPCategory.zpInitial` are not; and ⊥ of `L` is least and
not greatest).
The index above is where the precise line between proved and conjectural is kept.

## Order / lattice (ZP-A, ZP-E)

- `ZeroParadox/Order/AdjointTemplate.lean` - Adjoints of a self-map: when they exist, and where their iteration lands
  - ride-along docs: `ZeroParadox/Order/AdjointTemplate.md` - Adjoints of a self-map: prior art, controls and fences
- `ZeroParadox/Order/Atlas.lean` - The atlas: the category of elements of a functor out of the free category on named generators
  - ride-along docs: `ZeroParadox/Order/Atlas.md` - The atlas: prior art, controls and fences
- `ZeroParadox/Order/AtlasDie.lean` - The atlas and the die: two representations, related
  - ride-along docs: `ZeroParadox/Order/Atlas.md` - The atlas: prior art, controls and fences
- `ZeroParadox/Order/AtlasTower.lean` - Towers as atlases: the gluing, the sections, and the p-adic instance
  - ride-along docs: `ZeroParadox/Order/AtlasTower.md` - Towers as atlases: prior art, controls and fences
- `ZeroParadox/Order/ChoiceFreeWithTop.lean` - Choice-free orders on `WithTop α` and `WithBot α`
- `ZeroParadox/Order/CoverGap.lean` - Covers are gaps in the value set: the 2-adic norm order, the real absolute-value order, and ℝ with one adjoined point
  - ride-along docs: `ZeroParadox/Order/CoverGap.md` - Covers are gaps in the value set: prior art, pointers and fences
- `ZeroParadox/Order/DieAdjoinedSymmetry.lean` - One adjoined point: free or pinned
- `ZeroParadox/Order/DieBranches.lean` - If f carries L as the prefix order on Bool words, the map from s to its branch n ↦ f (first n bits of s) is injective, each branch is L-increasing, branches are L-incomparable past the first difference, and every L-increasing length-indexed node sequence is exactly one branch; under tree_of_square's hypotheses such f exists
- `ZeroParadox/Order/DieJoints.lean` - Joints and dual joints (cut points of an order approached from one side and not reached there), and a table of the limit roles of a self-map from both ends
  - ride-along docs: `ZeroParadox/Order/DieJoints.md` - Joints, and the limit roles of a self-map from both ends: sources, directions and fences
- `ZeroParadox/Order/HistoryAlphabet.lean` - The alphabet of the history tree: branching from two letters, and MP-1's least prime
  - ride-along docs: `ZeroParadox/Order/HistoryAlphabet.md` - The alphabet of the history tree: prior art, directions and fences
- `ZeroParadox/Order/HistoryCode.lean` - Constant-weight codes on the stack tree
  - ride-along docs: `ZeroParadox/Order/HistoryCode.md` - Constant-weight codes on the stack tree: sources, prior art, directions and fences
- `ZeroParadox/Order/HistoryReverse.lean` - Reversing the history: the prefix tree and the stack tree
  - ride-along docs: `ZeroParadox/Order/HistoryReverse.md` - Reversing the history: prior art, directions and fences
- `ZeroParadox/Order/HistorySplit.lean` - The history tree as the splitting of the play-from-the-cut idempotent
  - ride-along docs: `ZeroParadox/Order/HistoryTree.md` - The history tree: prior art, directions and fences
- `ZeroParadox/Order/HistoryTip.lean` - The branch end under a policy, and the play from a cut
  - ride-along docs: `ZeroParadox/Order/HistoryTip.md` - The branch end under a policy, and the play from a cut: prior art, directions and fences
- `ZeroParadox/Order/HistoryTree.lean` - The history tree: its collapse, given a letter, to the one-point loop, and meets in the prefix order
  - ride-along docs: `ZeroParadox/Order/HistoryTree.md` - The history tree: prior art, directions and fences
- `ZeroParadox/Order/Lattice.lean` - ZP-A: Lattice Algebra
- `ZeroParadox/Order/LeastFixedPoint.lean` - The μ abstraction: least fixed point reached from a seed (the ceiling analogue of `AbstractSelfApp`)
  - ride-along docs: `ZeroParadox/Order/LeastFixedPoint.md` - The schema, its three faces, and why the seed is a role rather than an origin
- `ZeroParadox/Order/MarkovContractionDual.lean` - The dual contraction dichotomy on the Markov ν-side (#2)
- `ZeroParadox/Order/MarkovPlacement.lean` - The unplaced node: does the Markov attractor (#2) admit ANY order-extremal or categorical placement?
- `ZeroParadox/Order/MotionFlips.lean` - Which leg first, which way the legs point, which way time runs
- `ZeroParadox/Order/OrbitDichotomy.lean` - The orbit dichotomy — "one or infinitely many", no finite middle (probe)
- `ZeroParadox/Order/PadicLimitCone.lean` - The p-adic floor `{0}` is a genuine categorical limit cone
- `ZeroParadox/Order/PataraiaChoiceFree.lean` - Pataraia's theorem and induction, with no axioms
- `ZeroParadox/Order/PataraiaFromBourbakiWitt.lean` - Pataraia's statement from Bourbaki–Witt, classically
  - ride-along docs: `ZeroParadox/Order/PataraiaFromBourbakiWitt.md` - Prior art for the classical route, and where the choice-free proofs are formalized
- `ZeroParadox/Order/PerronCapstone.lean` - Capstone: Perron–Frobenius for finite stochastic operators
- `ZeroParadox/Order/PerspectiveReplication.lean` - Position replication: when an up-set holds an order-copy of the whole carrier (DA-3-C1)
  - ride-along docs: `ZeroParadox/Order/PerspectiveReplication.md` - Position replication: prior art, carriers and controls
- `ZeroParadox/Order/PowerSet.lean` - ZP-H Extension: Power Set Lattice as Structural Floor Witness
- `ZeroParadox/Order/ProofFloorHomset.lean` - Axis III over the proof-theory floor #1 (the hom-set carrier convention)
- `ZeroParadox/Order/SeamSchema.lean` - A shared "seam schema" for the QPF root-seam and the lattice selfApp seam; this file exhibits no map between the two settings
- `ZeroParadox/Order/Snap.lean` - ZP-E: Bridge Document
  - ride-along docs: `ZeroParadox/Order/Snap.md` - ZP-E formal inserts, and what T-SNAP does and does not carry
- `ZeroParadox/Order/SnapCannotBe.lean` - Machine-checked characterization index of the snap ⊥ → ε₀ — what the snap IS and IS NOT
- `ZeroParadox/Order/SnapMotion.lean` - The join map: a position read as a motion, and back
  - ride-along docs: `ZeroParadox/Order/SnapMotion.md` - The join map as a position and as a motion: prior art, directions and fences
- `ZeroParadox/Order/UpAndOver.lean` - The up-and-over shape's climbing kind: a closure operator with a corner and a cover at every non-maximal landing
  - ride-along docs: `ZeroParadox/Order/UpAndOver.md` - The up-and-over shape's climbing kind: prior art, controls and fences
- `ZeroParadox/Order/WellFoundedObstruct.lean` - Well-foundedness obstructs the attractor character of the μ floor
  - ride-along docs: `ZeroParadox/Order/WellFoundedObstruct.md` - The NO-GO gauge on the attractor reading, and what the capstone does not claim

## Valuation / number theory (ZP-B, ZP-F)

- `ZeroParadox/Valuation/AdeleGlobal.lean` - ZP-H Direction A, Cycle A4 (depth b) — the adele ring as the global object for ℚ's places (assembly)
- `ZeroParadox/Valuation/ArchPlace.lean` - ZP-H Direction A, Cycle A1 — #2 (Markov) is the archimedean place; #3 (p-adic) is the 2-adic place
- `ZeroParadox/Valuation/AxisSweepProbe.lean` - Probes: the fork is trivially satisfiable, and the pole vs chain / branching pairs
- `ZeroParadox/Valuation/BallLine.lean` - The line of closed balls about 0 of `ℚ_[2]`: a cover at every vertex, none at either end
- `ZeroParadox/Valuation/BallTree.lean` - The tree of closed balls of `ℚ_[2]`: 3-regular, a tree, and the corpus `tree` embeds in it
- `ZeroParadox/Valuation/BottomInvariant.lean` - A first universal: the bottom carries an invariant probability measure
  - ride-along docs: `ZeroParadox/Valuation/BottomInvariant.md` - Evidence for a universal at the existence level, and where it stops
- `ZeroParadox/Valuation/BoundaryGap.lean` - The boundary embedding: the exact gap to the Bruhat-Tits tree
- `ZeroParadox/Valuation/BranchingPerfect.lean` - Nonempty discrete levels: the branch space is perfect iff infinitely many levels branch
- `ZeroParadox/Valuation/BranchingRequirement.lean` - A further requirement — the branching axis: branches are incomparable (the tower does not stack)
- `ZeroParadox/Valuation/BranchingSnapChain.lean` - The single chain: branching → disconnectedness → the forbidden return
- `ZeroParadox/Valuation/CantorPropertiesProbe.lean` - Completeness-critic, final pass: a shared node profile and ultrametric agreement; compactness assigned to MP-1
- `ZeroParadox/Valuation/CellsJoint.lean` - Cells and covers at ⊥ of `End`: depth and starting location carried by one index
- `ZeroParadox/Valuation/CompletenessCriticProbe.lean` - Completeness-critic probe: what property of the generic object do the four axes NOT capture?
- `ZeroParadox/Valuation/ComplexityLadder.lean` - The complexity ladder: the arity is the variable-count, and it climbs without bound
- `ZeroParadox/Valuation/ContractionRate.lean` - The contraction-rate dichotomy at the p-adic floor #3
- `ZeroParadox/Valuation/DenseValueSet.lean` - A dense value set: total disconnectedness does not give a first step
  - ride-along docs: `ZeroParadox/Valuation/DenseValueSet.md` - A densely ordered value set: prior art, directions and fences
- `ZeroParadox/Valuation/DepthIsWait.lean` - Depth on `End` is the waiting time of its digit tape
- `ZeroParadox/Valuation/DoublingAndTree.lean` - Doubling and the binary tree: one-point self-reference does not force it, the square embedded in the carrier and a point other than ⊥ of the carrier do, one way (sufficient, not necessary)
- `ZeroParadox/Valuation/FloorWitness.lean` - Floor-class witnesses: valuation = ⊤ at the bottom (P7)
- `ZeroParadox/Valuation/ForkPoleProbe.lean` - Probe: is the μ/ν fork independent of the pole?
- `ZeroParadox/Valuation/FullCopy.lean` - Full copies at 0 of `ℚ_[2]`, carried by inversion to ∞ of the 2-adic sphere
  - ride-along docs: `ZeroParadox/Valuation/FullCopy.md` - Prior art and citations for `ZeroParadox/Valuation/FullCopy.lean`
- `ZeroParadox/Valuation/HenonTwo.lean` - The area-preserving Hénon map over the 2-adic numbers
  - ride-along docs: `ZeroParadox/Valuation/HenonTwo.md` - HenonTwo — the area-preserving Hénon map over the 2-adic numbers
- `ZeroParadox/Valuation/IndependenceProbe.lean` - Probe: are the chain axis and the branching axis independent?
- `ZeroParadox/Valuation/InfinitudeFloor.lean` - The floor's infinite complexity AS an infinitude of zeros (research spike)
  - ride-along docs: `ZeroParadox/Valuation/InfinitudeFloor.md` - What the requirements class pins down, and why non-degeneracy must be an inequation
- `ZeroParadox/Valuation/Interleave.lean` - Directions inside ⊥ of `End`: interleaving, and seeds as the invariant
- `ZeroParadox/Valuation/InvTowerNorm.lean` - Batch 2 / G3 (pipeline, T6): the 0↔∞ duality on the 2-adic NORM (metric side of the flip)
- `ZeroParadox/Valuation/InversionValuation.lean` - An elementary fact: 2-adic inversion reverses the valuation filtration
- `ZeroParadox/Valuation/IrreversibilityProbe.lean` - Probe: is irreversibility (the snap direction) a fifth independent requirement?
- `ZeroParadox/Valuation/KolmogorovComputableBounds.lean` - Computable maps and Kolmogorov complexity: uses of the invariance bound
  - ride-along docs: `ZeroParadox/Valuation/KolmogorovComputableBounds.md` - Computable maps and Kolmogorov complexity: uses of the invariance bound
- `ZeroParadox/Valuation/KolmogorovValuation.lean` - Kolmogorov complexity against the complexity-floor valuation
  - ride-along docs: `ZeroParadox/Valuation/KolmogorovValuation.md` - Which way the bound runs: Kolmogorov complexity against an `InfinitudeFloor` valuation
- `ZeroParadox/Valuation/LocalFloor.lean` - Every node is a floor, literally: a genuine InfinitudeFloor at each node of the generic tree
  - ride-along docs: `ZeroParadox/Valuation/LocalFloor.md` - Why the 0-spine is standing still, and whose result this already is
- `ZeroParadox/Valuation/LocalTowers.lean` - Local towers: the local push at every node, and which nodes give distinct towers
- `ZeroParadox/Valuation/NuLeafReconcile.lean` - The within-ν edge reconciles at the LEAF, not the ambient
- `ZeroParadox/Valuation/NuRateEdge.lean` - The within-ν edge at the orbit-RATE level (#3 ↔ #2)
- `ZeroParadox/Valuation/NuRateMatch.lean` - Within-ν geometric-rate match: #2 (irreducible Markov) and #3 (p-adic) share rate 1/2
- `ZeroParadox/Valuation/OneWayFlow.lean` - The one-way flow: forward attraction and backward exit, two charts of `boundaryDouble`
- `ZeroParadox/Valuation/Ostrowski.lean` - ZP-P instance: the number-system fork (ℝ vs ℚ_p), via Ostrowski
- `ZeroParadox/Valuation/Padic.lean` - ZP-B: p-Adic Topology
  - ride-along docs: `ZeroParadox/Valuation/Padic.md` - Why Q₂ rather than a discrete two-point space
- `ZeroParadox/Valuation/PadicAttractor.lean` - The p-adic floor #3 as a dynamical attractor
- `ZeroParadox/Valuation/PadicBallIndicator.lean` - The p-adic ball indicator in L²(ℤ_p)
- `ZeroParadox/Valuation/PadicBallWave.lean` - On ℤ_p, an additive character integrates over the closed ball of radius p^(-j) about 0 to p^(-j) if it is 1 on that ball and to 0 otherwise; for paChar n φ, and for every continuous character, that is exactly when the character's level is at most j
- `ZeroParadox/Valuation/PadicCharacter.lean` - p-adic additive characters and their orthogonality on ℤ_p
- `ZeroParadox/Valuation/PadicErgodic.lean` - Ergodicity of the p-adic odometer
- `ZeroParadox/Valuation/PadicHaar.lean` - p-adic Haar measure on ℤ_p
- `ZeroParadox/Valuation/PadicJointSpectrum.lean` - The joint spectrum: Koopman ⋈ Vladimirov share the character eigenbasis
- `ZeroParadox/Valuation/PadicKoopman.lean` - The Koopman operator on L²(ℤ_p)
- `ZeroParadox/Valuation/PadicKoopmanVladimirov.lean` - Koopman ⋈ Vladimirov: the odometer intertwines with D^α
- `ZeroParadox/Valuation/PadicKozyrev.lean` - A genuine eigenfunction of D^α: the level-1 p-adic character
- `ZeroParadox/Valuation/PadicPerfect.lean` - M11 (re-attempt): the 2-adic ball is perfect — Cantor–Bendixson rank 0
- `ZeroParadox/Valuation/PadicStillPoint.lean` - The still-point: the trivial character is the joint fixed/annihilated bottom
- `ZeroParadox/Valuation/PadicTree.lean` - A rooted 2-adic tree as a `SimpleGraph`
- `ZeroParadox/Valuation/PadicVladimirov.lean` - The Taibleson–Vladimirov operator D^α on ℤ_p
- `ZeroParadox/Valuation/PadicWavelet.lean` - On ℤ_p, a primitive level-n character times the indicator of a ball of radius p^(-j), j < n, has integral zero and is an eigenfunction of D^α on ℤ_p (the `vladimirov` operator, not the ℚ_p one) with the bare character's level-n eigenvalue; any two characters times indicators of disjoint balls are orthogonal
- `ZeroParadox/Valuation/PlaceAllPrimes.lean` - ZP-H Direction A, Cycle A5 (depth c) — the framework's OWN bottom family = all places of ℚ
- `ZeroParadox/Valuation/PlaceForcing.lean` - ZP-H Direction A, Cycle A2 — the archimedean place is the product-formula balancer
- `ZeroParadox/Valuation/PlaceMetric.lean` - ZP-H Direction A, Cycle A3 — the place is load-bearing in the DYNAMICS: ⊥ as a place-relative limit
- `ZeroParadox/Valuation/PolarityFlip.lean` - 2-adic inversion negates the valuation (a cited Mathlib fact + one tower corollary)
- `ZeroParadox/Valuation/PoleChartSelection.lean` - Chart selection at the pole: free on the built sphere; one selector for every inhabited predicate gives excluded middle
- `ZeroParadox/Valuation/PoleCompletion.lean` - The pole completion: the floor is a genuine self-application fixed point (the Quine atom on the tree)
- `ZeroParadox/Valuation/PoleCorners.lean` - The four corners: 0 and ∞ have exactly four representations to each other
  - ride-along docs: `ZeroParadox/Valuation/PoleCorners.md` - The pole: two points, and the chart claim
- `ZeroParadox/Valuation/PoleCornersBridge.lean` - Bridge: the four corners are the corners of the tower to ω (shared-shape correspondence)
  - ride-along docs: `ZeroParadox/Valuation/PoleCornersBridge.md` - Assembling a correspondence without asserting an identity
- `ZeroParadox/Valuation/PolePassage.lean` - The snap arc on the 2-adic sphere: no passage through `∞`, a return in the valuation
- `ZeroParadox/Valuation/PoleRegistration.lean` - Registering the point at infinity: `Option` versus `Part`
  - ride-along docs: `ZeroParadox/Valuation/PoleRegistration.md` - Prior art and fences for `PoleRegistration.lean`
- `ZeroParadox/Valuation/PricedPadicInterface.lean` - A priced p-adic interface: a choice-free carrier for ZP-B/ZP-J Group A, a map into `ℤ_[2]`, and both sides' axiom footprints
  - ride-along docs: `ZeroParadox/Valuation/PricedPadicInterface.md` - Pricing the crossing: where choice enters a 2-adic interface, and where it does not
- `ZeroParadox/Valuation/RateTransport.lean` - within-Axis-I positive rate-transport via the shared geometric rate `2^(-n)`
- `ZeroParadox/Valuation/RiemannSphere.lean` - The p-adic Riemann sphere: inversion swaps the floor 0 and its antipode ∞
  - ride-along docs: `ZeroParadox/Valuation/RiemannSphere.md` - Prior art for the sphere's group action, the loxodromic vocabulary, and the stabiliser fence
- `ZeroParadox/Valuation/RootAsymmetry.lean` - Root-asymmetry test: #1 (μ order-floor) vs #3 (ν p-adic limit)
- `ZeroParadox/Valuation/Scale.lean` - ZPJ — Valuation Bridge: Deriving AFA Content from Scale Structure
  - ride-along docs: `ZeroParadox/Valuation/Scale.md` - From scale to AFA content: the valuation argument, the 2-adic parallel, and its prior art
- `ZeroParadox/Valuation/ScaleBridge.lean` - ZPJ — Scale Bridge: AFA Content from Valuation Without ZPSemilattice
  - ride-along docs: `ZeroParadox/Valuation/ScaleBridge.md` - Dropping the join, and a membership question settled exactly
- `ZeroParadox/Valuation/ScaleChainComplexity.lean` - The scale chain `2 ^ n`: bounded complexity given its index, unbounded without it
  - ride-along docs: `ZeroParadox/Valuation/ScaleChainComplexity.md` - Prior art and citations for `ZeroParadox/Valuation/ScaleChainComplexity.lean`
- `ZeroParadox/Valuation/ScaleDepthWitness.lean` - A concrete family satisfying ZP-I's `IsDepthChain`, and the gauge pricing what that satisfaction is worth
  - ride-along docs: `ZeroParadox/Valuation/ScaleDepthWitness.md` - What satisfying the depth-chain seam is worth, and what it is not
- `ZeroParadox/Valuation/ScaleRealization.lean` - Realizing an abstract scale step as 2-adic doubling: the ZP-I commitment as equivariance, with the valuation law derived and both valuations bridged
  - ride-along docs: `ZeroParadox/Valuation/ScaleRealization.md` - Why the welded form is not statable, the falsifiers, and how the self-supply residue is closed
- `ZeroParadox/Valuation/SemilatticeInstance.lean` - ZP-I: Inside Zero
  - ride-along docs: `ZeroParadox/Valuation/SemilatticeInstance.md` - SemilatticeInstance — ZP-I: Inside Zero
- `ZeroParadox/Valuation/SnapDichotomy.lean` - ZPF — the snap-occurrence dichotomy over ℚ
- `ZeroParadox/Valuation/StrippedBottom.lean` - ⊥ by inversion of attribute-classes — the "typecast" stand-in (Tim, 2026-06-30)
- `ZeroParadox/Valuation/TopFunctor.lean` - ZP-H Top Functor: F_B into the real category `TopCat` (MC-1 remediation)
- `ZeroParadox/Valuation/TowerHeightFloor.lean` - Height meets floor: the tower's 2-adic images as an InfinitudeFloor, norm order reversed from stage 1 — ε₀ ≠ ⊥ of `Ordinal` preserved
  - ride-along docs: `ZeroParadox/Valuation/TowerHeightFloor.md` - Height meets floor — the tower's 2-adic images as an InfinitudeFloor, norm order reversed from stage 1
- `ZeroParadox/Valuation/TowerTape.lean` - Local floors as subtape poles, and a tower as one tape
- `ZeroParadox/Valuation/TowerTapeSnap.lean` - The tower tape fed to the snap, chart by chart
- `ZeroParadox/Valuation/TreeNotForced.lean` - The binary tree above ⊥ of a join-semilattice: not forced by ⊥ as greatest lower bound of non-⊥ members, a first step, infinitely many atoms and strong atomicity of the whole order; forced, one way (sufficient, not necessary), by depth at every element with strong atomicity
- `ZeroParadox/Valuation/UltrametricView.lean` - In an ultrametric space, dist x c < dist y c implies dist x y = dist y c; on ℤ_[2], doubling halves distance and has image the closed ball of radius 1/2 about 0; ℤ_[2] and ℕ → Bool are homogeneous: for any two points, some isometry of ℤ_[2], likewise some involutive homeomorphism of ℕ → Bool, sends the first to the second
- `ZeroParadox/Valuation/ValuationAFA.lean` - P10: AFA self-containment derived from a bottom-valuation (the theorem-anchor)
- `ZeroParadox/Valuation/ValuationAFA_Padic.lean` - P10 concrete: the bottom-valuation axioms are THEOREMS for the 2-adic numbers

## Information (ZP-C)

- `ZeroParadox/Information/AgreementPoint.lean` - Cylinder sets: agreement below the node, a branch at the next position, and the play from a node following a policy
  - ride-along docs: `ZeroParadox/Information/AgreementPoint.md` - Cylinder sets and plays from a node: prior art, directions and fences
- `ZeroParadox/Information/BottomMeasure.lean` - P6: measure = +∞ at the bottom — per-domain bundle, and the type-boundary finding
- `ZeroParadox/Information/BottomTotality.lean` - One ensemble, two faces: the law and its members
- `ZeroParadox/Information/BrudnoBridge.lean` - Brudno bridge: `trials` and `MLRandom` against `kolmogorov-complexity-lean`
- `ZeroParadox/Information/ConservationRandomInput.lean` - Conservation of information under computable maps with random input
  - ride-along docs: `ZeroParadox/Information/ConservationRandomInput.md` - Conservation of information under computable maps with random input: directions, controls and prior art
- `ZeroParadox/Information/CrossingTrials.lean` - Crossing trials: what a probability on the crossing would buy
  - ride-along docs: `ZeroParadox/Information/CrossingTrials.md` - Crossing trials, § IV–IX: from almost surely to one run, from one firing to a state sequence, and why a finite reading can confirm a firing (`isOpen_fires_once`) and never refute one
- `ZeroParadox/Information/Dial.lean` - The dial: the chance of changing state as the parameter `p` of `trials p hp`
  - ride-along docs: `ZeroParadox/Information/Dial.md` - The dial: prior art, pointers and fences
- `ZeroParadox/Information/Disjunctive.lean` - Disjunctive sequences: a tape on which every finite word occurs
  - ride-along docs: `ZeroParadox/Information/Disjunctive.md` - Disjunctive sequences: prior art, footprints and fences
- `ZeroParadox/Information/EnsembleTape.lean` - The ensemble at depth `n` against one tape's prefix
  - ride-along docs: `ZeroParadox/Information/EnsembleTape.md` - The ensemble at depth `n` against one tape's prefix: directions, controls and prior art
- `ZeroParadox/Information/FairCoinLadder.lean` - The fair coin's ladder: timing against a reference tape versus the coin's behaviour
  - ride-along docs: `ZeroParadox/Information/FairCoinLadder.md` - The fair coin's ladder: prior art, directions and fences
- `ZeroParadox/Information/FinSuppHaar.lean` - Finitely supported translations force the fair coin
- `ZeroParadox/Information/ForgetConfirm.lean` - Forgetting and confirming: one role read along the step and against it, at the all-`false` tape
  - ride-along docs: `ZeroParadox/Information/ForgetConfirm.md` - ForgetConfirm: one role read along the step and against it, at the all-`false` tape
- `ZeroParadox/Information/MaxEntropy.lean` - Maximum entropy: the fair coin, missing information, and incompressible tapes
- `ZeroParadox/Information/PadicSurprisal.lean` - B3 (pipeline): information surprisal ≡ 2-adic depth at the floor
- `ZeroParadox/Information/PoleWithinEnsemble.lean` - The never-firing tape inside the firing ensemble
- `ZeroParadox/Information/RoundedNorm.lean` - The rounded 2-adic norm is minus the valuation
  - ride-along docs: `ZeroParadox/Information/RoundedNorm.md` - The rounded 2-adic norm is minus the valuation: prior art, directions and fences
- `ZeroParadox/Information/SnapEpsilonZero.lean` - The snap and ε₀ on two carriers: on `WithBot Ordinal` the first step lands at ↑0 and `up` carries it to ↑ε₀ (the corner); on `EpsilonOrZero` the first step is ε₀ (the cover)
- `ZeroParadox/Information/StartBit.lean` - The start bit, the end bit, and the tapes whose tail from some position on is ⊥ of `ℕ → Bool`
- `ZeroParadox/Information/Surprisal.lean` - ZP-C: Information Theory
  - ride-along docs: `ZeroParadox/Information/Surprisal.md` - The Archimedean fence, what repetition buys, and the concurrent readings
- `ZeroParadox/Information/TapeHalting.lean` - A tape's first hitting time, run as a computation
- `ZeroParadox/Information/TapeRace.lean` - The join of two tapes is the race of their runs
  - ride-along docs: `ZeroParadox/Information/TapeRace.md` - The join of two tapes is the race of their runs: prior art, directions and fences
- `ZeroParadox/Information/TwoRequirements.lean` - Two requirements: a first step at ⊥ of `L`, and a typical tape
- `ZeroParadox/Information/VoterDial.lean` - The lazy two-site voter model against the dial
  - ride-along docs: `ZeroParadox/Information/VoterDial.md` - The lazy two-site voter model against the dial: prior art and Reading
- `ZeroParadox/Information/WalshCoin.lean` - Walsh products of the coin's digits
  - ride-along docs: `ZeroParadox/Information/WalshCoin.md` - Walsh products of the coin's digits: prior art, directions and fences
- `ZeroParadox/Information/WalshTensor.lean` - Functions on depth-`n` binary words as an `n`-fold tensor power; Walsh products as pure tensors
  - ride-along docs: `ZeroParadox/Information/WalshTensor.md` - Functions on depth-`n` binary words as a tensor power: prior art, directions and fences

## State / Hilbert (ZP-D)

- `ZeroParadox/State/DieProjection.lean` - Orthogonal projection as a die motion: with an inner-product test on UP, landings forming a subspace with an orthogonal projection determine every value of UP; without the test they do not; strict isomorphism does not preserve the test, an inner-product-preserving one does
- `ZeroParadox/State/FermiStepDie.lean` - The cold logistic step as a die: the zero-temperature limit of the sigmoid is the sign map followed by y ↦ (y + 1)/2, the sign map is the UP of a three-landing die, and negation, which that relabelling carries to the sigmoid's point symmetry σ(−x) = 1 − σ(x), is a strict self-isomorphism of the die when OVER is ≠ and a strict isomorphism onto the reversed die when OVER is <
- `ZeroParadox/State/HilbFunctor.lean` - ZP-H Hilbert Functor: F_D into the real category `ModuleCat ℂ` (MC-1 remediation)
- `ZeroParadox/State/MeanErgodic.lean` - Mean ergodic convergence for doubly-stochastic kernels (STRETCH)
- `ZeroParadox/State/ProbeSeparates.lean` - `Fin 0` is empty; the zero ℂ-module on `Fin 0` is inhabited
- `ZeroParadox/State/QubitCHSH.lean` - The CHSH combination: at most 2 for commuting ±1 values, attained 2√2 on real 4 × 4 matrices at the Bell vector; and the Cartesian product of qubit planes has dimension 2n where the tensor product has 2^n
- `ZeroParadox/State/QubitDie.lean` - The qubit as a die: projection onto a basis line is an orthogonal-projection motion, the bit flip is an inner-product-preserving strict isomorphism between the projections onto the two basis lines, and on lines the bit flip and the orthocomplement agree at the basis lines and differ at |0⟩ + |1⟩
- `ZeroParadox/State/QubitInterference.lean` - Real Hadamard matrix against the fair-coin step: same one-step Born weights, opposite two-step outcome; orthostochastic matrices are doubly stochastic; the Hadamard exchanges the line through |0⟩ with the line through |0⟩ + |1⟩
- `ZeroParadox/State/QubitLogic.lean` - The subspace lattice of the real qubit plane is not distributive; the coordinate subspaces form a distributive sublattice that the Hadamard leaves
- `ZeroParadox/State/QubitMerminSquare.lean` - The Weyl commutation relation on functions of binary words, and the Peres–Mermin square in real 4 × 4 matrices with no product-respecting assignment of values
  - ride-along docs: `ZeroParadox/State/QubitMerminSquare.md` - The Weyl commutation relation and the Peres–Mermin square: sources and prior art
- `ZeroParadox/State/QubitMotion.lean` - Orthogonal matrices as the OVER leg of a die, projections as its UP leg: running an orthogonal map's motion backwards is the transpose's motion, a quarter turn is invertible and not detailed-balance reversible, the only orthogonal UP is the identity, and the Born weight is read at the corner
- `ZeroParadox/State/QubitSign.lean` - The plane rotation matrix from cosine and sine: the half turn is `-1`, a quarter-turn offset is `quarterTurn`, the Hadamard is a rotation times a reflection; and in a plane chart of the 4-cycle `rot4`, two steps land on the antipode
- `ZeroParadox/State/ReversibleSpectrum.lean` - Reversible chains have real spectrum (genuine Hilbert / self-adjoint content)
- `ZeroParadox/State/StateSpace.lean` - ZP-D: State Layer (Hilbert Space)
- `ZeroParadox/State/ThreeCarrierLeaf.lean` - The THREE-carrier ν/seam leaf set is one-point (adds #5 Hilbert to `ZeroParadox/Valuation/NuLeafReconcile.lean`'s #3/#2)

## Reals

- `ZeroParadox/Reals/ConnectedNoFirstStep.lean` - Connectedness and the first step on a linear order with its order topology
- `ZeroParadox/Reals/MarkovSpectralGap.lean` - ZP-H: Mode decay, and information loss at eigenvalue 0 for `fullMix` (the #2 DYN witness)
- `ZeroParadox/Reals/OrderedField.lean` - ZP-F: The Real Numbers as Counterexample
- `ZeroParadox/Reals/PerronFrobenius.lean` - Perron–Frobenius: existence of a stationary distribution (the first NON-thin dictionary entry)
- `ZeroParadox/Reals/RateClassInvariant.lean` - Axis IV probe: termination separates these descents; convergence-rate class is not shown to separate them
- `ZeroParadox/Reals/ResolutionFirstStep.lean` - A first step in the readout: the non-negative reals rounded at resolution `2⁻ⁿ`
  - ride-along docs: `ZeroParadox/Reals/ResolutionFirstStep.md` - A first step in the readout: directions, prior art and fences
- `ZeroParadox/Reals/SpectralRadius.lean` - Spectral side: the transfer operator is ℓ¹-nonexpansive, so every eigenvalue has |λ| ≤ 1

## Category theory (ZP-G, ZP-H)

- `ZeroParadox/Category/AxG2Reduce.lean` - B4 (pipeline): AX-G2 is derivable from strict-initiality (a ZP-G posit collapses)
- `ZeroParadox/Category/BottomUndecidable.lean` - Where the keystone's classical cost sits: unresolved identity, and NOT self-containment
- `ZeroParadox/Category/CardinalitySplit.lean` - Axis III generality: is the #4/#5 cardinality split canonical?
- `ZeroParadox/Category/Category.lean` - ZP-G: Category Theory
  - ride-along docs: `ZeroParadox/Category/Category.md` - ZP-G's surprisal against Kolmogorov complexity: the import, what the class carries, and what it does not
- `ZeroParadox/Category/ChoiceCalibration.lean` - Exact calibrations of the choice index's cases 2 (given unique choice into `Bool`) to 7 and 9 to 13
- `ZeroParadox/Category/ChoiceCannotBe.lean` - Machine-checked characterization index of the framework's relationship to `Classical.choice`
  - ride-along docs: `ZeroParadox/Category/ChoiceCannotBe.md` - Choice and the framework: the long form of the choice index
- `ZeroParadox/Category/ChoiceCantorTopology.lean` - Boolean-valued tests on Cantor space over choice-free topologies: "continuous iff determined by finitely many coordinates" implies the decidable fan theorem; the decidable fan theorem is equivalent to uniform continuity for decidably barred tests
- `ZeroParadox/Category/ChoicePerCarrier.lean` - Calibrations of the choice index's cases at one carrier against a local operator, some also over every carrier
- `ZeroParadox/Category/ChoicePrices.lean` - What the choice index's cases cost: a logical principle, a function existence principle, or both
  - ride-along docs: `ZeroParadox/Category/ChoicePrices.md` - What the choice index's cases cost: the table, prior art and what is open
- `ZeroParadox/Category/ChoiceSymmetry.lean` - Choice as symmetry breaking: invariant classes, unsupported selectors
  - ride-along docs: `ZeroParadox/Category/ChoiceSymmetry.md` - ChoiceSymmetry — invariant classes and unsupported selectors
- `ZeroParadox/Category/CoalgebraForkPlace.lean` - The ZP-P W/M coalgebra fork places on the μ/ν root
- `ZeroParadox/Category/CrossCategoryArrow.lean` - A genuine CROSS-category arrow from the μ-bottom #4 to the seam #5
- `ZeroParadox/Category/CrossRootEdge.lean` - The cross-root edge #4 (Kleisli μ-initial/colimit) ↔ #3 (p-adic ν-limit)
- `ZeroParadox/Category/DiagonalWitness.lean` - The minimum requirements to be a diagonal fixed point — the relativized Lawvere witness
  - ride-along docs: `ZeroParadox/Category/DiagonalWitness.md` - The relativized Lawvere witness: level sets, topology and prior art
- `ZeroParadox/Category/DieNucleus.lean` - UP legs as nuclei: the die on a meet-semilattice, the snap and its lift as members, the notation carrier as a non-member
- `ZeroParadox/Category/DifferenceGeneratesSystem.lean` - Nuclei and sublocales — the home of "a predicated difference generates a system"
  - ride-along docs: `ZeroParadox/Category/DifferenceGeneratesSystem.md` - Double negation as the canonical predicated difference: Glivenko's core, and logic versus choice
- `ZeroParadox/Category/Directed.lean` - The Kleisli snap floor is not isomorphic to any object above it
- `ZeroParadox/Category/DoubleNegationNucleus.lean` - The double-negation nucleus: the excluded-middle modality
  - ride-along docs: `ZeroParadox/Category/DoubleNegationNucleus.md` - The excluded-middle modality: its credit, its choice-free footprint, and what it is not
- `ZeroParadox/Category/ExcludedMiddleBridge.lean` - The excluded-middle bridge: choice → excluded middle → the `Prop` nucleus is trivial
  - ride-along docs: `ZeroParadox/Category/ExcludedMiddleBridge.md` - Why the arrow is scoped to `Prop`, how the instance is pinned, and whose argument it is
- `ZeroParadox/Category/GlobalZero.lean` - A 3-field structure bundling three objects, plus three pre-existing universal-property witnesses
- `ZeroParadox/Category/Heterogeneous.lean` - F_D's bottom admits a (zero) morphism back; F_C's does not
- `ZeroParadox/Category/IgnoranceSeam.lean` - Fills and semiconjugacy (the seam) between partial and complete digit motions
- `ZeroParadox/Category/KleisliInitialColimit.lean` - The Kleisli μ-bottom's `IsInitial` is definitionally an empty-colimit witness (a remark)
- `ZeroParadox/Category/Lawvere.lean` - ZPJ — The Lawvere bridge (keystone Tier-6 upgrade probe)
  - ride-along docs: `ZeroParadox/Category/Lawvere.md` - Category-relative verdicts: what each face fails, and what the shared shape is not
- `ZeroParadox/Category/LawvereDecidable.lean` - Lawvere's engine, priced: the same theorems over decidable equality
- `ZeroParadox/Category/LawvereTaboo.lean` - The diagonal engine's supplier is a constructive taboo
  - ride-along docs: `ZeroParadox/Category/LawvereTaboo.md` - The diagonal engine's supplier is a constructive taboo: result, fences and prior art
- `ZeroParadox/Category/LawvereTwoAdic.lean` - Add-one, doubling and the relativized Lawvere witness: on ℤ, ℤ_[2] and partial digit streams
- `ZeroParadox/Category/LinFunctor.lean` - Info → Hilbert: the linearization functor (a genuine inter-domain edge — full functoriality proved)
- `ZeroParadox/Category/Linearize.lean` - The free ℂ-module on the empty type is initial, hence isomorphic to the Hilbert bottom
- `ZeroParadox/Category/NextTimeCategorical.lean` - The next-time operator, categorically — and the bridge to the concrete one
  - ride-along docs: `ZeroParadox/Category/NextTimeCategorical.md` - Locators for AMM, the credit chain past them, and why the obvious descent fails
- `ZeroParadox/Category/NoUniformCharacter.lean` - A conjunction of three already-proved facts about the three domain bottoms
- `ZeroParadox/Category/Node4Generation.lean` - ZP-H node #4 GENERATION — the floor `Fin 0` generates the ceiling `ℕ` by iteration (an Adámek instance)
  - ride-along docs: `ZeroParadox/Category/Node4Generation.md` - Generation by iteration: the successor chain from the empty floor `Fin 0` to its colimit `ℕ`
- `ZeroParadox/Category/Obstruction.lean` - Two Finsupp facts (one ℂ-linearization stand-in pair, one opposite-category initiality)
- `ZeroParadox/Category/PointednessSharp.lean` - The pointedness dichotomy SHARPENED (the gap `ZeroParadox/Category/CardinalitySplit.lean` left open)
- `ZeroParadox/Category/RecursiveWellFoundedCat.lean` - Recursive implies well-founded, categorically (Taylor; Adámek–Milius–Moss Thm 8.6)
  - ride-along docs: `ZeroParadox/Category/RecursiveWellFoundedCat.md` - Recursive implies well-founded in a category with a subobject classifier: sources and scope
- `ZeroParadox/Category/RecursiveWellFoundedControl.lean` - The inverse-image hypothesis of recursive ⇒ well-founded is load-bearing (AMM Ex 8.8)
  - ride-along docs: `ZeroParadox/Category/RecursiveWellFoundedControl.md` - The control for recursive implies well-founded: sources, the corrected functor, prior formalization
- `ZeroParadox/Category/RootCutBinary.lean` - The root cut is binary in arity, not graded
- `ZeroParadox/Category/RootCutDegeneracy.lean` - The root-cut degeneracy dichotomy
- `ZeroParadox/Category/RoundingDie.lean` - Rounding and word reduction as die UP legs
  - ride-along docs: `ZeroParadox/Category/RoundingDie.md` - Rounding and word reduction as die UP legs: prior art, directions and fences
- `ZeroParadox/Category/SeamArrowLevel.lean` - Does the seam keystone hold AT THE ARROW LEVEL (μ-arrow = ν-arrow)?
- `ZeroParadox/Category/SeamArrowSignature.lean` - The seam's arrow-level signature (zero object vs bare-initial)
- `ZeroParadox/Category/SeamBiproductUnit.lean` - The seam #5 is the additive UNIT of the biproduct on `ModuleCat ℂ`
- `ZeroParadox/Category/SeamBridge.lean` - Is the seam a genuine BRIDGE between the subtrees, or a coincidentally two-sided object?
- `ZeroParadox/Category/SeamCoincidence.lean` - The seam IS the categorical μ=ν coincidence
- `ZeroParadox/Category/SeamComparisonMap.lean` - The canonical μ→ν comparison map at the root seam, and the root seam beside the node seam
- `ZeroParadox/Category/SeamFrameChange.lean` - The frame-change in the category frame: `op`-duality swaps initial ↔ terminal at the seam
- `ZeroParadox/Category/SeamGeneric.lean` - The seam as a GENERIC theorem (the μ=ν coincidence is a real categorical fact)
- `ZeroParadox/Category/SeamLimColim.lean` - The seam diagram-level coincidence (lim = colim at the zero object)
- `ZeroParadox/Category/SeamNotColimit.lean` - The seam is NOT a colimit (coproduct) apex over the μ-bottoms
- `ZeroParadox/Category/SeamUniqueness.lean` - Seam uniqueness extended: is any OTHER bottom a zero object?
  - ride-along docs: `ZeroParadox/Category/SeamUniqueness.md` - Which named bottom is a zero object: the per-bottom obstructions and the fence
- `ZeroParadox/Category/ShapeSwap.lean` - Exchanging two subsets without excluded middle: when the exchange undoes itself
  - ride-along docs: `ZeroParadox/Category/ShapeSwap.md` - Exchanging two subsets without excluded middle: tables and prior art
- `ZeroParadox/Category/TopNoGo.lean` - In TopCat the empty space is not isomorphic to the one-point space
- `ZeroParadox/Category/TreeSeam.lean` - ZP-H tree — the #5 straddle resolved: the Hilbert bottom is the μ=ν seam
- `ZeroParadox/Category/WellFoundedCoalgebra.lean` - The next time operator: μ/ν as an INTRINSIC property, not a construction
  - ride-along docs: `ZeroParadox/Category/WellFoundedCoalgebra.md` - Well-founded and recursive coalgebras: prior statements and prior formalizations

## Multi-homed bridges (ZP-H)

- `ZeroParadox/Multihomed/BendDie.lean` - The bend: the overlap condition, and complex scaling as a limit motion
  - ride-along docs: `ZeroParadox/Multihomed/BendDie.md` - BendDie — the overlap condition, and complex scaling as a limit motion
- `ZeroParadox/Multihomed/Boundary.lean` - ZPJ — The well-foundedness boundary (keystone snap-as-boundary probe)
  - ride-along docs: `ZeroParadox/Multihomed/Boundary.md` - Two poles of the floor, two sources of choice, and what the toy carrier models
- `ZeroParadox/Multihomed/BoundaryBridge.lean` - ZPJ — The snap-boundary, QPF bridge (best-effort; Rung C-QPF)
  - ride-along docs: `ZeroParadox/Multihomed/BoundaryBridge.md` - Which theorem carries which direction, and the survey's limits
- `ZeroParadox/Multihomed/BoundaryOrder.lean` - The boundary model ordered: floor below (`WithBot Ordinal`), floor above (`WithTop Ordinal`)
- `ZeroParadox/Multihomed/CategoricalBridge.lean` - ZP-H: Categorical Bridge
  - ride-along docs: `ZeroParadox/Multihomed/CategoricalBridge.md` - The categorical bridge: key results, functor witnesses and the OQ-G3 status
- `ZeroParadox/Multihomed/CollapseDie.lean` - The collapse family in the die: one lemma in two forms, six legacy results, with controls
  - ride-along docs: `ZeroParadox/Multihomed/CollapseDie.md` - CollapseDie — the collapse family as die motions
- `ZeroParadox/Multihomed/ContractingMultiplierConj.lean` - Contracting and expanding multipliers on `ℚ_[p]` up to topological conjugacy
  - ride-along docs: `ZeroParadox/Multihomed/ContractingMultiplierConj.md` - ContractingMultiplierConj: contracting and expanding multipliers on `ℚ_[p]` up to topological conjugacy
- `ZeroParadox/Multihomed/CornerCentralizer.lean` - The centralizer of the corner swaps
  - ride-along docs: `ZeroParadox/Multihomed/CornerCentralizer.md` - CornerCentralizer: the maps that commute with the corner swaps, from inside the group and from outside
- `ZeroParadox/Multihomed/CornerTwin.lean` - The corners of the line and their twin
  - ride-along docs: `ZeroParadox/Multihomed/CornerTwin.md` - CornerTwin: the corners of the line and their twin
- `ZeroParadox/Multihomed/CrossRootCompleteness.lean` - Cross-root completeness: the #1↔#3 and #5↔#3 edges
- `ZeroParadox/Multihomed/EigenvectorExists.lean` - Cross-domain entry: the transfer operator has a unit eigenvector (existence ⟹ existence)
- `ZeroParadox/Multihomed/FloorFactsCooccur.lean` - Co-occurrence of four ambient bottom-facts (thin: new fact is generic)
- `ZeroParadox/Multihomed/Fork.lean` - Restating two `IsInitial` and one `IsTerminal` witness as `IsColimit` / `IsLimit`
- `ZeroParadox/Multihomed/HilbertDiagonal.lean` - ZP-H: ⊥ is the unique finite-dimensional fixed point of the biproduct-diagonal
- `ZeroParadox/Multihomed/InfoFunctor.lean` - ZP-H Info Functor: F_C into the real category `KleisliCat PMF` (MC-1 remediation)
- `ZeroParadox/Multihomed/IterationCell.lean` - Where repeated steps settle: joint limits, Lyapunov stability, and the two ends of a scaling
  - ride-along docs: `ZeroParadox/Multihomed/IterationCell.md` - IterationCell: where repeated steps settle, and the two ends of a scaling
- `ZeroParadox/Multihomed/LimitMotion.lean` - The limit retraction as a die motion: convergence is arrival at a landing or a stage closure
  - ride-along docs: `ZeroParadox/Multihomed/LimitMotion.md` - LimitMotion — the limit retraction as a die motion
- `ZeroParadox/Multihomed/MC1Bridge.lean` - ZP-H MC-1 Correspondence: the snap floor realized across the real domain categories
  - ride-along docs: `ZeroParadox/Multihomed/MC1Bridge.md` - MC-1 over the real domain categories: what is assembled, and what is not claimed
- `ZeroParadox/Multihomed/MobiusClasses.lean` - Conjugacy classes of Möbius maps by order
  - ride-along docs: `ZeroParadox/Multihomed/MobiusClasses.md` - MobiusClasses: conjugacy classes of Möbius maps by order
- `ZeroParadox/Multihomed/MobiusOrder.lean` - The finite orders of Möbius maps
  - ride-along docs: `ZeroParadox/Multihomed/MobiusOrder.md` - MobiusOrder: the finite orders of Möbius maps, field by field
- `ZeroParadox/Multihomed/MobiusOrderPadic.lean` - The finite orders of Möbius maps over `ZMod p` and over `ℚ_[p]`
  - ride-along docs: `ZeroParadox/Multihomed/MobiusOrderPadic.md` - MobiusOrderPadic: the finite orders of Möbius maps over `ZMod p` and over `ℚ_[p]`
- `ZeroParadox/Multihomed/OrbitDie.lean` - The orbit family in the die: three "never lands" results as motions, with controls
  - ride-along docs: `ZeroParadox/Multihomed/OrbitDie.md` - OrbitDie — the orbit family as die motions
- `ZeroParadox/Multihomed/PadicBridge.lean` - B2 (pipeline): the computational bottom maps to the 2-adic floor
- `ZeroParadox/Multihomed/PowerMap.lean` - The power map on `OnePoint ℂ`: fibres, branch points and the turns
  - ride-along docs: `ZeroParadox/Multihomed/PowerMap.md` - PowerMap — the power map on `OnePoint ℂ`: fibres, branch points and the turns
- `ZeroParadox/Multihomed/RootCutObstruction.lean` - The ROOT cut is a strict, non-glueable μ/ν obstruction
- `ZeroParadox/Multihomed/ScaleTrades.lean` - Scalings under a change of chart: which end attracts, kept or exchanged
  - ride-along docs: `ZeroParadox/Multihomed/ScaleTrades.md` - ScaleTrades: which end of a scaling attracts, under a change of chart
- `ZeroParadox/Multihomed/SeamConnectorFail.lean` - The seam #5 fails as a two-sided connector to the ν-LIMIT node #3
- `ZeroParadox/Multihomed/SelfAppForkPlace.lean` - ZP-H tree, theory TH11 — placing the ZP-J selfApp fixed point on the μ/ν fork
- `ZeroParadox/Multihomed/SelfAppSeam.lean` - The selfApp bottom sits at the μ=ν seam, not on either branch
- `ZeroParadox/Multihomed/SelfClosureObstruction.lean` - Self-Closure Obstructions: the wall-side mirror of the diagonal fixed point
- `ZeroParadox/Multihomed/SeparatedSuccession.lean` - The type bridge: a separated succession as an interface, with two known implementations
- `ZeroParadox/Multihomed/SlowOrbit.lean` - How slowly an orbit in `ℚ_[p]` tends to a fixed point
  - ride-along docs: `ZeroParadox/Multihomed/SlowOrbit.md` - SlowOrbit: how slowly an orbit in `ℚ_[p]` tends to a fixed point
- `ZeroParadox/Multihomed/SnapFrameChange.lean` - The tower limit's two chart-readings: ⊥ and ∞ are two charts, swapped by `rInv`
  - ride-along docs: `ZeroParadox/Multihomed/SnapFrameChange.md` - SnapFrameChange — the tower limit's two chart-readings
- `ZeroParadox/Multihomed/SpanObstruction.lean` - The #1↔#3 cross-root obstruction under a SPAN (THIN-BUT-HONEST)
- `ZeroParadox/Multihomed/TH3Die.lean` - T-H3 in the die: four conjuncts as facts about motions, with controls and two obstructions
  - ride-along docs: `ZeroParadox/Multihomed/TH3Die.md` - TH3Die — T-H3's four conjuncts as die motions
- `ZeroParadox/Multihomed/ThreeMotions.lean` - Three motions of `OnePoint K`: two kinds of scaling, and adding one
  - ride-along docs: `ZeroParadox/Multihomed/ThreeMotions.md` - ThreeMotions: two kinds of scaling and adding one, side by side
- `ZeroParadox/Multihomed/TopNumEdge.lean` - Web edge: topology ↔ number theory (the valuation generates the ball topology)
- `ZeroParadox/Multihomed/TreeObstructions.lean` - ZP-H: The bottom-diagram tree — machine-checked obstruction core (E4 + SPLIT, rebuilt)
- `ZeroParadox/Multihomed/TreeT1.lean` - ZP-H tree, edge T1 — the within-μ edge: proof-theory floor ↔ categorical-initial bottoms
- `ZeroParadox/Multihomed/TreeT2.lean` - ZP-H tree, edge T2 — the within-ν edge: Markov attractor ↔ p-adic inverse-limit
- `ZeroParadox/Multihomed/Tumble.lean` - The tumble: a one-parameter family of SU(2) Möbius maps on `OnePoint ℂ`
  - ride-along docs: `ZeroParadox/Multihomed/Tumble.md` - Tumble — a one-parameter family of SU(2) Möbius maps on `OnePoint ℂ`
- `ZeroParadox/Multihomed/TurnOrder.lean` - Turn orders: the die isomorphism of periodic scalings over a normed field
  - ride-along docs: `ZeroParadox/Multihomed/TurnOrder.md` - TurnOrder — the die isomorphism of periodic scalings over a normed field
- `ZeroParadox/Multihomed/TwoAdicBend.lean` - The 2-adic bend: multiplier maps on `OnePoint ℚ_[2]` up to topological conjugacy
  - ride-along docs: `ZeroParadox/Multihomed/TwoAdicBend.md` - TwoAdicBend — multiplier maps on `OnePoint ℚ_[2]` up to topological conjugacy
- `ZeroParadox/Multihomed/TwoFacesBot.lean` - Direction B — the two faces of ⊥ at the seam: VACUOUS (they coincide, but only as a bare singleton)
- `ZeroParadox/Multihomed/TwoPrimes.lean` - Multipliers on `ℚ_[p]` and `ℚ_[q]` up to topological conjugacy
  - ride-along docs: `ZeroParadox/Multihomed/TwoPrimes.md` - TwoPrimes: multipliers on `ℚ_[p]` and `ℚ_[q]` up to topological conjugacy
- `ZeroParadox/Multihomed/TwoSolenoids.lean` - Two dyadic solenoids in the 3-sphere, exchanged by one flip that reverses the motion
  - ride-along docs: `ZeroParadox/Multihomed/TwoSolenoids.md` - TwoSolenoids — two dyadic solenoids in the 3-sphere, exchanged by one flip that reverses the motion
- `ZeroParadox/Multihomed/UnitMultiplierConj.lean` - Unit multipliers on `ℚ_[p]` up to topological conjugacy
  - ride-along docs: `ZeroParadox/Multihomed/UnitMultiplierConj.md` - UnitMultiplierConj: unit multipliers on `ℚ_[p]` up to topological conjugacy
- `ZeroParadox/Multihomed/WallSpanRobust.lean` - Spans into the ordinals: the wall bites on non-well-founded apexes (#1 vs #2, #2 taken as ℝ)
- `ZeroParadox/Multihomed/WeylTwist.lean` - Twisted commutation from an eigenfunction of a pullback: a common shape of the Walsh, 2-adic and logarithmic-spiral twist identities
  - ride-along docs: `ZeroParadox/Multihomed/WeylTwist.md` - Twisted commutation from an eigenfunction of a pullback: sources and search record

## Set theory / AFA (ZP-J)

- `ZeroParadox/Settheory/APG.lean` - ZPJ — Accessible Pointed Graphs and AFA Decoration Uniqueness
  - ride-along docs: `ZeroParadox/Settheory/APG.md` - Decoration existence over carriers: prior art and the search behind its "not located"
- `ZeroParadox/Settheory/AczelConn.lean` - ZPJ — Aczel Fixed Point Connection
- `ZeroParadox/Settheory/Coalgebra.lean` - ZP-P instance: the categorical parent (initial algebra vs final coalgebra)
- `ZeroParadox/Settheory/Curry.lean` - Curry's paradox — the diagonal family's EXPLOSION face (probe)
  - ride-along docs: `ZeroParadox/Settheory/Curry.md` - Why unrestricted comprehension yields every conclusion, and its floor dual
- `ZeroParadox/Settheory/FixedPointFork.lean` - ZP-P: The Fixed-Point Fork
- `ZeroParadox/Settheory/ForkDuality.lean` - The fork under duality: initial and terminal swap, the comparison is kept
  - ride-along docs: `ZeroParadox/Settheory/ForkDuality.md` - The fork under duality: sources and prior mechanizations
- `ZeroParadox/Settheory/ForkFrameChange.lean` - The order-theoretic universal frame-change: duality swaps the fork's ends
  - ride-along docs: `ZeroParadox/Settheory/ForkFrameChange.md` - The fork's two closures under order-duality, and the fences on the shared shape
- `ZeroParadox/Settheory/ForkSchema.lean` - ZP-P: the fork schema, initial algebra against terminal coalgebra
  - ride-along docs: `ZeroParadox/Settheory/ForkSchema.md` - The fork schema: sources and prior art
- `ZeroParadox/Settheory/GraphBisim.lean` - Membership graphs up to bisimulation: what is well defined on sets
- `ZeroParadox/Settheory/HypersetOrder.lean` - Hypersets ordered by subset: pruning as a kernel operator, the wrap-once step, member motion and quotients by sameness, and ∅ against Ω (dead end against self-loop)
- `ZeroParadox/Settheory/LawvereBridge.lean` - The Lawvere dereference — what the general engine gives selfApp, and what it does not (probe)
  - ride-along docs: `ZeroParadox/Settheory/LawvereBridge.md` - What Lawvere's theorem gives the self-application fixed point, what it does not, and where its hypothesis holds
- `ZeroParadox/Settheory/Loeb.lean` - Löb's theorem — the diagonal family's PROVABILITY-modal face (probe, from scratch)
  - ride-along docs: `ZeroParadox/Settheory/Loeb.md` - Building an abstract provability logic, and Gödel's second as a corollary
- `ZeroParadox/Settheory/MetaFork.lean` - The meta-level fork — the double dereference (probe)
- `ZeroParadox/Settheory/Model.lean` - ZPJ — Concrete ValuationStructure Instance: (ℕ∞, min, ⊤)
- `ZeroParadox/Settheory/OntBridge.lean` - ZPJ — OntologicalStates → AbstractSelfApp → AFA Content
- `ZeroParadox/Settheory/QuineDichotomy.lean` - ZPJ — the Quine-atom dichotomy
- `ZeroParadox/Settheory/QuineHost.lean` - The Quine-Host Requirements — the AFA fragment the framework actually needs
  - ride-along docs: `ZeroParadox/Settheory/QuineHost.md` - Why AFA, and what the forcing does not choose
- `ZeroParadox/Settheory/RequirementsGap.lean` - The instance-vs-requirements gap as a fork instance (probe)
- `ZeroParadox/Settheory/SetTheoryAFA.lean` - ZP-J: Executability of Self-Reference
- `ZeroParadox/Settheory/Tarski.lean` - Tarski's undefinability of truth — the diagonal family's TRUTH face (probe)
  - ride-along docs: `ZeroParadox/Settheory/Tarski.md` - The liar as the exact negation of the closing self-reference
- `ZeroParadox/Settheory/Wall.lean` - Zero as a Wall — the self-loop refutation and the diagonal engine (formal object)
  - ride-along docs: `ZeroParadox/Settheory/Wall.md` - Zero as a Wall — the failure-mode taxonomy
- `ZeroParadox/Settheory/Wall_OneRoot.lean` - Two small facts: self-loops exist without well-foundedness; the Lawvere lemma needs no order

## Computability (ZP-K, ZP-J)

- `ZeroParadox/Computability/ArrivalRungs.lean` - Run-to-arrival on motions, calibrated against bar induction, the fan theorem and dependent choice
- `ZeroParadox/Computability/ChoicePurityInvariant.lean` - Is choice-purity an IN-STATEMENT μ/ν separating invariant?
  - ride-along docs: `ZeroParadox/Computability/ChoicePurityInvariant.md` - ChoicePurityInvariant — ride-along documentation
- `ZeroParadox/Computability/CodeDataFrameChange.lean` - The frame-change in the computability frame: the code↔data involution, whose fixed locus holds every code's self-application
- `ZeroParadox/Computability/ComputableCrossing.lean` - The Lawvere bridge, crossed in the computability face (probe)
  - ride-along docs: `ZeroParadox/Computability/ComputableCrossing.md` - Where the obstruction is absent: the universal machine as a reflexive object
- `ZeroParadox/Computability/ComputationCannotBe.lean` - Machine-checked characterization index of COMPUTATION — what it can and cannot be
  - ride-along docs: `ZeroParadox/Computability/ComputationCannotBe.md` - ComputationCannotBe — ride-along documentation
- `ZeroParadox/Computability/ExecutionPoles.lean` - Staying and departing: the execution chart, and the halting chart at dial zero
- `ZeroParadox/Computability/GapDecoder.lean` - Reading a program off a tape: one decoder, and the class it witnesses under a coin `0 < p < 1`
- `ZeroParadox/Computability/GroundZero.lean` - Ground zero — the bottom as a behaviour, not a configuration
  - ride-along docs: `ZeroParadox/Computability/GroundZero.md` - GroundZero — ride-along documentation
- `ZeroParadox/Computability/IterateComplexity.lean` - Iterates add at most the information of their step count; the pole corners on bit strings
  - ride-along docs: `ZeroParadox/Computability/IterateComplexity.md` - Iterates and the pole corners: which way the Kolmogorov bound runs
- `ZeroParadox/Computability/Kleene.lean` - ZP-K: Computational Grounding of Self-Reference
  - ride-along docs: `ZeroParadox/Computability/Kleene.md` - The Gödel-number family, infinitely many fixed points, and a self-printing universal code
- `ZeroParadox/Computability/KleeneChoiceFree.lean` - Kleene's second recursion theorem for transformations given as codes, choice-free
- `ZeroParadox/Computability/LogStepPoles.lean` - One `log ω` step in the execution chart
  - ride-along docs: `ZeroParadox/Computability/LogStepPoles.md` - One `log ω` step in the execution chart: directions, prior art and fences
- `ZeroParadox/Computability/MarkovNuUniversal.lean` - Does the Markov node (#2) get a ν (terminal/unique-fixed-point) universal property?
- `ZeroParadox/Computability/NatListRegime.lean` - The third root-cut regime: the nat/list functor (leaf + recursive position)
- `ZeroParadox/Computability/Occurrence.lean` - Occurrence — what it takes for the bottom to move, in the computational face
  - ride-along docs: `ZeroParadox/Computability/Occurrence.md` - The carrier's reach, floor-directed motion, and stutter equivalence
- `ZeroParadox/Computability/OffsetReader.lean` - The offset reader: a program read off a tape at an offset, and the history order on its runs
- `ZeroParadox/Computability/OmegaRole.lean` - Omega steps to itself only: the untyped lambda term `(λx. x x)(λx. x x)` in the Quine-atom role
  - ride-along docs: `ZeroParadox/Computability/OmegaRole.md` - Omega in the Quine-atom role: directions, prior art and fences
- `ZeroParadox/Computability/OutputSeparates.lean` - The head decides, the arity does not: two instances of Rutten's final-system formula
  - ride-along docs: `ZeroParadox/Computability/OutputSeparates.md` - Which Rutten example governs which family, and a discriminator that fails
- `ZeroParadox/Computability/Periodicity.lean` - ZP-K metric: the selfApply periodicity invariant (P5)
- `ZeroParadox/Computability/Rice.lean` - Rice's theorem — the computability face's UNDECIDABILITY, from the recursion theorem (probe)
  - ride-along docs: `ZeroParadox/Computability/Rice.md` - ν-existence beside Rice undecidability: two conjuncts, two uses of the recursion theorem
- `ZeroParadox/Computability/RootCutTrichotomy.lean` - The root cut is a TRICHOTOMY (leaf × recursive position)
- `ZeroParadox/Computability/SelfApp.lean` - ZPJ — Abstract Self-Application Bridge
  - ride-along docs: `ZeroParadox/Computability/SelfApp.md` - SelfApp — ride-along documentation
- `ZeroParadox/Computability/SelfCopyPrice.lean` - The price of a self-copy map with exactly one fixed point, on every infinite type
  - ride-along docs: `ZeroParadox/Computability/SelfCopyPrice.md` - The price of a self-copy map with exactly one fixed point: the table, prior art and what is open
- `ZeroParadox/Computability/SelfCopyReference.lean` - Self-copying self-reference: infinite ⟺ a one-to-one, not-onto self-map with exactly one fixed point
- `ZeroParadox/Computability/StationaryUnique.lean` - One irreducible kernel, the cyclic shift, has a unique stationary distribution (node #2)
- `ZeroParadox/Computability/UniversalChoiceFree.lean` - A universal code for `Nat.Partrec.Code`, choice-free

## Ordinals / proof theory (ZP-L, ZP-M, ZP-N)

- `ZeroParadox/Ordinal/B6_CanonicalCNF.lean` - B6 (pipeline): canonical (CNF / log-ω) ordinal → 2-adic, valuation growth NOT tower-defined
- `ZeroParadox/Ordinal/CnfBridge.lean` - The CNF/ℤ₂ value bridge, at the construction level (`ZeroParadox/Ordinal/Gentzen.md` item 4)
  - ride-along docs: `ZeroParadox/Ordinal/CnfBridge.md` - CnfBridge — the CNF/ℤ₂ value bridge, at the construction level
- `ZeroParadox/Ordinal/CnfLogFibres.lean` - The fibres of the ordinal log-depth encoding
  - ride-along docs: `ZeroParadox/Ordinal/CnfLogFibres.md` - The fibres of the ordinal log-depth encoding: prior art, directions and fences
- `ZeroParadox/Ordinal/ConstructiveOrdinals.lean` - ZP-N: the ε₀ snap, constructively, on ordinal notations
  - ride-along docs: `ZeroParadox/Ordinal/ConstructiveOrdinals.md` - ZP-N, the ε₀ snap on ordinal notations: the probe, the result and its fences
- `ZeroParadox/Ordinal/DyadicCollapse.lean` - The ω-tower's 2-adic collapse as eventual divisibility on ℕ (the ℕ restatement is choice-free; the `ℤ_[2]` bridges are not)
  - ride-along docs: `ZeroParadox/Ordinal/DyadicCollapse.md` - Prior art and citations for `ZeroParadox/Ordinal/DyadicCollapse.lean`
- `ZeroParadox/Ordinal/Epsilon0CannotBe.lean` - Machine-checked characterization index of ε₀ — what ε₀ IS and what it IS NOT
  - ride-along docs: `ZeroParadox/Ordinal/Epsilon0CannotBe.md` - What ε₀ is and is not: the long form of the ε₀ index
- `ZeroParadox/Ordinal/Epsilon0LeastFP.lean` - Batch 2 / G1 (pipeline, T6): ε₀ is the LEAST fixed point of α ↦ ωᵅ — the snap sits at minimal closure
  - ride-along docs: `ZeroParadox/Ordinal/Epsilon0LeastFP.md` - Least in which order, Veblen's Corollary 1 to Theorem 4, and three traps around the seed range
- `ZeroParadox/Ordinal/Epsilon0MinMax.lean` - ε₀ is min ≡ max: the snap from ⊥ of `Ordinal` to ε₀ is one Kleene chain (seed → closure)
  - ride-along docs: `ZeroParadox/Ordinal/Epsilon0MinMax.md` - Least fixed point as a signature, and two fences on the seed
- `ZeroParadox/Ordinal/Gentzen.lean` - ZP-L: Incomputability Convergence
  - ride-along docs: `ZeroParadox/Ordinal/Gentzen.md` - The Kleene-ordinal bridge: where the value changes, and why that is not occurrence
- `ZeroParadox/Ordinal/Goodstein.lean` - Goodstein's theorem (full, hereditary base) — ε₀ ordinal descent
- `ZeroParadox/Ordinal/Incompleteness.lean` - ZP-M: Kleene–Ordinal Bridge Layer
  - ride-along docs: `ZeroParadox/Ordinal/Incompleteness.md` - Incompleteness — ride-along documentation
- `ZeroParadox/Ordinal/KirbyParis.lean` - Kirby–Paris hydra termination (the ε₀ gap) — proved
- `ZeroParadox/Ordinal/Kruskal.lean` - Kruskal's Tree Theorem (labeled) — finite rose trees are well-quasi-ordered
  - ride-along docs: `ZeroParadox/Ordinal/Kruskal.md` - Where the choice comes from, and which half of the axiom-free proof transfers
- `ZeroParadox/Ordinal/NaturalOpsPow.lean` - Natural sum on powers of ω — the deferred CNF characterization (ported)
- `ZeroParadox/Ordinal/NormalBand.lean` - The band theorem for any normal function, the base-indexed band, where the Veblen ladder's closure from below stops, and what a countable term language misses
  - ride-along docs: `ZeroParadox/Ordinal/NormalBand.md` - The band theorem for any normal function, and two readings of "a complete set of operators"
- `ZeroParadox/Ordinal/OrdinalChoiceEssential.lean` - Comparability of well-orders is a constructive taboo
  - ride-along docs: `ZeroParadox/Ordinal/OrdinalChoiceEssential.md` - Comparability of well-orders is a constructive taboo: result, prior art and fences
- `ZeroParadox/Ordinal/P8.lean` - P8 re-attempt: the ω-tower's encodings → 0 in ℤ₂ via a tower-rank 2-adic encoding
- `ZeroParadox/Ordinal/PricedInterface.lean` - A priced interface: notations denoting the ordinals up to ε₀, a map into `Ordinal`, and both sides' axiom footprints
  - ride-along docs: `ZeroParadox/Ordinal/PricedInterface.md` - PricedInterface — ride-along documentation
- `ZeroParadox/Ordinal/ProofFloorCanonical.lean` - Is the proof-theory bottom canonical across the depth campaign?
- `ZeroParadox/Ordinal/SnapMetaLattice.lean` - The lattice of systems: adjoining the point at infinity makes the ordinals a frame
- `ZeroParadox/Ordinal/SnapNucleus.lean` - The snap is a nucleus: the modality sends ⊥ of `Ordinal` to ε₀
  - ride-along docs: `ZeroParadox/Ordinal/SnapNucleus.md` - A modality on a chain: the recognized structure, its scope, and what is owed outward
- `ZeroParadox/Ordinal/SnapNucleusConstructive.lean` - No snap-shaped closure on the `ONote` carrier: a proved obstruction
  - ride-along docs: `ZeroParadox/Ordinal/SnapNucleusConstructive.md` - Cantor normal form, the ε₀ ceiling, and the choice question
- `ZeroParadox/Ordinal/SnapSuccession.lean` - The succession as a chain: the ε-numbers are the snap's successive targets, strictly climbing
  - ride-along docs: `ZeroParadox/Ordinal/SnapSuccession.md` - SnapSuccession — the ε-numbers as the snap's successive targets
- `ZeroParadox/Ordinal/SumIndecomposable.lean` - Points that no sum of other elements reaches
  - ride-along docs: `ZeroParadox/Ordinal/SumIndecomposable.md` - SumIndecomposable: points that no sum of other elements reaches
- `ZeroParadox/Ordinal/SyntacticCollapse.lean` - Syntactic surrogate for the 2-adic metric collapse (choice-free)
  - ride-along docs: `ZeroParadox/Ordinal/SyntacticCollapse.md` - Syntactic surrogate for the 2-adic metric collapse: the conjecture, the result and its fences
- `ZeroParadox/Ordinal/UniverseZoom.lean` - One universe of ordinals seen from the next
- `ZeroParadox/Ordinal/WeakGoodstein.lean` - Weak Goodstein termination (second-domain depth test: ordinals / proof theory)

## Algebra / wheel (ZP-J)

- `ZeroParadox/Algebra/AdjoinedConverse.lean` - An absorbing point and a new identity: converse reachability
  - ride-along docs: `ZeroParadox/Algebra/AdjoinedConverse.md` - AdjoinedConverse: an absorbing point and a new identity
- `ZeroParadox/Algebra/StepSettings.lean` - Multiply, turn, add: three settings of one step on a ring with a new zero
  - ride-along docs: `ZeroParadox/Algebra/StepSettings.md` - StepSettings: multiply, turn, add
- `ZeroParadox/Algebra/TwoZeros.lean` - Two zeros: a ring with a new zero, as a die motion and as two copies of the pole
  - ride-along docs: `ZeroParadox/Algebra/TwoZeros.md` - TwoZeros: a ring with a new zero, as a die motion and as two copies of the pole
- `ZeroParadox/Algebra/Wheel.lean` - ZPJ — Wheel Theory Formalization: /0 as a First-Class Element
- `ZeroParadox/Algebra/WheelFrac.lean` - The Wheel of Fractions `⊙_S A` (Carlström 2001:11, pp. 4-5; semirings, p. 22)
  - ride-along docs: `ZeroParadox/Algebra/WheelFrac.md` - Two forks that do not unify, and what Carlström proves instead
- `ZeroParadox/Algebra/WheelMotions.lean` - Add one, times c and the reciprocal on the wheel of fractions
  - ride-along docs: `ZeroParadox/Algebra/WheelMotions.md` - WheelMotions: add one, times c and the reciprocal on the wheel of fractions

## Root

- `ZeroParadox/AxiomProfile.lean` - Axiom Profile — the choice-free core of the Zero Paradox
  - ride-along docs: `ZeroParadox/AxiomProfile.md` - Axiom Profile — what the choice footprint actually says
- `ZeroParadox/BottomCannotBe.lean` - Index of declarations characterizing ⊥
- `ZeroParadox/ClaimsMirror.lean` - ZP Claims Mirror — the machine-checked representation of the claim graph
  - ride-along docs: `ZeroParadox/ClaimsMirror.md` - Claims that are not theorems: the faithful non-representation
- `ZeroParadox/DiagonalFixedPoint.lean` - Machine-checked characterization index of self-reference — the diagonal fixed point
  - ride-along docs: `ZeroParadox/DiagonalFixedPoint.md` - The μ/ν split, the host verdict, and what this index does not claim
- `ZeroParadox/Die.lean` - The die: an order-free motion, its switches, and its premises
- `ZeroParadox/DieCannotBe.lean` - Machine-checked characterization index of the die — its premises, with members and non-members
- `ZeroParadox/DieSameness.lean` - Homeomorphic and bi-Lipschitz isomorphisms of die motions, the levels above `Motion.StrictIso`
- `ZeroParadox/Givens.lean` - The givens at the die level: each a `Prop` (all but `GConnected`, `GJoined` on a die `Motion`), proved or refuted per chart; and a table of the limit roles in fourteen charts
  - ride-along docs: `ZeroParadox/Givens.md` - The givens at the die level: what each one is, and the theorem that carries it
- `ZeroParadox/Miniature.lean` - The Zero Paradox in miniature — the minimal core

## Meta / tooling (not framework content)

- `ZeroParadox/Meta/AxiomLedger.lean` - Axiom ledger: declared axiom profiles, checked on every build
- `ZeroParadox/Meta/ExtractDeps.lean` - Declaration-level dependency extractor (interop Issue 13, ZP side)
- `ZeroParadox/Meta/Snapshot.lean` - Golden-master snapshot for refactor verification (content-preservation harness)

## Vendored external code (Mathlib / CGT / GuardianEngineAI corpus auditor)

- `ZeroParadox/Vendored/CorpusAudit/Audit.lean` - The replacement and axiom-profile audit
- `ZeroParadox/Vendored/CorpusAudit/AuditChecks.lean` - Admission boundary checks
- `ZeroParadox/Vendored/CorpusAudit/Relation.lean` - Same-statement replacement relations
- `ZeroParadox/Vendored/NaturalOps.lean` - Natural operations on ordinals

---

*Generated by `build_manifest.py` from the Lean tree. Rerun after adding, moving, or renaming a file.*
