# The givens at the die level: what each one is, and the theorem that carries it

Ride-along for `ZeroParadox/Givens.lean`. Each given is a `Prop`, never a field of a class, so each one
can be true of one chart and false of another. All but `GConnected` and `GJoined` take a die `Motion`
(`ZeroParadox/Die.lean`); those two take two points of a topological space. The file proves or
refutes each given chart by chart. The main charts are four limit motions: doubling and halving on the
2-adic sphere `OnePoint ℚ_[2]`, and doubling and halving on the real projective line `OnePoint ℝ`. Further
charts are `machineJoinMotion` on `MachinePhase`, `ordinalSuccMotion` and `ordinalTowerMotion` on
`Ordinal`, `slotMotion`, doubling on ℤ_[2] mapped into `+1` on `ℕ∞`, and every `UpAndOver`. The controls
include `Unit`, a `Fin 3` motion and a constant map; the file labels the rest as CONTROL at their sites.

## The givens

Tim named three. Each one splits into the predicates below.

**(a) Minimally and maximally complex at once.**
- `GMinMax M p q`: `p` steps only to itself, and `p` is the limit sink of every point other than `q`.
  The sink half is one pole of `lmDipole`, which `ZeroParadox/Multihomed/LimitMotion.md` reads as
  north–south dynamics and cites there. It holds at 0 of `ℚ_[2]` under doubling (`q2_GMinMax`). It holds
  at ∞ of `OnePoint ℝ` under real doubling (`real_GMinMax_infty`), and fails there at 0 of ℝ
  (`real_not_GMinMax_zero`). It fails at `c₀`, ⊥ of `MachinePhase`, and at every ordinal of
  universe 0 under `Order.succ` (`ordinal_no_selfOnly`). Controls: the identity on `Unit`, and the constant map at 0
  (`const_GMinMax`). Both meet it, so `GMinMax` alone says little. The constant map has no limit motion
  as its dipole partner (`const_no_limit_partner`).
- `GCoincidence`: a strict map of motions sends a point `y` that steps only to itself and is least in
  the source view to a point that steps only to itself and is greatest in the target view, and sends no
  other point there. It holds for `q2Val` from doubling on ℤ_[2] to `+1` on `ℕ∞`, at ℤ_[2]'s 0
  (`z2_GCoincidence`). With the target fixed as `+1` on `ℕ∞`, it fails at 0 of every field, ℝ and
  `ℚ_[2]` included (`field_no_GCoincidence_any`; the characteristic-0 form is `field_no_GCoincidence`):
  in a field 2 is 0 or a unit, so no `f` with `f (2x) = f x + 1` is finite off 0
  (`no_doubling_valuation_field_any`). On a commutative ring such an `f` exists exactly when 2 is a
  non-zero-divisor and the ring is 2-adically separated (`doubling_counter_iff`,
  `doubling_counter_iff_isHausdorff`).
- Reading: COINCIDENCE, in the valuation chart (`z2_GCoincidence`). The tape-chart reading of (a) is the
  fair-coin ensemble: `tape_totality_two_faces` and `maxEntropy_mlRandom_and_snap_ae`. It sits beside
  the die-level face, and it is not a hypothesis of the snap.

**(b) The run from 0 to infinity is discrete and continuous at once.**
- Discrete face: `GDiscrete M P`, where some step moves and every moving step is a cover, in either
  direction, in the view `P`; and `GCoverAtLanding`. The verdict belongs to the pair of motion and view.
  2-adic doubling meets `GDiscrete` in the norm view `lmSphN` (`q2_GDiscrete`). Real doubling fails it in
  the absolute-value view `lmRealN` (`real_not_GDiscrete`: `3/2` lies between 1 and 2), and meets it in
  the binary-exponent view (`real_dbl_GDiscrete_expView`). `MachinePhase`, `ordinalSuccMotion` on
  `Ordinal` (universe 0) and every `UpAndOver` meet both. `ordinalTowerMotion` on `Ordinal` (universe 0)
  fails both (`ordinal_tower_not_discrete`: 1 steps to ω, and 2 lies between). No motion on `Unit`
  meets `GDiscrete`.
- So the discrete/continuous contrast is stated at each carrier's own absolute value. In `ℚ_[2]` the
  nonzero norms are exactly the integer powers of 2 (`q2_norm_image`), so no norm lies strictly between
  `‖x‖` and `2‖x‖` (`q2_norm_gap`). In ℝ the nonzero absolute values are every positive real
  (`real_norm_image`), so another lies between any two (`real_norm_dense`).
- Continuous face: `GConnected` and `GJoined`. On `OnePoint ℝ`, ∞ is in 0's connected component
  (`real_GConnected`). On the 2-adic sphere it is not (`q2_not_GConnected`), and no path joins them
  (`q2_not_GJoined`). The path form on `OnePoint ℝ` is not proved here. The component form is.
- Both at once: `givens_two_charts`. Two dipoles, poles disconnected in one carrier and connected in the
  other, and one rational orbit `2ⁿ` that tends to 0 in `ℚ_[2]` and to infinity in ℝ
  (`doubling_place_dichotomy`). The two carriers are not homeomorphic (`no_homeo_sphere_real`), so the
  two doubling motions are never `HomeoIso` (`no_homeoIso_dblQ2_dblReal`). They are strictly isomorphic,
  by a map Borel measurable in both directions (`dblQ2_dblReal_borel_not_homeo`; credit at `exists_borel_strictIso_scale`), and every
  strict isomorphism sends 0 of `ℚ_[2]` to ∞ of `OnePoint ℝ` (`strictIso_zero_to_infty`); so does every
  injective strict `Hom` (`injHom_dblQ2_dblReal_exchange`). Over proper nontrivially normed fields in universe 0,
  any two nonzero multipliers of norm different from 1 match in the same Borel way (`exists_borel_strictIso_scale`). For
  every injective strict `Hom` between two such scalings, in any universe, the two norms decide whether 0 and ∞ are
  kept or exchanged (`scale_injHom_ends`). A strict `Hom`
  exists too, the constant map at ∞ (`const_infty_hom`), so a `Hom` alone carries nothing.

**(c) Breaking away, and returning to zero the long way round.**
- Breaking away: `GLeavesByRun M y`. It holds at `c₀` of `MachinePhase`, at 0 of `Ordinal` (universe 0) and at `false`
  in the slot chart. It fails at 0 of `ℚ_[2]` under doubling (§ V, limit (a)).
- The climb: `GClimbNotLoop`. It holds for `ordinalSuccMotion` (universe 0) and every `UpAndOver`. The control is a
  `Fin 3` motion with always-true OVER, which loops. The limit motion of a continuous self-map of a Hausdorff
  space neither climbs nor loops (`lm_not_climb_not_loop`).
- The return: `GReturnToStart M s`. The tail of `s` is a run whose closure contains `s 0`.
  Statement: CARRIER, two charts meet it from 0. The 2-adic arc meets it under 2-adic doubling
  (`q2_arc_returnToStart`), and the sequence `0, 1, 1/2, 1/4, …` meets it under real halving
  (`real_hlv_returnToStart`). So `GReturnToStart` alone does not separate the long way round from a
  plain contraction. Inside its own carrier the 2-adic return is a plain contraction too: 0 of `ℚ_[2]`
  is an attracting fixed point of doubling (`padic_two_poles`, `ZeroParadox/Multihomed/TwoAdicBend.lean`).
  The two return runs differ step by step at each carrier's own absolute value. Each 2-adic doubling
  step from a nonzero point is a cover in the norm order (`q2_double_covBy`). Real halving is not
  `GDiscrete` in the absolute-value view `lmRealN` (`real_hlv_not_GDiscrete`), because 3/4 lies
  between 1/2 and 1. The nonzero 2-adic norms are the integer powers of 2 (`q2_norm_image`: Mathlib's
  `Padic.padicNormE.image` gives one inclusion, `Padic.norm_p_zpow` the other), and the nonzero
  absolute values of ℝ fill (0, ∞)
  (`real_norm_image`), with another between any two (`real_norm_dense`). That is the
  discrete/continuous contrast of (b).
  Reading: INVERSION, the long way round is a two-chart reading: one rational orbit `2ⁿ` tends to 0 in
  `ℚ_[2]` and to infinity in ℝ (`doubling_place_dichotomy`). Under real doubling no sequence from 0 of
  ℝ meets `GReturnToStart` (`real_dbl_no_return_zero`). The ordinal tower from 0 of `Ordinal` (universe 0) does not
  meet `GReturnToStart` (`ordinal_tower_no_return`); the proof: its tail's closure is ε₀
  (`ordinalTowerMotion_stageClosure`), and ε₀ ≠ 0 of `Ordinal` (`epsilon0_ne_zero`).

## AX-B1 as a chart choice

Reading (the Engineer's Take in `ZeroParadox/Givens.lean`): AX-B1 is a chart choice, the discrete chart
being where we evaluate. Which carrier steps off its least element at a nonzero dial is a theorem, not a commitment. For
every carrier, the step-off mass is 1 when the least element has a first step and the dial is nonzero,
and 0 otherwise (`stepOff_mass`). The discrete chart is a choice of where to evaluate, not an
assumption about the world. Once the carrier is chosen, the step-off mass as a function of the dial is fixed: Bool (join or) gives the
switch, NNReal (join max) gives 0 at every dial (`two_charts_snap`). Whether the world steps off in the
discrete chart is a separate question, not settled here. In this file occurrence enters as the dial setting `p` and the hypothesis `hocc` of `t_snap_given` (§ VI); for occurrence itself, see the DA-1 row of `CLAIMS.md`. Kept separate, on purpose: discreteness ALONG
the run (every doubling step that moves is a cover, one way or the other, in the view order,
`GDiscrete`) is a different notion from a first step AT the least element. The 2-adic chart has
discreteness along the run (`q2_GDiscrete`) and lacks a first step at 0 of `ℚ_[2]`
(`q2_zero_not_firstStep`). The continuous chart stands beside the discrete one and is not denied. The
connectivity of each chart is proved: 0 and ∞ lie in one connected component of `OnePoint ℝ`
(`real_GConnected`), and no path joins them in the 2-adic sphere (`q2_not_GJoined`).
`BotHasFirstStep L` (§ VI) stays a hypothesis of the theorems that use it; `stepOff_mass` says what
follows on each side of it.

## The field lines

In `ℚ_[2]` the field line through a nonzero `x` is `{2 ^ k * x | k : ℤ}`, and its label is
`fieldLineLabel x = x * 2 ^ (-v(x))`, with `v` the 2-adic valuation. A line is a coset of the subgroup
generated by 2 inside the standard decomposition of the multiplicative group, `ℚ_2^× ≅ 2^ℤ × ℤ_2^×`, the
case `p = 2` of `ℚ_p^× ≅ ⟨p⟩ × ℤ_p^×`: A. Jenkins and S. Spallone, arXiv:1011.2451v1, § 3.2, p. 7, "the
basic decomposition Q_p^× ≅ <p> × Z_p^×", also cited in `ZeroParadox/Multihomed/TwoAdicBend.md`. On
ℤ_[2] the label is Mathlib's unit part `PadicInt.unitCoeff` (`PadicInt.unitCoeff_spec`), checked by an
`example` in § III. Relative to Mathlib, which states the unit part on ℤ_[2], the file adds the `ℚ_[2]`
form and the reading of each line as a run between the shared ends 0 and ∞.

Two lines are equal or disjoint (`fieldLine_same_iff`). Each line has a label of norm 1
(`norm_fieldLineLabel`), and a point of norm 1 is its own label (`fieldLineLabel_of_norm_one`), so
distinct units give distinct lines. The lines through 1 and through 3 never meet
(`fieldLines_one_three_disjoint`). Every line has the same two ends: forward it tends to 0 of `ℚ_[2]`,
and backward its norm grows without bound (`fieldLine_two_ends`).

## Given these, then

`given_then_fixed_destination` is the general form. Take a motion whose UP is unchanged along steps, a
point `p` that is the limit sink off `q`, and a run from off `q` with no landing among its stages. Then
the run closes at UP of its start, `p` is in that closure, and the start `s 0` does not arrive at `p`
(`¬ M.Arrives p (s 0)`). It
runs one way. `fixed_destination_two_charts` applies it twice: the 2-adic line from 2 closes at 0 of
`ℚ_[2]`, the real one at ∞ of `OnePoint ℝ`. The destination is fixed, and there is no finite step
count to it: in each chart the start 2 does not arrive at its destination (`¬ Arrives`).

## The limits

- **(a)** 0 of `ℚ_[2]` meets `GMinMax` under doubling (a constant map meets it too, `const_GMinMax`), and
  no run of doubling from 0 of `ℚ_[2]` leaves it at the first step (`q2_not_leavesByRun_zero`). Departure comes from another chart: the
  machine (`machine_leavesByRun`) or the tape (`slot_occurrence_ae`).
- **(b)** Reading: complexity selects the coin. It does not make the step happen. Any `0 < p ≤ 1`
  together with a first step gives firing on almost every run (`snap_ae_of_firstStep`). At `p = 0`
  almost every tape fires nowhere (`never_fires_ae_zero`). Reading: CARRIER, the coin is a real,
  Archimedean, nonzero chance, as the signature of `snap_ae_of_firstStep` takes `p : NNReal` with
  `0 < p`. Repetition does its work in exactly those carriers: an ordered field is Archimedean exactly
  when every crossing probability strictly between 0 and 1 drives survival below every positive bound
  (`archimedean_iff_survival_eventually_lt`), and an infinitesimal crossing probability stays
  infinitesimal at every standard `n`, no standard multiple of it reaching 1
  (`crossing_stays_infinitesimal`; standard `n` only, see `ZeroParadox/Information/Surprisal.md`, the
  Archimedean fence).
- **(c)** The same 0, as a limit: the tower's image starts at 0 of ℤ_[2] and tends to that same 0
  (`snap_arc_z2_loop`); on the sphere the run closure of the arc's tail contains its start, 0 of
  `ℚ_[2]` (`q2_arc_returnToStart`), along a route unique to its line (`fieldLine_same_iff`), by cover
  steps in the norm order (`q2_double_covBy`).

## The role table

A chart here is a carrier, an order on it and a self-map `g`, run by `s (n + 1) = g (s n)`. A row says
which roles some point of the chart fills, and one theorem of § VII carries the whole row (`ChartRow`).
An engineer's reading: fourteen loops, each tested for the same things. Is there a lowest state, a highest
state, a state that maps to itself, a value the loop approaches and never holds?

The first five columns say that a role is filled somewhere in the chart, not by which point. A *floor* is
a least point (`IsBot`) and a *ceiling* a greatest one (`IsTop`). The limit roles are those of
`ZeroParadox/Order/DieJoints.md`, relative / strict. The next two columns hold two one-way properties each,
one pair per end:

- *never lands* (`NeverLandsOnFloor`, `NeverLandsOnCeiling`): from off that end, one step does not reach it;
- *never closes in* (`NeverClosesInOnFloor`, `NeverClosesInOnCeiling`): on a run from off that end, the
  end is not the greatest lower bound of every tail (at the ceiling, the least upper bound). A run that
  lands on an end and stays there does close in on it; that is why the ceiling cell of `Bool` is `n / n`.

In the table `y` is yes, `n` is no, and `v` is yes with nothing to test, because the chart has no floor or
no ceiling. The theorem states `v` as `true`; its `floor` or `ceiling` column, `false`, is what tells it
from `y`.

| Chart: carrier, order, map | Floor | Ceiling | Self-loop | From below | From above | Floor: never lands / never closes in | Ceiling: never lands / never closes in | Where 0 is |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| ℤ, usual, `+ 1` (`int_succ_row`) | n | n | n | n / n | n / n | v / v | v / v | neither end |
| ℕ, usual, `+ 1` (`nat_succ_row`) | y | n | n | n / n | n / n | y / y | v / v | floor |
| `Ordinal`, usual, `succ` (`ordinal_succ_row`) | y | n | n | n / n | n / n | y / y | v / v | floor |
| `Ordinal`, usual, `ω ^ ·` (`ordinal_opow_row`) | y | n | y | y / y | n / n | y / y | v / v | floor |
| `NInf`, usual, `succ` (`ninf_succ_row`) | y | y | y | y / y | n / n | y / y | y / n | |
| `Bool`, usual, constant `true` (`bool_const_true_row`) | y | y | y | n / n | n / n | y / y | n / n | |
| `Computation Unit`, from `NInf`, `think` (`computation_think_row`) | y | y | y | y / y | n / n | y / y | y / n | |
| `ℕ → Part ℕ`, definedness, `firstRecPhi` (`firstRecPhi_row`) | y | n | y | y / y | n / n | y / y | v / v | |
| ℤ_[2], valuation, `2 * ·` (`z2_double_valuation_row`) | y | y | y | y / y | n / n | y / y | y / n | ceiling |
| ℤ_[2], norm, `2 * ·` (`z2_double_norm_row`) | y | y | y | n / n | y / y | y / n | y / y | floor |
| ℚ_[2], valuation, `2 * ·` (`q2_double_valuation_row`) | n | y | y | y / y | n / n | v / v | y / n | ceiling |
| ℚ_[2], norm, `2 * ·` (`q2_double_norm_row`) | y | n | y | n / n | y / y | y / n | v / v | floor |
| 2-adic sphere, `lmSphV`, doubling (`sphere_double_row`) | y | y | y | y / n | n / n | y / y | y / n | ceiling |
| 2-adic sphere, `lmSphN`, halving (`sphere_halve_row`) | y | y | y | y / n | n / n | y / y | y / n | floor |

`Ordinal` is taken in universe 0. In the `ω ^ ·` row the role is filled by ε₀ (`epsilon0_pinnedLimit`),
which is not 0 of `Ordinal` (`epsilon0_ne_zero`), the floor. The last column is blank where the theorem
states no 0. In the valuation orders the larger valuation is above, so the smaller norm is above.

**The central reading, both ways.** In these fourteen charts a run from off the floor closes in on it in exactly two:
doubling on ℤ_[2] and on ℚ_[2], each in the norm order. It never lands there. In the valuation order the
same doubling run closes in on the ceiling instead. The point approached is the same 0 of the carrier, and
its position depends on the order. `z2_double_run_zero_two_orders` states this for one run, `2 ^ n` in
ℤ_[2]: 0 is approached in both orders, and the order decides which end it is. Two facts about this run need
no order: it is never 0, and it tends to 0 in ℤ_[2] (the doubling CONTROL after `state_sequence_off_bot`,
`ZeroParadox/Order/Snap.lean`). The exchange belongs to reversing the order, not to doubling: for any
preorder and self-map, the row in the dual order is the same row with its two ends exchanged
(`ChartRow.dual`).

**Why the others never close in.** If `x ≤ g x` for every `x`, a run climbs, so it neither lands on a floor
nor closes in on one from off it (`never_floor_of_le_map`; the other end is `never_ceiling_of_map_le`).
Twelve of the fourteen never close in on a floor; `firstRecPhi` is proved directly, since it does not satisfy
`f ≤ firstRecPhi f`.

**Controls.** `n - 1` on ℕ lands on the floor (`control_lands_on_floor`). A map on `Fin 3` lands on the
floor and does not close in on it (`control_lands_without_closing_in`), and the norm charts close in without
landing, so neither column gives the other.

**Reached only from itself.** The self-loop column says whether some point steps to itself only, not which. In
the reversed motion the same question is whether some point is reached only from itself.
- For a map, such a point is fixed (`selfOnlyAt_of_reverse_ofFun`). The other way fails: the constant map at
  `true` on `Bool` has a self-loop and no such point (the `example` after `bool_const_true_row`). For a
  relation that is not a map the first way can fail too (`reverse_const_true_control`).
- In a partial order, a floor is reached only from itself iff it is fixed and the map never lands on it from
  off it (`floor_reachedOnlyFromItself_iff`; the other end is `ceiling_reachedOnlyFromItself_iff`). In a
  preorder this can fail (`floor_reachedOnlyFromItself_preorder_control`).
- Reversing the motion is not reversing the order. By `ChartRow.dual` the second exchanges the two ends. On
  the nonnegative reals halving fills the strict role from above, and its reverse, doubling, fills no limit
  role from either side (`halving_reverse_no_limit_role`).

**Fences.**
- The table is a finding about these fourteen charts, not about every chart.
- The orders on ℤ_[2], ℚ_[2], the sphere and `Computation Unit` are pulled back along a map, and are used
  only as preorders. In the norm order on ℤ_[2], 1 and -1 are each below the other. So the exclusions of
  `ZeroParadox/Order/DieJoints.lean` that assume a partial order are not applied to them; § VII proves the
  corresponding cells from the maps.
- A table of yes/no attributes over examples is a *formal context* (A. Revenko and S. O. Kuznetsov, CLA
  2010, p. 314). This table stops there. Attribute exploration goes on to derive implications, each to be
  proved or rejected (p. 313 there; B. Ganter, *Order* 40 (2023), Figure 1, p. 459, is the result of one).
  Both are credited in `ZeroParadox/Order/DieJoints.md`.

**The words elsewhere.** "Never lands" says that the complement of the end is mapped into itself, which
dynamics calls forward invariant: Mathlib's `IsForwardInvariant` (`Mathlib/Dynamics/Flow.lean`) for a flow,
`Set.MapsTo` for one map. "Never closes in" on the floor, in the norm order on ℚ_[2], says that the norms along
each run from off 0 have positive `liminf` in [0, ∞] (the `example` after `z2_double_run_zero_two_orders`). In
dynamics that is a strong, non-uniform form of persistence, here for a map. *Strong* is `liminf`, *weak* is
`limsup`, and *uniform* asks for one bound for every start: X. Duan and S. Pilyugin, arXiv:2411.05213,
Definition 5.1, p. 12, for semiflows. H. Smith, "Some persistence results for systems of difference
equations" (Vigo, 2011), p. 231, defines the uniform form for a map. The search for the order form is in
`LEAN_CUSTOM_REGISTRY.md` under `NeverClosesInOnFloor`.

## The magnet, as a Reading

Reading: the core of the magnet has two faces. One is the continuous chart, where 0 and infinity sit in
one connected piece and there is no first step. The other is the coincidence chart, where one point is
read as 0 and as infinity and nothing travels. The outer field lines are the discrete chart. There the
same journey breaks into covers, each doubling one step, and every line ends at the same two poles. None
of this picture is a theorem beyond the declarations named above.
