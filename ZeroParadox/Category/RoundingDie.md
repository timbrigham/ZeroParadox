# Rounding and word reduction as die UP legs: prior art, directions and fences

Ride-along for `ZeroParadox/Category/RoundingDie.lean`. It runs two familiar idempotent maps through
the die's `Motion.ofTotal` (`ZeroParadox/Die.lean`) and the nucleus class of
`ZeroParadox/Category/DieNucleus.lean`.

## What the file states

- `idem_of_up_eq_some`: if a motion's UP is a total map `f`, then `f` is idempotent. With
  `Motion.ofTotal` (idempotent gives an UP) this makes "a total map is an UP iff it is idempotent".
- Rounding ℝ onto ℤ: `floorMotion`, `ceilMotion` and `roundMotion` all have the integers as
  landings. Floor lowers and does not raise; ceiling raises and does not lower; nearest rounding does
  neither (witnesses 2 / 5 going to 0 and 3 / 5 going to 1).
- Ceiling is a Mathlib `Nucleus` on ℝ (`ceilNucleus`), and its motion is `ceilMotion` by `rfl`.
- `round_not_nucleus`: no `Nucleus ℝ` gives nearest rounding's UP, because every `ofNucleus` UP raises
  (`ofNucleus_upRaises`) and nearest rounding does not.
- `floor_round_same_landings_different_collapse`: floor and nearest rounding have the same landings
  and different kernels (2 / 5 and 3 / 5 are identified by floor, not by rounding). This is the
  rounding analogue of `landings_not_determine_up` in `ZeroParadox/State/DieProjection.lean`.
- `negFloorCeilIso`: `x ↦ -x` is a `StrictIso` from the floor motion to the ceiling motion (empty step
  relation). The map reverses order, so raising and lowering are swapped.
- Word reduction: `nfMotion` has UP `FreeGroup.reduce`. Its landings are the reduced words
  (`FreeGroup.IsReduced`), equivalently the words `g.toWord`; its UP lowers in the reduction order and
  in word length, and does not raise in the reduction order; its kernel is the free group's own
  identification, `FreeGroup.mk L₁ = FreeGroup.mk L₂` (`nf_ker_iff`).
- Controls: `x ↦ ⌊x⌋ + 1` and `cancelFirstPair` (cancel only the first adjacent inverse pair) are not
  idempotent, so no motion has either as UP.

## Directions

- `round_not_nucleus` runs: an `ofNucleus` UP raises, contraposed with nearest rounding not raising.
  It is a statement about the standard order on ℝ only.
- `negFloorCeilIso` is an isomorphism in both directions whose underlying map reverses order;
  raising and lowering are not preserved by it, as `upRaises_dual` already predicts.

## Prior art

- `ZeroParadox/DieCannotBe.lean` § I already cites the normal form of a convergent rewrite system as
  an UP (Meseguer, LNCS 2018, Def. 8; R. Diaconescu, arXiv:2204.12133).
- Mathlib supplies every ingredient: `Int.floor_intCast`, `Int.ceil_intCast`, `round_intCast`,
  `round_eq`, `Int.floor_neg`, `Int.ceil_neg`; `FreeGroup.reduce` with `reduce.idem`, `reduce.red`,
  `reduce.sound`, `reduce.exact`, `isReduced_iff_reduce_eq`, `Red.length_le`, `Red.nil_iff`.
- Standard names: idempotent map or retraction; closure operator (ceiling); interior or kernel
  operator (floor); reduced word or normal form.
- A floor, round or `FreeGroup` die instance was not located in the corpus as of 2026-11-30, searched
  as follows: grep for `Int.floor`, `Int.ceil`, `round`, `FreeGroup` and "rewrit" over `Die*.lean`.

## Fences

- Both families fitting the die carries no information by itself; the content is nearest rounding as
  a member outside the nucleus class, and three UPs with the same landings and different collapses.
- `Classical.choice` is carried by the definitions `floorR`, `ceilR`, `roundR` and `nfMotion`; its
  source is not traced. `idem_of_up_eq_some` and the `cancelFirstPair` controls are at most
  `[propext]`.
