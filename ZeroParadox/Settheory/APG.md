# Decoration existence over carriers: prior art and the search behind its "not located"

Prior art for § X of `ZeroParadox/Settheory/APG.lean`. The Lean file holds the declarations and their
glosses.

## Uniqueness over carriers

For uniqueness the abstraction over carriers is MeTTapedia's (zariuq/MeTTapedia@7d2656ba):
`unique_decoration_of_strong` (`SetTheory/AntiFoundation/Core.lean`, any carrier whose membership is strongly
extensional) and `decorates_unique_of_acc` (`SetTheory/CarveOuts/WellFoundedBubble.lean`, any extensional
membership, on the accessible part).

## Existence over carriers

Existence into an arbitrary carrier, recursing on the accessible part with ⊥ of `U` off it, was not located
as of 2026-11-29, searched as follows: the survey of 2026-11-09 (Aczel, CUV, UHH, AMM, AHM 2014; theoremsearch,
LeanExplore, GitHub, web; pinned Mathlib grep and `exact?`), and in MeTTapedia the signatures of those two files
plus a name grep for `exist` over 29 of the 194 `.lean` files under `SetTheory/` (existence there is for `HSet`,
`existsUnique_isDecoration`, and for `ZFSet` on well-founded graphs, `existsUnique_zfSet_decoration`). A
declaration grep for decoration existence over every `.lean` file in the MeTTapedia source archive at 7d2656ba
(33,569 files, 2026-11-29) found it only for `HSet`, `ZFSet`, an internal `HSet`, or by transport from a given decoration
(`existsUnique_isDecoration`, `existsUnique_decoration`, `existsUnique_setDecoration`,
`existsUnique_isLabelledDecoration`, `existsUnique_zfSet_decoration`, `AFAClosed.existsUnique_setDecoration`,
`exists_injective_decoration_iff`, `transport_canonicalDecoration`), none into an arbitrary carrier.
