# Towers as atlases: prior art, controls and fences

Ride-along for `ZeroParadox/Order/AtlasTower.lean`. The Lean file holds the declarations and a
`Statement:` per declaration. This file holds the credits, the controls and the fences.

The mathematics here is known. What is added is the instances linking it to this corpus's atlas
(`ZeroParadox/Order/Atlas.lean`), dial (`ZeroParadox/Information/Dial.lean`) and digit tape
(`ZeroParadox/Valuation/DepthIsWait.lean`). Outside sources were read, not elaborated here.

## Two constructions on one diagram

| side | construction | general tower | p-adic tower |
|---|---|---|---|
| colimit | gluing: classes of points under the generators | `tower_eqvGen`: any two points in one class, if level 0 has at most one point | `padic_eqvGen`: one class |
| limit | sections: one compatible point per level | `towerSectionsEquiv` | `padicSectionsEquiv`: ℤ_[p] |

## Credits

- Sections and loops (`Atlas.mem_sections_iff`, `Atlas.section_fixed`, used in §§ I and V): credited in
  `ZeroParadox/Order/Atlas.md`. Mathlib has the monoid-action form of `loopSectionsEquiv`,
  `Types.sections.equivFixedPoints` (`Mathlib/CategoryTheory/Limits/Shapes/SingleObj.lean`).
- The tree of residues: Schmidt and Stewart, Trans. AMS 349 (1997) 605–639, pp. 605 and 607. Its vertices
  are the elements of the `ℤ/pⁿ` and its edges the reduction maps. In print there: the rooted tree
  (`padic_eqvGen` is its connectedness), exactly `p` edges ending at each vertex (`ncard_cell`), and the
  bijection of the infinite stalks with the p-adic integers (`padicSectionsEquiv`).
- The equivalence in Lean: competemath/tengoku at commit f36978f2651c18f2313d570cf9e6c8172171f38f,
  `PadicInt.compatSeqEquiv`, on step-wise compatible sequences, the form used here; and
  TauCetiProject/TauCeti at commit 0670fb5269bc23cb10717fced45ebb3c279a9910,
  `PadicInt.inverseLimitRingEquiv`. Both are ring equivalences, which is stronger than the bijection
  here. The proof here uses Mathlib's `PadicInt.lift` and `PadicInt.ext_of_toZModPow`
  (`Mathlib/NumberTheory/Padics/RingHoms.lean`).
- The fibre count in Lean: `fiber` in lefttosolve2/open-math-agents at commit ab480a13;
  `primePowerCast_fiber_card` in plby/lean-proofs at commit 8822f7dd; `card_filter_castHom_eq` in
  google-deepmind/formal-papers-2024 at commit 386f845d. Mathlib's `AddMonoidHom.card_fiber_eq_of_mem_range`
  (`Mathlib/GroupTheory/Index.lean`) says that the nonempty fibres of a homomorphism have equal size.
- Digits: Caruso, arXiv:1701.06794, 1.1.5; Bodin and Drouin, arXiv:2602.20649, Definition 2.2 and
  Remark 2.3; Cégielski, Grigorieff and Guessarian, arXiv:1506.00149, Proposition 33. In Rocq,
  `Zp_digits_iso` in jwiegley/category-theory at commit eb849419 (`Instance/Rng/Zp.v`).
- Depth as the index of the first nonzero digit: Sutherland, MIT 18.782, Lecture 4, Definition 4.10.
- The law on a fibre. For Haar measure on every residue class, `PadicInt.measure_toZModPow_fiber` in
  rwst/lean-code at commit a58c1a43. For uniform resampling inside a fibre of any map,
  `bind_sampleUniformPreimage_eq_uniform` in Verified-zkEVM/VCVio at commit f8d7f8ef.
  `topBit_eq_uniformOn_cell` as stated, the corpus's `topBit` as Mathlib's `uniformOn` of one fibre: not
  located as of 2026-12-23, searched as follows. This corpus and the pinned Mathlib by grep; GitHub code
  search in Lean (`"uniformOn" "castHom" fiber`, `"uniformOn" "toZModPow"`), Agda, Rocq and Isabelle;
  LeanExplore; theorem search in three phrasings; two web searches. Some result pages were left unread.
  It is elementary.

## Controls

§ VI of the Lean file. Charts that all have a point do not force a section (`ℕ` with successor maps).
A two-point chart does not force a two-point fibre (`Bool` with identity maps), and fibres of one tower
map can differ in size (`Bool` with constant maps). At `p = 3` a fibre has three points, so `cell_two` is
about `p = 2`. The one-chart atlas on `Unit` is as small as its chart, so `climb_strict`
(`ZeroParadox/Order/AtlasDie.lean`) is about the die atlas, not every atlas.

## Fences

- The two rows of the table are different constructions. ℤ_[p] is on the limit side only.
- `reads_zero_everywhere_iff` names two carriers: 0 of ℤ_[2] is the point, ⊤ of `ℕ∞` is its valuation
  under `q2Val`. No equation between them is stated.
- No single level tells 0 of ℤ_[2] apart (`exists_ne_zero_reads_zero`); all levels together do.
- `ZeroParadox/Order/PadicLimitCone.lean` takes the limit of a different diagram, balls under inclusion
  in `TopCat`, whose limit is the one point 0 of `ℚ_[2]`.
- The equivalences here are bijections of types. No ring structure or topology is claimed for them.
