# Prior art and citations for `ZeroParadox/Ordinal/DyadicCollapse.lean`

Search record for the file, from the prior-art sweep of 2026-11-30. Every external declaration below was
retrieved at a pinned commit (Mathlib `56a00585`, the rev in `lake-manifest.json`) and elaborated with
`#check` and `#print axioms` in a scratch file outside the repository; none is quoted from memory.

## Closest prior art, and the relation

| Here | Closest located | Relation | Why this file keeps its own |
|---|---|---|---|
| `v2nat_two_mul` | Mathlib `padicValNat_base_mul` (`Mathlib/Data/Nat/PadicValNat.lean`) | same statement at `p = 2`, for `padicValNat` instead of `v2nat`; the two counts agree by `v2nat_eq_padicValNat` | footprint, below |
| `v2nat_two_pow` | Mathlib `padicValNat_base_pow` (same file); also `padicValNat.prime_pow` (`Mathlib/NumberTheory/Padics/PadicVal/Basic.lean`) | same statement at `p = 2`, for `padicValNat` | footprint, below |
| `tendsto_of_dyadicCollapse` | Mathlib `tendsto_pow_atTop_nhds_zero_of_norm_lt_one` (`Mathlib/Analysis/SpecificLimits/Normed.lean`), with `PadicInt.norm_p` | adjacent: the same limit by a different route. From stage 1 on, the image sequence is `(2 : ℤ_[2]) ^ (n + 1)` (`cnfToNat_tower_succ`, `cnfToNat_natToZ2`, `towerNONote_val`), and the Mathlib lemma at `x = 2` gives that sequence's limit | the route here goes through `dyadicCollapse`, whose statement is on `ℕ` and choice-free |
| `cnfToNat` | `Goodstein.Dom.evalNat`, FormalizedFormalLogic/goodstein-independence @ `cc0bfad5`, `GoodsteinPA/ToMathlib/Goodstein/Domination/Growth.lean` | adjacent: a different structural recursion `ONote → ℕ` (hereditary base-`(b+1)` evaluation, used for Goodstein sequences). At `b = 1` it puts `2 ^ evalNat b e` in the exponent slot where `cnfToNat` puts `2 ^ (v2nat (cnfToNat e) (cnfToNat e) + 1)`; neither map is a special case of the other | a different map |

The two scratch checks behind the third row compiled on 2026-11-30: the stage identity
`cnfToZp2 (towerNONote (n + 1)) = (2 : ℤ_[2]) ^ (n + 1)` by `rw [← cnfToNat_natToZ2, towerNONote_val, cnfToNat_tower_succ]`,
and `Tendsto (fun n => (2 : ℤ_[2]) ^ n) atTop (𝓝 0)` by `tendsto_pow_atTop_nhds_zero_of_norm_lt_one` with `PadicInt.norm_p`.

`evalNat` as retrieved (GitHub contents API, at the commit above), in namespace `Goodstein.Dom`:

```
def evalNat (b : ℕ) : ONote → ℕ
  | 0 => 0
  | oadd e n r => (n : ℕ) * (b + 1) ^ evalNat b e + evalNat b r
```

## Footprints measured (2026-11-30, `#print axioms`)

| Declaration | Axioms |
|---|---|
| `v2nat_two_mul`, `v2nat_two_pow`, `dyadicCollapse` | `[propext, Quot.sound]` |
| `cnfToNat` | `[propext]` |
| `padicValNat`, `padicValNat_base_mul`, `padicValNat_base_pow`, `padicValNat.prime_pow` | `[propext, Classical.choice, Quot.sound]` |
| `tendsto_pow_atTop_nhds_zero_of_norm_lt_one`, `tendsto_of_dyadicCollapse` | `[propext, Classical.choice, Quot.sound]` |

On `ℕ` the Mathlib counterparts carry `Classical.choice` at this pin and the corpus forms do not, so the
Mathlib lemmas cannot replace them in a choice-free statement. On `ℤ_[2]` both routes carry
`Classical.choice`, so the footprint gives no reason to prefer either there. `#print axioms` reports what a
proof used, never what it needed.

## Searches run (2026-11-30)

- GitHub code search: `ONote padic language:Lean` (1, unrelated); `"Cantor normal form" "2-adic"` (13, six
  of them this repository, the rest prose); `ordinal notation "2-adic" OR "dyadic" epsilon0 extension:v`
  (0); `"epsilon_0" 2-adic language:Isabelle` (0); `ordinal notation padic OR "2-adic" language:Agda` (0);
  `Goodstein ONote language:Lean` (68, all goodstein-independence); `"def evalNat"` (1).
- LeanExplore: 2-adic valuation by halving (`padicValNat_base_mul`, `padicValNat_base_pow_mul`,
  `padicValNat`); `padicValNat` of `p ^ n` (`padicValNat.prime_pow`); `p ^ n` tends to zero in the p-adic
  integers (`PadicInt.norm_p_pow`); Cantor normal form to a natural number or p-adic integer (`Ordinal.CNF`,
  `ONote.NF`, `NONote.ofNat`, none a 2-adic map).
- theoremsearch (formal): `Int.padicValuation`, `padicValNat.pow_two_sub_pow`, `PadicInt.valuation`.
- A map from ordinal notations into `ℤ_[2]` or `ℕ` under which the ω-tower's images become divisible by
  every power of 2: not located as of 2026-11-30, searched as above.
