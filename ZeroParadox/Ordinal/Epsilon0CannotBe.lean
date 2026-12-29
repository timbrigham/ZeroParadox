import ZeroParadox.Ordinal.Epsilon0LeastFP
import ZeroParadox.Ordinal.Epsilon0MinMax
import ZeroParadox.Ordinal.Gentzen
import ZeroParadox.Ordinal.Incompleteness
import ZeroParadox.Ordinal.CnfBridge
import ZeroParadox.Ordinal.PricedInterface
import ZeroParadox.Order.LeastFixedPoint
import ZeroParadox.Valuation.SemilatticeInstance
import ZeroParadox.Multihomed.BoundaryOrder
import ZeroParadox.Information.SnapEpsilonZero
import ZeroParadox.Ordinal.UniverseZoom
import ZeroParadox.Valuation.TowerHeightFloor
import ZeroParadox.Ordinal.CnfLogFibres
import ZeroParadox.Ordinal.SumIndecomposable

/-!
# Machine-checked characterization index of ε₀ — what ε₀ IS and what it IS NOT

An index of established results pinning ε₀, Mathlib `Ordinal.epsilon 0`. Every indexed name is
`#check`ed, so the `import`s recompile each home file. It creates no named declarations; § I-b,
§ I-c, § IV, § V and § VII carry anonymous `example`s, the only things proved here. The `#check`s cannot overclaim; the
glosses can. Long form: `ZeroParadox/Ordinal/Epsilon0CannotBe.md`.

## Engineer's Take

A canonical official representation of what ε₀ can and cannot be. Defined in Lean and referenced by the
proof assistant during development.

---
-/

section Epsilon0CannotBeIndex

universe u

/-! ### § I. What ε₀ IS NOT — the invariants (the bedrock guards) -/
#check @ZeroParadox.epsilon0_ne_zero          -- Statement: ε₀ ≠ 0 in `Ordinal`; against ℤ_[2]'s 0 the equation is ill-typed (§ V)
#check @ZeroParadox.epsilon0_ne_bot           -- Statement: ε₀ ≠ ⊥ of `Ordinal`. Reading: seeded at that ⊥ the base is not its closure; seeded at a fixed point it is (§ I-b, the μ schema at ε₀)

/-! ### § I-b. The ε₀ ROLE is never its floor, at any floor in `Ordinal` (the role, not the value) -/
-- Reading: the ε₀ role relative to a floor `f` is the least ε-number strictly greater than `f`, the
-- least fixed point of `α ↦ ω^α` strictly above `f` (Veblen 1908, Corollary 1 to Theorem 4; see
-- `ZeroParadox/Ordinal/Epsilon0LeastFP.md`); `f` is the bottom of the carrier `Set.Ici f`.
#check @Ordinal.epsilon_add_one_eq_nfp        -- Statement: Mathlib, `ε_(o + 1) = nfp (ω^·) (ε_o + 1)`
-- Reading: Veblen calls the function whose values are these fixed points the first derived function
-- (Veblen 1908, Theorem 4, p. 283; p. 284, Corollaries 1 and 4, the latter for `ω^x`).
-- Statement: `nfp (ω^·)` sends each seed `a` to the least fixed point at or above it; this is the
-- die's ordinal UP (`ZeroParadox/Ordinal/Epsilon0LeastFP.lean`, `ordinalTowerMotion`).
example (a : Ordinal) : IsLeast {x : Ordinal | Ordinal.omega0 ^ x = x ∧ a ≤ x}
    (Ordinal.nfp (fun α => Ordinal.omega0 ^ α) a) := by
  have hn := Ordinal.isNormal_opow Ordinal.one_lt_omega0
  exact ⟨⟨Ordinal.nfp_fp hn a, Ordinal.le_nfp _ a⟩,
    fun x ⟨hx, hax⟩ => Ordinal.nfp_le_fp hn.strictMono.monotone hax hx.le⟩
-- Statement: INVARIANT over ordinal floors under `α ↦ ω^α`. At every floor `f`, the least fixed point
-- strictly above ⊥ of `Set.Ici f` is `nfp (ω^·) (succ f)`, and it is not that ⊥.
example (f : Ordinal) :
    IsLeast {x : Ordinal | Ordinal.omega0 ^ x = x ∧ ((⊥ : Set.Ici f) : Ordinal) < x}
      (Ordinal.nfp (fun α => Ordinal.omega0 ^ α) (Order.succ f)) ∧
    Ordinal.nfp (fun α => Ordinal.omega0 ^ α) (Order.succ f) ≠ ((⊥ : Set.Ici f) : Ordinal) := by
  have hn := Ordinal.isNormal_opow Ordinal.one_lt_omega0
  have hlt : f < Ordinal.nfp (fun α => Ordinal.omega0 ^ α) (Order.succ f) :=
    lt_of_lt_of_le (Order.lt_succ f) (Ordinal.le_nfp _ _)
  refine ⟨⟨⟨Ordinal.nfp_fp hn _, hlt⟩, ?_⟩, hlt.ne'⟩
  rintro x ⟨hx, hfx⟩
  exact Ordinal.nfp_le_fp hn.strictMono.monotone (Order.succ_le_of_lt hfx) (le_of_eq hx)
-- Statement: at the floor `0`, ⊥ of `Ordinal`, that occupant is ε₀.
example : Ordinal.nfp (fun α => Ordinal.omega0 ^ α) (Order.succ 0) = Ordinal.epsilon 0 :=
  ZeroParadox.nfp_seed_independent_below_epsilon0 _ (Order.succ_le_of_lt (Ordinal.epsilon_pos 0))
-- Statement: that strict form is the die's corner composite `ordinalCornerStep`
-- (`ZeroParadox/Order/UpAndOver.lean` § V; indexed in `ZeroParadox/DieCannotBe.lean` § VIII).
example (f : Ordinal) :
    ZeroParadox.ordinalCornerStep f = Ordinal.nfp (fun α => Ordinal.omega0 ^ α) (Order.succ f) := rfl
#check @ZeroParadox.ordinalCornerStep_iterate -- Statement: iterated `n + 1` times from 0, ⊥ of `Ordinal`, it gives `ε_n`
#check @ZeroParadox.ordinalView              -- Statement: the die's restriction of `ordinalSuccMotion` to `Set.Ici` of the `n`-th iterate (`ZeroParadox/Order/UpAndOver.lean` § V; indexed in `ZeroParadox/DieCannotBe.lean` § XVIII)
-- Statement: in `Ordinal`, the at-or-above form `nfp (ω^·) f` returns the floor `f` exactly when `f`
-- is itself a fixed point.
-- Reading: this is why the role is taken strictly above. The strict form differs from the
-- at-or-above μ schema `IsLeastFixedPointFrom` that § II uses for ε₀: at the floor ε₀ the μ schema
-- gives ε₀ (the next example) and the strict form gives ε₁ (the role-versus-value example).
example (f : Ordinal) :
    Ordinal.nfp (fun α => Ordinal.omega0 ^ α) f = f ↔ Ordinal.omega0 ^ f = f := by
  refine ⟨fun h => ?_, Ordinal.nfp_eq_self⟩
  have := Ordinal.nfp_fp (Ordinal.isNormal_opow Ordinal.one_lt_omega0) f
  rwa [h] at this
-- Statement: in `Ordinal`, the μ schema seeded at ε₀ closes at ε₀ itself.
example : ZeroParadox.IsLeastFixedPointFrom (· ≤ ·) (fun α => Ordinal.omega0 ^ α)
    (Ordinal.epsilon 0) (Ordinal.epsilon 0) :=
  ⟨le_rfl, Ordinal.omega0_opow_epsilon 0, fun _ _ h => h⟩
-- Statement: CARRIER, role versus value. The value ε₀ is ⊥ of the carrier `Set.Ici ε₀` (and is not
-- ⊥ of `Ordinal`, § I), and in that carrier the ε₀ role is filled by a different value, ε₁.
example :
    ((⊥ : Set.Ici (Ordinal.epsilon 0)) : Ordinal) = Ordinal.epsilon 0 ∧
    IsLeast {x : Ordinal | Ordinal.omega0 ^ x = x ∧ ((⊥ : Set.Ici (Ordinal.epsilon 0)) : Ordinal) < x}
      (Ordinal.epsilon 1) := by
  have hn := Ordinal.isNormal_opow Ordinal.one_lt_omega0
  have e : Ordinal.epsilon 1
      = Ordinal.nfp (fun α => Ordinal.omega0 ^ α) (Order.succ (Ordinal.epsilon 0)) := by
    rw [Order.succ_eq_add_one, ← Ordinal.epsilon_add_one_eq_nfp, zero_add]
  refine ⟨rfl, ⟨Ordinal.omega0_opow_epsilon 1, ?_⟩, ?_⟩
  · rw [e]; exact lt_of_lt_of_le (Order.lt_succ _) (Ordinal.le_nfp _ _)
  · rintro x ⟨hx, hlt⟩
    rw [e]
    exact Ordinal.nfp_le_fp hn.strictMono.monotone (Order.succ_le_of_lt hlt) (le_of_eq hx)
-- Statement: every ordinal is ⊥ of its own `Set.Ici`.
-- Reading: so occupying a carrier's bottom singles out no value.
example : ∀ o : Ordinal, ((⊥ : Set.Ici o) : Ordinal) = o := fun _ => rfl
-- Reading: other chart. In ℤ_[2] read by its norm, ℤ_[2]'s 0 is least and uniquely least (next
-- example); the tower's images tend to that 0 (`mu_construction_correspondence`), and ε₀ gets no
-- image: `cnfToZp2` takes `NONote`, and every notation denotes below ε₀ (`repr_lt_epsilon0`, the
-- example after). `cnf_bridge_type_boundary` pairs ε₀'s least-fixed-point face with that limit;
-- ε₀ is also the tower's supremum, the other face (`epsilon0_min_eq_max`, § III). No identity.
-- Statement: in ℤ_[2], `‖0‖ ≤ ‖x‖`, and `‖x‖ = 0` forces `x = 0`.
example (x : ℤ_[2]) : ‖(0 : ℤ_[2])‖ ≤ ‖x‖ ∧ (‖x‖ = 0 → x = 0) :=
  ⟨norm_zero (E := ℤ_[2]) ▸ norm_nonneg x, norm_eq_zero.1⟩
#check @ZeroParadox.repr_lt_epsilon0          -- Statement: every `ONote`, in normal form or not, denotes strictly below ε₀
-- Statement: so every `NONote`, the domain of `cnfToZp2`, denotes strictly below ε₀.
example (o : NONote) : o.repr < Ordinal.epsilon 0 := ZeroParadox.repr_lt_epsilon0 o.1

/-! ### § I-c. The ⊥ role, one occupant per `ZPSemilattice`; the at-or-above μ schema, at most one per seed for an antisymmetric relation, and not the ε₀ role -/
-- Reading: the ⊥ role is a structure's floor and the ε₀ role a position strictly above a floor
-- (§ I-b); a Lean object fills either as an occupant. The schema is Knaster–Tarski's and Veblen's
-- (`ZeroParadox/Order/LeastFixedPoint.md`).
#check @ZeroParadox.da2_bottom_characterization -- Statement: in one `ZPSemilattice`, `(∀ x, join S x = x) ↔ S = bot`
#check @ZeroParadox.IsLeastFixedPointFrom      -- Statement: `mu` is the least fixed point of `f` at or above `seed` under `r`
#check @ZeroParadox.IsLeastFixedPointFrom.unique -- Statement: for antisymmetric `r`, one seed has at most one such `mu`
#check @ZeroParadox.isLeastFixedPointFrom_nfp  -- Statement: for normal `f`, `nfp f a` is that `mu` at the seed `a`
-- Statement: in `Ordinal` under `α ↦ ω^α`, at every seed `a` the at-or-above closure `nfp (ω^·) a`
-- equals § I-b's strict form `nfp (ω^·) (succ a)` exactly when `ω^a ≠ a`; at the seed `0`, ⊥ of
-- `Ordinal`, the two are equal.
-- Reading: the BIFURCATION (Tim's word). One carrier, `Ordinal`, two operators: the at-or-above
-- closure `nfp (ω^·) a`, the schema at the seed `a`, and the strictly-above form
-- `nfp (ω^·) (succ a)`, the ε₀ role above the floor `a`. They part exactly at the fixed points of
-- `α ↦ ω^α`: at a fixed-point floor such as `ε_o` the schema returns that floor (§ I-b,
-- `nfp f = f`), so the ε₀ role is taken strictly above it, at `ε_(o+1)`
-- (`Ordinal.epsilon_add_one_eq_nfp`). At the seed ε₀ the first holds at ε₀ and the second climbs to
-- ε₁: one point, two branches, both at once. Kind: INVARIANT off the fixed points; the parting is
-- the content. Not CARRIER: the carrier never changes. Not the dynamical-systems sense (a
-- qualitative change as a parameter of the map varies): only the seed varies; the map does not.
example : (∀ a : Ordinal.{u}, Ordinal.nfp (fun α => Ordinal.omega0 ^ α) a =
      Ordinal.nfp (fun α => Ordinal.omega0 ^ α) (Order.succ a) ↔ Ordinal.omega0 ^ a ≠ a) ∧
    Ordinal.nfp (fun α => Ordinal.omega0 ^ α) (0 : Ordinal.{u}) =
      Ordinal.nfp (fun α => Ordinal.omega0 ^ α) (Order.succ 0) := by
  have hn := Ordinal.isNormal_opow Ordinal.one_lt_omega0
  have key : ∀ a : Ordinal.{u}, Ordinal.nfp (fun α => Ordinal.omega0 ^ α) a =
      Ordinal.nfp (fun α => Ordinal.omega0 ^ α) (Order.succ a) ↔ Ordinal.omega0 ^ a ≠ a := by
    intro a
    constructor
    · intro h hfix
      have h2 : a < Ordinal.nfp (fun α => Ordinal.omega0 ^ α) (Order.succ a) :=
        lt_of_lt_of_le (Order.lt_succ a) (Ordinal.le_nfp _ _)
      rw [← h, Ordinal.nfp_eq_self hfix] at h2
      exact lt_irrefl _ h2
    · intro hne
      refine le_antisymm (Ordinal.nfp_le_fp hn.strictMono.monotone
        ((Order.le_succ a).trans (Ordinal.le_nfp _ _)) (le_of_eq (Ordinal.nfp_fp hn _))) ?_
      have hlt : a < Ordinal.omega0 ^ a := lt_of_le_of_ne (hn.strictMono.id_le a) (Ne.symm hne)
      have hs : Order.succ a ≤ Ordinal.nfp (fun α => Ordinal.omega0 ^ α) a :=
        Order.succ_le_of_lt (lt_of_lt_of_le hlt (by
          rw [← Ordinal.nfp_fp hn a]; exact hn.strictMono.monotone (Ordinal.le_nfp _ _)))
      exact Ordinal.nfp_le_fp hn.strictMono.monotone hs (le_of_eq (Ordinal.nfp_fp hn _))
  exact ⟨key, (key 0).2 ZeroParadox.bot_is_not_a_step⟩
#check @ZeroParadox.iterate_log_le_iff_lt_omegaTowerAbove -- Statement: at every floor `f`, `(log ω)^[m] α ≤ f ↔ α < (ω^·)^[m] (succ f)`; so an ordinal reaches `f` or below in finitely many `log ω` steps exactly when it lies below `nfp (ω^·) (succ f)`, the fixed point seeded strictly above f, and never from at or above it (`exists_iterate_log_le_iff_lt_nfp`, `ZeroParadox/Ordinal/CnfLogFibres.lean` § IV)
#check @ZeroParadox.log_omega0_fixes_zero_and_epsilon0 -- Statement: `log ω 0 = 0` by Mathlib's convention while `ω ^ 0 ≠ 0`, at 0, ⊥ of `Ordinal`; `log ω ε₀ = ε₀` because `ω ^ ε₀ = ε₀`
#check @ZeroParadox.log_omega0_eq_self_iff_opow_eq -- Statement: for `e ≠ 0`, `log ω e = e ↔ ω ^ e = e`; ε₀, ⊥ of `Set.Ici ε₀`, satisfies both sides, and 0, ⊥ of `Ordinal`, is the one fixed point of `log ω` that `ω^·` does not fix
#check @ZeroParadox.range_two_pow_cellLogDepth -- Statement: for every floor `f`, the range of `α ↦ 2 ^ cellLogDepth f α` in ℤ_[2] is `{2 ^ n | n : ℕ}`; INVARIANT over floors is the depth's surjectivity onto ℕ (`cellLogDepth_surjective`), while the fibres vary with `f` (`cellLogDepth_eq_succ_iff`)
#check @ZeroParadox.cellLogDepth_zero_eq_cnfLogDepth -- Statement: for every `α < ε₀`, `cellLogDepth 0 α = cnfLogDepth α`: at the floor 0, ⊥ of `Ordinal`, the floor-relative depth is the log-depth below ε₀; at the floor ε₀, ⊥ of `Set.Ici ε₀`, the cell runs up to ε₁ instead (the ε₁ `example` in `ZeroParadox/Ordinal/CnfLogFibres.lean` § IV)
#check @ZeroParadox.cnf_log_encode_eq_two_pow_cellLogDepth_zero -- Statement: for every `α < ε₀`, `cnf_log_encode α = 2 ^ cellLogDepth 0 α` in ℤ_[2]
#check @ZeroParadox.basin_iff                  -- Statement: for a fixed point `e` of `log ω` and `e ≤ α`, some iterate `(log ω)^[m] α` equals `e` iff `α < nfp (ω^·) (succ e)`: the basin of 0, ⊥ of `Ordinal`, is `α < ε₀`, and of ε₀, ⊥ of `Set.Ici ε₀`, is `ε₀ ≤ α < ε₁` (`ZeroParadox/Ordinal/CnfLogFibres.lean` § V)
#check @ZeroParadox.log_fixed_iff_cell_lands   -- Statement: at every floor `f`, every start in `[f, nfp (ω^·) (succ f))` lands on `f` iff `log ω f = f`: `basin_iff`'s hypothesis is necessary (`ZeroParadox/Ordinal/CnfLogFibres.lean` § V)
#check @ZeroParadox.cell_unique_fixed          -- Statement: `e` is the only fixed point of `log ω` in `[e, nfp (ω^·) (succ e))`
#check @ZeroParadox.log_fixed_iff              -- Statement: `log ω e = e ↔ e = 0 ∨ ω ^ e = e`: the fixed points of `log ω` are 0, ⊥ of `Ordinal`, and the epsilon numbers (`ZeroParadox/Ordinal/CnfLogFibres.lean` § V)
#check @ZeroParadox.log_fibre_infinite         -- Statement: for every `β`, `{α | log ω α = β}` is infinite: run backwards, one `log ω` step has infinitely many pre-steps
#check @ZeroParadox.backward_chain             -- Statement: from every `β` some strictly increasing `c` has `c 0 = β` and `log ω (c (n + 1)) = c n` for all `n`: the arrow of `basin_iff` run backwards never stops
-- Statement: at the floor ε₀, ⊥ of `Set.Ici ε₀`, every `ε₀ ≤ α < ε₁` reaches ε₀ under `log ω` and stays.
example (α : Ordinal.{u}) (h1 : Ordinal.epsilon 0 ≤ α) (h2 : α < Ordinal.epsilon 1) :
    ∃ m, ∀ k, (fun a => Ordinal.log Ordinal.omega0 a)^[m + k] α = Ordinal.epsilon 0 := by
  have he := ZeroParadox.log_omega0_eq_self_of_opow_eq (Ordinal.omega0_opow_epsilon (0 : Ordinal.{u}))
  have hn : Ordinal.nfp (fun a => Ordinal.omega0 ^ a) (Order.succ (Ordinal.epsilon 0 : Ordinal.{u}))
      = Ordinal.epsilon 1 := by
    rw [Order.succ_eq_add_one, ← Ordinal.epsilon_add_one_eq_nfp, zero_add]
  obtain ⟨m, hm⟩ := (ZeroParadox.basin_iff he α h1).2 (h2.trans_eq hn.symm)
  exact ⟨m, ZeroParadox.iterate_log_stays he α m hm⟩
-- Statement: the strict form in the floor-below boundary model: `↑ε₀` is the least closed point
-- (landing) of `phaseUpAndOver.up` strictly above ⊥ of `WithBot Ordinal`.
#check @ZeroParadox.phase_epsilon0_isLeast_landing_above_floor
#check @ZeroParadox.phase_snap_of_MLRandom        -- Statement: CORNER: on `WithBot Ordinal` under join `max`, if the tape `w` is Martin-Löf random for `trials p hp` with `0 < p`, some run starting at ⊥ of `WithBot Ordinal` has its first step cover that ⊥ at the snap `↑0`, not at `↑ε₀`, and `phaseUpAndOver.up` sends `↑0` to `↑ε₀`; the randomness enters only through the tape firing (`phase_snap_of_fires`); one way
#check @ZeroParadox.epsilonOrZero_snap_of_MLRandom -- Statement: COVER: on `EpsilonOrZero`, whose ⊥ is 0 of `Ordinal`, under the same hypothesis some run starting at that ⊥ has its first step cover it with value ε₀ ≠ 0 (`epsilonOrZero_snap_of_fires` without the randomness); one way. Reading: ε₀ occupies the cover of that floor, never the floor (§ I)

/-! ### § II. What ε₀ IS — the construction: first fixed point of the ω-tower from ⊥ of `Ordinal` -/
#check @ZeroParadox.epsilon0_eq_nfp_bot       -- Statement: ε₀ = nfp (ω^·) ⊥, seeded at ⊥ of `Ordinal`
#check @ZeroParadox.epsilonZero_eq_nfp        -- Statement: ε₀ = nfp (ω^·) 0, the same seed written as 0
#check @ZeroParadox.epsilon0_is_fixedpoint    -- Statement: ω ^ ε₀ = ε₀
#check @ZeroParadox.epsilon0_isLeastFixedPointFrom  -- Statement: ε₀ is the least fixed point of ω^· at or above ⊥ of `Ordinal` (μ schema)
#check @ZeroParadox.epsilon0_eq_veblen_one_zero     -- Statement: ε₀ = veblen 1 0, Veblen coordinates (1, 0)

/-! ### § III. ε₀ is BOTH min AND max at once — direction/instance-specific, never collapsed -/
#check @ZeroParadox.epsilon0_min_eq_max       -- Statement: ε₀ is the sup of the tower ∧ the least fixed point of ω^· (`IsLeast`)
#check @ZeroParadox.epsilon0_least_fixedpoint -- Statement: the MIN face, lower-bound half only: ε₀ ≤ every fixed point of ω^·
#check @ZeroParadox.epsilonZero_eq_iSup       -- Statement: the MAX face: ε₀ is the supremum of the ω-tower
-- Statement: a continuous map out of `OnePoint ℕ` that starts at 0 of `Ordinal` and carries add one to ω^· sends the last
-- point of `OnePoint ℕ` to ε₀ of `Ordinal` (an `example`, `ZeroParadox/Multihomed/LimitMotion.lean` § IX); it is the only
-- one (`lm_existsUnique_reads_iff`).
#check @ZeroParadox.epsilon0_faces_disjoint   -- Statement: the MIN set (fixed points of ω^·) and the MAX set (tower stages) are disjoint: no tower stage is fixed by ω^·, ε₀ is not a stage, and neither set is a subsingleton. Reading: the one-set collapse the two faces stay out of is `inter_subset_of_mem_lowerBounds_upperBounds` (`ZeroParadox/DieCannotBe.lean` § I)
#check @ZeroParadox.snap_epsilon0_two_faces   -- Statement: on `WithBot Ordinal`, `up` sends the snap `↑0` to `↑ε₀` and ε₀ is the tower's supremum; on `EpsilonOrZero`, ε₀ covers 0 of `Ordinal` and is the least fixed point of ω^·; the iso sends that cover to `up`'s landing from the snap. Reading: one face per carrier, related by the iso, neither collapsed into the other
#check @ZeroParadox.epsilon0_pinnedLimit      -- Statement: the tower is a run of ω^·, and ε₀ occupies the die role `PinnedLimit` (least upper bound of the stages, not a stage, least fixed point, the run climbing: `Monotone s`, a property of the run, distinct from the motion property `Motion.Climb`)
#check @ZeroParadox.epsilon0_not_pinnedLimitUnique -- Statement: and not its strong form `PinnedLimitUnique`: ε₁ is another fixed point
#check @ZeroParadox.pinnedLimit_opow_eq_epsilon0 -- Statement: under ω^·, every occupant of `PinnedLimit`, over any run, is ε₀; so ε₁, the § I-b role at the floor ε₀, occupies none
#check @ZeroParadox.ordinalCornerStep_pinnedLimitAbove -- Statement: at every floor `f`, the § I-b strict form `ordinalCornerStep f` occupies the relative form `PinnedLimitAbove (ω^·)` at the run from `succ f`
#check @ZeroParadox.epsilon_succ_pinnedLimitAbove -- Statement: at the floor ε_o that occupant is ε_(o+1), for every `o` (`ZeroParadox/Order/UpAndOver.lean` § V)
#check @ZeroParadox.nothing_between_is_a_step -- Statement: no ordinal below ε₀ is fixed by ω^·. Reading: the in-between ordinals are stages of the ascent, not landings
#check @ZeroParadox.bot_is_not_a_step         -- Statement: ω^0 ≠ 0: ⊥ of `Ordinal` is not fixed by ω^·. Reading: with the line above, ε₀ is the first landing in the FIXED-POINT order; ⊥ ⋖ ε₀ is false and is not claimed
-- Reading: ε₀ is the minimum step next to the pole, never the pole: "next to" in the fixed-point order
-- above, the pole ⊥ = 0 = ∞ a chart claim (`ZeroParadox/BottomCannotBe.lean` § INVERSION), "never"
-- `epsilon0_ne_bot` (§ I). Scopes: `ZeroParadox/Ordinal/Epsilon0CannotBe.md`.
#check @ZeroParadox.eps0_edge                  -- Statement: in the order of `Ordinal`: no cover below ε₀, the cover `ε₀ ⋖ succ ε₀` above, and every `a < ε₀` absorbed, `a + ε₀ = ε₀` (`isPrincipal_add_edge` at `eps0_isPrincipal_add`). Reading: this does not single out ε₀, ω too (`isPrincipal_add_edge` at ω, `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`)
#check @ZeroParadox.SumIndecomposable.absorbs_below_iff -- Statement: `x + b = b` for every `x < b` iff `b = 0` or `b` is a power of ω: ε₀ among them, and ω too (`ZeroParadox/Ordinal/SumIndecomposable.lean`)
#check @ZeroParadox.SumIndecomposable.sums_below_iff -- Statement: sums of ordinals below `b` stay below `b` iff `b = 0` or `b` is a power of ω: ε₀ among them, and ω too
#check @ZeroParadox.SumIndecomposable.lastPointFixed_iff_opow -- Statement: every self-homeomorphism of `[0, b]` fixes `b` iff `b = 0` or `b = ω ^ c` with `c > 0`: ε₀ is fixed as the last point of `[0, ε₀]`, and so is ω in `[0, ω]`
#check @ZeroParadox.SumIndecomposable.exchange_add -- Statement: for `r > 0` and every `a`, a self-homeomorphism of `Ordinal` exchanges `r` and `a + r`: in `Ordinal` some self-homeomorphism moves ε₀, to `ε₀ + ε₀` (an `example` there)

/-! ### § IV. ε₀ as the snap threshold ⊥ of `Ordinal` → ε₀, co-witnessed with the limit of the tower's 2-adic images and the machine snap -/
#check @ZeroParadox.epsilonZero_fixedPoint    -- Statement: ω ^ ε₀ = ε₀ (the `epsilonZero` spelling). Reading: the fixed point the snap lands the ascent on
#check @ZeroParadox.snap_exactly_at_epsilon_zero
#check @ZeroParadox.c1_epsilon_zero_identification
#check @ZeroParadox.zpm_triangle              -- Statement: tower stages < ε₀ ∧ the threshold map sends ε₀ to c₁ ∧ the images tend to ℤ_[2]'s 0 ∧ `snapEmbed` sends that c₁ to ℤ_[2]'s 0 (NB no computational conjunct)
#check @ZeroParadox.both_fixed_points_exist   -- Statement: some code `c` has `eval c n = eval c (encode c + n)` for all `n` ∧ a least ordinal fixed by ω^· exists. The first conjunct is trivially inhabited (example below). A conjunction, not a cross-domain identity
-- Statement: some code meets the first conjunct. Reading: the witness in the proof is `Code.zero`,
-- with period 0, since `encode Code.zero = 0`.
example : ∃ c : Nat.Partrec.Code, ∀ n, c.eval n = c.eval (Encodable.encode c + n) :=
  ⟨Nat.Partrec.Code.zero, fun n => by simp [Encodable.encode, Nat.Partrec.Code.encodeCode]⟩

/-! ### § V. The 2-adic realization (along the tower: valuation order agrees, norm order reverses from stage 1; ε₀ ≠ 0 preserved, no identity) -/
#check @ZeroParadox.snap_arc_z2_loop          -- Statement: the images start at ℤ_[2]'s 0, are ≠ 0 for every stage n ≥ 1, and tend to that 0 (the loop)
#check @ZeroParadox.mu_construction_correspondence  -- Statement: one tower, two carrier closures: ε₀ in `Ordinal`, ℤ_[2]'s 0 as the images' limit
#check @ZeroParadox.cnf_bridge_type_boundary  -- Statement: ε₀ is the least fixed point at or above ⊥ of `Ordinal` ∧ the images tend to ℤ_[2]'s 0 ∧ each stage's `repr` is its tower stage. Reading: a co-witness; `ε₀ = (0 : ℤ_[2])` fails to elaborate, `Ordinal` vs `ℤ_[2]`
#check @ZeroParadox.tower_orders_agree        -- Statement: on the tower stages, ordinal `<` iff `<` on the 2-adic valuations of the images; at the seed this rests on Mathlib's `valuation 0 = 0`
-- Statement: DRIFT. Read by the norm, the order reverses only from stage 1 on: at the seed the norm
-- rises from 0 (first example), and for 1 ≤ m < n it falls (second example).
example : ‖ZeroParadox.cnfToZp2 (ZeroParadox.towerNONote 0)‖ <
    ‖ZeroParadox.cnfToZp2 (ZeroParadox.towerNONote 1)‖ := by
  rw [ZeroParadox.snap_arc_z2_loop.1, norm_zero]
  exact norm_pos_iff.2 (ZeroParadox.snap_arc_z2_loop.2.1 1 le_rfl)
example (m n : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    ‖ZeroParadox.cnfToZp2 (ZeroParadox.towerNONote n)‖ <
      ‖ZeroParadox.cnfToZp2 (ZeroParadox.towerNONote m)‖ := by
  rw [PadicInt.norm_eq_zpow_neg_valuation (ZeroParadox.snap_arc_z2_loop.2.1 n (hm.trans hmn.le)),
    PadicInt.norm_eq_zpow_neg_valuation (ZeroParadox.snap_arc_z2_loop.2.1 m hm),
    ZeroParadox.cnfToZp2_tower_valuation, ZeroParadox.cnfToZp2_tower_valuation]
  exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
#check @ZeroParadox.asymptote_preserved       -- Statement: from stage 1, the denotations climb strictly, each below ε₀, with supremum ε₀; their `cnfToZp2` images are never ℤ_[2]'s 0, tend to it, and climb strictly in `towerCx` through finite values to `towerCx 0 = ⊤`, their supremum; the two orders agree, which follows from the two strict climbs alone (`ZeroParadox/Valuation/TowerHeightFloor.lean` § V)
#check @ZeroParadox.eps0_no_preimage          -- Statement: no `NONote` denotes ε₀, so ε₀ has no `cnfToZp2` image

/-! ### § VI. The loop returns to a ⊥, never to ε₀ (the *successor* reading, C-DA2, is retired: `CLAIMS.md`) -/
#check @ZeroParadox.t_iz_limit_is_new_null    -- Statement: role half only, in any `ZPSemilattice`: (∀ x, join terminal x = x) → terminal = bot. No chain, no limit, no novelty in the statement; it is no witness for "a fresh instance" (C-DA2, retired: `CLAIMS.md`)

/-! ### § VII. ε₀ as a WIDTH, not a value — the order type and the count of a cell of seeds -/
-- Statement: in the lines below ε₀ occurs only as a LANDING (the least fixed point a seed reaches)
-- and as an ORDER TYPE (a width). None of them places ε₀ at the floor of any carrier; § I stands.
#check @ZeroParadox.first_cell_eq_Iic          -- Statement: the seeds `α` with `nfp (ω^·) α = ε₀` are exactly `Set.Iic ε₀`
#check @ZeroParadox.snapLower_epsilon0         -- Statement: `snapLower (epsilon 0) = 0`: the lower adjoint of `snapNucleus` (`snapLower_gc`) sends ε₀ to 0 of `Ordinal`, the least element of the cell `Set.Iic ε₀` on the line above; it does not place ε₀ at ⊥ of `Ordinal` (§ I) (`ZeroParadox/Ordinal/SnapNucleus.lean`)
#check @ZeroParadox.snapLower_epsilon0_add_one -- Statement: `snapLower (epsilon 0 + 1) = epsilon 0 + 1`
#check @ZeroParadox.nfp_natOpow_eq_omega0      -- Statement: for a natural number `b > 1`, every seed `a ≤ ω` has `nfp (b ^ ·) a = ω`: at the seed 0, ⊥ of `Ordinal`, the step `2 ^ ·` reaches ω where `ω ^ ·` reaches ε₀, and every seed at or below ω lands on ω under `2 ^ ·`, as every seed at or below ε₀ lands on ε₀ under `ω ^ ·` (the step-axis table, `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`)
#check @ZeroParadox.nfp_le_nfp_of_le           -- Statement: for monotone `f` with `f x ≤ g x` at every `x`, `nfp f a ≤ nfp g a`; one way: `2 ^ ·` and `3 ^ ·` differ and both reach ω from 0, so the map from steps to destinations is not injective (CONTROL `example` there)
#check @ZeroParadox.epsilon0_le_nfp_opow_of_omega0_le -- Statement: for every ordinal `b ≥ ω`, `ε₀ ≤ nfp (b ^ ·) 0`: from the seed 0, ⊥ of `Ordinal`, an exponential step with natural base `b > 1` lands at ω (`nfp_natOpow_eq_omega0`) and with base `b ≥ ω` at ε₀ or above; equality holds exactly for `ω ≤ b < ε₀` (`nfp_opow_eq_epsilon0`, `epsilon0_lt_nfp_opow_of_epsilon0_le`) (CONTROL `b = 1` reaches 1; the sharper control is `2 ^ ·`, below ω and landing at ω < ε₀, the `example` comparing it with `ω ^ ·`, `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`)
#check @ZeroParadox.nfp_opow_eq_omega0_or_epsilon0_le -- Statement: for every ordinal base `b > 1`, `nfp (b ^ ·) 0 = ω ∨ ε₀ ≤ nfp (b ^ ·) 0`: from the seed 0, ⊥ of `Ordinal`, no exponential step lands strictly between ω and ε₀ (CONTROL `b = 1` lands at 1, neither disjunct, `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`)
#check @ZeroParadox.nfp_opow_eq_omega0_iff   -- Statement: for every ordinal base `b > 1`, `nfp (b ^ ·) 0 = ω ↔ b < ω`: the two disjuncts above are exclusive, decided by `b < ω` (CONTROL `b = 1`, outside `1 < b`, breaks the biconditional, `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`)
#check @ZeroParadox.nfp_opow_eq_epsilon0     -- Statement: for every ordinal base `b` with `ω ≤ b < ε₀`, `nfp (b ^ ·) 0 = ε₀`: from the seed 0, ⊥ of `Ordinal`, every such step lands exactly at ε₀, `b = ω ^ ω` included (`example`, `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`)
#check @ZeroParadox.epsilon0_lt_nfp_opow_of_epsilon0_le -- Statement: for every ordinal base `b ≥ ε₀`, `ε₀ < nfp (b ^ ·) 0`: from the seed 0, ⊥ of `Ordinal`, the step overshoots ε₀; with `nfp_opow_eq_epsilon0`, the lower bound `ε₀ ≤ nfp (b ^ ·) 0` for `b ≥ ω` is an equality exactly when `b < ε₀` (CONTROL `b = ε₀`, `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`)
#check @ZeroParadox.lt_nfp_opow_of_one_lt      -- Statement: for every ordinal base `b > 1` and every seed, `b < nfp (b ^ ·) a`: the step lands strictly above its base (CONTROL `b = 1`, `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`)
#check @ZeroParadox.nfp_opow_eq_epsilon0_of_seed_le -- Statement: for `ω ≤ b < ε₀` and every seed `a ≤ ε₀`, `nfp (b ^ ·) a = ε₀` (CONTROL: the seed `succ ε₀` under `ω ^ ·`, `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`)
#check @ZeroParadox.nfp_epsilon_opow_eq_epsilon_succ -- Statement: for every `o` and every seed `a ≤ ε_(o+1)`, `nfp (ε_o ^ ·) a = ε_(o+1)`: from 0, ⊥ of `Ordinal`, the base ε₀ lands at ε₁ (`example`), the base ω at ε₀ (CONTROL, `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`)
#check @ZeroParadox.band_opow                  -- Statement: for `ε_o ≤ b < ε_(o+1)` and every seed `a ≤ ε_(o+1)`, `nfp (b ^ ·) a = ε_(o+1)` (CONTROL: the base `ε_(o+1)` lands above it, `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`)
#check @ZeroParadox.nfp_opow_eq_nfp_omega0_opow_succ -- Statement: for every ordinal base `b ≥ ω` and every seed `a ≤ nfp (ω ^ ·) (succ b)`, `nfp (b ^ ·) a = nfp (ω ^ ·) (succ b)`, the least fixed point of `ω ^ ·` strictly above `b` (`isLeast_nfp_opow_zero`) (CONTROL: the base 2 lands at ω, `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`)
#check @ZeroParadox.omega0_opow_eq_self_and_lt_of_opow_eq_self -- Statement: for every ordinal base `b ≥ ω`, `b ^ x = x → ω ^ x = x ∧ b < x`: a fixed point of `b ^ ·` is an epsilon number strictly above `b` (Cantor 1897 § 20, Theorem H; CONTROL: the base 2 fixes ω, which `ω ^ ·` does not, `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`)
#check @ZeroParadox.opow_eq_self_of_omega0_opow_eq_self -- Statement: for every ordinal base `b > 1`, `ω ^ x = x → b < x → b ^ x = x` (Cantor 1897 § 20, Theorem G; CONTROL: the base 1 fixes no epsilon number, `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`)
#check @ZeroParadox.opow_eq_self_iff_omega0_opow_eq_self_and_lt -- Statement: for every ordinal base `b ≥ ω`, `b ^ x = x ↔ ω ^ x = x ∧ b < x`: the fixed points of `b ^ ·` are exactly the epsilon numbers strictly above `b` (CONTROL: with `b ≤ x` in place of `b < x` it fails at `b = x = ε₀`, `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`)
#check @ZeroParadox.cell_add_one_eq_Ioc        -- Statement: for any normal `f`, the seeds with `nfp f a = deriv f (o + 1)` are `Set.Ioc (deriv f o) (deriv f (o + 1))`; at `f = ω ^ ·` this is `successor_cell_eq_Ioc` (`ZeroParadox/Ordinal/NormalBand.lean` § I)
#check @ZeroParadox.successor_cell_width       -- Statement: the seeds strictly between `ε_o` and `ε_(o+1)` have order type `ε_(o+1)`, lifted one universe. That the seeds strictly below ε₀ have order type ε₀ is Mathlib's `Ordinal.type_lt_Iio`, true of every ordinal
-- Statement: control, the cell strictly between ε₀ and ε₁ has width ε₁, not ε₀.
open Ordinal in
example : typeLT (Set.Ioo (Ordinal.epsilon 0 : Ordinal.{0}) (Ordinal.epsilon 1)) ≠
    Ordinal.lift.{1, 0} (Ordinal.epsilon 0) := by
  have h := ZeroParadox.successor_cell_width (0 : Ordinal.{0})
  rw [Order.succ_eq_add_one, zero_add] at h
  rw [h, Ne, Ordinal.lift_inj]
  exact (Ordinal.veblen_right_strictMono 1 zero_lt_one).ne'
#check @ZeroParadox.tail_type                  -- Statement: for additively principal `o` and `a < o`, `[a, o)` has order type `o`, lifted one universe. Reading: this does not single out ε₀, ω too (the ω `example` beside it in `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`)
#check @ZeroParadox.card_epsilon0             -- Statement: COUNTING chart, `ε₀.card = ℵ₀`. A cell indexed past the countable ordinals is not countable (the control in `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`)
#check @ZeroParadox.repr_surj_below_epsilon0   -- Statement: every ordinal below ε₀ is denoted by a normal-form `ONote`, a finite term; no `ONote` denotes ε₀ (`repr_lt_epsilon0`, § I-b)
-- Reading: CARRIER, two charts of one cell, neither denied: the order-type chart (`first_cell_eq_Iic`,
-- `successor_cell_width`) and the counting chart (`card_epsilon0`, `repr_surj_below_epsilon0`) above.

/-! ### § VIII. One universe seen from the next: the § I-b role at a point floor and at a level floor -/
#check @ZeroParadox.below_univ_is_a_copy          -- Statement: below `univ.{u, u+1}` every ordinal is the lift of exactly one ordinal of `Ordinal.{u}`, and the lift keeps and reflects `<`
#check @ZeroParadox.over_univ_reveals_frame       -- Statement: `univ ⋖ succ univ`, and neither is the lift of an ordinal of `Ordinal.{u}`
-- Reading: CARRIER, Tim, 2026-11-14: "if it's strictly an up motion, you still can't tell the two
-- universes apart.. once you do an over motion, you understand your frame of reference".
#check @ZeroParadox.lift_epsilon_zero             -- Statement: `lift ε₀ = ε₀`, from `Ordinal.{u}` to `Ordinal.{max u v}`
#check @ZeroParadox.univ_isLeast_above_level      -- Statement: `univ.{u, u+1}` is the least ordinal of `Ordinal.{u+1}` that is above every lift and fixed by `α ↦ ω^α`; the fixed-point clause selects nothing, since every ordinal strictly below `univ` is a lift (`lift_of_lt_univ`)
#check @ZeroParadox.epsilon_zero_lt_univ          -- Statement: in `Ordinal.{u+1}`, ε₀ < `univ.{u, u+1}`
-- Reading: CARRIER, Tim, 2026-11-14: "New point, not new bottom". `univ` is a point of `Ordinal.{u+1}`;
-- a new ⊥ there is not claimed (C-DA2, retired: `CLAIMS.md`, § VI).
#check @ZeroParadox.roleAbove                     -- Statement: `sInf` of the fixed points of `α ↦ ω^α` strictly above every point of a set `S`: the least one when one exists (`roleAbove_eq_of_isLeast`); when none exists it is `sInf ∅ = 0` (`Ordinal.sInf_empty`), ⊥ of `Ordinal` (at `Set.univ`: the CONTROL `example` in `ZeroParadox/Ordinal/UniverseZoom.lean`). Reading: that 0 is a junk value of `sInf`, never a role
#check @ZeroParadox.roleAbove_point_floor         -- Statement: at `{f}` it is `ordinalCornerStep f`, the § I-b strict form
#check @ZeroParadox.roleAbove_one_construction    -- Statement: in `Ordinal.{u+1}`, `roleAbove {0}` is the lift of ε₀ and `roleAbove (Set.range lift)` is `univ.{u, u+1}`
#check @ZeroParadox.roleAbove_work_split          -- Statement: `succ 0 < nfp (ω^·) (succ 0)`; the supremum of `succ (lift o)` is `univ`; `nfp (ω^·) univ = univ`
-- Reading: INVARIANT, Tim, 2026-11-14: "One construction (Recommended)". At `{0}`, 0 of `Ordinal` is the
-- floor and ε₀ the role strictly above it (§ I, `epsilon0_ne_zero`).

end Epsilon0CannotBeIndex
