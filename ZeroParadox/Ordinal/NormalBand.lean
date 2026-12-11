import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Tactic.DeriveCountable
import ZeroParadox.Order.AdjointTemplate

/-!
# The band theorem for any normal function, the base-indexed band, where the Veblen ladder's closure from below stops, and what a countable term language misses

## Engineer's Take

The more that I've talked about that the more I think inside of the die we are going to end up with a
complete set of operators. I could honestly see this being true inside of a whole lot of different
operators... that might be a unifying force in and of itself for adding content to this project.

---

## Formal Overview (AI-assisted)
Where `nfp f` lands for a normal `f` (§ I), at every Veblen level (§ II) and for a base-indexed family
(§ III); the derivative and operation kind (§ IV); where derivative steps stop (§ V); a countable term
language misses a level below ω₁ (§ VI). Prior art and fences: `ZeroParadox/Ordinal/NormalBand.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open Ordinal Order

universe u

/-! ### § I. The band of a normal function, at the values of its derivative -/

/-- `Statement:` for normal `f`, every seed at or below `deriv f 0` lands at `deriv f 0`. -/
theorem nfp_eq_deriv_zero_of_le {f : Ordinal.{u} → Ordinal.{u}} (hf : Order.IsNormal f)
    {a : Ordinal.{u}} (ha : a ≤ deriv f 0) : nfp f a = deriv f 0 := by
  refine le_antisymm (nfp_le_fp hf.monotone ha (deriv_fp hf 0).le) ?_
  rw [deriv_zero_right]
  exact nfp_monotone hf.monotone zero_le

/-- `Statement:` for normal `f`, `deriv f o < a ≤ deriv f (o + 1)` gives `nfp f a = deriv f (o + 1)`. -/
theorem nfp_eq_deriv_add_one_of_band {f : Ordinal.{u} → Ordinal.{u}} (hf : Order.IsNormal f)
    {o a : Ordinal.{u}} (h1 : deriv f o < a) (h2 : a ≤ deriv f (o + 1)) :
    nfp f a = deriv f (o + 1) := by
  refine le_antisymm (nfp_le_fp hf.monotone h2 (deriv_fp hf _).le) ?_
  rw [deriv_add_one]
  exact nfp_monotone hf.monotone (Order.add_one_le_of_lt h1)

/-- `Statement:` for normal `f` and a limit index `o`, the only seed landing at `deriv f o` is
`deriv f o`. -/
theorem seed_eq_of_nfp_eq_deriv_limit {f : Ordinal.{u} → Ordinal.{u}} (hf : Order.IsNormal f)
    {o s : Ordinal.{u}} (ho : Order.IsSuccLimit o) (h : nfp f s = deriv f o) : s = deriv f o := by
  refine le_antisymm (h ▸ le_nfp f s) (not_lt.mp fun hlt => ?_)
  obtain ⟨p, hp, hsp⟩ := ((isNormal_deriv f).lt_iff_exists_lt ho).mp hlt
  have hfp := nfp_le_fp hf.monotone hsp.le (deriv_fp hf p).le
  rw [h] at hfp
  exact absurd hfp (not_le.mpr (deriv_strictMono f hp))

/-- `Statement:` for normal `f`, the seeds landing at `deriv f 0` are exactly `Set.Iic (deriv f 0)`. -/
theorem cell_zero_eq_Iic {f : Ordinal.{u} → Ordinal.{u}} (hf : Order.IsNormal f) :
    {a | nfp f a = deriv f 0} = Set.Iic (deriv f 0) := by
  ext a
  exact ⟨fun h => (show nfp f a = _ from h) ▸ le_nfp f a, fun h => nfp_eq_deriv_zero_of_le hf h⟩

/-- `Statement:` for normal `f`, the seeds landing at `deriv f (o + 1)` are exactly
`Set.Ioc (deriv f o) (deriv f (o + 1))`. -/
theorem cell_add_one_eq_Ioc {f : Ordinal.{u} → Ordinal.{u}} (hf : Order.IsNormal f)
    (o : Ordinal.{u}) :
    {a | nfp f a = deriv f (o + 1)} = Set.Ioc (deriv f o) (deriv f (o + 1)) := by
  ext a
  refine ⟨fun h => ⟨?_, (show nfp f a = _ from h) ▸ le_nfp f a⟩,
    fun h => nfp_eq_deriv_add_one_of_band hf h.1 h.2⟩
  by_contra hle
  have hfp := nfp_le_fp hf.monotone (not_lt.mp hle) (deriv_fp hf o).le
  rw [show nfp f a = _ from h] at hfp
  exact absurd hfp (not_le.mpr (deriv_strictMono f (Order.lt_add_one_iff.2 le_rfl)))

/-- `Statement:` for normal `f` and a limit index `o`, the seeds landing at `deriv f o` are
exactly `{deriv f o}`. -/
theorem cell_limit_eq_singleton {f : Ordinal.{u} → Ordinal.{u}} (hf : Order.IsNormal f)
    {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) :
    {a | nfp f a = deriv f o} = {deriv f o} := by
  ext s
  refine ⟨fun h => seed_eq_of_nfp_eq_deriv_limit hf ho h, ?_⟩
  rintro rfl
  exact nfp_eq_self (deriv_fp hf o)

/-- `Statement:` for normal `f`, every seed lands at `deriv f o` for exactly one index `o`. -/
theorem exists_unique_nfp_eq_deriv {f : Ordinal.{u} → Ordinal.{u}} (hf : Order.IsNormal f)
    (a : Ordinal.{u}) : ∃! o, nfp f a = deriv f o := by
  obtain ⟨o, ho⟩ := (le_iff_deriv hf).1 (nfp_fp hf a).le
  exact ⟨o, ho.symm, fun o' h' => (deriv_strictMono f).injective (h'.symm.trans ho.symm)⟩

-- `Statement:` at `f = ω ^ ·` the successor band is the ε-number band (`Ordinal.epsilon_eq_deriv`).
example (o s : Ordinal.{u}) (h1 : ε_ o < s) (h2 : s ≤ ε_ (o + 1)) :
    nfp (fun a => ω ^ a) s = ε_ (o + 1) := by
  rw [epsilon_eq_deriv] at h1 h2 ⊢
  exact nfp_eq_deriv_add_one_of_band (isNormal_opow one_lt_omega0) h1 h2

-- `Statement:` CONTROL, normality is needed: `x ↦ x + 1` is strictly monotone, fixes no point, and
-- its `nfp` from 0 is not fixed by it.
example : StrictMono (fun x : Ordinal.{u} => x + 1) ∧ (∀ x : Ordinal.{u}, x + 1 ≠ x) ∧
    nfp (fun x : Ordinal.{u} => x + 1) 0 + 1 ≠ nfp (fun x : Ordinal.{u} => x + 1) 0 :=
  ⟨fun _ _ h => by simpa using h, fun x => (lt_add_one x).ne', fun h => (lt_add_one _).ne' h⟩

-- `Statement:` CONTROL, continuity at limits is needed: `x ↦ if x < ω then x else x + 1` is strictly
-- monotone, not normal, and its `nfp` from ω is not fixed by it.
example : ∃ g : Ordinal.{u} → Ordinal.{u},
    StrictMono g ∧ ¬ Order.IsNormal g ∧ nfp g ω ≠ g (nfp g ω) := by
  refine ⟨fun x => if x < ω then x else x + 1, ?_⟩
  have hge : ∀ x : Ordinal.{u}, ω ≤ x → (if x < ω then x else x + 1) = x + 1 := fun x hx => by
    simp [not_lt.2 hx]
  have hsm : StrictMono (fun x : Ordinal.{u} => if x < ω then x else x + 1) := by
    intro x y hxy
    by_cases hy : y < ω
    · simp [hxy.trans hy, hy, hxy]
    · by_cases hx : x < ω
      · simp only [hx, hy, ite_true, ite_false]
        exact hxy.trans (lt_add_one y)
      · simp only [hx, hy, ite_false]; simpa using hxy
  have hnofix : ∀ x : Ordinal.{u}, ω ≤ x → (if x < ω then x else x + 1) ≠ x := fun x hx => by
    rw [hge x hx]; exact (lt_add_one x).ne'
  have hω : ω ≤ nfp (fun x : Ordinal.{u} => if x < ω then x else x + 1) ω := le_nfp _ _
  exact ⟨hsm, fun hn => hnofix _ hω (nfp_fp hn ω), fun h => hnofix _ hω h.symm⟩

/-! ### § II. Every Veblen level is a normal function, so the band re-applies on every rung -/

/-- `Statement:` `veblen (β + 1) o < a ≤ veblen (β + 1) (o + 1)` gives
`nfp (veblen β) a = veblen (β + 1) (o + 1)`. -/
theorem nfp_veblen_band (β o a : Ordinal.{u}) (h1 : veblen (β + 1) o < a)
    (h2 : a ≤ veblen (β + 1) (o + 1)) : nfp (veblen β) a = veblen (β + 1) (o + 1) := by
  rw [veblen_add_one] at h1 h2 ⊢
  exact nfp_eq_deriv_add_one_of_band (isNormal_veblen β) h1 h2

-- `Statement:` one rung up, the epsilon function's band between consecutive values of `veblen 2`.
example (o a : Ordinal.{u}) (h1 : veblen 2 o < a) (h2 : a ≤ veblen 2 (o + 1)) :
    nfp (fun x => ε_ x) a = veblen 2 (o + 1) := by
  have := nfp_veblen_band 1 o a (by rw [one_add_one_eq_two]; exact h1)
    (by rw [one_add_one_eq_two]; exact h2)
  rw [one_add_one_eq_two] at this
  exact this

-- `Statement:` and its first cell: every seed at or below `veblen 2 0` lands at `veblen 2 0`.
example (a : Ordinal.{u}) (ha : a ≤ veblen 2 0) : nfp (fun x => ε_ x) a = veblen 2 0 := by
  have h := nfp_eq_deriv_zero_of_le (isNormal_veblen 1) (a := a)
    (by rw [← veblen_add_one, one_add_one_eq_two]; exact ha)
  rw [← veblen_add_one, one_add_one_eq_two] at h
  exact h

-- `Statement:` the diagonal `x ↦ veblen x 0`, normal (`Ordinal.isNormal_veblen_zero`), has its band
-- between consecutive values of `Ordinal.gamma`.
example (o a : Ordinal.{u}) (h1 : Γ_ o < a) (h2 : a ≤ Γ_ (o + 1)) :
    nfp (fun x => veblen x 0) a = Γ_ (o + 1) :=
  nfp_eq_deriv_add_one_of_band isNormal_veblen_zero h1 h2

/-! ### § III. A family of maps indexed by a base: the sandwich -/

/-- `Statement:` for monotone `g ≤ h` pointwise, if `g` climbs from `a` to at least `q`, `a ≤ q`, and
`h q ≤ q`, then `nfp h a = q`. -/
theorem nfp_eq_of_sandwich {g h : Ordinal.{u} → Ordinal.{u}} (hg : Monotone g) (hh : Monotone h)
    (hgh : ∀ x, g x ≤ h x) {a q : Ordinal.{u}} (hq : q ≤ nfp g a) (haq : a ≤ q)
    (hfix : h q ≤ q) : nfp h a = q :=
  le_antisymm (nfp_le_fp hh haq hfix)
    (hq.trans (nfp_le fun n => (hg.iterate_le_of_le hgh n a).trans (iterate_le_nfp h a n)))

-- `Statement:` CONTROL, the premise `h q ≤ q` is needed: `g = ω ^ ·`, `h = ε₀ ^ ·`, `q = ε₀`, `a = 0`
-- meet every other premise, and `nfp (ε₀ ^ ·) 0 ≠ ε₀`.
example : (∀ x : Ordinal.{u}, ω ^ x ≤ ε₀ ^ x) ∧ ε₀ ≤ nfp (fun x : Ordinal.{u} => ω ^ x) 0 ∧
    nfp (fun x : Ordinal.{u} => ε₀ ^ x) 0 ≠ ε₀ := by
  have h1 : (1 : Ordinal.{u}) < ε₀ := one_lt_omega0.trans (omega0_lt_epsilon 0)
  have hit : (fun x : Ordinal.{u} => ε₀ ^ x)^[3] 0 = ε₀ ^ ε₀ := by
    simp [Function.iterate_succ_apply']
  refine ⟨fun x => opow_le_opow_left x (omega0_lt_epsilon 0).le, epsilon_zero_eq_nfp.le, ?_⟩
  refine ne_of_gt ?_
  calc (ε₀ : Ordinal.{u}) = ε₀ ^ (1 : Ordinal.{u}) := (opow_one _).symm
    _ < ε₀ ^ ε₀ := (opow_lt_opow_iff_right h1).2 h1
    _ = _ := hit.symm
    _ ≤ _ := iterate_le_nfp _ _ 3

/-- `Statement:` for `op` monotone in each argument, if the floor base `p` climbs from `a` to at least
`q` and `op c q ≤ q` for every `c < q`, then every base `b` with `p ≤ b < q` has `nfp (op b) a = q`
for `a ≤ q`. -/
theorem nfp_op_band (op : Ordinal.{u} → Ordinal.{u} → Ordinal.{u})
    (hR : ∀ b, Monotone (op b)) (hL : ∀ x, Monotone (fun b => op b x))
    {p q a b : Ordinal.{u}} (hq : q ≤ nfp (op p) a) (habs : ∀ c < q, op c q ≤ q)
    (hpb : p ≤ b) (hbq : b < q) (haq : a ≤ q) : nfp (op b) a = q :=
  nfp_eq_of_sandwich (hR p) (hR b) (fun x => hL x hpb) hq haq (habs b hbq)

/-- `Statement:` addition: `ω ^ α ≤ b < ω ^ (α + 1)` and `a ≤ ω ^ (α + 1)` give
`nfp (b + ·) a = ω ^ (α + 1)`. -/
theorem band_add (α b a : Ordinal.{u}) (h1 : ω ^ α ≤ b) (h2 : b < ω ^ (α + 1))
    (ha : a ≤ ω ^ (α + 1)) : nfp (fun x => b + x) a = ω ^ (α + 1) := by
  refine nfp_op_band (· + ·) (fun b x y hxy => by simp only; gcongr)
    (fun x c d hcd => by simp only; gcongr) ?_ (fun c hc => (add_omega0_opow hc).le) h1 h2 ha
  calc ω ^ (α + 1) = ω ^ α * ω := by rw [opow_add, opow_one]
    _ = nfp (fun x => ω ^ α + x) 0 := (nfp_add_zero _).symm
    _ ≤ _ := nfp_monotone (isNormal_add_right _).monotone zero_le

-- `Statement:` CONTROL, the base `ω ^ (α + 1)` at the top of the band lands above it, at
-- `ω ^ (α + 1) * ω` (`Ordinal.nfp_add_zero`).
example (α : Ordinal.{u}) : nfp (fun x => ω ^ (α + 1) + x) 0 ≠ ω ^ (α + 1) := by
  rw [nfp_add_zero]
  exact (lt_mul_of_one_lt_right (opow_pos _ omega0_pos) one_lt_omega0).ne'

/-- `Statement:` multiplication: `ω ^ ω ^ α ≤ b < ω ^ ω ^ (α + 1)` and `0 < a ≤ ω ^ ω ^ (α + 1)` give
`nfp (b * ·) a = ω ^ ω ^ (α + 1)`. -/
theorem band_mul (α b a : Ordinal.{u}) (h1 : ω ^ ω ^ α ≤ b) (h2 : b < ω ^ ω ^ (α + 1))
    (ha0 : 0 < a) (ha : a ≤ ω ^ ω ^ (α + 1)) : nfp (fun x => b * x) a = ω ^ ω ^ (α + 1) := by
  have hp0 : 0 < ω ^ ω ^ α := opow_pos _ omega0_pos
  have hb0 : 0 < b := hp0.trans_le h1
  refine nfp_eq_of_sandwich (isNormal_mul_right hp0).monotone (isNormal_mul_right hb0).monotone
    (fun x => by gcongr) ?_ ha (mul_omega0_opow_opow hb0 h2).le
  calc ω ^ ω ^ (α + 1) = (ω ^ ω ^ α) ^ ω := by rw [← opow_mul, opow_add, opow_one]
    _ = nfp (fun x => ω ^ ω ^ α * x) 1 := (nfp_mul_one hp0).symm
    _ ≤ _ := nfp_monotone (isNormal_mul_right hp0).monotone (Order.one_le_iff_pos.2 ha0)

-- `Statement:` CONTROL, the seed 0 is outside `0 < a`: every `b * ·` fixes 0 (`Ordinal.nfp_mul_zero`).
example (α b : Ordinal.{u}) : nfp (fun x => b * x) 0 ≠ ω ^ ω ^ (α + 1) := by
  rw [nfp_mul_zero]; exact (opow_pos _ omega0_pos).ne

/-! ### § III-b. Adjoints of `b + ·` and of doubling -/

/-- `Statement:` for `b ≠ 0`, `b + ·` has no upper adjoint: it moves ⊥ of `Ordinal`
(`no_upper_adjoint_of_moves_bot`). -/
theorem add_no_upper_adjoint {b : Ordinal.{u}} (hb : b ≠ 0) :
    ¬ ∃ g : Ordinal.{u} → Ordinal.{u}, GaloisConnection (fun x => b + x) g :=
  no_upper_adjoint_of_moves_bot (by simpa using hb)

-- `Statement:` Mathlib, `· - b` is the lower adjoint of `b + ·` (`Ordinal.sub_le`).
example (b : Ordinal.{u}) : GaloisConnection (fun a => a - b) (fun x => b + x) :=
  fun _ _ => Ordinal.sub_le

-- `Statement:` Mathlib, `· / 2` is the upper adjoint of `2 * ·` (`Ordinal.mul_div_gc`).
example : GaloisConnection (fun x : Ordinal.{u} => 2 * x) (· / 2) := Ordinal.mul_div_gc two_ne_zero

/-- `Statement:` `2 * ·` has the lower adjoint `y ↦ sInf {x | y ≤ 2 * x}`
(`exists_lower_adjoint_of_wellFoundedLT`). -/
theorem two_mul_lower_gc :
    GaloisConnection (fun y => sInf {x | y ≤ 2 * x}) (fun x : Ordinal.{u} => 2 * x) :=
  exists_lower_adjoint_of_wellFoundedLT (fun _ _ h => by gcongr)
    fun y => ⟨y, Ordinal.le_mul_right y (by norm_num)⟩

/-- `Statement:` `· * 2` has the lower adjoint `y ↦ sInf {x | y ≤ x * 2}`
(`exists_lower_adjoint_of_wellFoundedLT`). -/
theorem mul_two_lower_gc :
    GaloisConnection (fun y => sInf {x | y ≤ x * 2}) (fun x : Ordinal.{u} => x * 2) :=
  exists_lower_adjoint_of_wellFoundedLT (fun _ _ h => by gcongr)
    fun y => ⟨y, Ordinal.le_mul_left y (by norm_num)⟩

/-! ### § IV. The derivative keeps the operation kind -/

-- `Statement:` Mathlib, `deriv (c + ·) = (c * ω + ·)` (`Ordinal.deriv_add_eq_mul_omega0_add`).
example (c : Ordinal.{u}) : deriv (fun x => c + x) = fun x => c * ω + x :=
  funext (deriv_add_eq_mul_omega0_add c)
-- `Statement:` Mathlib, `deriv (c * ·) = (c ^ ω * ·)` for `0 < c` (`Ordinal.deriv_mul_eq_opow_omega0_mul`).
example {c : Ordinal.{u}} (hc : 0 < c) : deriv (fun x => c * x) = fun x => c ^ ω * x :=
  funext (deriv_mul_eq_opow_omega0_mul hc)

/-- `Statement:` `n` derivative steps from `1 + ·` give `ω ^ n + ·`. -/
theorem deriv_iterate_one_add (n : ℕ) :
    deriv^[n] (fun x : Ordinal.{u} => 1 + x) = fun x => ω ^ (n : Ordinal.{u}) + x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, funext (deriv_add_eq_mul_omega0_add _), Nat.cast_succ,
      opow_add, opow_one]

/-- `Statement:` `ω ^ ·` is no translation `c + ·`. -/
theorem opow_ne_add (c : Ordinal.{u}) : (fun x : Ordinal.{u} => ω ^ x) ≠ fun x => c + x := by
  intro h
  have h0 := congrFun h 0
  have hω := congrFun h ω
  simp only [opow_zero, add_zero] at h0 hω
  subst h0
  rw [one_add_omega0] at hω
  have : ω < ω ^ ω := by
    simpa using (opow_lt_opow_iff_right one_lt_omega0).2 one_lt_omega0
  exact this.ne' hω

/-- `Statement:` `ω ^ ·` is no dilation `c * ·`. -/
theorem opow_ne_mul (c : Ordinal.{u}) : (fun x : Ordinal.{u} => ω ^ x) ≠ fun x => c * x := by
  intro h
  have h0 := congrFun h 0
  simp at h0

-- `Statement:` Mathlib, `nfp` moves between kinds: from 0 the translation `b + ·` lands at `b * ω`
-- (`Ordinal.nfp_add_zero`), and from 1 the dilation `b * ·`, `0 < b`, at `b ^ ω` (`Ordinal.nfp_mul_one`).
example (b : Ordinal.{u}) : nfp (fun x => b + x) 0 = b * ω := nfp_add_zero b
example {b : Ordinal.{u}} (hb : 0 < b) : nfp (fun x => b * x) 1 = b ^ ω := nfp_mul_one hb

/-! ### § V. Closure is Mathlib's; finite derivative steps stop below level ω, closure from below stops at Γ₀ -/

#check @Ordinal.isNormal_deriv        -- Statement: the derivative of any map is normal
#check @Order.IsNormal.comp           -- Statement: normal maps compose
#check @Ordinal.isNormal_derivFamily  -- Statement: the common-fixed-point enumeration of a small family is normal
#check @Ordinal.isNormal_veblenWith   -- Statement: every Veblen level from a normal start is normal
#check @Ordinal.veblenWith_add_one    -- Statement: level `o + 1` is the derivative of level `o`, from any normal start
#check @Ordinal.isNormal_veblen_zero  -- Statement: the diagonal `x ↦ veblen x 0` is normal
#check @Ordinal.isNormal_gamma        -- Statement: its derivative `Ordinal.gamma` is normal
-- `Statement:` Mathlib, level ω is the common-fixed-point enumeration of every lower level.
example : veblen (ω : Ordinal.{u}) = derivFamily fun x : Set.Iio (ω : Ordinal.{u}) => veblen x.1 :=
  veblen_of_ne_zero omega0_ne_zero

/-- `Statement:` `n` derivative steps from `ω ^ ·` give `veblen n`. -/
theorem veblen_natCast_eq_deriv_iterate (n : ℕ) :
    veblen (n : Ordinal.{u}) = deriv^[n] (fun a => ω ^ a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, Nat.cast_succ, veblen_add_one]

/-- `Statement:` `veblen ω` is no finite derivative iterate of `ω ^ ·`. -/
theorem veblen_omega0_ne_deriv_iterate (n : ℕ) :
    veblen (ω : Ordinal.{u}) ≠ deriv^[n] (fun a => ω ^ a) := by
  rw [← veblen_natCast_eq_deriv_iterate]
  intro h
  have := congrFun h 0
  rw [veblen_zero_inj] at this
  exact (natCast_lt_omega0 n).ne' this

/-- `Statement:` the diagonal `x ↦ veblen x 0` is no level `veblen o`. -/
theorem diagonal_ne_veblen (o : Ordinal.{u}) : (fun x => veblen x 0) ≠ veblen o := by
  intro h
  have h0 : veblen 0 0 = veblen o 0 := congrFun h 0
  have ho : o = 0 := (veblen_zero_inj.1 h0).symm
  subst ho
  have h1 : veblen 1 0 = veblen 0 1 := congrFun h 1
  rw [veblen_zero_apply, opow_one] at h1
  exact (omega0_lt_epsilon 0).ne' h1

/-- `Statement:` every `Γ_ o` is principal under `veblen`: `a, b < Γ_ o` give `veblen a b < Γ_ o`. -/
theorem isPrincipal_veblen_gamma (o : Ordinal.{u}) : IsPrincipal veblen (Γ_ o) := by
  intro a b ha hb
  calc veblen a b < veblen a (Γ_ o) := veblen_lt_veblen_iff_right.2 hb
    _ = Γ_ o := by
      conv_lhs => rw [← veblen_gamma_zero o]
      rw [veblen_veblen_of_lt ha]
      exact veblen_gamma_zero o

-- `Statement:` at `o = 0`: arguments below Γ₀ give values below Γ₀.
example {a b : Ordinal.{u}} (ha : a < Γ₀) (hb : b < Γ₀) : veblen a b < Γ₀ :=
  isPrincipal_veblen_gamma 0 ha hb

-- `Statement:` CONTROL, a fixed point of a single level is not enough: ε₀ is not principal under
-- `veblen`, since `veblen 1 0 = ε₀` with `1, 0 < ε₀`.
example : ¬ IsPrincipal veblen (ε₀ : Ordinal.{u}) := fun h =>
  (lt_irrefl (ε₀ : Ordinal.{u})) (h (one_lt_omega0.trans (omega0_lt_epsilon 0)) (epsilon_pos 0))

/-- `Statement:` Γ₀ is at or below every positive ordinal principal under `veblen`. -/
theorem gamma_zero_le_of_isPrincipal_veblen {c : Ordinal.{u}} (hc : 0 < c)
    (hcl : IsPrincipal veblen c) : Γ₀ ≤ c := by
  rw [gamma_zero_eq_nfp]
  refine nfp_le fun n => ?_
  have : ∀ n : ℕ, (fun a => veblen a 0)^[n] 0 < c := by
    intro n
    induction n with
    | zero => simpa using hc
    | succ n ih => rw [Function.iterate_succ_apply']; exact hcl ih hc
  exact (this n).le

-- `Statement:` CONTROL, `0 < c` is needed: 0 is vacuously principal under `veblen`, and `Γ₀ ≤ 0` fails.
example : IsPrincipal veblen (0 : Ordinal.{u}) ∧ ¬ (Γ₀ : Ordinal.{u}) ≤ 0 :=
  ⟨fun _ _ ha _ => absurd ha (not_lt.2 zero_le), not_le.2 gamma_pos⟩

/-! ### § VI. Generation by a countable term language misses a Veblen level below ω₁ -/

-- Reading: standard name: a cardinality argument; countably many terms denote countably many maps, and
--   the levels `veblen o`, `o < ω₁`, are uncountably many distinct maps.

universe v

/-- `Statement:` terms with atoms indexed by `ι`, unary rules by `κ`, binary rules by `μ`. -/
inductive OpTerm (ι κ μ : Type v) where
  | atom : ι → OpTerm ι κ μ
  | un : κ → OpTerm ι κ μ → OpTerm ι κ μ
  | bin : μ → OpTerm ι κ μ → OpTerm ι κ μ → OpTerm ι κ μ
  deriving Countable

variable {ι κ μ : Type v}

/-- `Statement:` a term evaluated to a map on `Ordinal`, given a basis `b` and rules `s`, `c`. -/
def OpTerm.eval (b : ι → Ordinal.{u} → Ordinal.{u})
    (s : κ → (Ordinal.{u} → Ordinal.{u}) → Ordinal.{u} → Ordinal.{u})
    (c : μ → (Ordinal.{u} → Ordinal.{u}) → (Ordinal.{u} → Ordinal.{u}) → Ordinal.{u} → Ordinal.{u}) :
    OpTerm ι κ μ → Ordinal.{u} → Ordinal.{u}
  | .atom i => b i
  | .un k t => s k (eval b s c t)
  | .bin m t t' => c m (eval b s c t) (eval b s c t')

/-- `Statement:` `o ↦ veblen o` is injective (from `Ordinal.veblen_zero_inj` at the argument 0). -/
theorem veblen_level_injective :
    Function.Injective (veblen : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}) :=
  fun _ _ h => veblen_zero_inj.1 (congrFun h 0)

/-- `Statement:` `Set.Iio ω₁` is not countable. -/
theorem not_countable_Iio_omega_one : ¬ (Set.Iio (ω₁ : Ordinal.{u})).Countable := by
  intro h
  have h1 := Cardinal.le_aleph0_iff_set_countable.2 h
  rw [Cardinal.mk_Iio_ordinal, ← Cardinal.ord_aleph, Cardinal.card_ord,
    Cardinal.lift_le_aleph0] at h1
  exact absurd h1 (not_le.2 Cardinal.aleph0_lt_aleph_one)

/-- `Statement:` a countable set of maps on `Ordinal` omits `veblen o` for some `o < ω₁`. -/
theorem exists_lt_omega_one_veblen_not_mem {S : Set (Ordinal.{u} → Ordinal.{u})}
    (hS : S.Countable) : ∃ o < (ω₁ : Ordinal.{u}), veblen o ∉ S := by
  by_contra h
  push Not at h
  exact not_countable_Iio_omega_one
    ((hS.preimage veblen_level_injective).mono fun o ho => h o ho)

/-- `Statement:` for countable `ι`, `κ`, `μ`, some `o < ω₁` has `veblen o` the value of no term. -/
theorem exists_level_not_generated [Countable ι] [Countable κ] [Countable μ]
    (b : ι → Ordinal.{u} → Ordinal.{u})
    (s : κ → (Ordinal.{u} → Ordinal.{u}) → Ordinal.{u} → Ordinal.{u})
    (c : μ → (Ordinal.{u} → Ordinal.{u}) → (Ordinal.{u} → Ordinal.{u}) → Ordinal.{u} → Ordinal.{u}) :
    ∃ o < (ω₁ : Ordinal.{u}), ∀ t : OpTerm ι κ μ, OpTerm.eval b s c t ≠ veblen o := by
  obtain ⟨o, ho, hn⟩ := exists_lt_omega_one_veblen_not_mem (Set.countable_range (OpTerm.eval b s c))
  exact ⟨o, ho, fun t ht => hn ⟨t, ht⟩⟩

/-- `Statement:` every `Small.{u}` set of maps on `Ordinal.{u}` omits some level `veblen o`. -/
theorem exists_veblen_not_mem_of_small (S : Set (Ordinal.{u} → Ordinal.{u})) [Small.{u} S] :
    ∃ o, veblen o ∉ S := by
  by_contra h
  push Not at h
  refine not_injective_of_ordinal (fun o => equivShrink S ⟨veblen o, h o⟩) ?_
  intro a a' haa
  exact veblen_level_injective (congrArg Subtype.val ((equivShrink S).injective haa))

/-- `Statement:` the set of term values is closed under every unary rule. -/
theorem generated_closed_un (b : ι → Ordinal.{u} → Ordinal.{u})
    (s : κ → (Ordinal.{u} → Ordinal.{u}) → Ordinal.{u} → Ordinal.{u})
    (c : μ → (Ordinal.{u} → Ordinal.{u}) → (Ordinal.{u} → Ordinal.{u}) → Ordinal.{u} → Ordinal.{u})
    (k : κ) {f : Ordinal.{u} → Ordinal.{u}} (hf : f ∈ Set.range (OpTerm.eval b s c)) :
    s k f ∈ Set.range (OpTerm.eval b s c) := by
  obtain ⟨t, rfl⟩ := hf
  exact ⟨.un k t, rfl⟩

/-- `Statement:` the normal maps are closed under `deriv` and composition, and for countable `ι`, `κ`,
`μ` some normal map is the value of no term. -/
theorem normal_closed_not_countably_generated [Countable ι] [Countable κ] [Countable μ]
    (b : ι → Ordinal.{u} → Ordinal.{u})
    (s : κ → (Ordinal.{u} → Ordinal.{u}) → Ordinal.{u} → Ordinal.{u})
    (c : μ → (Ordinal.{u} → Ordinal.{u}) → (Ordinal.{u} → Ordinal.{u}) → Ordinal.{u} → Ordinal.{u}) :
    (∀ f : Ordinal.{u} → Ordinal.{u}, IsNormal (deriv f)) ∧
    (∀ f g : Ordinal.{u} → Ordinal.{u}, IsNormal f → IsNormal g → IsNormal (g ∘ f)) ∧
    ∃ f : Ordinal.{u} → Ordinal.{u}, IsNormal f ∧ f ∉ Set.range (OpTerm.eval b s c) := by
  obtain ⟨o, -, hn⟩ := exists_level_not_generated b s c
  exact ⟨isNormal_deriv, fun _ _ hf hg => hg.comp hf, veblen o, isNormal_veblen o,
    fun ⟨t, ht⟩ => hn t ht⟩

/-- `Statement:` the unary rules `s` with `deriv` adjoined as the rule `none`. -/
noncomputable def withDeriv (s : κ → (Ordinal.{u} → Ordinal.{u}) → Ordinal.{u} → Ordinal.{u}) :
    Option κ → (Ordinal.{u} → Ordinal.{u}) → Ordinal.{u} → Ordinal.{u}
  | none => deriv
  | some k => s k

/-- `Statement:` with `deriv` adjoined and basis containing `ω ^ ·`, the terms reach `veblen n` for every
`n : ℕ`, and for countable `ι`, `κ`, `μ` some `o < ω₁` has `veblen o` the value of no term. -/
theorem finite_levels_and_miss [Countable ι] [Countable κ] [Countable μ]
    (b : ι → Ordinal.{u} → Ordinal.{u})
    (s : κ → (Ordinal.{u} → Ordinal.{u}) → Ordinal.{u} → Ordinal.{u})
    (c : μ → (Ordinal.{u} → Ordinal.{u}) → (Ordinal.{u} → Ordinal.{u}) → Ordinal.{u} → Ordinal.{u})
    (i₀ : ι) (hb : b i₀ = fun a => ω ^ a) :
    (∀ n : ℕ, veblen (n : Ordinal.{u}) ∈ Set.range (OpTerm.eval b (withDeriv s) c)) ∧
      ∃ o < (ω₁ : Ordinal.{u}), ∀ t, OpTerm.eval b (withDeriv s) c t ≠ veblen o := by
  refine ⟨fun n => ?_, exists_level_not_generated b (withDeriv s) c⟩
  induction n with
  | zero => exact ⟨.atom i₀, by simp [OpTerm.eval, hb, veblen_zero]⟩
  | succ n ih =>
    rw [Nat.cast_succ, veblen_add_one]
    exact generated_closed_un b (withDeriv s) c none ih

-- `Statement:` CONTROL, countability of the atom index is load-bearing: atoms indexed by `Ordinal`
-- reach every level, and `Ordinal` is not countable.
example : (∀ o : Ordinal.{u}, veblen o ∈ Set.range (OpTerm.eval (κ := PEmpty.{u + 2})
      (μ := PEmpty.{u + 2}) (fun o : Ordinal.{u} => veblen o) PEmpty.elim PEmpty.elim)) ∧
    ¬ Countable Ordinal.{u} :=
  ⟨fun o => ⟨.atom o, rfl⟩, not_countable⟩

-- `Statement:` CONTROL, the identity is normal and is its own derivative, a member of the closure.
example : IsNormal (id : Ordinal.{u} → Ordinal.{u}) ∧ deriv (id : Ordinal.{u} → Ordinal.{u}) = id :=
  ⟨IsNormal.id, ((isNormal_deriv _).ext_iff .id).2 (by simp [nfp_id])⟩

end ZeroParadox

/-! ## Axiom Purity Check -/

section PurityCheck
open ZeroParadox
#print axioms nfp_eq_deriv_zero_of_le
#print axioms nfp_eq_deriv_add_one_of_band
#print axioms seed_eq_of_nfp_eq_deriv_limit
#print axioms cell_zero_eq_Iic
#print axioms cell_add_one_eq_Ioc
#print axioms cell_limit_eq_singleton
#print axioms exists_unique_nfp_eq_deriv
#print axioms nfp_veblen_band
#print axioms nfp_eq_of_sandwich
#print axioms nfp_op_band
#print axioms band_add
#print axioms band_mul
#print axioms add_no_upper_adjoint
#print axioms two_mul_lower_gc
#print axioms mul_two_lower_gc
#print axioms deriv_iterate_one_add
#print axioms opow_ne_add
#print axioms opow_ne_mul
#print axioms veblen_natCast_eq_deriv_iterate
#print axioms veblen_omega0_ne_deriv_iterate
#print axioms diagonal_ne_veblen
#print axioms isPrincipal_veblen_gamma
#print axioms gamma_zero_le_of_isPrincipal_veblen
#print axioms OpTerm
#print axioms OpTerm.eval
#print axioms veblen_level_injective
#print axioms not_countable_Iio_omega_one
#print axioms exists_lt_omega_one_veblen_not_mem
#print axioms exists_level_not_generated
#print axioms exists_veblen_not_mem_of_small
#print axioms generated_closed_un
#print axioms normal_closed_not_countably_generated
#print axioms withDeriv
#print axioms finite_levels_and_miss
end PurityCheck
