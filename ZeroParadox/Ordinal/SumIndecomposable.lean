-- the condition "`a + b = p` only if `a = p` or `b = p`" on a point `p` of an additive structure; where it holds (`WithZero R` at the new zero, ℕ, `Ordinal`, `WithTop Ordinal`) and controls; what each such point of `WithTop Ordinal` absorbs; the ordinals `b` that absorb every smaller ordinal on the left, and those fixed by every self-homeomorphism of `[0, b]`.
import ZeroParadox.Algebra.TwoZeros
import ZeroParadox.Ordinal.Epsilon0LeastFP
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Ordinal.Topology
import Mathlib.Topology.CantorBendixson
import Mathlib.Topology.Order.SuccPred

/-!
# Points that no sum of other elements reaches

## Engineer's Take

A companion to `ZeroParadox/Ordinal/Epsilon0LeastFP.lean`. See the Engineer's Take there.

---

## Formal Overview (AI-assisted)

The published names are "+-indecomposable" and "irreducible". Credits and search: `SumIndecomposable.md`.
-/

set_option maxHeartbeats 400000

open Set Order Topology Ordinal Filter CantorBendixson

namespace ZeroParadox.SumIndecomposable

universe u

/-! ## § I. The condition -/

/-- `Statement:` `a + b = p` only if `a = p` or `b = p`. -/
def IsSumIndecomposable {M : Type*} [Add M] (p : M) : Prop := ∀ a b, a + b = p → a = p ∨ b = p

/-- `Statement:` the condition at `p` iff the elements other than `p` are closed under addition. -/
theorem iff_others_closed {M : Type*} [Add M] (p : M) :
    IsSumIndecomposable p ↔ ∀ a b, a ≠ p → b ≠ p → a + b ≠ p :=
  forall₂_congr fun a b => by tauto

/-- `Statement:` at the identity `0` of `M` the condition says that `0` is not entered again by adding
    (`Reentered`, `ZeroParadox/Algebra/TwoZeros.lean`). -/
theorem zero_iff_not_reentered (M : Type*) [AddZeroClass M] :
    IsSumIndecomposable (0 : M) ↔ ¬ TwoZeros.Reentered M := by
  constructor
  · rintro h ⟨a, b, ha, e⟩
    rcases h a b e with h | rfl
    · exact ha h
    · exact ha (by rwa [add_zero] at e)
  · exact fun h a b e => .inl (by_contra fun ha => h ⟨a, b, ha, e⟩)

/-! ## § II. Where it holds -/

/-- `Statement:` it holds at the new zero of `WithZero R`. -/
theorem withZero_zero {R : Type*} [Add R] : IsSumIndecomposable (0 : WithZero R) :=
  fun a b h => .inl ((TwoZeros.add_eq_zero_iff a b).1 h).1

/-- `Statement:` in ℕ it holds exactly at 0 and 1. -/
theorem nat_iff (n : ℕ) : IsSumIndecomposable n ↔ n = 0 ∨ n = 1 := by
  refine ⟨fun h => ?_, fun h a b e => by omega⟩
  by_contra hn
  rcases h 1 (n - 1) (by omega) with h | h <;> omega

/-- `Statement:` on `Ordinal` the condition is Mathlib's `IsPrincipal (· + ·)`. -/
theorem ordinal_iff_isPrincipal (p : Ordinal.{u}) :
    IsSumIndecomposable p ↔ IsPrincipal (· + ·) p := by
  rw [isPrincipal_add_iff_add_lt_ne_self]
  refine ⟨fun h b hb c hc e => (h b c e).elim hb.ne hc.ne, fun h a b e => ?_⟩
  by_contra! hn
  exact h a (lt_of_le_of_ne (e ▸ le_self_add) hn.1) b (lt_of_le_of_ne (e ▸ le_add_self) hn.2) e

/-- `Statement:` on `Ordinal` it holds exactly at 0 and the powers of ω. -/
theorem ordinal_iff (p : Ordinal.{u}) :
    IsSumIndecomposable p ↔ p = 0 ∨ ∃ c : Ordinal.{u}, ω ^ c = p :=
  (ordinal_iff_isPrincipal p).trans isPrincipal_add_iff_zero_or_omega0_opow

-- Statement: 1, ω and ε₀ of `Ordinal` are the powers `ω ^ 0`, `ω ^ 1` and `ω ^ ε₀`.
example : ω ^ (0 : Ordinal.{u}) = 1 ∧ ω ^ (1 : Ordinal.{u}) = ω ∧ ω ^ (ε_ 0 : Ordinal.{u}) = ε_ 0 :=
  ⟨opow_zero _, opow_one _, omega0_opow_epsilon 0⟩

/-- `Statement:` for any addition on `M`, it holds at `⊤` of `WithTop M`. -/
theorem withTop_top {M : Type*} [Add M] : IsSumIndecomposable (⊤ : WithTop M) :=
  fun _ _ h => WithTop.add_eq_top.1 h

/-- `Statement:` for any addition on `M`, it holds at `p : M` seen in `WithTop M` iff it holds at `p` in `M`. -/
theorem withTop_coe_iff {M : Type*} [Add M] (p : M) :
    IsSumIndecomposable (p : WithTop M) ↔ IsSumIndecomposable p := by
  constructor
  · intro h a b e
    exact (h a b (by rw [← WithTop.coe_add, e])).imp WithTop.coe_inj.1 WithTop.coe_inj.1
  · intro h a b e
    obtain ⟨a', b', rfl, rfl, e'⟩ := WithTop.add_eq_coe.1 e
    exact (h a' b' e').imp (congrArg _) (congrArg _)

/-- `Statement:` in `WithTop Ordinal` it holds exactly at 0, the powers of ω, and `⊤`. -/
theorem withTop_ordinal_iff (p : WithTop Ordinal.{u}) :
    IsSumIndecomposable p ↔ p = 0 ∨ (∃ c : Ordinal.{u}, ((ω ^ c : Ordinal.{u}) : WithTop Ordinal) = p) ∨ p = ⊤ := by
  induction p using WithTop.recTopCoe with
  | top => exact ⟨fun _ => .inr (.inr rfl), fun _ => withTop_top⟩
  | coe p => simp [withTop_coe_iff, ordinal_iff]

/-! ## § III. Controls -/

/-- `Statement:` CONTROL: in an additive group it holds at `p` iff every element is `p` or `0`. -/
theorem addGroup_iff {G : Type*} [AddGroup G] (p : G) : IsSumIndecomposable p ↔ ∀ z : G, z = p ∨ z = 0 := by
  refine ⟨fun h z => (h z (-z + p) (by simp)).imp_right fun e => by simpa using e, fun h a b e => ?_⟩
  exact (h a).imp_right fun ha => by simpa [ha] using e

-- Statement: CONTROL: so in an additive group with three or more elements it holds at no point.
example {G : Type*} [AddGroup G] (h3 : ∀ x y : G, ∃ z, z ≠ x ∧ z ≠ y) (p : G) : ¬ IsSumIndecomposable p :=
  fun h => have ⟨z, hp, h0⟩ := h3 p 0; ((addGroup_iff p).1 h z).elim hp h0
-- Statement: CONTROL: in the group of two elements it holds at 1 and fails at 0.
example : IsSumIndecomposable (1 : ZMod 2) ∧ ¬ IsSumIndecomposable (0 : ZMod 2) := by
  simp only [addGroup_iff]; decide
-- Statement: CONTROL: it fails at 2 of ℕ, at 0 of ℤ, and at 1 of the nonnegative rationals.
example : ¬ IsSumIndecomposable (2 : ℕ) := by simp [nat_iff]
example : ¬ IsSumIndecomposable (0 : ℤ) := fun h => by rcases h 1 (-1) rfl with h | h <;> omega
example : ¬ IsSumIndecomposable (1 : ℚ≥0) := fun h => by
  rcases h (1 / 2) (1 / 2) (by norm_num) with h | h <;> norm_num at h
-- Statement: CONTROL: it holds at the top of `ℕ∞` and fails at the top of `ℕ∞ × ℕ∞`, which is `(⊤, 0) + (0, ⊤)`.
example : IsSumIndecomposable (⊤ : ℕ∞) := withTop_top
example : ¬ IsSumIndecomposable (⊤ : ℕ∞ × ℕ∞) := fun h => by
  rcases h (⊤, 0) (0, ⊤) (by ext <;> simp) with h | h <;> simp [Prod.ext_iff] at h
-- Statement: CONTROL: on `Ordinal` it fails at `ε₀ + ε₀`.
example : ¬ IsSumIndecomposable (ε_ 0 + ε_ 0 : Ordinal.{u}) := fun h => by
  have p : (0 : Ordinal.{u}) < ε_ 0 := epsilon_pos 0
  rcases h _ _ rfl with h | h <;> exact absurd h (by simpa using p.ne')
-- Statement: CONTROL: when addition is `max` of a linear order it holds at every point.
example {L : Type*} [LinearOrder L] (p : L) : @IsSumIndecomposable L ⟨max⟩ p := fun a b h =>
  (max_choice a b).imp (fun e => e.symm.trans h) (fun e => e.symm.trans h)

/-! ## § IV. What each absorbs in `WithTop Ordinal` -/

/-- `Statement:` in `WithTop Ordinal`, `a + ω ^ c = ω ^ c` iff `a < ω ^ c`, for every ordinal `c`. -/
theorem add_opow_eq_iff (c : Ordinal.{u}) (a : WithTop Ordinal.{u}) :
    a + ((ω ^ c : Ordinal.{u}) : WithTop Ordinal) = (ω ^ c : Ordinal.{u}) ↔ a < (ω ^ c : Ordinal.{u}) := by
  induction a using WithTop.recTopCoe with
  | top => simp
  | coe a =>
    rw [← WithTop.coe_add, WithTop.coe_inj, WithTop.coe_lt_coe]
    refine ⟨fun h => lt_of_not_ge fun hn => ?_, (isPrincipal_add_omega0_opow c).add_eq_right⟩
    exact (hn.trans_lt (lt_add_of_pos_right a (opow_pos c omega0_pos))).ne' h

/-- `Statement:` in `WithTop Ordinal`, on the other side an ordinal `p` absorbs only 0: `p + a = p` iff `a = 0`. -/
theorem coe_add_eq_iff (p : Ordinal.{u}) (a : WithTop Ordinal.{u}) :
    (p : WithTop Ordinal) + a = p ↔ a = 0 := by
  induction a using WithTop.recTopCoe with
  | top => simp
  | coe a => rw [← WithTop.coe_add, WithTop.coe_inj, add_eq_left, WithTop.coe_eq_zero]

-- Statement: in `WithTop Ordinal`, 0 absorbs only itself, and `⊤` absorbs every element on both sides.
example (a : WithTop Ordinal.{u}) : (a + 0 = 0 ↔ a = 0) ∧ a + ⊤ = ⊤ ∧ ⊤ + a = ⊤ := by simp

/-! ## § V. A top added to the ordinals below `b`, and adding -/

/-- `Statement:` the ordinals below `b` with a top added are order isomorphic to `[0, b]`; the top goes to `b`
    (`topIso_top`) and the rest stay (`topIso_coe`). -/
noncomputable def topIso (b : Ordinal.{u}) : WithTop (Iio b) ≃o Iic b :=
  StrictMono.orderIsoOfSurjective
    (fun | ⊤ => ⟨b, self_mem_Iic⟩ | (x : Iio b) => ⟨x.1, le_of_lt (mem_Iio.1 x.2)⟩)
    (fun x y h => by
      induction x using WithTop.recTopCoe with
      | top => exact absurd h not_top_lt
      | coe x =>
        induction y using WithTop.recTopCoe with
        | top => exact x.2
        | coe y => exact (WithTop.coe_lt_coe.1 h : x < y))
    (fun y => (lt_or_eq_of_le y.2).elim (fun h => ⟨((⟨y, h⟩ : Iio b) : WithTop (Iio b)), rfl⟩)
      fun h => ⟨⊤, Subtype.ext h.symm⟩)

/-- `Statement:` the added top goes to the ordinary point `b`. -/
theorem topIso_top (b : Ordinal.{u}) : (topIso b ⊤ : Ordinal) = b := rfl

/-- `Statement:` every ordinal below `b` goes to itself. -/
theorem topIso_coe (b : Ordinal.{u}) (x : Iio b) : (topIso b x : Ordinal) = x := rfl

/-- `Statement:` sums of ordinals below `b` stay below `b` iff `b = 0` or `b` is a power of ω. -/
theorem sums_below_iff (b : Ordinal.{u}) :
    (∀ x < b, ∀ y < b, x + y < b) ↔ b = 0 ∨ ∃ c : Ordinal.{u}, ω ^ c = b :=
  have e : (∀ x < b, ∀ y < b, x + y < b) ↔ IsPrincipal (· + ·) b :=
    ⟨fun h x y hx hy => h x hx y hy, fun h _ hx _ hy => h hx hy⟩
  e.trans isPrincipal_add_iff_zero_or_omega0_opow

/-- `Statement:` `x + b = b` for every `x < b` iff `b = 0` or `b` is a power of ω. -/
theorem absorbs_below_iff (b : Ordinal.{u}) :
    (∀ x < b, x + b = b) ↔ b = 0 ∨ ∃ c : Ordinal.{u}, ω ^ c = b := by
  refine ⟨fun h => (sums_below_iff b).1 fun x hx y hy => ?_, fun h x hx => ?_⟩
  · exact ((add_lt_add_iff_left x).2 hy).trans_eq (h x hx)
  · exact IsPrincipal.add_eq_right (isPrincipal_add_iff_zero_or_omega0_opow.2 h) hx

-- Statement: ε₀ is passed by adding 1 in `Ordinal`; `⊤` of `WithTop Ordinal` is not.
example : (ε_ 0 : Ordinal.{u}) < ε_ 0 + 1 ∧ (⊤ : WithTop Ordinal.{u}) + 1 = ⊤ := by simp

/-! ## § VI. Exchanging two ordinals by a homeomorphism -/

/-- `Statement:` disjoint clopen sets `A`, `B` with `e : A ≃ₜ B` are exchanged by a self-homeomorphism of the whole
    space that follows `e`, is its own inverse, and fixes every other point.
    Adapted from `swap` in DRMacIver/topology-by-example, `lean/TopologyByExample/Theorems/OrdinalRank.lean`,
    copyright 2026 David R. MacIver, Apache-2.0 (`NOTICE`); changed: the last two properties are stated. -/
theorem swap_clopen {X : Type*} [TopologicalSpace X] {A B : Set X} (hA : IsClopen A) (hB : IsClopen B)
    (hd : Disjoint A B) (e : A ≃ₜ B) :
    ∃ f : X ≃ₜ X, (∀ a : A, f a = e a) ∧ Function.Involutive f ∧ ∀ z, z ∉ A → z ∉ B → f z = z := by
  classical
  let f (z : X) : X := if h : z ∈ A then e ⟨z, h⟩ else if h : z ∈ B then e.symm ⟨z, h⟩ else z
  have fA (a : A) : f a = e a := by simp [f]
  have fB (b : B) : f b = e.symm b := by
    have : (b : X) ∉ A := fun h ↦ disjoint_left.mp hd h b.property
    simp [f, this]
  have fC (z : X) (h : z ∉ A) (h' : z ∉ B) : f z = z := by simp [f, h, h']
  have hf : Function.Involutive f := by
    intro z
    by_cases h : z ∈ A
    · rw [show f z = _ from fA ⟨z, h⟩, fB, e.symm_apply_apply]
    by_cases h' : z ∈ B
    · rw [show f z = _ from fB ⟨z, h'⟩, fA, e.apply_symm_apply]
    · rw [fC z h h', fC z h h']
  have hc : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases h : z ∈ A
    · refine (continuousOn_iff_continuous_domRestrict.mpr ?_).continuousAt (hA.isOpen.mem_nhds h)
      exact (continuous_subtype_val.comp e.continuous).congr fun a ↦ (fA a).symm
    by_cases h' : z ∈ B
    · refine (continuousOn_iff_continuous_domRestrict.mpr ?_).continuousAt (hB.isOpen.mem_nhds h')
      exact (continuous_subtype_val.comp e.symm.continuous).congr fun a ↦ (fB a).symm
    · refine continuousAt_id.congr ?_
      filter_upwards [hA.compl.isOpen.mem_nhds h, hB.compl.isOpen.mem_nhds h'] with y h1 h2
      exact (fC y h1 h2).symm
  exact ⟨⟨hf.toPerm f, hc, hc⟩, fA, hf, fC⟩

/-- `Statement:` for `r > 0` and every `a`, a self-homeomorphism of `Ordinal` exchanges `r` and `a + r` and maps
    `[0, a + r]` onto itself. In the proof, for `a + r ≠ r`, the map exchanges `(q, r]` and `(a + q, a + r]`, where
    `a + q = max a r`; this follows `move` in the file named at `swap_clopen`. -/
theorem exchange_add (a r : Ordinal.{u}) (hr : 0 < r) :
    ∃ f : Ordinal.{u} ≃ₜ Ordinal.{u}, f r = a + r ∧ f (a + r) = r ∧ ∀ x, x ≤ a + r ↔ f x ≤ a + r := by
  by_cases hfix : a + r = r
  · exact ⟨.refl _, by simp [hfix], by simp [hfix], fun x ↦ by simp⟩
  obtain ⟨q, hq, hqr⟩ : ∃ q, r ≤ a + q ∧ q < r := by
    rcases lt_or_ge a r with h | h
    · have e : a + (r - a) = r := Ordinal.add_sub_cancel_of_le h.le
      exact ⟨r - a, e.ge, (Ordinal.sub_le_self r a).lt_of_ne fun h' ↦ hfix (by rwa [h'] at e)⟩
    · exact ⟨0, by simpa using h, hr⟩
  have clop (s t : Ordinal.{u}) : IsClopen (Ioc s t) := by
    have o (s : Ordinal.{u}) : IsOpen (Iic s) := by rw [← Iio_succ]; exact isOpen_Iio
    rw [← Ioi_inter_Iic, ← compl_Iic]
    exact ⟨(o s).isClosed_compl.inter isClosed_Iic, isClosed_Iic.isOpen_compl.inter (o t)⟩
  let g : Ioc q r → Ioc (a + q) (a + r) := fun z ↦
    ⟨a + z.1, (add_lt_add_iff_left a).2 z.2.1, (add_le_add_iff_left a).2 z.2.2⟩
  have hm : StrictMono g := fun u v h ↦ (add_lt_add_iff_left a).2 (show u.1 < v.1 from h)
  have hs : Function.Surjective g := by
    rintro ⟨w, h1, h2⟩
    obtain ⟨z, rfl⟩ : ∃ z, a + z = w := ⟨w - a, Ordinal.add_sub_cancel_of_le (le_self_add.trans h1.le)⟩
    exact ⟨⟨z, (add_lt_add_iff_left a).1 h1, (add_le_add_iff_left a).1 h2⟩, rfl⟩
  obtain ⟨f, hf, hi, hn⟩ := swap_clopen (clop q r) (clop (a + q) (a + r))
    (disjoint_left.mpr fun z h h' ↦ (h.2.trans hq).not_gt h'.1) (hm.orderIsoOfSurjective g hs).toHomeomorph
  have hfr : f r = a + r := hf ⟨r, hqr, le_rfl⟩
  have key : ∀ x ≤ a + r, f x ≤ a + r := fun x hx ↦ by
    by_cases h : x ∈ Ioc q r
    · exact (hf ⟨x, h⟩).trans_le (g ⟨x, h⟩).2.2
    by_cases h' : x ∈ Ioc (a + q) (a + r)
    · obtain ⟨y, hy⟩ := hs ⟨x, h'⟩
      have : f y = x := (hf y).trans (congrArg Subtype.val hy)
      rw [← this, hi]; exact y.2.2.trans le_add_self
    · rwa [hn x h h']
  exact ⟨f, hfr, by rw [← hfr, hi], fun x ↦ ⟨key x, fun h ↦ by simpa [hi x] using key _ h⟩⟩

-- Statement: so some self-homeomorphism of `Ordinal` moves ε₀, to `ε₀ + ε₀`.
example : ∃ f : Ordinal.{u} ≃ₜ Ordinal.{u}, f (ε_ 0) = ε_ 0 + ε_ 0 :=
  (exchange_add _ _ (epsilon_pos 0)).imp fun _ h => h.1

/-! ## § VII. Iterated derived sets (Mathlib's `CantorBendixson.iteratedDerivedSet`, written `sᵈ[g]`) -/

/-- `Statement:` `x` is in the `g`-th derived set of the whole space iff it is an accumulation point of the `d`-th
    one for every `d < g`. -/
theorem mem_iteratedDerivedSet_univ {X : Type u} [TopologicalSpace X] (g : Ordinal.{u}) :
    ∀ x : X, x ∈ (univ : Set X)ᵈ[g] ↔ ∀ d < g, AccPt x (𝓟 (univ : Set X)ᵈ[d]) := by
  induction g using WellFoundedLT.induction with
  | ind g ih =>
    intro x
    rw [iteratedDerivedSet, OrdinalApprox.gfpApprox]
    simp only [inf_eq_inter, univ_inter, iInf_eq_iInter, mem_iInter, relDerivedSet_apply, mem_inter_iff]
    exact ⟨fun h d hd ↦ (h d hd).1, fun h d hd ↦ ⟨h d hd, (ih d hd x).2 fun e he ↦ h e (he.trans hd)⟩⟩

/-- `Statement:` an injective continuous map from `X` to `Y` takes the `g`-th derived set of `X` into that of `Y`. -/
theorem mapsTo_iteratedDerivedSet {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) (hi : Function.Injective f) (g : Ordinal.{u}) :
    MapsTo f (univ : Set X)ᵈ[g] (univ : Set Y)ᵈ[g] := by
  induction g using WellFoundedLT.induction with
  | ind g ih =>
    intro x hx
    rw [mem_iteratedDerivedSet_univ] at hx ⊢
    exact fun d hd ↦ ((hx d hd).map hf.continuousAt hi).mono
      (by rw [map_principal]; exact principal_mono.2 (ih d hd).image_subset)

/-- `Statement:` an open embedding `f` has `x` in the `g`-th derived set iff `f x` is. -/
theorem mem_iteratedDerivedSet_openEmbedding {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsOpenEmbedding f) (g : Ordinal.{u}) : ∀ x, x ∈ (univ : Set X)ᵈ[g] ↔ f x ∈ (univ : Set Y)ᵈ[g] := by
  induction g using WellFoundedLT.induction with
  | ind g ih =>
    intro x
    rw [mem_iteratedDerivedSet_univ, mem_iteratedDerivedSet_univ]
    refine forall₂_congr fun d hd ↦ ?_
    rw [show (univ : Set X)ᵈ[d] = f ⁻¹' (univ : Set Y)ᵈ[d] from Set.ext (ih d hd), ← comap_principal,
      hf.accPt_comap_iff]

/-- `Statement:` if the nonzero members of `S` are the nonzero multiples of `ω ^ d`, the accumulation points of `S`
    are the nonzero multiples of `ω ^ (d + 1)`. -/
theorem accPt_multiples (d x : Ordinal.{u}) {S : Set Ordinal.{u}} (hS : ∀ y ≠ 0, y ∈ S ↔ ω ^ d ∣ y) :
    AccPt x (𝓟 S) ↔ x ≠ 0 ∧ ω ^ (d + 1) ∣ x := by
  have hp : 0 < ω ^ d := opow_pos d omega0_pos
  rw [SuccOrder.accPt_principal, isMin_iff_eq_bot, Ordinal.bot_eq_zero]
  refine and_congr_right fun hx ↦ ⟨fun h ↦ ?_, ?_⟩
  · have key : ∀ q, ω ^ d * q < x → x ≤ ω ^ d * succ q → False := by
      intro q h1 h2
      obtain ⟨y, hy, h3, h4⟩ := h _ h1
      obtain ⟨k, rfl⟩ := (hS y (pos_of_gt h3).ne').1 hy
      exact absurd (lt_succ_iff.1 ((mul_lt_mul_iff_right₀ hp).1 (h4.trans_le h2)))
        ((mul_lt_mul_iff_right₀ hp).1 h3).not_ge
    have hr : x % ω ^ d = 0 := by
      by_contra hr
      apply key (x / ω ^ d)
      · conv_rhs => rw [← div_add_mod x (ω ^ d)]
        exact lt_add_of_pos_right _ (pos_iff_ne_zero.2 hr)
      · rw [mul_succ]
        conv_lhs => rw [← div_add_mod x (ω ^ d)]
        gcongr
        exact (mod_lt _ hp.ne').le
    obtain ⟨q, rfl⟩ := dvd_of_mod_eq_zero hr
    rw [opow_add, opow_one]
    refine mul_dvd_mul_left _ (isSuccPrelimit_iff_omega0_dvd.1 ?_)
    rcases zero_or_succ_or_isSuccLimit q with h0 | ⟨p, rfl⟩ | h0
    · subst h0; simp at hx
    · exact (key p ((mul_lt_mul_iff_right₀ hp).2 (lt_succ p)) le_rfl).elim
    · exact h0.isSuccPrelimit
  · rintro ⟨k, rfl⟩ p hpx
    rw [opow_add, opow_one, mul_assoc] at hpx hx ⊢
    have hk : IsSuccLimit (ω * k) :=
      isSuccLimit_iff.2 ⟨right_ne_zero_of_mul hx, isSuccPrelimit_iff_omega0_dvd.2 (dvd_mul_right _ _)⟩
    obtain ⟨q, hq, hpq⟩ := (lt_mul_iff_of_isSuccLimit hk).1 hpx
    have h1 : p < ω ^ d * succ q := hpq.trans ((mul_lt_mul_iff_right₀ hp).2 (lt_succ q))
    exact ⟨ω ^ d * succ q, (hS _ (pos_of_gt h1).ne').2 (dvd_mul_right _ _), h1,
      (mul_lt_mul_iff_right₀ hp).2 (hk.succ_lt hq)⟩

/-- `Statement:` for `g > 0` the `g`-th derived set of `Ordinal` is the nonzero multiples of `ω ^ g`. The index is
    lifted because Mathlib indexes the derived sets of `X : Type v` by `Ordinal.{v}`. -/
theorem mem_iteratedDerivedSet_ordinal (g : Ordinal.{u}) : ∀ x : Ordinal.{u},
    x ∈ (univ : Set Ordinal.{u})ᵈ[lift.{u + 1} g] ↔ (g = 0 ∨ x ≠ 0 ∧ ω ^ g ∣ x) := by
  induction g using WellFoundedLT.induction with
  | ind g ih =>
    intro x
    have h1 : x ∈ (univ : Set Ordinal.{u})ᵈ[lift.{u + 1} g] ↔ ∀ d < g, x ≠ 0 ∧ ω ^ (d + 1) ∣ x := by
      have h2 (d : Ordinal.{u}) (hd : d < g) := accPt_multiples d x (S := (univ : Set Ordinal.{u})ᵈ[lift.{u + 1} d])
        fun y hy ↦ by
          rw [ih d hd y]
          exact ⟨by rintro (rfl | h); exacts [by simp, h.2], fun h ↦ .inr ⟨hy, h⟩⟩
      rw [mem_iteratedDerivedSet_univ]
      refine ⟨fun h d hd ↦ (h2 d hd).1 (h _ (lift_lt.2 hd)), fun h d hd ↦ ?_⟩
      obtain ⟨d, hd, rfl⟩ := lt_lift_iff.1 hd
      exact (h2 d (lift_lt.1 hd)).2 (h d (lift_lt.1 hd))
    rw [h1]
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    simp only [hg, false_or]
    refine ⟨fun h ↦ ⟨(h 0 (pos_iff_ne_zero.2 hg)).1, ?_⟩, fun h d hd ↦
      ⟨h.1, (opow_dvd_opow _ (succ_le_of_lt hd)).trans h.2⟩⟩
    rcases zero_or_succ_or_isSuccLimit g with h0 | ⟨p, rfl⟩ | hl
    · exact (hg h0).elim
    · exact (h p (lt_succ p)).2
    apply dvd_of_mod_eq_zero
    by_contra hr
    obtain ⟨d, hd, hlt⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero hl).1
      (mod_lt x (opow_pos g omega0_pos).ne')
    have h2 : ω ^ d ∣ x := (opow_dvd_opow _ (le_succ d)).trans (h d hd).2
    rw [← div_add_mod x (ω ^ g),
      dvd_add_iff ((opow_dvd_opow _ hd.le).trans (dvd_mul_right _ _))] at h2
    exact (le_of_dvd hr h2).not_gt hlt

-- Statement: CONTROL: `r > 0` is needed in `exchange_add`: no self-homeomorphism of `Ordinal` takes 0 to ω.
example : ¬ ∃ f : Ordinal.{u} ≃ₜ Ordinal.{u}, f 0 = ω + 0 := fun ⟨f, h⟩ ↦ by
  have h1 := (mem_iteratedDerivedSet_openEmbedding f.isOpenEmbedding (lift.{u + 1} 1) 0).2
    ((mem_iteratedDerivedSet_ordinal 1 _).2 (.inr (by rw [h]; simp [omega0_ne_zero])))
  simpa using (mem_iteratedDerivedSet_ordinal 1 0).1 h1

/-! ## § VIII. When the last point of `[0, b]` is fixed -/

/-- `Statement:` every self-homeomorphism of `[0, b]` fixes `b`. -/
def LastPointFixed (b : Ordinal.{u}) : Prop :=
  ∀ h : Iic b ≃ₜ Iic b, h ⟨b, self_mem_Iic⟩ = ⟨b, self_mem_Iic⟩

/-- `Statement:` for `c ≠ 0`, every injective continuous map of `[0, ω ^ c]` to itself fixes `ω ^ c`. -/
theorem injective_fixes_opow (c : Ordinal.{u}) (hc : c ≠ 0) {f : Iic (ω ^ c) → Iic (ω ^ c)} (hf : Continuous f)
    (hi : Function.Injective f) : f ⟨ω ^ c, self_mem_Iic⟩ = ⟨ω ^ c, self_mem_Iic⟩ := by
  have emb : IsOpenEmbedding (Subtype.val : Iic (ω ^ c) → Ordinal.{u}) :=
    IsOpen.isOpenEmbedding_subtypeVal (by rw [← Iio_succ]; exact isOpen_Iio)
  have h1 : (⟨ω ^ c, self_mem_Iic⟩ : Iic (ω ^ c)) ∈ (univ : Set (Iic (ω ^ c)))ᵈ[lift.{u + 1} c] := by
    rw [mem_iteratedDerivedSet_openEmbedding emb, mem_iteratedDerivedSet_ordinal]
    exact .inr ⟨(opow_pos c omega0_pos).ne', dvd_rfl⟩
  have h2 := mapsTo_iteratedDerivedSet hf hi _ h1
  rw [mem_iteratedDerivedSet_openEmbedding emb, mem_iteratedDerivedSet_ordinal] at h2
  obtain ⟨h3, h4⟩ := h2.resolve_left hc
  exact Subtype.ext (le_antisymm (f _).2 (le_of_dvd h3 h4))

-- Statement: CONTROL: injectivity is needed: a constant map of `[0, ω]` is continuous and moves ω.
example : ∃ f : Iic (ω : Ordinal.{u}) → Iic (ω : Ordinal.{u}), Continuous f ∧ f ⟨ω, self_mem_Iic⟩ ≠ ⟨ω, self_mem_Iic⟩ :=
  ⟨fun _ ↦ ⟨0, by simp⟩, continuous_const, fun h ↦ omega0_ne_zero (congrArg Subtype.val h).symm⟩

/-- `Statement:` for `c ≠ 0`, every self-homeomorphism of `[0, ω ^ c]` fixes `ω ^ c`. -/
theorem lastPointFixed_opow (c : Ordinal.{u}) (hc : c ≠ 0) : LastPointFixed (ω ^ c) :=
  fun h ↦ injective_fixes_opow c hc h.continuous h.injective

/-- `Statement:` for `r > 0` and every `a`, some self-homeomorphism of `[0, a + r]` takes `a + r` to `r`. -/
theorem lastPoint_moved (a r : Ordinal.{u}) (hr : 0 < r) :
    ∃ h : Iic (a + r) ≃ₜ Iic (a + r), (h ⟨a + r, self_mem_Iic⟩ : Ordinal) = r := by
  obtain ⟨f, -, h, hs⟩ := exchange_add a r hr
  exact ⟨f.subtype hs, h⟩

/-- `Statement:` the condition of § I fails at an ordinal `b` iff `b = a + r` for some `0 < r ≤ a`. -/
theorem not_iff_exists_split (b : Ordinal.{u}) :
    ¬ IsSumIndecomposable b ↔ ∃ a r, 0 < r ∧ r ≤ a ∧ a + r = b := by
  refine ⟨fun hb ↦ ?_, ?_⟩
  swap
  · rintro ⟨a, r, h0, hr, rfl⟩ h
    have h1 : a < a + r := lt_add_of_pos_right a h0
    exact (h a r rfl).elim h1.ne (hr.trans_lt h1).ne
  rw [ordinal_iff_isPrincipal] at hb
  have hne : {r : Ordinal.{u} | 0 < r ∧ ∃ a, a + r = b}.Nonempty := by
    refine ⟨b, pos_iff_ne_zero.2 ?_, 0, zero_add b⟩
    rintro rfl; exact hb (by intro x y hx; simp at hx)
  obtain ⟨r, ⟨hr, a, hab⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt) _ hne
  have hp : IsPrincipal (· + ·) r := by
    by_contra hn
    obtain ⟨p, hp, q, hq, hpq⟩ := exists_lt_add_of_not_isPrincipal_add hn
    refine hmin q ⟨pos_iff_ne_zero.2 ?_, a + p, by rw [add_assoc, hpq, hab]⟩ hq
    rintro rfl
    rw [add_zero] at hpq; exact hp.ne hpq
  refine ⟨a, r, hr, le_of_not_gt fun h ↦ ?_, hab⟩
  rw [hp.add_eq_right h] at hab
  exact hb (hab ▸ hp)

/-- `Statement:` some self-homeomorphism of `[0, 1]` moves 1. In the proof, it exchanges the two points 0 and 1. -/
theorem not_lastPointFixed_one : ¬ LastPointFixed (1 : Ordinal.{u}) := fun H ↦ by
  classical
  have : Finite (Iic (1 : Ordinal.{u})) :=
    ((Set.toFinite {0, 1}).subset fun x hx ↦ by simpa using Order.le_one_iff.1 (mem_Iic.1 hx)).to_subtype
  have h := H (Equiv.swap ⟨1, self_mem_Iic⟩ ⟨0, mem_Iic.2 zero_le_one⟩).toHomeomorphOfDiscrete
  exact zero_ne_one (congrArg Subtype.val ((Equiv.swap_apply_left _ _).symm.trans h))

/-- `Statement:` every self-homeomorphism of `[0, b]` fixes `b` iff the condition of § I holds at `b` and `b ≠ 1`. -/
theorem lastPointFixed_iff (b : Ordinal.{u}) : LastPointFixed b ↔ IsSumIndecomposable b ∧ b ≠ 1 := by
  refine ⟨fun H ↦ ⟨by_contra fun hb ↦ ?_, ?_⟩, fun ⟨h, h1⟩ ↦ ?_⟩
  · obtain ⟨a, r, hr, hra, rfl⟩ := (not_iff_exists_split b).1 hb
    obtain ⟨h, hh⟩ := lastPoint_moved a r hr
    rw [H h] at hh
    exact (lt_add_of_pos_right a hr).not_ge (hh.trans_le hra)
  · rintro rfl; exact not_lastPointFixed_one H
  · rcases (ordinal_iff b).1 h with rfl | ⟨c, rfl⟩
    · exact fun h ↦ Subtype.ext (le_antisymm (h _).2 zero_le)
    · exact lastPointFixed_opow c (by rintro rfl; exact h1 (opow_zero _))

/-- `Statement:` every self-homeomorphism of `[0, b]` fixes `b` iff `b = 0` or `b = ω ^ c` with `c > 0`. -/
theorem lastPointFixed_iff_opow (b : Ordinal.{u}) :
    LastPointFixed b ↔ b = 0 ∨ ∃ c : Ordinal.{u}, 0 < c ∧ ω ^ c = b := by
  rw [lastPointFixed_iff, ordinal_iff]
  constructor
  · rintro ⟨h | ⟨c, rfl⟩, h1⟩
    · exact .inl h
    · exact .inr ⟨c, pos_iff_ne_zero.2 (by rintro rfl; exact h1 (opow_zero _)), rfl⟩
  · rintro (rfl | ⟨c, hc, rfl⟩)
    · exact ⟨.inl rfl, zero_ne_one⟩
    · exact ⟨.inr ⟨c, rfl⟩, ((one_lt_omega0).trans_le (left_le_opow ω hc)).ne'⟩

-- Statement: every self-homeomorphism of `[0, ε₀]` fixes ε₀, and every one of `[0, ω]` fixes ω.
example : LastPointFixed (ε_ 0 : Ordinal.{u}) ∧ LastPointFixed (ω : Ordinal.{u}) :=
  ⟨(lastPointFixed_iff_opow _).2 (.inr ⟨ε_ 0, epsilon_pos 0, omega0_opow_epsilon 0⟩),
    (lastPointFixed_iff_opow _).2 (.inr ⟨1, one_pos, opow_one _⟩)⟩
-- Statement: CONTROL: `[0, ε₀ + ε₀]` has a self-homeomorphism that takes its last point to ε₀.
example : ∃ h : Iic (ε_ 0 + ε_ 0 : Ordinal.{u}) ≃ₜ Iic (ε_ 0 + ε_ 0 : Ordinal.{u}),
    (h ⟨ε_ 0 + ε_ 0, self_mem_Iic⟩ : Ordinal) = ε_ 0 := lastPoint_moved _ _ (epsilon_pos 0)

end ZeroParadox.SumIndecomposable

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox.SumIndecomposable
#print axioms IsSumIndecomposable
#print axioms iff_others_closed
#print axioms zero_iff_not_reentered
#print axioms withZero_zero
#print axioms nat_iff
#print axioms ordinal_iff_isPrincipal
#print axioms ordinal_iff
#print axioms withTop_top
#print axioms withTop_coe_iff
#print axioms withTop_ordinal_iff
#print axioms addGroup_iff
#print axioms add_opow_eq_iff
#print axioms coe_add_eq_iff
#print axioms topIso
#print axioms topIso_top
#print axioms topIso_coe
#print axioms sums_below_iff
#print axioms absorbs_below_iff
#print axioms swap_clopen
#print axioms exchange_add
#print axioms mem_iteratedDerivedSet_univ
#print axioms mapsTo_iteratedDerivedSet
#print axioms mem_iteratedDerivedSet_openEmbedding
#print axioms accPt_multiples
#print axioms mem_iteratedDerivedSet_ordinal
#print axioms LastPointFixed
#print axioms injective_fixes_opow
#print axioms lastPointFixed_opow
#print axioms lastPoint_moved
#print axioms not_iff_exists_split
#print axioms not_lastPointFixed_one
#print axioms lastPointFixed_iff
#print axioms lastPointFixed_iff_opow
end PurityCheck
