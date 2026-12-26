import ZeroParadox.Valuation.PoleCompletion
import ZeroParadox.Die
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic

set_option maxHeartbeats 400000

/-!
# Self-copying self-reference: infinite ⟺ a one-to-one, not-onto self-map with exactly one fixed point

## Engineer's Take

The question here is whether infinite complexity at the bottom denotes a mandatory ability for self reference, whether by definition it needs at some point to include it. The self reference is an action, and if you make an exact copy it is by definition a duplicate. Guaranteeing one thing and forbidding another is the exact direction I would have expected here. Where choice enters needed to be measured first.

---
## Formal Overview (AI-assisted)
`SelfCopyRef f`: `f` is one-to-one, not onto, with exactly one fixed point. Central result:
`infinite_iff_exists_selfCopyRef`. Prior art: Dedekind (1888), *Was sind und was sollen die Zahlen?*,
Erklärung 64; Sätze 159, 160 — infinite ⟺ a proper self-embedding; the unique-fixed-point refinement is
this file's packaging. Fences: § IV. Choice footprints, and the set-theory status of ⟹: `PurityCheck`.
-/

namespace ZeroParadox

/-! ## § I. The predicate and the iff -/

/-- `Statement:` `f` is one-to-one, not onto, and has exactly one fixed point. -/
def SelfCopyRef {α : Type*} (f : α → α) : Prop :=
  Function.Injective f ∧ ¬ Function.Surjective f ∧ ∃! b, f b = b

/-- `Statement:` a finite carrier has no `SelfCopyRef` map (a one-to-one self-map of a finite type
is onto, Mathlib `Finite.injective_iff_surjective`). -/
theorem no_selfCopyRef_of_finite {α : Type} [Finite α] (f : α → α) : ¬ SelfCopyRef f :=
  fun ⟨hi, hns, _⟩ => hns (Finite.injective_iff_surjective.mp hi)

/-- `Statement:` every infinite carrier, in every universe, has a `SelfCopyRef` map: fix `none` and shift each ℕ-column
of `Option (α × ℕ)` up by one, transported along an equivalence `α ≃ Option (α × ℕ)` obtained from
cardinal arithmetic. -/
theorem exists_selfCopyRef_of_infinite_univ {α : Type*} [Infinite α] : ∃ f : α → α, SelfCopyRef f := by
  have hc : Cardinal.mk (Option (α × ℕ)) = Cardinal.mk α := by
    rw [Cardinal.mk_option, Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0,
      Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk α),
      Cardinal.add_one_eq (Cardinal.aleph0_le_mk α)]
  obtain ⟨e⟩ := Cardinal.eq.mp hc
  let g : Option (α × ℕ) → Option (α × ℕ) := fun o => o.map (fun p => (p.1, p.2 + 1))
  have gi : Function.Injective g := Option.map_injective fun p q h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega)
  have gns : ¬ Function.Surjective g := by
    intro hs
    obtain ⟨o, ho⟩ := hs (some (Classical.arbitrary α, 0))
    cases o <;> simp [g] at ho
  have gfix : ∀ o, g o = o → o = none := by
    intro o h
    cases o with
    | none => rfl
    | some p =>
      simp only [g, Option.map_some, Option.some.injEq] at h
      have := congrArg Prod.snd h; simp at this
  refine ⟨fun x => e (g (e.symm x)), ?_, ?_, ⟨e none, by simp [g], ?_⟩⟩
  · intro a b h
    exact e.symm.injective (gi (e.injective h))
  · intro hs
    apply gns
    intro y
    obtain ⟨x, hx⟩ := hs (e y)
    exact ⟨e.symm x, e.injective (by simpa using hx)⟩
  · intro y hy
    have : g (e.symm y) = e.symm y := e.injective (by simpa using hy)
    rw [← gfix _ this]; simp

/-- `Statement:` the case `α : Type` of `exists_selfCopyRef_of_infinite_univ`. -/
theorem exists_selfCopyRef_of_infinite {α : Type} [Infinite α] : ∃ f : α → α, SelfCopyRef f :=
  exists_selfCopyRef_of_infinite_univ

/-- `Statement:` a type in universe 0 is infinite iff it carries a `SelfCopyRef` map; for every universe,
`infinite_iff_exists_selfCopyRef_univ` (§ III). -/
theorem infinite_iff_exists_selfCopyRef {α : Type} : Infinite α ↔ ∃ f : α → α, SelfCopyRef f := by
  constructor
  · intro _; exact exists_selfCopyRef_of_infinite
  · rintro ⟨f, hf⟩
    by_contra h
    haveI : Finite α := not_infinite_iff_finite.mp h
    exact no_selfCopyRef_of_finite f hf

/-! ## § II. Where the counting is data: ℕ, a given `α ≃ ℕ`, and the tree boundary -/

/-- On ℕ: fix `0`, send every other `n` to `n + 1`. `1` is never hit. -/
def natSCR (n : ℕ) : ℕ := if n = 0 then 0 else n + 1

/-- `Statement:` `natSCR` is a `SelfCopyRef` map on ℕ. -/
theorem natSCR_selfCopyRef : SelfCopyRef natSCR := by
  refine ⟨?_, ?_, ⟨0, rfl, ?_⟩⟩
  · intro a b h
    unfold natSCR at h
    split_ifs at h <;> omega
  · intro hs
    obtain ⟨n, hn⟩ := hs 1
    unfold natSCR at hn
    split_ifs at hn
    omega
  · intro y hy
    unfold natSCR at hy
    split_ifs at hy with h
    · exact h
    · omega

/-- `Statement:` along a GIVEN equivalence `e : α ≃ ℕ`, the conjugate of `natSCR` is a `SelfCopyRef`
map on `α`. -/
theorem selfCopyRef_of_equiv_nat {α : Type} (e : α ≃ ℕ) :
    SelfCopyRef (fun x => e.symm (natSCR (e x))) := by
  obtain ⟨hi, hns, b, hb, hu⟩ := natSCR_selfCopyRef
  refine ⟨fun a c h => e.injective (hi (e.symm.injective h)), fun hs => hns fun y => ?_,
    ⟨e.symm b, by simp [hb], fun y hy => ?_⟩⟩
  · obtain ⟨x, hx⟩ := hs (e.symm y)
    exact ⟨e x, by simpa using congrArg e hx⟩
  · have : natSCR (e y) = e y := by simpa using congrArg e hy
    rw [← hu _ this]; simp

/-- `Statement:` the boundary self-application `boundaryDouble` (×2 in digits on `End = ℕ → Fin 2`)
is a `SelfCopyRef` map; its unique fixed point is the all-zeros end `botEnd`. -/
theorem boundaryDouble_selfCopyRef : SelfCopyRef boundaryDouble := by
  refine ⟨?_, ?_, ⟨botEnd, boundaryDouble_botEnd, fun y hy => boundaryDouble_unique_fp y hy⟩⟩
  · intro a b h
    funext n
    exact congrFun h (n + 1)
  · intro hs
    obtain ⟨x, hx⟩ := hs (fun _ => 1)
    have := congrFun hx 0
    simp [boundaryDouble] at this

/-! ## § III. The finite half without choice, and orbit dynamics -/

-- The two instances are the explicit enumeration the choice-free proof consumes; the linters'
-- suggested `Finite` + `classical` route is the choice-carrying one this declaration avoids.
set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
/-- `Statement:` over a `Fintype` with decidable equality, no `SelfCopyRef` map exists — proved by
list pigeonhole on the enumeration (`List.Nodup.subperm`, `List.length_filter_lt_length_iff_exists`)
rather than through `Finite.injective_iff_surjective`. -/
theorem no_selfCopyRef_of_fintype {α : Type*} [Fintype α] [DecidableEq α] (f : α → α) :
    ¬ SelfCopyRef f := by
  rintro ⟨hi, hns, _⟩
  apply hns
  intro y
  obtain ⟨⟨s, hnd⟩, hc⟩ := (inferInstance : Fintype α)
  induction s using Quot.ind with
  | mk l =>
    change l.Nodup at hnd
    change ∀ x, x ∈ l at hc
    rcases Decidable.em (∃ x ∈ l, f x = y) with h | h
    · obtain ⟨x, _, hx⟩ := h
      exact ⟨x, hx⟩
    · exfalso
      have hsub : l.map f ⊆ l.filter (fun x => decide (x ≠ y)) := by
        intro z hz
        obtain ⟨x, hxl, rfl⟩ := List.mem_map.mp hz
        exact List.mem_filter.mpr ⟨hc _, decide_eq_true (fun he => h ⟨x, hxl, he⟩)⟩
      have hle := ((hnd.map hi).subperm hsub).length_le
      rw [List.length_map] at hle
      have hlt : (l.filter (fun x => decide (x ≠ y))).length < l.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨y, hc y, by simp⟩
      omega

/-- `Statement:` over a `Finite` type no `SelfCopyRef` map exists — the same list pigeonhole, on the
enumeration `α ≃ Fin n` the `Finite` proof carries, deciding equality through `Fin n`. -/
theorem no_selfCopyRef_of_finite_constructive {α : Type*} [hfin : Finite α] (f : α → α) :
    ¬ SelfCopyRef f := by
  rintro ⟨hi, hns, _⟩
  apply hns
  intro y
  cases hfin with
  | intro e =>
    let l := (List.finRange _).map e.symm
    have hnd : l.Nodup := (List.nodup_finRange _).map e.symm.injective
    have hc : ∀ x, x ∈ l := fun x =>
      List.mem_map.mpr ⟨e x, List.mem_finRange _, e.symm_apply_apply x⟩
    rcases Decidable.em (∃ x ∈ l, e (f x) = e y) with h | h
    · obtain ⟨x, _, hx⟩ := h
      exact ⟨x, e.injective hx⟩
    · exfalso
      have hsub : l.map f ⊆ l.filter (fun x => decide (e x ≠ e y)) := by
        intro z hz
        obtain ⟨x, hxl, rfl⟩ := List.mem_map.mp hz
        exact List.mem_filter.mpr ⟨hc _, decide_eq_true (fun he => h ⟨x, hxl, he⟩)⟩
      have hle := ((hnd.map hi).subperm hsub).length_le
      rw [List.length_map] at hle
      have hlt : (l.filter (fun x => decide (e x ≠ e y))).length < l.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨y, hc y, by simp⟩
      omega

/-- `Statement:` in every universe, a type is infinite iff it carries a `SelfCopyRef` map. -/
theorem infinite_iff_exists_selfCopyRef_univ {α : Type*} : Infinite α ↔ ∃ f : α → α, SelfCopyRef f :=
  ⟨fun _ => exists_selfCopyRef_of_infinite_univ, fun ⟨f, hf⟩ =>
    not_finite_iff_infinite.1 fun _ => no_selfCopyRef_of_finite_constructive f hf⟩

-- Statement: `no_selfCopyRef_of_finite_constructive` proves the statement of `no_selfCopyRef_of_finite` as written.
example {α : Type} [Finite α] (f : α → α) : ¬ SelfCopyRef f :=
  no_selfCopyRef_of_finite_constructive f

/-- `Statement:` on a finite type, if `b` is the only periodic point of `f`, every orbit lands on `b`
after finitely many steps. -/
theorem orbit_reaches_unique_periodic_of_finite {α : Type*} [Finite α] (f : α → α) (b : α)
    (hper : ∀ x : α, ∀ p : ℕ, 0 < p → f^[p] x = x → x = b) (x : α) :
    ∃ n : ℕ, f^[n] x = b := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] x)
  rcases lt_or_gt_of_ne hij with h | h
  · refine ⟨i, hper _ (j - i) (Nat.sub_pos_of_lt h) ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]; exact heq.symm
  · refine ⟨j, hper _ (i - j) (Nat.sub_pos_of_lt h) ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]; exact heq

/-- `Statement:` on the 2-adic numbers ℚ₂, the only periodic point of doubling is `0`.
`Reading:` the hypothesis of `orbit_reaches_unique_periodic_of_finite` holds here, and yet a nonzero
orbit never lands on `0` — `padic_orbit_never_reaches_zero` (`ZeroParadox/Order/WellFoundedObstruct.lean`). -/
theorem doubling_only_periodic_point_zero (x : ℚ_[2]) (p : ℕ) (hp : 0 < p)
    (h : (fun q : ℚ_[2] => 2 * q)^[p] x = x) : x = 0 := by
  have hit : ∀ n : ℕ, (fun q : ℚ_[2] => 2 * q)^[n] x = 2 ^ n * x := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ]; ring
  rw [hit] at h
  have h1 : ((2 : ℚ_[2]) ^ p - 1) * x = 0 := by rw [sub_mul, h, one_mul, sub_self]
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exfalso
    have : (2 : ℚ_[2]) ^ p = 1 := sub_eq_zero.mp h2
    have hn := congrArg norm this
    rw [norm_pow, norm_one] at hn
    have h2n : ‖(2 : ℚ_[2])‖ = 1 / 2 := by
      simpa using (Padic.norm_p (p := 2))
    rw [h2n] at hn
    have : (1 / 2 : ℝ) ^ p < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.pos_iff_ne_zero.mp hp)
    linarith
  · exact h2

/-! ## § III-b. The die form (`ZeroParadox/Die.lean`) -/

/-- `Statement:` in `Motion.ofFun g`: no point has fan-in, some point has no predecessor, and exactly
    one point steps to itself only. -/
-- [ZP-CUSTOM] no Mathlib analog | reason: `SelfCopyRef` restated in the die's vocabulary
-- (`FanIn`, `reverse.NoStepAt`, `SelfOnlyAt` on `Motion.ofFun`); Mathlib has the function-side
-- notions (`Function.Injective`, `Function.Surjective`), not the die's.
def DieSelfCopyRef {α : Type*} (g : α → α) : Prop :=
  (∀ y, ¬ (Motion.ofFun g).FanIn y) ∧ (∃ y, (Motion.ofFun g).reverse.NoStepAt y) ∧
    ∃! y, (Motion.ofFun g).SelfOnlyAt y

-- The `DecidableEq` binder is kept in the type on purpose: the proof cases on equality, and the
-- PurityCheck prints the footprint that binder buys.
set_option linter.unusedDecidableInType false in
/-- `Statement:` with decidable equality, the die form gives `SelfCopyRef`. -/
theorem selfCopyRef_of_dieSelfCopyRef {α : Type*} [DecidableEq α] (g : α → α)
    (h : DieSelfCopyRef g) : SelfCopyRef g := by
  obtain ⟨hnf, ⟨y, hy⟩, hu⟩ := h
  refine ⟨fun a b hab => ?_, fun hs => ?_, ?_⟩
  · by_cases e : a = b
    · exact e
    · exact absurd ⟨a, b, e, rfl, hab⟩ (hnf (g a))
  · obtain ⟨a, ha⟩ := hs y
    exact hy a ha.symm
  · obtain ⟨b, hb, hbu⟩ := hu
    exact ⟨b, (Motion.selfOnlyAt_ofFun_iff g b).1 hb,
      fun c hc => hbu c ((Motion.selfOnlyAt_ofFun_iff g c).2 hc)⟩

/-- `Statement:` `SelfCopyRef` gives no fan-in and exactly one point stepping to itself only. -/
theorem fanIn_selfOnlyAt_of_selfCopyRef {α : Type*} (g : α → α) (h : SelfCopyRef g) :
    (∀ y, ¬ (Motion.ofFun g).FanIn y) ∧ ∃! y, (Motion.ofFun g).SelfOnlyAt y := by
  obtain ⟨hi, -, b, hb, hu⟩ := h
  exact ⟨fun y => Motion.not_fanIn_of_injective g hi (fun _ _ => Iff.rfl) y,
    ⟨b, (Motion.selfOnlyAt_ofFun_iff g b).2 hb,
      fun c hc => hu c ((Motion.selfOnlyAt_ofFun_iff g c).1 hc)⟩⟩

/-- `Statement:` `SelfCopyRef` gives the die form; the point with no predecessor is obtained by
    contradiction from not-onto. -/
theorem dieSelfCopyRef_of_selfCopyRef {α : Type*} (g : α → α) (h : SelfCopyRef g) :
    DieSelfCopyRef g := by
  obtain ⟨hnf, hu⟩ := fanIn_selfOnlyAt_of_selfCopyRef g h
  refine ⟨hnf, ?_, hu⟩
  classical
  by_contra hc
  exact h.2.1 fun y => by
    by_contra hy
    exact hc ⟨y, fun a ha => hy ⟨a, ha.symm⟩⟩

-- Statement: CONTROL: no `g : Fin 3 → Fin 3` meets the die form.
example (g : Fin 3 → Fin 3) : ¬ DieSelfCopyRef g :=
  fun h => no_selfCopyRef_of_finite g (selfCopyRef_of_dieSelfCopyRef g h)

/-! ## § IV. Fences

* Proved: the AVAILABILITY of a `SelfCopyRef` map, on infinite carriers only. That ⊥ of a `ZPSemilattice`
  whose carrier is INFINITE PERFORMS one is a commitment — see `l_inf` (`ZeroParadox/Information/Surprisal.lean`).
  `MachinePhase`, the two-element carrier of `machinePhaseKleene`, admits none
  (`no_selfCopyRef_of_finite`; the `example` in `ZeroParadox/Computability/ComputationCannotBe.lean` § IX).
* `#print axioms` on a proof reports that proof's footprint, never a principle's necessity; whether a
  statement as written carries choice is a separate measurement (`ZeroParadox/Category/ChoiceCannotBe.md`). -/

end ZeroParadox

/-! ## Axiom Purity Check -/

section PurityCheck
open ZeroParadox

#print axioms SelfCopyRef
#print axioms natSCR
-- Measured: the five below carry `Classical.choice` (Mathlib routes). For the ⟹ half it enters
-- turning bare `Infinite α` into a counting — `Cardinal.aleph0_le_mk`, `Cardinal.mul_aleph0_eq`,
-- `Cardinal.add_one_eq`, `Cardinal.mk_option` (and `Infinite.natEmbedding`) each report it;
-- `Cardinal.eq` does not. A proof's footprint, never a principle's necessity: the ⟹ half, over every
-- `Type`, is ESSENTIAL by `SelfCopyPrice.em_of_scrAll` (`ZeroParadox/Computability/SelfCopyPrice.lean`);
-- the finite half is classified in the note on the list pigeonhole below. In set theory
-- without choice the ⟹ half is unprovable: infinite Dedekind-finite sets, with no one-to-one, not-onto
-- self-map, are consistent there (Banakh, arXiv:2006.01613v4, Rem. 43.14, citing Jech 1973 § 4.6).
-- Dependent choice gives every infinite set such a self-map (Prop. 43.12); the unique fixed point is not
-- in that result; dependent choice in ZFA: `ZeroParadox/Computability/SelfCopyPrice.md`.
#print axioms no_selfCopyRef_of_finite
#print axioms exists_selfCopyRef_of_infinite
#print axioms infinite_iff_exists_selfCopyRef
#print axioms exists_selfCopyRef_of_infinite_univ
#print axioms infinite_iff_exists_selfCopyRef_univ
-- Measured `[propext, Quot.sound]`: the counting is data here (ℕ itself, a given `α ≃ ℕ`, digit
-- positions on `End`).
#print axioms natSCR_selfCopyRef
#print axioms selfCopyRef_of_equiv_nat
#print axioms boundaryDouble_selfCopyRef
-- The finite half by list pigeonhole, under two instance readings. `[Finite]`: the statement's
-- constants `Finite` and `SelfCopyRef` measure no axioms, and `no_selfCopyRef_of_finite_constructive`
-- proves it at `[propext, Quot.sound]` (the `example` after it gives `no_selfCopyRef_of_finite`), so
-- `no_selfCopyRef_of_finite`'s choice is ACCIDENTAL, as in set theory without choice: Banakh,
-- arXiv:2006.01613v4, Thm 43.3 and Cor. 43.4 (p. 102), and "By Theorem 43.3, every finite set is
-- Dedekind-finite" (p. 104). `[Fintype] [DecidableEq]`: the proof spends no
-- choice, and the statement carries it through the `[Fintype α]` binder, since `Fintype` itself reports
-- it at the pinned Mathlib, so `no_selfCopyRef_of_fintype` is STATEMENT-CARRIED
-- (`ZeroParadox/Category/ChoiceCannotBe.lean` § III, STATEMENT-CARRIED IS INSTANCE-RELATIVE).
#print axioms Finite
#print axioms Fintype
#print axioms no_selfCopyRef_of_finite_constructive
#print axioms no_selfCopyRef_of_fintype
-- The die form: `dieSelfCopyRef_of_selfCopyRef` adds to `fanIn_selfOnlyAt_of_selfCopyRef` only the
-- step obtaining a point with no predecessor by contradiction from not-onto, and only it reports
-- `Classical.choice`.
#print axioms DieSelfCopyRef
#print axioms selfCopyRef_of_dieSelfCopyRef
#print axioms fanIn_selfOnlyAt_of_selfCopyRef
#print axioms dieSelfCopyRef_of_selfCopyRef
#print axioms orbit_reaches_unique_periodic_of_finite
#print axioms doubling_only_periodic_point_zero

end PurityCheck
