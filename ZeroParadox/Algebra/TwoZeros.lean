-- a ring `R` with a new zero adjoined, the zero of `R` kept as a second element (`WithZero R`): a known construction (Faul, Goswami, Joubert, Manuell, arXiv:2411.12318, Definition 3.6), read as a die motion with one step = adding any element of `R`. The new zero is left and never entered, and is the only point at which `NonDegenerateAt` holds; in a Hausdorff topology in which adding the old zero is continuous it is isolated (known for both operations continuous: Bertman and Selden 1973). In the wheel of fractions over `WithZero R`, at a submonoid of a commutative `R` without `0`, the two zeros and their reciprocals are two copies of `Pole`, and merging the two zeros leaves one.
import ZeroParadox.Die
import ZeroParadox.Algebra.WheelFrac
import ZeroParadox.Valuation.PoleCorners
import Mathlib.Algebra.Ring.WithZero
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Two zeros: a ring with a new zero, as a die motion and as two copies of the pole

## Engineer's Take

This file is one of a series of iterative attempts on this branch to build a map of how the various
bottoms interconnect, and by extension how bottom moves from being the floor, a thing (a noun), to a
verb (an action). The Lean here is our attempt, one way or the other, to get a clean verification. I
defer to my AI assistant regarding the specifics of how the internals work.

---

## Formal Overview (AI-assisted)

The construction is Definition 3.6 of Faul, Goswami, Joubert and Manuell, arXiv:2411.12318; Mathlib's
`WithZero R` carries it. The zeros: `0`, and `oldZero`, the image of `0` of `R`. Credits: `TwoZeros.md`.
-/

set_option maxHeartbeats 400000

open Topology Filter

namespace ZeroParadox.TwoZeros

/-! ## § I. The two zeros -/

section Zeros
variable {R : Type*}

/-- `Statement:` the zero of `R`, as an element of `WithZero R`. -/
abbrev oldZero (R : Type*) [Zero R] : WithZero R := ((0 : R) : WithZero R)

/-- `Statement:` addition on `WithZero R` restricts to addition on `R`. -/
theorem withZero_coe_add [Add R] (a b : R) :
    (a : WithZero R) + (b : WithZero R) = ((a + b : R) : WithZero R) := rfl

/-- `Statement:` a sum in `WithZero R` is the new zero iff both terms are. The standard word is
    zerosumfree; `R` needs only an addition. -/
theorem add_eq_zero_iff [Add R] (x y : WithZero R) : x + y = 0 ↔ x = 0 ∧ y = 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    induction y using WithZero.recZeroCoe with
    | zero => simp
    | coe b => exact iff_of_false (WithZero.coe_ne_zero (a := a + b)) (by simp)

/-- `Statement:` from the new zero, add `a` and then `-a`: the result is the old zero. -/
theorem zero_add_add_neg [AddGroup R] (a : R) :
    (0 : WithZero R) + (a : WithZero R) + ((-a : R) : WithZero R) = oldZero R := by
  rw [zero_add, withZero_coe_add, add_neg_cancel]

/-- `Statement:` adding the old zero fixes every element except the new zero. -/
theorem add_oldZero [AddZeroClass R] {x : WithZero R} (hx : x ≠ 0) : x + oldZero R = x := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a => rw [withZero_coe_add, add_zero]

/-- `Statement:` the semiring homomorphism `WithZero R → R` sending both zeros to `0` of `R` and every
    other element to itself. -/
def merge (R : Type*) [Semiring R] : WithZero R →+* R where
  toFun := fun x => WithZero.recZeroCoe 0 id x
  map_one' := rfl
  map_zero' := rfl
  map_mul' x y := by
    induction x using WithZero.recZeroCoe with
    | zero => rw [zero_mul]; exact (zero_mul _).symm
    | coe a =>
      induction y using WithZero.recZeroCoe with
      | zero => rw [mul_zero]; exact (mul_zero _).symm
      | coe b => rfl
  map_add' x y := by
    induction x using WithZero.recZeroCoe with
    | zero => rw [zero_add]; exact (zero_add _).symm
    | coe a =>
      induction y using WithZero.recZeroCoe with
      | zero => rw [add_zero]; exact (add_zero _).symm
      | coe b => rfl

/-- `Statement:` exactly the two zeros go to `0` of `R` under `merge`. -/
theorem merge_eq_zero_iff [Semiring R] (x : WithZero R) : merge R x = 0 ↔ x = 0 ∨ x = oldZero R := by
  induction x using WithZero.recZeroCoe with
  | zero => exact iff_of_true rfl (.inl rfl)
  | coe a =>
    exact ⟨fun h => .inr (congrArg _ h),
      fun h => h.elim (fun h => absurd h WithZero.coe_ne_zero) WithZero.coe_inj.1⟩

/-- `Statement:` `a + b = 0` for some `a ≠ 0`: `0` is entered again. A monoid without this is zerosumfree, or conical. -/
def Reentered (M : Type*) [Add M] [Zero M] : Prop := ∃ a b : M, a ≠ 0 ∧ a + b = 0

/-- `Statement:` in an additive monoid `M`, commutative or not, `0` is never entered again by adding iff `M` is
    `WithZero S`, `S` the subsemigroup of its nonzero elements: the zero of `M` is then an adjoined one. Associativity is not
    used. -/
theorem not_reentered_iff_adjoined (M : Type*) [AddZeroClass M] :
    ¬ Reentered M ↔ ∃ (S : AddSubsemigroup M) (e : WithZero S ≃ M), (S : Set M) = {0}ᶜ ∧
      e 0 = 0 ∧ (∀ s : S, e s = s) ∧ ∀ x y, e (x + y) = e x + e y := by
  classical
  refine ⟨fun h => ?_, fun ⟨S, e, _, e0, _, hadd⟩ ⟨a, b, ha, hab⟩ => ha ?_⟩
  · have h' : ∀ {a b : M}, a + b = 0 → a = 0 := fun hab => by_contra fun ha => h ⟨_, _, ha, hab⟩
    let S : AddSubsemigroup M := ⟨{0}ᶜ, fun ha _ hab => ha (h' hab)⟩
    let e : WithZero S ≃ M :=
      { toFun := fun x => WithZero.recZeroCoe 0 (fun s => (s : M)) x
        invFun := fun m => if hm : m = 0 then 0 else ((⟨m, hm⟩ : S) : WithZero S)
        left_inv := fun x => by
          induction x using WithZero.recZeroCoe with
          | zero => exact dite_eq_left rfl
          | coe s => exact dite_eq_right s.2
        right_inv := fun m => by
          by_cases hm : m = 0
          · simp only [dite_eq_left hm]; exact hm.symm
          · simp only [dite_eq_right hm]; rfl }
    refine ⟨S, e, rfl, rfl, fun _ => rfl, fun x y => ?_⟩
    induction x using WithZero.recZeroCoe with
    | zero => rw [zero_add]; exact (zero_add _).symm
    | coe a =>
      induction y using WithZero.recZeroCoe with
      | zero => rw [add_zero]; exact (add_zero _).symm
      | coe b => rfl
  · have k := (add_eq_zero_iff (e.symm a) (e.symm b)).1 (e.injective (by simpa [hadd, e0] using hab))
    rw [← e.apply_symm_apply a, k.1, e0]

/-- `Statement:` from one group `G`: in the quotient by a normal subgroup `H`, `0` is entered again iff `H` is not all of
    `G`; in `WithZero G` it never is. -/
theorem same_start (G : Type*) [AddGroup G] (H : AddSubgroup G) [H.Normal] :
    (Reentered (G ⧸ H) ↔ H ≠ ⊤) ∧ ¬ Reentered (WithZero G) := by
  refine ⟨Iff.trans ⟨fun ⟨a, _, h, _⟩ => ⟨a, 0, h⟩, fun hn => ?_⟩ QuotientAddGroup.nontrivial_iff,
    fun ⟨a, b, ha, h⟩ => ha ((add_eq_zero_iff a b).1 h).1⟩
  have : Nontrivial (G ⧸ H) := hn
  obtain ⟨a, h⟩ := exists_ne (0 : G ⧸ H)
  exact ⟨a, -a, h, add_neg_cancel a⟩

-- Statement: CONTROL, a zero made by a quotient and never entered again: `ℕ × ℕ → ℕ` forgets the second coordinate, so
-- it sends other points than `0` to `0`.
example : Function.Surjective (AddMonoidHom.fst ℕ ℕ) ∧ AddMonoidHom.fst ℕ ℕ (0, 1) = 0 ∧ ¬ Reentered ℕ :=
  ⟨Prod.fst_surjective, rfl, fun ⟨_, _, ha, h⟩ => ha (Nat.add_eq_zero_iff.1 h).1⟩

-- Statement: CONTROL, a zero added by a completion and entered again: no positive natural number is `0`, they generate
-- the group `ℤ`, and in `ℤ` the zero is entered again from each of them.
example : (∀ n : ℕ+, (n : ℤ) ≠ 0) ∧ AddSubgroup.closure (Set.range fun n : ℕ+ => (n : ℤ)) = ⊤ ∧
    ∀ n : ℕ+, ∃ b : ℤ, (n : ℤ) + b = 0 := by
  refine ⟨fun n => by exact_mod_cast n.ne_zero, (AddSubgroup.eq_top_iff' _).2 fun z => ?_,
    fun n => ⟨-n, add_neg_cancel (n : ℤ)⟩⟩
  have h1 : (1 : ℤ) ∈ AddSubgroup.closure (Set.range fun n : ℕ+ => (n : ℤ)) :=
    AddSubgroup.subset_closure ⟨1, by simp⟩
  simpa using AddSubgroup.zsmul_mem _ h1 z

end Zeros

/-! ## § II. The die roles: one step adds any element of `R` -/

section Roles
variable {R : Type*} [AddGroup R]

/-- `Statement:` the motion on `WithZero R` whose step from `x` goes to every `x + a`, `a : R`. -/
def addAny (R : Type*) [Add R] : Motion (WithZero R) :=
  Motion.ofTotal id (fun _ => rfl) (fun x y => ∃ a : R, y = x + (a : WithZero R))

/-- `Statement:` no point steps to the new zero, itself included. -/
theorem not_step_zero {R : Type*} [Add R] (x : WithZero R) : ¬ (addAny R).step x 0 :=
  fun ⟨_, h⟩ => WithZero.coe_ne_zero ((add_eq_zero_iff _ _).1 h.symm).2

/-- `Statement:` every point steps to every element of `R`, the old zero included. -/
theorem step_coe (x : WithZero R) (b : R) : (addAny R).step x b := by
  induction x using WithZero.recZeroCoe with
  | zero => exact ⟨b, by simp⟩
  | coe a => exact ⟨-a + b, by rw [withZero_coe_add, add_neg_cancel_left]⟩

/-- `Statement:` the new zero steps to a point other than itself. -/
theorem leavesAt_zero {R : Type*} [Add R] [Nonempty R] : (addAny R).LeavesAt 0 :=
  ‹Nonempty R›.elim fun a => ⟨a, ⟨a, (zero_add _).symm⟩, WithZero.coe_ne_zero⟩

/-- `Statement:` with the arrow reversed, the new zero has no step. -/
theorem reverse_noStepAt_zero {R : Type*} [Add R] : (addAny R).reverse.NoStepAt 0 := fun b h => not_step_zero b h

/-- `Statement:` no finite run of steps from another point ends at the new zero. -/
theorem ne_zero_of_reach {R : Type*} [Add R] {x y : WithZero R} (hx : x ≠ 0)
    (h : Relation.ReflTransGen (addAny R).step x y) : y ≠ 0 := by
  induction h with
  | refl => exact hx
  | tail _ hs _ => rintro rfl; exact not_step_zero _ hs

/-- `Statement:` `NonDegenerateAt` (some point is reached that does not reach back) holds at the new
    zero and at no other point. -/
theorem nonDegenerateAt_iff (x : WithZero R) : (addAny R).NonDegenerateAt x ↔ x = 0 := by
  constructor
  · rintro ⟨a, -, h⟩
    induction x using WithZero.recZeroCoe with
    | zero => rfl
    | coe b => exact absurd (.single (step_coe a b)) h
  · rintro rfl
    exact ⟨oldZero R, .single (step_coe 0 0), fun h => ne_zero_of_reach WithZero.coe_ne_zero h rfl⟩

-- Statement: CONTROL, the ring alone: with the same steps on `R`, `NonDegenerateAt` holds nowhere.
example (x : R) : ¬ (Motion.ofTotal id (fun _ => rfl)
    (fun x y : R => ∃ a : R, y = x + a)).NonDegenerateAt x :=
  fun ⟨a, _, h⟩ => h (.single ⟨-a + x, (add_neg_cancel_left a x).symm⟩)

/-- `Statement:` under `x ↦ x * c`, `c : R`, both zeros step to themselves only: multiplying does not
    separate them. -/
theorem selfOnlyAt_mul {R : Type*} [MulZeroClass R] (c : R) :
    (Motion.ofFun fun x : WithZero R => x * c).SelfOnlyAt 0 ∧
      (Motion.ofFun fun x : WithZero R => x * c).SelfOnlyAt (oldZero R) :=
  ⟨(Motion.selfOnlyAt_ofFun_iff _ _).2 (zero_mul _), (Motion.selfOnlyAt_ofFun_iff _ _).2
    (congrArg ((↑) : R → WithZero R) (zero_mul c))⟩

end Roles

/-! ## § III. In a Hausdorff topology with adding the old zero continuous at the new zero, the new zero is isolated -/

section Closeness

/-- `Statement:` let `f` fix every point of a Hausdorff space except `a`, which it moves. Then `f` is
    continuous at `a` iff `a` is isolated. No algebra is used. -/
theorem continuousAt_iff_nhdsNE_eq_bot {X : Type*} [TopologicalSpace X] [T2Space X] {f : X → X} {a : X}
    (ha : f a ≠ a) (hf : ∀ x, x ≠ a → f x = x) : ContinuousAt f a ↔ 𝓝[≠] a = ⊥ := by
  refine ⟨fun hc => by_contra fun hne => ?_, fun h => continuousAt_of_not_accPt_top fun hA => ?_⟩
  · have : (𝓝[≠] a).NeBot := ⟨hne⟩
    exact ha ((hc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_id).1
      (eventually_nhdsWithin_of_forall hf)).eq_of_nhds
  · rw [AccPt, h, bot_inf_eq] at hA; exact hA.ne rfl

-- Statement: CONTROL, Hausdorff is used: on `ℤ` with the cofinite topology, which is T1, moving `0` to
-- `1` and fixing the rest is continuous at `0`, and `0` is not isolated.
example : ∃ (f : CofiniteTopology ℤ → CofiniteTopology ℤ) (a : CofiniteTopology ℤ),
    T1Space (CofiniteTopology ℤ) ∧ f a ≠ a ∧ (∀ x, x ≠ a → f x = x) ∧ ContinuousAt f a ∧
      𝓝[≠] a ≠ ⊥ := by
  classical
  let a : CofiniteTopology ℤ := CofiniteTopology.of (0 : ℤ)
  let b : CofiniteTopology ℤ := CofiniteTopology.of (1 : ℤ)
  have hab : b ≠ a := CofiniteTopology.of.injective.ne one_ne_zero
  refine ⟨fun x => if x = a then b else x, a, ⟨fun x => ?_⟩, by simpa using hab,
    fun x hx => by simp [hx], fun s hs => ?_, fun h => ?_⟩
  · rw [CofiniteTopology.isClosed_iff]; exact Or.inr (Set.finite_singleton x)
  · simp only [ite_true] at hs
    rw [CofiniteTopology.mem_nhds_iff] at hs
    rw [Filter.mem_map, CofiniteTopology.mem_nhds_iff]
    refine ⟨by simpa using hs.1, hs.2.subset fun x hx hxs => hx ?_⟩
    by_cases h : x = a
    · simpa [h] using hs.1
    · simpa [h] using hxs
  · have h2 : 𝓝 a = pure a := by rw [← nhdsNE_sup_pure, h, bot_sup_eq]
    have h3 := (CofiniteTopology.mem_nhds_iff.1 (h2 ▸ mem_pure.2 rfl : {a} ∈ 𝓝 a)).2
    have : Infinite (CofiniteTopology ℤ) := .of_injective _ CofiniteTopology.of.injective
    exact (Set.finite_singleton a).infinite_compl h3

/-- `Statement:` let `M` have an addition with identity `0`, a Hausdorff topology, and `e ≠ 0`
    with `x + e = x` for every `x ≠ 0`. If `x ↦ x + e` is continuous at `0` of `M`, then `0` is
    isolated. -/
theorem nhdsNE_zero_eq_bot {M : Type*} [AddZeroClass M] [TopologicalSpace M] [T2Space M] {e : M}
    (he : e ≠ 0) (hid : ∀ x : M, x ≠ 0 → x + e = x) (hc : ContinuousAt (fun x : M => x + e) 0) :
    𝓝[≠] (0 : M) = ⊥ :=
  (continuousAt_iff_nhdsNE_eq_bot (by rwa [zero_add]) hid).1 hc

variable {R : Type*} [AddZeroClass R]

/-- `Statement:` in a Hausdorff topology on `WithZero R` in which adding the old zero is continuous at
    the new zero, no family of elements of `R` tends to the new zero, along any filter but `⊥`. -/
theorem not_tendsto_zero [TopologicalSpace (WithZero R)] [T2Space (WithZero R)]
    (hc : ContinuousAt (fun x : WithZero R => x + oldZero R) 0) {ι : Type*} {l : Filter ι} [l.NeBot]
    (u : ι → R) : ¬ Tendsto (fun n => (u n : WithZero R)) l (𝓝 0) := fun h => by
  have h' : Tendsto (fun n => (u n : WithZero R)) l (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h, .of_forall fun _ => WithZero.coe_ne_zero⟩
  rw [nhdsNE_zero_eq_bot WithZero.coe_ne_zero (fun _ => add_oldZero) hc] at h'
  exact (map_neBot (f := l) (m := fun n => (u n : WithZero R))).ne (le_bot_iff.1 h')

/-- `Statement:` for every Hausdorff topology on `R` some Hausdorff topology on `WithZero R` makes
    adding the old zero continuous and `R → WithZero R` an open embedding; so in it a sequence of `R`
    tending to `0` of `R` tends to the old zero, and the hypotheses of `not_tendsto_zero` can be met. -/
theorem exists_topology_tendsto_oldZero [TopologicalSpace R] [T2Space R] :
    ∃ t : TopologicalSpace (WithZero R), @T2Space _ t ∧
      (@Continuous _ _ t t fun x : WithZero R => x + oldZero R) ∧
      @IsOpenEmbedding _ _ _ t ((↑) : R → WithZero R) ∧
      ∀ u : ℕ → R, Tendsto u atTop (𝓝 0) →
        Tendsto (fun n => (u n : WithZero R)) atTop (@nhds _ t (oldZero R)) := by
  let g : WithZero R → R ⊕ Unit := fun x => WithZero.recZeroCoe (.inr ()) .inl x
  have hg : Function.Injective g := fun x y h => by
    induction x using WithZero.recZeroCoe with
    | zero =>
      induction y using WithZero.recZeroCoe with
      | zero => rfl
      | coe b => exact absurd h (by simp [g])
    | coe a =>
      induction y using WithZero.recZeroCoe with
      | zero => exact absurd h (by simp [g])
      | coe b => exact congrArg _ (Sum.inl_injective h)
  let t : TopologicalSpace (WithZero R) := .induced g inferInstance
  have cg : Continuous g := continuous_induced_dom
  refine ⟨t, .of_injective_continuous hg cg, continuous_induced_rng.2 ?_,
    ?_, fun u hu => ?_⟩
  · have : (g ∘ fun x : WithZero R => x + oldZero R) = Sum.elim .inl (fun _ => .inl 0) ∘ g := by
      funext x
      induction x using WithZero.recZeroCoe with
      | zero => show g (0 + oldZero R) = g (oldZero R); rw [zero_add]
      | coe a => exact congrArg g (add_oldZero WithZero.coe_ne_zero)
    rw [this]
    exact (continuous_inl.sumElim continuous_const).comp cg
  · refine .of_continuous_injective_isOpenMap (continuous_induced_rng.2 continuous_inl)
      WithZero.coe_injective fun U hU => ⟨Sum.inl '' U, IsOpenEmbedding.inl.isOpenMap U hU, ?_⟩
    ext x
    induction x using WithZero.recZeroCoe with
    | zero => simp [g]
    | coe a => simp [g]
  · rw [nhds_induced, tendsto_comap_iff]
    exact (continuous_inl.tendsto (0 : R)).comp hu

end Closeness

/-! ## § IV. With division: two copies of the pole -/

section WheelMap
variable {A B : Type*} [CommSemiring A] [CommSemiring B] {S : Submonoid A} {T : Submonoid B}

/-- `Statement:` a semiring homomorphism carrying `S` into `T` induces `[x, y] ↦ [f x, f y]` on wheels
    of fractions (Carlström 2001:11, printed p. 22, the functor). -/
def wheelMap (f : A →+* B) (h : ∀ s ∈ S, f s ∈ T) : WheelFrac S → WheelFrac T :=
  Quotient.lift (fun p => mk T (f p.1, f p.2)) (by
    rintro p q ⟨s, hs, t, ht, h1, h2⟩
    exact Quotient.sound ⟨f s, h s hs, f t, h t ht,
      by rw [← map_mul, h1, map_mul], by rw [← map_mul, h2, map_mul]⟩)

/-- `Statement:` the induced map keeps sums, products, reciprocals and the two constants. -/
theorem wheelMap_ops (f : A →+* B) (h : ∀ s ∈ S, f s ∈ T) (x y : WheelFrac S) :
    wheelMap f h (Wheel.wadd x y) = Wheel.wadd (wheelMap f h x) (wheelMap f h y) ∧
      wheelMap f h (Wheel.wmul x y) = Wheel.wmul (wheelMap f h x) (wheelMap f h y) ∧
      wheelMap f h (Wheel.winv x) = Wheel.winv (wheelMap f h x) ∧
      wheelMap f h (Wheel.wzero : WheelFrac S) = Wheel.wzero ∧
      wheelMap f h (Wheel.wone : WheelFrac S) = Wheel.wone := by
  induction x, y using Quotient.inductionOn₂ with
  | _ p q =>
    refine ⟨congrArg (mk T) (Prod.ext ?_ (map_mul f _ _)),
      congrArg (mk T) (Prod.ext (map_mul f _ _) (map_mul f _ _)), rfl,
      congrArg (mk T) (Prod.ext (map_zero f) (map_one f)),
      congrArg (mk T) (Prod.ext (map_one f) (map_one f))⟩
    show f (p.1 * q.2 + q.1 * p.2) = f p.1 * f q.2 + f q.1 * f p.2
    rw [map_add, map_mul, map_mul]

end WheelMap

section Poles
variable {R : Type*} [CommSemiring R] {S : Submonoid R}

/-- `Statement:` `WithZero R` is a commutative semiring for commutative `R`; local to this file. -/
local instance withZeroCommSemiring (R : Type*) [CommSemiring R] : CommSemiring (WithZero R) :=
  { (inferInstance : Semiring (WithZero R)) with mul_comm := mul_comm }

/-- `Statement:` the nonzero elements of a nontrivial commutative semiring `R` in which a product is
    `0` only if a factor is, as a submonoid of `R`. -/
def nz (R : Type*) [CommSemiring R] [NoZeroDivisors R] [Nontrivial R] : Submonoid R where
  carrier := {a | a ≠ 0}
  one_mem' := one_ne_zero
  mul_mem' := mul_ne_zero

-- Statement: `nz R` meets the condition used below on a submonoid `S` of `R`.
example (R : Type*) [CommSemiring R] [NoZeroDivisors R] [Nontrivial R] : 0 ∉ nz R := fun h => h rfl

/-- `Statement:` a submonoid `S` of `R`, as a submonoid of `WithZero R`; the new zero is not in it, and
    the old zero is in it only if `0` of `R` is in `S`. -/
def nzW (S : Submonoid R) : Submonoid (WithZero R) where
  carrier := {x | ∃ a ∈ S, x = (a : WithZero R)}
  one_mem' := ⟨1, S.one_mem, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, S.mul_mem ha hb, rfl⟩

/-- `Statement:` the two poles of the wheel of fractions of `R`: `0` and `/0`. -/
def pole (S : Submonoid R) : Pole → WheelFrac S
  | .zero => Wheel.wzero
  | .infty => wheelInf

/-- `Statement:` four elements of the wheel of fractions of `WithZero R`: `(p, false)` is the new zero
    or its reciprocal, `(p, true)` the old zero or its reciprocal. -/
def ends (S : Submonoid R) : Pole × Bool → WheelFrac (nzW S)
  | (.zero, false) => mk _ (0, 1)
  | (.infty, false) => mk _ (1, 0)
  | (.zero, true) => mk _ (oldZero R, 1)
  | (.infty, true) => mk _ (1, oldZero R)

/-- `Statement:` the reciprocal acts on the four as `Pole.swap` on the pole, and fixes the mark. -/
theorem winv_ends (p : Pole) (b : Bool) :
    Wheel.winv (ends S (p, b)) = ends S (Pole.swap p, b) := by
  cases p <;> cases b <;> rfl

/-- `Statement:` `merge` on wheels of fractions, `[x, y] ↦ [merge x, merge y]`; it keeps sums, products,
    reciprocals, `0` and `1` (`wheelMap_ops`). -/
def mergeW (S : Submonoid R) : WheelFrac (nzW S) → WheelFrac S :=
  wheelMap (merge R) (by rintro _ ⟨a, ha, rfl⟩; exact ha)

/-- `Statement:` on the four elements merging drops the mark. -/
theorem mergeW_ends (p : Pole) (b : Bool) : mergeW S (ends S (p, b)) = pole S p := by
  cases p <;> cases b <;> rfl

/-- `Statement:` the two poles of the wheel of fractions of `R` differ iff `0` of `R` is not in `S`. -/
theorem pole_injective : Function.Injective (pole S) ↔ 0 ∉ S := by
  refine ⟨fun h => (wheelFrac_fork_open S).2 fun h' => Pole.noConfusion (@h .zero .infty h'),
    fun h0 => ?_⟩
  have h := (wheelFrac_fork_open S).1 h0
  rintro (_ | _) (_ | _) h'
  exacts [rfl, absurd h' h, absurd h'.symm h, rfl]

/-- `Statement:` in the wheel over `WithZero R`, equal classes have the new zero in the same places. -/
theorem mk_eq_zero_iff {x y x' y' : WithZero R} (h : mk (nzW S) (x, y) = mk (nzW S) (x', y')) :
    (x = 0 ↔ x' = 0) ∧ (y = 0 ↔ y' = 0) := by
  obtain ⟨_, ⟨a, _, rfl⟩, _, ⟨b, _, rfl⟩, h1, h2⟩ := Quotient.exact h
  have k : ∀ {u v : WithZero R}, (a : WithZero R) * u = b * v → (u = 0 ↔ v = 0) := by
    refine fun e => ⟨?_, ?_⟩ <;> rintro rfl <;> rw [mul_zero] at e
    exacts [(mul_eq_zero.1 e.symm).resolve_left WithZero.coe_ne_zero,
      (mul_eq_zero.1 e).resolve_left WithZero.coe_ne_zero]
  exact ⟨k h1, k h2⟩

/-- `Statement:` the four are four distinct elements, two copies of the pole, iff `0` of `R` is not in
    `S`; no domain hypothesis. -/
theorem ends_injective : Function.Injective (ends S) ↔ 0 ∉ S := by
  refine ⟨fun h h0 => ?_, fun h0 => ?_⟩
  · have : ends S (.zero, true) = ends S (.infty, true) :=
      Quotient.sound ⟨oldZero R, ⟨0, h0, rfl⟩, oldZero R, ⟨0, h0, rfl⟩,
        congrArg ((↑) : R → WithZero R) (show (0 : R) * 0 = 0 * 1 by simp),
        congrArg ((↑) : R → WithZero R) (show (0 : R) * 1 = 0 * 0 by simp)⟩
    exact Pole.noConfusion (congrArg Prod.fst (h this))
  · have o : oldZero R ≠ 0 := WithZero.coe_ne_zero
    rintro ⟨p, b⟩ ⟨q, c⟩ h
    obtain rfl : p = q := pole_injective.2 h0 (by rw [← mergeW_ends p b, h, mergeW_ends])
    cases p <;> cases b <;> cases c <;> first
      | rfl
      | exact absurd ((mk_eq_zero_iff h).1.1 rfl) o
      | exact absurd ((mk_eq_zero_iff h).1.2 rfl) o
      | exact absurd ((mk_eq_zero_iff h).2.1 rfl) o
      | exact absurd ((mk_eq_zero_iff h).2.2 rfl) o

/-- `Statement:` over each pole of the wheel of `R` lie its two copies and nothing else, iff `0` of `R`
    is not in `S`. -/
theorem mergeW_eq_pole_iff :
    (∀ (p : Pole) (x : WheelFrac (nzW S)),
      mergeW S x = pole S p ↔ x = ends S (p, false) ∨ x = ends S (p, true)) ↔ 0 ∉ S := by
  refine ⟨fun h h0 => ?_, fun h0 p x => ?_⟩
  · have hm : mergeW S (mk _ (0, 0)) = pole S .zero := Quotient.sound ⟨0, h0, 0, h0, by simp, by simp⟩
    rcases (h _ _).1 hm with h | h <;> exact one_ne_zero ((mk_eq_zero_iff h).2.1 rfl)
  have hz : ∀ x : WheelFrac (nzW S), mergeW S x = pole S .zero →
      x = ends S (.zero, false) ∨ x = ends S (.zero, true) := by
    intro x
    induction x using Quotient.inductionOn with
    | _ p =>
      obtain ⟨x, y⟩ := p
      intro h
      obtain ⟨a, ha, b, hb, h1, h2⟩ := Quotient.exact h
      replace h1 : a * merge R x = b * 0 := h1
      replace h2 : a * merge R y = b * 1 := h2
      rw [mul_zero] at h1
      rw [mul_one] at h2
      induction y using WithZero.recZeroCoe with
      | zero =>
        have hb0 : b = 0 := by rw [← h2, map_zero, mul_zero]
        exact absurd (hb0 ▸ hb) h0
      | coe d =>
        have e2 : (a : WithZero R) * d = b * 1 := by rw [mul_one]; exact congrArg _ h2
        induction x using WithZero.recZeroCoe with
        | zero => exact .inl (Quotient.sound ⟨a, ⟨a, ha, rfl⟩, b, ⟨b, hb, rfl⟩, by simp, e2⟩)
        | coe r => exact .inr (Quotient.sound ⟨a, ⟨a, ha, rfl⟩, b, ⟨b, hb, rfl⟩,
            congrArg ((↑) : R → WithZero R) (show a * r = b * 0 by rw [mul_zero]; exact h1), e2⟩)
  constructor
  · cases p with
    | zero => exact hz x
    | infty =>
      intro h
      have h' : mergeW S (Wheel.winv x) = pole S .zero := by
        rw [show mergeW S (Wheel.winv x) = Wheel.winv (mergeW S x) from
          (wheelMap_ops _ _ x x).2.2.1, h]
        exact Wheel.winv_winv _
      refine (hz _ h').imp (fun h => ?_) (fun h => ?_) <;>
        · rw [← Wheel.winv_winv x, h, winv_ends]; rfl
  · rintro (rfl | rfl) <;> exact mergeW_ends _ _

-- Statement: for every `R` and `S`, `0` in `S` included, over `0·/0` lie exactly four elements, the
-- classes `[x, y]` with `x` and `y` each one of the two zeros; they are pairwise distinct.
example (z : WheelFrac (nzW S)) :
    (mergeW S z = wheelBot ↔ z ∈ [mk (nzW S) (0, 0), mk _ (0, oldZero R), mk _ (oldZero R, 0),
      mk _ (oldZero R, oldZero R)]) ∧
    [mk (nzW S) (0, 0), mk _ (0, oldZero R), mk _ (oldZero R, 0),
      mk _ (oldZero R, oldZero R)].Nodup := by
  have o : oldZero R ≠ 0 := WithZero.coe_ne_zero
  have hb : (wheelBot : WheelFrac S) = mk S (0, 0) := by
    show mk S (0 * 1, 1 * 0) = _
    simp
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  refine ⟨⟨?_, ?_⟩, ⟨fun h => o ((mk_eq_zero_iff h).2.1 rfl), fun h => o ((mk_eq_zero_iff h).1.1 rfl),
    fun h => o ((mk_eq_zero_iff h).1.1 rfl)⟩, ⟨fun h => o ((mk_eq_zero_iff h).1.1 rfl),
    fun h => o ((mk_eq_zero_iff h).1.1 rfl)⟩, fun h => o ((mk_eq_zero_iff h).2.1 rfl)⟩
  · rw [hb]
    induction z using Quotient.inductionOn with
    | _ p =>
      obtain ⟨x, y⟩ := p
      intro h
      obtain ⟨a, ha, b, hb, h1, h2⟩ := Quotient.exact h
      replace h1 : a * merge R x = b * 0 := h1
      replace h2 : a * merge R y = b * 0 := h2
      rw [mul_zero] at h1 h2
      have k : ∀ w : WithZero R, a * merge R w = 0 → w = 0 ∨ (a : WithZero R) * w = a * oldZero R := by
        intro w hw
        induction w using WithZero.recZeroCoe with
        | zero => exact .inl rfl
        | coe r =>
          exact .inr (congrArg ((↑) : R → WithZero R) (show a * r = a * 0 by rw [mul_zero]; exact hw))
      have s : ∀ {u v : WithZero R}, (a : WithZero R) * x = a * u → (a : WithZero R) * y = a * v →
          mk (nzW S) (x, y) = mk _ (u, v) := fun h h' =>
        Quotient.sound ⟨a, ⟨a, ha, rfl⟩, a, ⟨a, ha, rfl⟩, h, h'⟩
      rcases k x h1 with rfl | hx <;> rcases k y h2 with rfl | hy
      exacts [.inl rfl, .inr (.inl (s rfl hy)), .inr (.inr (.inl (s hx rfl))), .inr (.inr (.inr (s hx hy)))]
  · rw [hb]
    rintro (rfl | rfl | rfl | rfl) <;> rfl

end Poles

/-! ## § V. Adding, from zero's side and from infinity's side

The fixed points come first; the reciprocal carries them from one side to the other (Mathlib
`Function.IsFixedPt.map`). That the new zero is never entered is a separate fact, from `add_eq_zero_iff`. -/

section Adding
variable {R : Type*}

attribute [local instance] withZeroCommSemiring

/-- `Statement:` adding `a` of `R` on the wheel of fractions over `WithZero R`. -/
def addAtZero [CommSemiring R] {S : Submonoid R} (a : R) (x : WheelFrac (nzW S)) : WheelFrac (nzW S) :=
  Wheel.wadd x (mk _ ((a : WithZero R), 1))

/-- `Statement:` the same step read from infinity: reciprocal, add `a`, reciprocal. -/
def addAtInf [CommSemiring R] {S : Submonoid R} (a : R) (x : WheelFrac (nzW S)) : WheelFrac (nzW S) :=
  Wheel.winv (addAtZero a (Wheel.winv x))

/-- `Statement:` on classes, adding `a` is `[p, q] ↦ [p + a * q, q]`. -/
theorem addAtZero_mk [CommSemiring R] {S : Submonoid R} (a : R) (p q : WithZero R) :
    addAtZero (S := S) a (mk _ (p, q)) = mk _ (p + a * q, q) := by
  show mk (nzW S) (p * 1 + a * q, q * 1) = _
  rw [mul_one, mul_one]

/-- `Statement:` on classes, the step read from infinity is `[p, q] ↦ [p, q + a * p]`. -/
theorem addAtInf_mk [CommSemiring R] {S : Submonoid R} (a : R) (p q : WithZero R) :
    addAtInf (S := S) a (mk _ (p, q)) = mk _ (p, q + a * p) := by
  show Wheel.winv (addAtZero a (mk (nzW S) (q, p))) = _
  rw [addAtZero_mk]; rfl

/-- `Statement:` the reciprocal carries the fixed points of one step to those of the other. -/
theorem isFixedPt_addAtInf_iff [CommSemiring R] {S : Submonoid R} (a : R) (x : WheelFrac (nzW S)) :
    Function.IsFixedPt (addAtInf a) x ↔ Function.IsFixedPt (addAtZero a) (Wheel.winv x) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.map (g := Wheel.winv) (fb := addAtZero a) fun y => Wheel.winv_winv _
    exact this
  · exact (congrArg Wheel.winv h).trans (Wheel.winv_winv x)

/-- `Statement:` adding `a` fixes the new infinity and the old infinity, for every `a` of `R`. -/
theorem addAtZero_infty [CommSemiring R] {S : Submonoid R} (a : R) (b : Bool) :
    Function.IsFixedPt (addAtZero a) (ends S (.infty, b)) := by
  cases b
  · change addAtZero a (mk _ (1, 0)) = mk _ (1, 0)
    rw [addAtZero_mk, mul_zero, add_zero]
  · change addAtZero a (mk _ (1, oldZero R)) = mk _ (1, oldZero R)
    rw [addAtZero_mk]
    exact congrArg (fun u => mk (nzW S) (u, oldZero R))
      (congrArg ((↑) : R → WithZero R) (show 1 + a * 0 = 1 by rw [mul_zero, add_zero]))

/-- `Statement:` read from infinity, the same step fixes the new zero and the old zero. -/
theorem addAtInf_zero [CommSemiring R] {S : Submonoid R} (a : R) (b : Bool) :
    Function.IsFixedPt (addAtInf a) (ends S (.zero, b)) :=
  (isFixedPt_addAtInf_iff a _).2 (by rw [winv_ends]; exact addAtZero_infty a b)

/-- `Statement:` adding `a` fixes the old zero iff some `s` in `S` has `s * a = 0`; in a domain with `0`
    not in `S`, iff `a = 0`. -/
theorem addAtZero_oldZero_iff [CommSemiring R] {S : Submonoid R} (a : R) :
    Function.IsFixedPt (addAtZero a) (ends S (.zero, true)) ↔ ∃ s ∈ S, s * a = 0 := by
  have e : addAtZero a (ends S (.zero, true)) = mk _ ((a : WithZero R), 1) := by
    change addAtZero a (mk _ (oldZero R, 1)) = _
    rw [addAtZero_mk, mul_one, withZero_coe_add, zero_add]
  show addAtZero a _ = _ ↔ _
  rw [e]
  constructor
  · intro h
    obtain ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, _, rfl⟩, h1, _⟩ := Quotient.exact h
    have h1' : s * a = t * 0 := WithZero.coe_inj.1 h1
    exact ⟨s, hs, h1'.trans (mul_zero t)⟩
  · rintro ⟨s, hs, h⟩
    exact Quotient.sound ⟨s, ⟨s, hs, rfl⟩, s, ⟨s, hs, rfl⟩,
      congrArg ((↑) : R → WithZero R) (show s * a = s * 0 by rw [h, mul_zero]), rfl⟩

/-- `Statement:` adding an element of `R` sends nothing to the new zero, itself included. -/
theorem addAtZero_ne [CommSemiring R] {S : Submonoid R} (a : R) (x : WheelFrac (nzW S)) :
    addAtZero a x ≠ ends S (.zero, false) := by
  induction x using Quotient.inductionOn with
  | _ p =>
    obtain ⟨p, q⟩ := p
    change addAtZero a (mk _ (p, q)) ≠ mk _ (0, 1)
    rw [addAtZero_mk]
    intro h
    have h1 := (mk_eq_zero_iff h).1.2 rfl
    have h2 : q = 0 := (mul_eq_zero.1 ((add_eq_zero_iff _ _).1 h1).2).resolve_left WithZero.coe_ne_zero
    exact one_ne_zero ((mk_eq_zero_iff h).2.1 h2)

/-- `Statement:` read from infinity, the step sends nothing to the new infinity. -/
theorem addAtInf_ne [CommSemiring R] {S : Submonoid R} (a : R) (x : WheelFrac (nzW S)) :
    addAtInf a x ≠ ends S (.infty, false) := fun h =>
  addAtZero_ne a (Wheel.winv x) (by
    have := congrArg Wheel.winv h
    rwa [addAtInf, Wheel.winv_winv, winv_ends] at this)

/-- `Statement:` add `a`, then `-a`: the same as adding the old zero, so `a` plays no part. -/
theorem addAtZero_neg_add [CommRing R] {S : Submonoid R} (a : R) (x : WheelFrac (nzW S)) :
    addAtZero (-a) (addAtZero a x) = addAtZero 0 x := by
  induction x using Quotient.inductionOn with
  | _ p =>
    change addAtZero (-a) (addAtZero a (mk _ (p.1, p.2))) = addAtZero 0 (mk _ (p.1, p.2))
    rw [addAtZero_mk, addAtZero_mk, addAtZero_mk, add_assoc, ← add_mul, withZero_coe_add, add_neg_cancel]

/-- `Statement:` the same read from infinity. -/
theorem addAtInf_neg_add [CommRing R] {S : Submonoid R} (a : R) (x : WheelFrac (nzW S)) :
    addAtInf (-a) (addAtInf a x) = addAtInf 0 x := by
  show Wheel.winv (addAtZero (-a) (Wheel.winv (Wheel.winv _))) = _
  rw [Wheel.winv_winv, addAtZero_neg_add]; rfl

/-- `Statement:` adding the old zero twice is adding it once, so everything it reaches it fixes. -/
theorem addAtZero_zero_idem [CommSemiring R] {S : Submonoid R} (x : WheelFrac (nzW S)) :
    Function.IsFixedPt (addAtZero 0) (addAtZero 0 x) := by
  induction x using Quotient.inductionOn with
  | _ p =>
    change addAtZero 0 (addAtZero 0 (mk _ (p.1, p.2))) = addAtZero 0 (mk _ (p.1, p.2))
    rw [addAtZero_mk, addAtZero_mk, add_assoc, ← add_mul, withZero_coe_add, add_zero]

/-- `Statement:` adding the old zero sends both zeros to the old zero, and read from infinity it sends
    both infinities to the old infinity. -/
theorem addAtZero_zero_ends [CommSemiring R] {S : Submonoid R} (b : Bool) :
    addAtZero 0 (ends S (.zero, b)) = ends S (.zero, true) ∧
      addAtInf 0 (ends S (.infty, b)) = ends S (.infty, true) := by
  have h : addAtZero 0 (ends S (.zero, b)) = ends S (.zero, true) := by
    cases b
    · change addAtZero 0 (mk _ (0, 1)) = mk _ (oldZero R, 1)
      rw [addAtZero_mk, mul_one, zero_add]
    · exact (addAtZero_oldZero_iff 0).2 ⟨1, S.one_mem, mul_zero 1⟩
  refine ⟨h, ?_⟩
  rw [addAtInf, winv_ends]
  exact (congrArg Wheel.winv h).trans (winv_ends _ _)

/-- `Statement:` adding the old zero once from each side sends each of the four ends to the old end of
    its pole. -/
theorem addAtInf_addAtZero_ends [CommSemiring R] {S : Submonoid R} (p : Pole) (b : Bool) :
    addAtInf 0 (addAtZero 0 (ends S (p, b))) = ends S (p, true) := by
  cases p
  · rw [(addAtZero_zero_ends b).1]; exact addAtInf_zero 0 true
  · rw [(addAtZero_infty 0 b).eq]; exact (addAtZero_zero_ends b).2

-- Statement: CONTROL: in the wheel of fractions of `R` itself, zero is entered: `[-1, 1] + [1, 1] = [0, 1]`.
example [CommRing R] (S : Submonoid R) :
    Wheel.wadd (mk S (-1, 1)) (mk S (1, 1)) = (Wheel.wzero : WheelFrac S) := by
  show mk S (-1 * 1 + 1 * 1, 1 * 1) = mk S (0, 1)
  simp

-- Statement: CONTROL: adding the NEW zero, which is not an element of `R`, moves nothing.
example [CommSemiring R] (S : Submonoid R) (x : WheelFrac (nzW S)) : Wheel.wadd x (mk _ (0, 1)) = x :=
  Wheel.wadd_zero x

-- Statement: the marks `Pole × Bool` beside the four self-maps of `Pole` (`ZeroParadox/Valuation/PoleCorners.lean`): a
-- bijection carries "swap the pole" to `swap ∘ g`, carries "mark as old" to `g ∘ cornerZero`, and sends the
-- old marks to the maps that are not one-to-one. It is one of two: composed with `swap ∘ ·` it is the other.
example : ∃ e : Pole × Bool → (Pole → Pole), Function.Bijective e ∧
    (∀ x, e (Pole.swap x.1, x.2) = Pole.swap ∘ e x) ∧ (∀ x, e (x.1, true) = e x ∘ Pole.cornerZero) ∧
    ∀ x, x.2 = true ↔ ¬ Function.Injective (e x) := by
  let e : Pole × Bool → (Pole → Pole) := fun x q => if x.2 then x.1 else if x.1 = .zero then q else Pole.swap q
  refine ⟨e, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨p, b⟩ ⟨q, c⟩ h
    have h0 := congrFun h .zero
    have h1 := congrFun h .infty
    cases p <;> cases b <;> cases q <;> cases c <;> simp_all [e, Pole.swap]
  · intro g
    rcases Pole.four_corners_exhaustive g with rfl | rfl | rfl | rfl
    exacts [⟨(.zero, true), rfl⟩, ⟨(.infty, true), rfl⟩, ⟨(.zero, false), rfl⟩, ⟨(.infty, false), rfl⟩]
  · rintro ⟨p, b⟩; cases p <;> cases b <;> funext q <;> cases q <;> rfl
  · rintro ⟨p, b⟩; cases p <;> cases b <;> funext q <;> cases q <;> rfl
  · rintro ⟨p, b⟩
    cases b
    · refine iff_of_false (by simp) (not_not.2 ?_)
      cases p
      exacts [Pole.cornerId_bijective.1, Pole.swap_bijective.1]
    · exact iff_of_true rfl fun h => Pole.noConfusion (@h .zero .infty rfl)

-- Statement: CONTROL: the match is generic. Any four points match the marks the same way, given a map `s` that is
-- its own inverse and fixes none, and a map `r` commuting with it, its own square, that moves some `a`.
example {X : Type*} (s r : X → X) (hs : ∀ x, s (s x) = x) (hf : ∀ x, s x ≠ x) (hr : ∀ x, r (r x) = r x)
    (hc : ∀ x, r (s x) = s (r x)) (a : X) (ha : r a ≠ a)
    (hX : ∀ x, x = a ∨ x = s a ∨ x = r a ∨ x = s (r a)) :
    ∃ e : Pole × Bool → X, Function.Bijective e ∧ (∀ x, e (Pole.swap x.1, x.2) = s (e x)) ∧
      ∀ x, e (x.1, true) = r (e x) := by
  let e : Pole × Bool → X := fun x =>
    match x with
    | (.zero, false) => a
    | (.infty, false) => s a
    | (.zero, true) => r a
    | (.infty, true) => s (r a)
  have h1 : r a ≠ s a := fun h => hf (r a) (by rw [← hc, ← h, hr])
  have h2 : s (r a) ≠ a := fun h => h1 (by rw [← h, hs, h])
  have h3 : s (r a) ≠ s a := fun h => ha (by rw [← hs (r a), h, hs])
  refine ⟨e, ⟨?_, fun x => ?_⟩, ?_, ?_⟩
  · rintro ⟨p, b⟩ ⟨q, c⟩ h
    cases p <;> cases b <;> cases q <;> cases c <;> first
      | rfl
      | (exfalso; revert h; simp only [e]; first
          | exact hf _ | exact (hf _).symm | exact ha | exact ha.symm | exact h1 | exact h1.symm
          | exact h2 | exact h2.symm | exact h3 | exact h3.symm)
  · rcases hX x with rfl | rfl | rfl | rfl
    exacts [⟨(.zero, false), rfl⟩, ⟨(.infty, false), rfl⟩, ⟨(.zero, true), rfl⟩, ⟨(.infty, true), rfl⟩]
  · rintro ⟨p, b⟩; cases p <;> cases b <;> simp [e, Pole.swap, hs]
  · rintro ⟨p, b⟩; cases p <;> cases b <;> simp [e, hr, hc]

end Adding

end ZeroParadox.TwoZeros

/-! ## Axiom Purity Check -/
section PurityCheck
open ZeroParadox.TwoZeros
#print axioms oldZero
#print axioms withZero_coe_add
#print axioms add_eq_zero_iff
#print axioms zero_add_add_neg
#print axioms add_oldZero
#print axioms merge
#print axioms merge_eq_zero_iff
#print axioms Reentered
#print axioms not_reentered_iff_adjoined
#print axioms same_start
#print axioms addAny
#print axioms not_step_zero
#print axioms step_coe
#print axioms leavesAt_zero
#print axioms reverse_noStepAt_zero
#print axioms ne_zero_of_reach
#print axioms nonDegenerateAt_iff
#print axioms selfOnlyAt_mul
#print axioms continuousAt_iff_nhdsNE_eq_bot
#print axioms nhdsNE_zero_eq_bot
#print axioms not_tendsto_zero
#print axioms exists_topology_tendsto_oldZero
#print axioms wheelMap
#print axioms wheelMap_ops
#print axioms withZeroCommSemiring
#print axioms nz
#print axioms nzW
#print axioms pole
#print axioms ends
#print axioms mergeW
#print axioms winv_ends
#print axioms mergeW_ends
#print axioms pole_injective
#print axioms mk_eq_zero_iff
#print axioms ends_injective
#print axioms mergeW_eq_pole_iff
#print axioms addAtZero
#print axioms addAtInf
#print axioms addAtZero_mk
#print axioms addAtInf_mk
#print axioms isFixedPt_addAtInf_iff
#print axioms addAtZero_infty
#print axioms addAtInf_zero
#print axioms addAtZero_oldZero_iff
#print axioms addAtZero_ne
#print axioms addAtInf_ne
#print axioms addAtZero_neg_add
#print axioms addAtInf_neg_add
#print axioms addAtZero_zero_idem
#print axioms addAtZero_zero_ends
#print axioms addAtInf_addAtZero_ends
end PurityCheck
