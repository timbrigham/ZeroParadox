-- a ring `R` with a new zero adjoined, the zero of `R` kept as a second element (`WithZero R`): a known construction (Faul, Goswami, Joubert, Manuell, arXiv:2411.12318, Definition 3.6), read as a die motion with one step = adding any element of `R`. The new zero is left and never entered, and is the only point at which `NonDegenerateAt` holds; in a Hausdorff topology in which adding the old zero is continuous it is isolated (known for both operations continuous: Bertman and Selden 1973). In the wheel of fractions over `WithZero R`, `R` a domain, the two zeros and their reciprocals are two copies of `Pole`, and merging the two zeros leaves one.
import ZeroParadox.Die
import ZeroParadox.Algebra.WheelFrac
import ZeroParadox.Valuation.PoleCorners
import Mathlib.Algebra.Ring.WithZero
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
variable {R : Type*} [Ring R]

/-- `Statement:` the zero of `R`, as an element of `WithZero R`. -/
abbrev oldZero (R : Type*) [Ring R] : WithZero R := ((0 : R) : WithZero R)

/-- `Statement:` addition on `WithZero R` restricts to addition on `R`. -/
theorem withZero_coe_add (a b : R) :
    (a : WithZero R) + (b : WithZero R) = ((a + b : R) : WithZero R) := rfl

/-- `Statement:` a sum in `WithZero R` is the new zero iff both terms are. The standard word is
    zerosumfree. -/
theorem add_eq_zero_iff (x y : WithZero R) : x + y = 0 ↔ x = 0 ∧ y = 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    induction y using WithZero.recZeroCoe with
    | zero => simp
    | coe b => exact iff_of_false (WithZero.coe_ne_zero (a := a + b)) (by simp)

/-- `Statement:` from the new zero, add `a` and then `-a`: the result is the old zero. -/
theorem zero_add_add_neg (a : R) :
    (0 : WithZero R) + (a : WithZero R) + ((-a : R) : WithZero R) = oldZero R := by
  rw [zero_add, withZero_coe_add, add_neg_cancel]

/-- `Statement:` adding the old zero fixes every element except the new zero. -/
theorem add_oldZero {x : WithZero R} (hx : x ≠ 0) : x + oldZero R = x := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a => rw [withZero_coe_add, add_zero]

/-- `Statement:` the semiring homomorphism `WithZero R → R` sending both zeros to `0` of `R` and every
    other element to itself. -/
def merge (R : Type*) [Ring R] : WithZero R →+* R where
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
theorem merge_eq_zero_iff (x : WithZero R) : merge R x = 0 ↔ x = 0 ∨ x = oldZero R := by
  induction x using WithZero.recZeroCoe with
  | zero => exact iff_of_true rfl (.inl rfl)
  | coe a =>
    exact ⟨fun h => .inr (congrArg _ h),
      fun h => h.elim (fun h => absurd h WithZero.coe_ne_zero) WithZero.coe_inj.1⟩

end Zeros

/-! ## § II. The die roles: one step adds any element of `R` -/

section Roles
variable {R : Type*} [Ring R]

/-- `Statement:` the motion on `WithZero R` whose step from `x` goes to every `x + a`, `a : R`. -/
def addAny (R : Type*) [Ring R] : Motion (WithZero R) :=
  Motion.ofTotal id (fun _ => rfl) (fun x y => ∃ a : R, y = x + (a : WithZero R))

/-- `Statement:` no point steps to the new zero, itself included. -/
theorem not_step_zero (x : WithZero R) : ¬ (addAny R).step x 0 :=
  fun ⟨_, h⟩ => WithZero.coe_ne_zero ((add_eq_zero_iff _ _).1 h.symm).2

/-- `Statement:` every point steps to every element of `R`, the old zero included. -/
theorem step_coe (x : WithZero R) (b : R) : (addAny R).step x b := by
  induction x using WithZero.recZeroCoe with
  | zero => exact ⟨b, by simp⟩
  | coe a => exact ⟨-a + b, by rw [withZero_coe_add, add_neg_cancel_left]⟩

/-- `Statement:` the new zero steps to a point other than itself. -/
theorem leavesAt_zero : (addAny R).LeavesAt 0 :=
  ⟨oldZero R, step_coe 0 0, WithZero.coe_ne_zero⟩

/-- `Statement:` with the arrow reversed, the new zero has no step. -/
theorem reverse_noStepAt_zero : (addAny R).reverse.NoStepAt 0 := fun b h => not_step_zero b h

/-- `Statement:` no finite run of steps from another point ends at the new zero. -/
theorem ne_zero_of_reach {x y : WithZero R} (hx : x ≠ 0)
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
theorem selfOnlyAt_mul (c : R) :
    (Motion.ofFun fun x : WithZero R => x * c).SelfOnlyAt 0 ∧
      (Motion.ofFun fun x : WithZero R => x * c).SelfOnlyAt (oldZero R) :=
  ⟨(Motion.selfOnlyAt_ofFun_iff _ _).2 (zero_mul _), (Motion.selfOnlyAt_ofFun_iff _ _).2
    (congrArg ((↑) : R → WithZero R) (zero_mul c))⟩

end Roles

/-! ## § III. When adding the old zero is continuous at the new zero, the new zero is isolated -/

section Closeness

/-- `Statement:` let `M` have an addition with identity `0`, a Hausdorff topology, and `e ≠ 0`
    with `x + e = x` for every `x ≠ 0`. If `x ↦ x + e` is continuous at `0` of `M`, then `0` is
    isolated. -/
theorem nhdsNE_zero_eq_bot {M : Type*} [AddZeroClass M] [TopologicalSpace M] [T2Space M] {e : M}
    (he : e ≠ 0) (hid : ∀ x : M, x ≠ 0 → x + e = x) (hc : ContinuousAt (fun x : M => x + e) 0) :
    𝓝[≠] (0 : M) = ⊥ := by
  by_contra hne
  have : (𝓝[≠] (0 : M)).NeBot := ⟨hne⟩
  have h1 : Tendsto (fun x : M => x + e) (𝓝[≠] 0) (𝓝 (0 + e)) :=
    hc.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x : M => x + e) (𝓝[≠] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun x hx => (hid x hx).symm)
  exact he (by rw [← zero_add e]; exact tendsto_nhds_unique h1 h2)

variable {R : Type*} [Ring R]

/-- `Statement:` in a Hausdorff topology on `WithZero R` in which adding the old zero is continuous at
    the new zero, no sequence of elements of `R` tends to the new zero. -/
theorem not_tendsto_zero [TopologicalSpace (WithZero R)] [T2Space (WithZero R)]
    (hc : ContinuousAt (fun x : WithZero R => x + oldZero R) 0) (u : ℕ → R) :
    ¬ Tendsto (fun n => (u n : WithZero R)) atTop (𝓝 0) := fun h => by
  have h' : Tendsto (fun n => (u n : WithZero R)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h, .of_forall fun _ => WithZero.coe_ne_zero⟩
  rw [nhdsNE_zero_eq_bot WithZero.coe_ne_zero (fun _ => add_oldZero) hc] at h'
  exact (map_neBot (f := atTop) (m := fun n => (u n : WithZero R))).ne (le_bot_iff.1 h')

/-- `Statement:` for every Hausdorff topology on `R` some Hausdorff topology on `WithZero R` makes
    adding the old zero continuous, and in it a sequence of `R` tending to `0` of `R` tends to the old
    zero. So the hypotheses of `not_tendsto_zero` can be met. -/
theorem exists_topology_tendsto_oldZero [TopologicalSpace R] [T2Space R] :
    ∃ t : TopologicalSpace (WithZero R), @T2Space _ t ∧
      (@Continuous _ _ t t fun x : WithZero R => x + oldZero R) ∧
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
  refine ⟨t, .of_injective_continuous hg cg, continuous_induced_rng.2 ?_, fun u hu => ?_⟩
  · have : (g ∘ fun x : WithZero R => x + oldZero R) = Sum.elim .inl (fun _ => .inl 0) ∘ g := by
      funext x
      induction x using WithZero.recZeroCoe with
      | zero => show g (0 + oldZero R) = g (oldZero R); rw [zero_add]
      | coe a => exact congrArg g (add_oldZero WithZero.coe_ne_zero)
    rw [this]
    exact (continuous_inl.sumElim continuous_const).comp cg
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

/-- `Statement:` the induced map keeps sums, products and reciprocals. -/
theorem wheelMap_ops (f : A →+* B) (h : ∀ s ∈ S, f s ∈ T) (x y : WheelFrac S) :
    wheelMap f h (Wheel.wadd x y) = Wheel.wadd (wheelMap f h x) (wheelMap f h y) ∧
      wheelMap f h (Wheel.wmul x y) = Wheel.wmul (wheelMap f h x) (wheelMap f h y) ∧
      wheelMap f h (Wheel.winv x) = Wheel.winv (wheelMap f h x) := by
  induction x, y using Quotient.inductionOn₂ with
  | _ p q =>
    refine ⟨congrArg (mk T) (Prod.ext ?_ (map_mul f _ _)),
      congrArg (mk T) (Prod.ext (map_mul f _ _) (map_mul f _ _)), rfl⟩
    show f (p.1 * q.2 + q.1 * p.2) = f p.1 * f q.2 + f q.1 * f p.2
    rw [map_add, map_mul, map_mul]

end WheelMap

section Poles
variable {R : Type*} [CommRing R] [IsDomain R]

/-- `Statement:` `WithZero R` is a commutative semiring for commutative `R`; local to this file. -/
local instance withZeroCommSemiring (R : Type*) [CommRing R] : CommSemiring (WithZero R) :=
  { (inferInstance : Semiring (WithZero R)) with mul_comm := mul_comm }

/-- `Statement:` the nonzero elements of `R`, as a submonoid of `R`. -/
def nz (R : Type*) [CommRing R] [IsDomain R] : Submonoid R where
  carrier := {a | a ≠ 0}
  one_mem' := one_ne_zero
  mul_mem' := mul_ne_zero

/-- `Statement:` the same elements as a submonoid of `WithZero R`; neither zero is in it. -/
def nzW (R : Type*) [CommRing R] [IsDomain R] : Submonoid (WithZero R) where
  carrier := {x | ∃ a : R, a ≠ 0 ∧ x = a}
  one_mem' := ⟨1, one_ne_zero, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_ne_zero ha hb, rfl⟩

/-- `Statement:` the two poles of the wheel of fractions of `R`: `0` and `/0`. -/
def pole (R : Type*) [CommRing R] [IsDomain R] : Pole → WheelFrac (nz R)
  | .zero => Wheel.wzero
  | .infty => wheelInf

/-- `Statement:` four elements of the wheel of fractions of `WithZero R`: `(p, false)` is the new zero
    or its reciprocal, `(p, true)` the old zero or its reciprocal. -/
def ends (R : Type*) [CommRing R] [IsDomain R] : Pole × Bool → WheelFrac (nzW R)
  | (.zero, false) => mk _ (0, 1)
  | (.infty, false) => mk _ (1, 0)
  | (.zero, true) => mk _ (oldZero R, 1)
  | (.infty, true) => mk _ (1, oldZero R)

/-- `Statement:` the reciprocal acts on the four as `Pole.swap` on the pole, and fixes the mark. -/
theorem winv_ends (p : Pole) (b : Bool) :
    Wheel.winv (ends R (p, b)) = ends R (Pole.swap p, b) := by
  cases p <;> cases b <;> rfl

/-- `Statement:` `merge` on wheels of fractions, `[x, y] ↦ [merge x, merge y]`; it keeps sums, products
    and reciprocals (`wheelMap_ops`). -/
def mergeW (R : Type*) [CommRing R] [IsDomain R] : WheelFrac (nzW R) → WheelFrac (nz R) :=
  wheelMap (merge R) (by rintro _ ⟨a, ha, rfl⟩; exact ha)

/-- `Statement:` on the four elements merging drops the mark. -/
theorem mergeW_ends (p : Pole) (b : Bool) : mergeW R (ends R (p, b)) = pole R p := by
  cases p <;> cases b <;> rfl

/-- `Statement:` the two poles of the wheel of fractions of `R` differ. -/
theorem pole_injective : Function.Injective (pole R) := by
  have h := wheelFrac_fork_open (nz R) (fun h => h rfl)
  rintro (_ | _) (_ | _) h'
  exacts [rfl, absurd h' h, absurd h'.symm h, rfl]

/-- `Statement:` the four are four distinct elements: two copies of the pole. -/
theorem ends_injective : Function.Injective (ends R) := by
  have key : ∀ {x y : WithZero R}, (∃ s ∈ nzW R, ∃ t ∈ nzW R, s * x = t * y) → (x = 0 ↔ y = 0) := by
    rintro x y ⟨_, ⟨a, _, rfl⟩, _, ⟨b, _, rfl⟩, h⟩
    constructor
    · rintro rfl
      rw [mul_zero] at h; exact (mul_eq_zero.1 h.symm).resolve_left WithZero.coe_ne_zero
    · rintro rfl
      rw [mul_zero] at h; exact (mul_eq_zero.1 h).resolve_left WithZero.coe_ne_zero
  have h0 : ends R (.zero, false) ≠ ends R (.zero, true) := fun h => by
    obtain ⟨s, hs, t, ht, h1, -⟩ := Quotient.exact h
    exact WithZero.coe_ne_zero ((key ⟨s, hs, t, ht, h1⟩).1 rfl)
  have h1 : ends R (.infty, false) ≠ ends R (.infty, true) := fun h =>
    h0 (congrArg Wheel.winv h)
  rintro ⟨p, b⟩ ⟨q, c⟩ h
  obtain rfl : p = q := pole_injective (R := R) (by rw [← mergeW_ends p b, h, mergeW_ends])
  cases p <;> cases b <;> cases c <;>
    first
    | rfl
    | exact absurd h h0
    | exact absurd h.symm h0
    | exact absurd h h1
    | exact absurd h.symm h1

/-- `Statement:` over each pole of the wheel of `R` lie exactly two elements, its two copies. -/
theorem mergeW_eq_pole_iff (p : Pole) (x : WheelFrac (nzW R)) :
    mergeW R x = pole R p ↔ x = ends R (p, false) ∨ x = ends R (p, true) := by
  have hz : ∀ x : WheelFrac (nzW R), mergeW R x = pole R .zero →
      x = ends R (.zero, false) ∨ x = ends R (.zero, true) := by
    intro x
    induction x using Quotient.inductionOn with
    | _ p =>
      obtain ⟨x, y⟩ := p
      intro h
      obtain ⟨a, ha, b, hb, h1, h2⟩ := Quotient.exact h
      have h1 : a * merge R x = b * 0 := h1
      have h2 : a * merge R y = b * 1 := h2
      rw [mul_zero] at h1
      rw [mul_one] at h2
      have hx := (merge_eq_zero_iff x).1 ((mul_eq_zero.1 h1).resolve_left ha)
      have hy : merge R y ≠ 0 := fun h => hb (by rw [← h2, h, mul_zero])
      induction y using WithZero.recZeroCoe with
      | zero => exact absurd rfl hy
      | coe d =>
        have hd : (d : WithZero R) ∈ nzW R := ⟨d, hy, rfl⟩
        have e2 : (1 : WithZero R) * d = d * 1 := by rw [one_mul, mul_one]
        rcases hx with rfl | rfl
        · exact .inl (Quotient.sound ⟨1, one_mem _, d, hd, by simp, e2⟩)
        · exact .inr (Quotient.sound ⟨1, one_mem _, d, hd,
            congrArg ((↑) : R → WithZero R) (show 1 * 0 = d * 0 by simp), e2⟩)
  constructor
  · cases p with
    | zero => exact hz x
    | infty =>
      intro h
      have h' : mergeW R (Wheel.winv x) = pole R .zero := by
        rw [show mergeW R (Wheel.winv x) = Wheel.winv (mergeW R x) from (wheelMap_ops _ _ x x).2.2, h]
        exact Wheel.winv_winv _
      refine (hz _ h').imp (fun h => ?_) (fun h => ?_) <;>
        · rw [← Wheel.winv_winv x, h, winv_ends]; rfl
  · rintro (rfl | rfl) <;> exact mergeW_ends _ _

-- Statement: over `0·/0` lie four distinct elements `[x, y]`, `x` and `y` each one of the two zeros.
example : (∀ x ∈ [0, oldZero R], ∀ y ∈ [0, oldZero R], mergeW R (mk _ (x, y)) = wheelBot) ∧
    [mk (nzW R) (0, 0), mk _ (0, oldZero R), mk _ (oldZero R, 0),
      mk _ (oldZero R, oldZero R)].Nodup := by
  have o : oldZero R ≠ 0 := WithZero.coe_ne_zero
  have hb : (wheelBot : WheelFrac (nz R)) = mk (nz R) (0, 0) := by
    show mk (nz R) (0 * 1, 1 * 0) = _
    simp
  have k : ∀ {x y x' y' : WithZero R}, mk (nzW R) (x, y) = mk (nzW R) (x', y') →
      (x = 0 ↔ x' = 0) ∧ (y = 0 ↔ y' = 0) := by
    intro x y x' y' h
    obtain ⟨_, ⟨a, _, rfl⟩, _, ⟨b, _, rfl⟩, h1, h2⟩ := Quotient.exact h
    have k : ∀ {u v : WithZero R}, (a : WithZero R) * u = b * v → (u = 0 ↔ v = 0) := by
      intro u v e
      constructor
      · rintro rfl
        rw [mul_zero] at e; exact (mul_eq_zero.1 e.symm).resolve_left WithZero.coe_ne_zero
      · rintro rfl
        rw [mul_zero] at e; exact (mul_eq_zero.1 e).resolve_left WithZero.coe_ne_zero
    exact ⟨k h1, k h2⟩
  constructor
  · intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rw [hb]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rfl
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨fun h => o ((k h).2.1 rfl), fun h => o ((k h).1.1 rfl), fun h => o ((k h).1.1 rfl)⟩,
      ⟨fun h => o ((k h).1.1 rfl), fun h => o ((k h).1.1 rfl)⟩, fun h => o ((k h).2.1 rfl)⟩

end Poles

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
#print axioms addAny
#print axioms not_step_zero
#print axioms step_coe
#print axioms leavesAt_zero
#print axioms reverse_noStepAt_zero
#print axioms ne_zero_of_reach
#print axioms nonDegenerateAt_iff
#print axioms selfOnlyAt_mul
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
#print axioms ends_injective
#print axioms mergeW_eq_pole_iff
end PurityCheck
