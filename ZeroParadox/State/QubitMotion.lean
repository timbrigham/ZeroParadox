import ZeroParadox.State.QubitInterference
import ZeroParadox.Die
import ZeroParadox.Information.Dial
import Mathlib.Tactic

/-!
# Orthogonal matrices as the OVER leg of a die, projections as its UP leg: running an orthogonal map's motion backwards is the transpose's motion, a quarter turn is invertible and not detailed-balance reversible, the only orthogonal UP is the identity, and the Born weight is read at the corner

## Engineer's Take

"I'm wondering if this is something that is in the die or if it's in the motion of the die. Do you know what I mean... Trying to break things down into those two separate objects I think is exactly what we've been trying to align.. and the physics stuff might be that exact seam"

"we still definitely need to hedge this appropriately. I'm all for building connections that show how these theories connect to quantum physics, and I don't think we can say today that it actually explains it, or that that's what reality is, all that good stuff. As for the math itself? That's a different story."

---
## Formal Overview (AI-assisted)
§ I reverses `Motion.ofFun`; § II orthogonal matrices on OVER; § III the quarter-turn control;
§ IV projections on UP and the corner. `Reading:` statements about real matrices; they make no
claim about physical systems.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox

open Matrix

/-! ### § I. Reversing the motion of a function -/

namespace Motion

/-- `Statement:` the reverse of `ofFun g` is `ofFun h` iff `h ∘ g = id` and `g ∘ h = id`; both
    directions. -/
theorem reverse_ofFun_eq_ofFun_iff {α : Type*} (g h : α → α) :
    (ofFun g).reverse = ofFun h ↔ Function.LeftInverse h g ∧ Function.RightInverse h g := by
  constructor
  · intro e
    have hs : ∀ x y, (x = g y) ↔ (y = h x) := fun x y =>
      iff_of_eq (congrArg (fun M : Motion α => M.step x y) e)
    exact ⟨fun y => ((hs (g y) y).1 rfl).symm, fun x => ((hs x (h x)).2 rfl).symm⟩
  · rintro ⟨hl, hr⟩
    show Motion.mk _ _ _ = Motion.mk _ _ _
    congr 1
    funext x y
    apply propext
    show x = g y ↔ y = h x
    constructor
    · rintro rfl; exact (hl y).symm
    · rintro rfl; exact (hr x).symm

/-- `Statement:` `ofFun g` equals its reverse iff `g` is an involution; both directions. -/
theorem reverse_ofFun_eq_self_iff {α : Type*} (g : α → α) :
    (ofFun g).reverse = ofFun g ↔ Function.Involutive g := by
  rw [reverse_ofFun_eq_ofFun_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

end Motion

/-! ### § II. An orthogonal matrix on the OVER leg -/

/-- `Statement:` `DetailedBalance A` at the constant weight `1` holds iff `A` is symmetric; both
    directions. -/
theorem detailedBalance_one_iff_transpose {ι R : Type*} [CommSemiring R] (A : Matrix ι ι R) :
    DetailedBalance A (fun _ => 1) ↔ Aᵀ = A := by
  constructor
  · intro h; ext i j; simpa [DetailedBalance] using (h i j).symm
  · intro h x y
    have := congrFun (congrFun h y) x
    simp only [transpose_apply] at this
    simp [this]

/-- `Statement:` for an orthogonal `A`, the reverse of `ofFun (A *ᵥ ·)` is `ofFun (Aᵀ *ᵥ ·)`. -/
theorem reverse_ofFun_mulVec_orthogonal {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : A ∈ orthogonalGroup n R) :
    (Motion.ofFun (A *ᵥ ·)).reverse = Motion.ofFun (Aᵀ *ᵥ ·) := by
  have hl : Aᵀ * A = 1 := (mem_orthogonalGroup_iff' (A := A)).1 hA
  have hr : A * Aᵀ = 1 := (mem_orthogonalGroup_iff (A := A)).1 hA
  rw [Motion.reverse_ofFun_eq_ofFun_iff]
  exact ⟨fun v => by simp [mulVec_mulVec, hl], fun v => by simp [mulVec_mulVec, hr]⟩

/-- `Statement:` for an orthogonal `A`: `DetailedBalance A` at weight `1` iff `Aᵀ = A`; `Aᵀ = A` iff
    `A * A = 1`; `A * A = 1` iff `ofFun (A *ᵥ ·)` equals its reverse; each both directions. -/
theorem orthogonal_reversible_iff {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : A ∈ orthogonalGroup n R) :
    (DetailedBalance A (fun _ => 1) ↔ Aᵀ = A) ∧ (Aᵀ = A ↔ A * A = 1) ∧
    (A * A = 1 ↔ (Motion.ofFun (A *ᵥ ·)).reverse = Motion.ofFun (A *ᵥ ·)) := by
  have hl : Aᵀ * A = 1 := (mem_orthogonalGroup_iff' (A := A)).1 hA
  refine ⟨detailedBalance_one_iff_transpose A, ⟨fun h => by rw [h] at hl; exact hl, fun h => ?_⟩, ?_⟩
  · calc Aᵀ = Aᵀ * (A * A) := by rw [h, Matrix.mul_one]
      _ = A := by rw [← Matrix.mul_assoc, hl, Matrix.one_mul]
  · rw [Motion.reverse_ofFun_eq_self_iff]
    constructor
    · intro h v; simp [mulVec_mulVec, h]
    · intro h; exact ext_iff_mulVec.mpr fun v => by simpa [mulVec_mulVec] using h v

/-- `Statement:` the motion with UP the identity and OVER the graph of `v ↦ hadamard *ᵥ v`. -/
noncomputable def hadamardMotion : Motion (Fin 2 → ℝ) := Motion.ofFun (hadamard *ᵥ ·)

/-- `Statement:` `hadamardMotion` equals its reverse, and `DetailedBalance hadamard` holds at weight
    `1`. -/
theorem hadamardMotion_reverse :
    hadamardMotion.reverse = hadamardMotion ∧ DetailedBalance hadamard (fun _ => 1) := by
  have h := orthogonal_reversible_iff hadamard_mem_orthogonalGroup
  exact ⟨h.2.2.1 hadamard_mul_self, h.1.2 hadamard_transpose⟩

/-! ### § III. Control: the quarter turn -/

/-- `Statement:` the quarter turn `[[0,-1],[1,0]]`. -/
def quarterTurn : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- `Statement:` `quarterTurn` lies in the real orthogonal group. -/
theorem quarterTurn_mem_orthogonalGroup : quarterTurn ∈ orthogonalGroup (Fin 2) ℝ := by
  rw [mem_orthogonalGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [quarterTurn, mul_apply, Fin.sum_univ_two]

/-- `Statement:` `DetailedBalance quarterTurn π` holds iff `π 1 = -π 0`; both directions. -/
theorem quarterTurn_detailedBalance_iff (π : Fin 2 → ℝ) :
    DetailedBalance quarterTurn π ↔ π 1 = -π 0 := by
  constructor
  · intro h; have := h 0 1; simp [quarterTurn] at this; linarith
  · intro h x y; fin_cases x <;> fin_cases y <;> simp [quarterTurn, h]

/-- `Statement:` `quarterTurn` is orthogonal, the reverse of its motion is the motion of its
    transpose, it is not symmetric, it squares to `-1`, its motion differs from its reverse, and
    `DetailedBalance quarterTurn π` fails for every `π` with both entries positive. -/
theorem quarterTurn_separates :
    quarterTurn ∈ orthogonalGroup (Fin 2) ℝ ∧
    (Motion.ofFun (quarterTurn *ᵥ ·)).reverse = Motion.ofFun (quarterTurnᵀ *ᵥ ·) ∧
    quarterTurnᵀ ≠ quarterTurn ∧ quarterTurn * quarterTurn = -1 ∧
    (Motion.ofFun (quarterTurn *ᵥ ·)).reverse ≠ Motion.ofFun (quarterTurn *ᵥ ·) ∧
    (∀ π : Fin 2 → ℝ, 0 < π 0 → 0 < π 1 → ¬ DetailedBalance quarterTurn π) := by
  have hQ := quarterTurn_mem_orthogonalGroup
  have hT : quarterTurnᵀ ≠ quarterTurn := by
    intro h; have := congrFun (congrFun h 0) 1; simp [quarterTurn] at this; norm_num at this
  refine ⟨hQ, reverse_ofFun_mulVec_orthogonal hQ, hT, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [quarterTurn, mul_apply, Fin.sum_univ_two]
  · intro h
    have := orthogonal_reversible_iff hQ
    exact hT (this.2.1.2 (this.2.2.2 h))
  · intro π h0 h1 h; rw [quarterTurn_detailedBalance_iff] at h; linarith

/-- `Statement:` the entrywise squares of `quarterTurn` and of its transpose are both the swap matrix
    `[[0,1],[1,0]]`, and `DetailedBalance` holds for the swap matrix at weight `1`. -/
theorem quarterTurn_entrywise_sq :
    quarterTurn.map (· ^ 2) = !![0, 1; 1, 0] ∧ quarterTurnᵀ.map (· ^ 2) = !![0, 1; 1, 0] ∧
    DetailedBalance (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) (fun _ => 1) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [quarterTurn]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [quarterTurn]
  · rw [detailedBalance_one_iff_transpose]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-! ### § IV. Projections on the UP leg, and the corner -/

/-- `Statement:` `proj0R` is idempotent. -/
theorem proj0R_mul_self : proj0R * proj0R = proj0R := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj0R, mul_apply, Fin.sum_univ_two]

/-- `Statement:` `proj1R` is idempotent. -/
theorem proj1R_mul_self : proj1R * proj1R = proj1R := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj1R, mul_apply, Fin.sum_univ_two]

/-- `Statement:` if a motion's UP is total and equal to `x ↦ A *ᵥ x` with `A` orthogonal, then
    `A = 1`. -/
theorem up_orthogonal_eq_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : A ∈ orthogonalGroup n R) (M : Motion (n → R))
    (hup : ∀ x, M.up x = Part.some (A *ᵥ x)) : A = 1 := by
  refine orthogonal_idempotent_eq_one hA (ext_iff_mulVec.mpr fun v => ?_)
  have h1 : A *ᵥ v ∈ M.up v := by rw [hup]; exact Part.mem_some _
  have h2 := M.up_idem _ _ h1
  rw [hup, Part.mem_some_iff] at h2
  rw [← mulVec_mulVec]; exact h2.symm

/-- `Statement:` a square matrix is orthogonal and idempotent iff it is `1`; both directions.
    `Reading:` the forward direction is `orthogonal_idempotent_eq_one`; Mathlib's `IsUnit.mul_eq_left`
    gives it for any unit of a monoid. -/
theorem orthogonal_and_idempotent_iff {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) : (A ∈ orthogonalGroup n R ∧ A * A = A) ↔ A = 1 :=
  ⟨fun ⟨h, h'⟩ => orthogonal_idempotent_eq_one h h',
    fun h => ⟨h ▸ one_mem _, by rw [h, Matrix.mul_one]⟩⟩

/-- `Statement:` no motion on `Fin 2 → ℝ` has total UP equal to `x ↦ hadamard *ᵥ x`. -/
theorem hadamard_not_up : ¬ ∃ M : Motion (Fin 2 → ℝ), ∀ x, M.up x = Part.some (hadamard *ᵥ x) := by
  rintro ⟨M, hM⟩
  have := up_orthogonal_eq_one hadamard_mem_orthogonalGroup M hM
  have h01 := congrFun (congrFun this 0) 1
  simp [hadamard_apply, hadamardPM, invSqrtTwo] at h01

/-- `Statement:` the corner of `hadamardMotion` does not fire. -/
theorem not_corner_hadamardMotion : ¬ hadamardMotion.Corner := by
  rintro ⟨y, b, z, -, -, hz, hne⟩
  exact hne (Part.mem_some_iff.1 hz)

/-- `Statement:` the motion with UP `x ↦ proj0R *ᵥ x` and OVER the graph of `v ↦ hadamard *ᵥ v`. -/
noncomputable def proj0HadamardMotion : Motion (Fin 2 → ℝ) :=
  Motion.ofTotal (proj0R *ᵥ ·) (fun x => by rw [mulVec_mulVec, proj0R_mul_self])
    (fun x y => y = hadamard *ᵥ x)

/-- `Statement:` the corner of `proj0HadamardMotion` fires, from the landing `ket0R` through
    `hadamard *ᵥ ket0R`; UP sends that point to `(1/√2, 0)`, whose squared norm is `coinStep 0 0`. -/
theorem corner_proj0HadamardMotion :
    proj0HadamardMotion.Corner ∧
    proj0R *ᵥ (hadamard *ᵥ ket0R) = ![invSqrtTwo, 0] ∧
    (proj0R *ᵥ (hadamard *ᵥ ket0R)) ⬝ᵥ (proj0R *ᵥ (hadamard *ᵥ ket0R)) = coinStep 0 0 := by
  have hz : proj0R *ᵥ (hadamard *ᵥ ket0R) = ![invSqrtTwo, 0] := by
    rw [hadamard_mulVec_ket0R]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, proj0R, Fin.sum_univ_two]
  refine ⟨⟨ket0R, hadamard *ᵥ ket0R, ![invSqrtTwo, 0], ?_, rfl, ?_, ?_⟩, hz, ?_⟩
  · show ket0R ∈ Part.some (proj0R *ᵥ ket0R)
    rw [Part.mem_some_iff]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, proj0R, ket0R, Fin.sum_univ_two]
  · show _ ∈ Part.some (proj0R *ᵥ (hadamard *ᵥ ket0R)); rw [hz]; exact Part.mem_some _
  · rw [hadamard_mulVec_ket0R]; intro h
    have := congrFun h 1; simp [invSqrtTwo] at this; exact absurd this.symm (by positivity)
  · rw [hz]; simp [dotProduct, Fin.sum_univ_two, coinStep, invSqrtTwo_mul_self]

/-- `Statement:` for any real `2 × 2` matrix `A` and basis vector `Pi.single j 1`, the squared norm of
    `proj0R *ᵥ (A *ᵥ Pi.single j 1)` is `(A 0 j) ^ 2` and that of `proj1R *ᵥ (A *ᵥ Pi.single j 1)` is
    `(A 1 j) ^ 2`, as entries of `A.map (· ^ 2)`. -/
theorem born_at_corner (A : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2) :
    (proj0R *ᵥ (A *ᵥ Pi.single j 1)) ⬝ᵥ (proj0R *ᵥ (A *ᵥ Pi.single j 1)) = A.map (· ^ 2) 0 j ∧
    (proj1R *ᵥ (A *ᵥ Pi.single j 1)) ⬝ᵥ (proj1R *ᵥ (A *ᵥ Pi.single j 1)) = A.map (· ^ 2) 1 j := by
  fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_two, proj0R, proj1R, sq, Pi.single_apply]

end ZeroParadox

section PurityCheck
open ZeroParadox

#print axioms Motion.reverse_ofFun_eq_ofFun_iff
#print axioms Motion.reverse_ofFun_eq_self_iff
#print axioms detailedBalance_one_iff_transpose
#print axioms reverse_ofFun_mulVec_orthogonal
#print axioms orthogonal_reversible_iff
#print axioms hadamardMotion
#print axioms hadamardMotion_reverse
#print axioms quarterTurn
#print axioms quarterTurn_mem_orthogonalGroup
#print axioms quarterTurn_detailedBalance_iff
#print axioms quarterTurn_separates
#print axioms quarterTurn_entrywise_sq
#print axioms proj0R_mul_self
#print axioms proj1R_mul_self
#print axioms up_orthogonal_eq_one
#print axioms orthogonal_and_idempotent_iff
#print axioms hadamard_not_up
#print axioms not_corner_hadamardMotion
#print axioms proj0HadamardMotion
#print axioms corner_proj0HadamardMotion
#print axioms born_at_corner

end PurityCheck
