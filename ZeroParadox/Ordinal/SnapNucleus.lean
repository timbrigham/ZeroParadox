import ZeroParadox.Ordinal.Epsilon0MinMax
import Mathlib.Order.Nucleus
import ZeroParadox.Order.AdjointTemplate

set_option maxHeartbeats 400000

/-!
# The snap is a nucleus: the modality sends ⊥ of `Ordinal` to ε₀

## Engineer's Take

Is there always a system created out of the predicated object's difference itself? That was where this
started, and the next question was what of it we actually needed to realize in Lean.

From there it ran through the succession. When one instance ends, another has to begin, by definition, on
an orthogonal tangent, and the move away from zero is just one representation of that.

The object itself came from the last question. That unbounded upward system that marches toward infinity,
that very unboundedness is what creates the new instance of a new system. Is that not its own type of
boundary? It is, and that is the point where bottom stops being the floor, a thing, a noun, and becomes a
verb, an action.

---

## Formal Overview
`snapNucleus : Nucleus Ordinal` is a genuine **nucleus** — the point-free form of a Lawvere–Tierney
modality — and it sends ⊥ to ε₀. ⚠ ⊥ is the *least* seed, not a distinguished one; the modality carries
the content. Recognized structure, the frame-vs-semilattice scope, and credit outward: `ZeroParadox/Ordinal/SnapNucleus.md`.
-/

namespace ZeroParadox

open Order Ordinal

/-- **The snap as a nucleus.** The next-fixed-point of the snap-step `α ↦ ω^α` is an inflationary,
    idempotent, meet-preserving endomap of the ordinals — a genuine `Nucleus` (a point-free
    Lawvere–Tierney modality). The snap-step is normal (`isNormal_opow` at `1 < ω`); meet-preservation is
    free on a chain (a monotone map sends `min` to `min`); inflationary is `Ordinal.le_nfp`; idempotent is
    `Ordinal.nfp_fp` at the normal snap-step. -/
noncomputable def snapNucleus : Nucleus Ordinal where
  toFun := Ordinal.nfp (fun α => Ordinal.omega0 ^ α)
  map_inf' a b := by
    have hmono : Monotone (Ordinal.nfp (fun α => Ordinal.omega0 ^ α)) :=
      Ordinal.nfp_monotone (isNormal_opow one_lt_omega0).strictMono.monotone
    rcases le_total a b with h | h
    · rw [inf_eq_left.mpr h, inf_eq_left.mpr (hmono h)]
    · rw [inf_eq_right.mpr h, inf_eq_right.mpr (hmono h)]
  idempotent' x := (Ordinal.nfp_eq_self (Ordinal.nfp_fp (isNormal_opow one_lt_omega0) x)).le
  le_apply' x := Ordinal.le_nfp _ x

/-- Unfolding lemma: the nucleus acts as the next-fixed-point of the snap-step. -/
@[simp] theorem snapNucleus_apply (a : Ordinal) :
    snapNucleus a = Ordinal.nfp (fun α => Ordinal.omega0 ^ α) a := rfl

/-- **The difference generates ε₀ from the bottom.** The snap-nucleus sends the ordinal bottom ⊥ to ε₀
    (`epsilon0_eq_nfp_bot`): ⊥ the seed, ε₀ the fixed point the modality generates. ⊥ is the least
    seed rather than a distinguished one (`isLeastFixedPointFrom_nfp`). -/
theorem snapNucleus_bot : snapNucleus (⊥ : Ordinal) = epsilonZero :=
  epsilon0_eq_nfp_bot.symm

/-- **ε₀ is the generated system's closed point.** ε₀ is fixed by the snap-nucleus (a closed point /
    sublocale point): the modality has already run to completion there. -/
theorem snapNucleus_epsilon0 : snapNucleus epsilonZero = epsilonZero :=
  Ordinal.nfp_eq_self epsilonZero_fixedPoint

/-- **The difference is nontrivial at the bottom.** The snap-nucleus moves ⊥ strictly — it does not fix
    the floor, it generates ε₀ from it (`epsilon0_ne_bot`). The modality genuinely acts. -/
theorem snapNucleus_bot_ne_bot : snapNucleus (⊥ : Ordinal) ≠ (⊥ : Ordinal) := by
  rw [snapNucleus_bot]; exact epsilon0_ne_bot

/-- `Statement:` `snapNucleus` has no upper adjoint: it moves ⊥ of `Ordinal`
(`snapNucleus_bot_ne_bot`, `no_upper_adjoint_of_moves_bot`). -/
theorem snapNucleus_no_upper_adjoint :
    ¬ ∃ g : Ordinal → Ordinal, GaloisConnection (fun x => snapNucleus x) g :=
  no_upper_adjoint_of_moves_bot snapNucleus_bot_ne_bot

/-- `Statement:` the least seed whose `snapNucleus` closure reaches `y`. -/
noncomputable def snapLower (y : Ordinal) : Ordinal := sInf {x | y ≤ snapNucleus x}

/-- `Statement:` `snapLower` is the lower adjoint of `snapNucleus`
(`exists_lower_adjoint_of_wellFoundedLT`). -/
theorem snapLower_gc : GaloisConnection snapLower (fun x : Ordinal => snapNucleus x) :=
  exists_lower_adjoint_of_wellFoundedLT (fun _ _ h => snapNucleus.monotone h)
    fun y => ⟨y, snapNucleus.le_apply⟩

/-- `Statement:` `snapLower (epsilon 0) = 0`: the lower adjoint sends ε₀ to 0 of `Ordinal`, its least
element, in one step. It is not a statement that ε₀ is ⊥ of `Ordinal` (`epsilon0_ne_bot`). -/
theorem snapLower_epsilon0 : snapLower (epsilon 0) = 0 := by
  refine le_antisymm (csInf_le' ?_) bot_le
  show epsilon 0 ≤ nfp (fun a => ω ^ a) 0
  rw [← epsilon_zero_eq_nfp]

/-- `Statement:` `snapLower (epsilon 0 + 1) = epsilon 0 + 1`: one step above ε₀ the lower adjoint
fixes its argument and does not return to 0 of `Ordinal`. -/
theorem snapLower_epsilon0_add_one : snapLower (epsilon 0 + 1) = epsilon 0 + 1 := by
  have hn := isNormal_opow (a := ω) one_lt_omega0
  refine le_antisymm (csInf_le' snapNucleus.le_apply) ?_
  refine le_csInf ⟨_, snapNucleus.le_apply⟩ fun x hx => ?_
  by_contra hlt
  have hx' : x ≤ epsilon 0 := Order.le_of_lt_add_one (not_le.1 hlt)
  have : nfp (fun a => ω ^ a) x ≤ epsilon 0 :=
    nfp_le_fp hn.monotone hx' (omega0_opow_epsilon 0).le
  exact absurd (lt_of_lt_of_le (lt_add_one _) ((show _ ≤ snapNucleus x from hx).trans this))
    (lt_irrefl _)

-- Statement: CONTROL, `snapLower` is not a left inverse of `snapNucleus`: `snapNucleus 1 = ε₀`,
-- which `snapLower` sends to 0 of `Ordinal`, not to 1.
example : ¬ Function.LeftInverse snapLower (fun x : Ordinal => snapNucleus x) := by
  intro h
  have hn := isNormal_opow (a := ω) one_lt_omega0
  have h1 : snapNucleus (1 : Ordinal) = epsilon 0 := by
    rw [snapNucleus_apply]
    refine le_antisymm (nfp_le_fp hn.monotone ?_ (omega0_opow_epsilon 0).le) ?_
    · exact (lt_trans one_lt_omega0 (omega0_lt_epsilon 0)).le
    · rw [epsilon_zero_eq_nfp]; exact nfp_monotone hn.monotone zero_le_one
  have : snapLower (snapNucleus 1) = 1 := h 1
  rw [h1, snapLower_epsilon0] at this
  exact zero_ne_one this

/-- `Statement:` a nucleus on `Ordinal.{0}` exists, as a bare proposition (statement control). -/
def snapNucleusNonemptyStatement : Prop := Nonempty (Nucleus Ordinal.{0})

/-- `Statement:` `snapNucleus_bot_ne_bot`'s statement at universe 0, bare (statement control). -/
def snapNucleusBotStatement : Prop := snapNucleus.{0} (⊥ : Ordinal.{0}) ≠ (⊥ : Ordinal.{0})

example : snapNucleusNonemptyStatement := ⟨snapNucleus⟩
example : snapNucleusBotStatement := snapNucleus_bot_ne_bot

end ZeroParadox

/-! ## Axiom Purity Check

The results inherit `Classical.choice` from Mathlib's `Ordinal` fixed-point theory (`nfp`, `epsilon`).
**Status: STATEMENT-CARRIED** (`ZeroParadox/Category/ChoiceCannotBe.md`): the statements, with no proof
attached, already carry the choice (the statement controls `snapNucleusNonemptyStatement` and
`snapNucleusBotStatement`, printed below), so no proof of these statements as written can drop it. The
remaining question is a restatement on a carrier whose statements are choice-free, with two readings: a
defined one, in Lean on `E0Note`, and a derived one, on a well-founded
carrier, not located as of 2026-10-13. Where the choice enters, both readings
and the search record are in `ZeroParadox/Ordinal/SnapNucleus.md` § "Axiom footprint". -/

section PurityCheck
open ZeroParadox
#print axioms snapNucleus
#print axioms snapNucleus_bot
#print axioms snapNucleus_epsilon0
#print axioms snapNucleus_bot_ne_bot
#print axioms snapNucleus_no_upper_adjoint
#print axioms snapLower
#print axioms snapLower_gc
#print axioms snapLower_epsilon0
#print axioms snapLower_epsilon0_add_one
-- The statement controls: the statements alone.
#print axioms snapNucleusNonemptyStatement
#print axioms snapNucleusBotStatement
end PurityCheck
