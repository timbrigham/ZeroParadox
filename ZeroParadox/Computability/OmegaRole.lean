-- EXPERIMENTAL (bottom-diagram probe, not a finalized layer): the untyped lambda term Omega in the die's
-- Quine-atom role, under full beta and under head beta. Curated results indexed in ZeroParadox/MANIFEST.md.

import ZeroParadox.Die

/-!
# Omega steps to itself only: the untyped lambda term `(λx. x x)(λx. x x)` in the Quine-atom role

## Engineer's Take

The bottom is also concurrently. Noun and a verb.. it reads itself

---

## Formal Overview (AI-assisted)
Full beta and head beta on de Bruijn terms as die OVER legs; `Ω` steps to itself only under both,
with controls `λx. x Ω` and `W3`, and one way to no head normal form. Directions, prior art and the
unchecked denotational bridge: `ZeroParadox/Computability/OmegaRole.md`.
-/

set_option maxHeartbeats 400000

namespace ZeroParadox.Lam

open ZeroParadox

/-! ## § I — Terms, substitution, two reductions -/

/-- `Statement:` untyped lambda terms, de Bruijn indices. -/
inductive Tm
  | var : ℕ → Tm
  | lam : Tm → Tm
  | app : Tm → Tm → Tm
  deriving DecidableEq

open Tm

/-- `Statement:` shift every index `≥ c` up by one. -/
def lift (c : ℕ) : Tm → Tm
  | var k => if k < c then var k else var (k + 1)
  | lam t => lam (lift (c + 1) t)
  | app a b => app (lift c a) (lift c b)

/-- `Statement:` substitute `s` for index `j`, lowering the indices above `j`. -/
def subst (j : ℕ) (s : Tm) : Tm → Tm
  | var k => if k = j then s else if k < j then var k else var (k - 1)
  | lam t => lam (subst (j + 1) (lift 0 s) t)
  | app a b => app (subst j s a) (subst j s b)

/-- `Statement:` full beta reduction, the compatible closure of the beta rule. -/
inductive Beta : Tm → Tm → Prop
  | beta (t u : Tm) : Beta (app (lam t) u) (subst 0 u t)
  | appL {a a' : Tm} (b : Tm) : Beta a a' → Beta (app a b) (app a' b)
  | appR (a : Tm) {b b' : Tm} : Beta b b' → Beta (app a b) (app a b')
  | lam {t t' : Tm} : Beta t t' → Beta (lam t) (lam t')

/-- `Statement:` head beta reduction: the head redex only, under abstractions, left of applications
    whose function part is not an abstraction. -/
inductive Head : Tm → Tm → Prop
  | beta (t u : Tm) : Head (app (lam t) u) (subst 0 u t)
  | appL {a a' : Tm} (b : Tm) : Head a a' → (∀ t, a ≠ lam t) → Head (app a b) (app a' b)
  | lam {t t' : Tm} : Head t t' → Head (lam t) (lam t')

/-- `Statement:` `λx. x x`. -/
def omegaHalf : Tm := lam (app (var 0) (var 0))

/-- `Statement:` `Ω = (λx. x x)(λx. x x)`. -/
def Omega : Tm := app omegaHalf omegaHalf

/-- `Statement:` the beta contractum of `Ω` is `Ω`. -/
theorem Omega_contractum : subst 0 omegaHalf (app (var 0) (var 0)) = Omega := rfl

/-- `Statement:` a variable has no full beta step. -/
theorem beta_var_none (k : ℕ) (t : Tm) : ¬ Beta (var k) t := by intro h; cases h

/-- `Statement:` `λx. x x` has no full beta step. -/
theorem beta_omegaHalf_none (t : Tm) : ¬ Beta omegaHalf t := by
  intro h
  cases h with
  | lam h' =>
    cases h' with
    | appL _ h'' => exact beta_var_none _ _ h''
    | appR _ h'' => exact beta_var_none _ _ h''

/-- `Statement:` `Ω` full-beta-steps to `t` iff `t = Ω`; both directions. -/
theorem beta_Omega_iff (t : Tm) : Beta Omega t ↔ t = Omega := by
  constructor
  · intro h
    cases h with
    | beta => rfl
    | appL _ h' => exact absurd h' (beta_omegaHalf_none _)
    | appR _ h' => exact absurd h' (beta_omegaHalf_none _)
  · rintro rfl; exact Beta.beta _ _

/-- `Statement:` `Ω` head-steps to `t` iff `t = Ω`; both directions. -/
theorem head_Omega_iff (t : Tm) : Head Omega t ↔ t = Omega := by
  constructor
  · intro h
    cases h with
    | beta => rfl
    | appL _ _ hne => exact absurd rfl (hne _)
  · rintro rfl; exact Head.beta _ _

/-! ## § II — The two motions, and Omega in the role -/

/-- `Statement:` UP the identity, OVER full beta. -/
def betaMotion : Motion Tm := Motion.ofTotal id (fun _ => rfl) Beta

/-- `Statement:` UP the identity, OVER head beta. -/
def headMotion : Motion Tm := Motion.ofTotal id (fun _ => rfl) Head

/-- `Statement:` `Ω` steps to itself and to nothing else under full beta. -/
theorem Omega_selfOnly_beta : betaMotion.SelfOnlyAt Omega :=
  ⟨(beta_Omega_iff Omega).2 rfl, fun b h => (beta_Omega_iff b).1 h⟩

/-- `Statement:` `Ω` steps to itself and to nothing else under head beta. -/
theorem Omega_selfOnly_head : headMotion.SelfOnlyAt Omega :=
  ⟨(head_Omega_iff Omega).2 rfl, fun b h => (head_Omega_iff b).1 h⟩

/-! ## § III — Controls -/

/-- `Statement:` `λx. x Ω`. -/
def xOmega : Tm := lam (app (var 0) Omega)

/-- `Statement:` `λx. x Ω` full-beta-steps to `t` iff `t = λx. x Ω`; both directions. -/
theorem beta_xOmega_iff (t : Tm) : Beta xOmega t ↔ t = xOmega := by
  constructor
  · intro h
    cases h with
    | lam h' =>
      cases h' with
      | appL _ h'' => exact absurd h'' (beta_var_none _ _)
      | appR _ h'' => rw [(beta_Omega_iff _).1 h'']; rfl
  · rintro rfl; exact Beta.lam (Beta.appR _ ((beta_Omega_iff Omega).2 rfl))

/-- `Statement:` CONTROL: `λx. x Ω` steps to itself only under full beta. -/
theorem xOmega_selfOnly_beta : betaMotion.SelfOnlyAt xOmega :=
  ⟨(beta_xOmega_iff xOmega).2 rfl, fun b h => (beta_xOmega_iff b).1 h⟩

/-- `Statement:` a variable has no head step. -/
theorem head_var_none (k : ℕ) (t : Tm) : ¬ Head (var k) t := by intro h; cases h

/-- `Statement:` `λx. x Ω` has no head step: it is a head normal form. -/
theorem xOmega_no_head (t : Tm) : ¬ Head xOmega t := by
  intro h
  cases h with
  | lam h' =>
    cases h' with
    | appL _ h'' _ => exact head_var_none _ _ h''

/-- `Statement:` CONTROL: so `λx. x Ω` does not step to itself only under head beta. -/
theorem xOmega_not_selfOnly_head : ¬ headMotion.SelfOnlyAt xOmega :=
  fun h => xOmega_no_head _ h.1

/-- `Statement:` `λx. x x x`. -/
def w3 : Tm := lam (app (app (var 0) (var 0)) (var 0))

/-- `Statement:` `W3 = (λx. x x x)(λx. x x x)`. -/
def W3 : Tm := app w3 w3

/-- `Statement:` `W3` head-steps to `t` iff `t = W3 w3`; both directions. -/
theorem head_W3_iff (t : Tm) : Head W3 t ↔ t = app (app w3 w3) w3 := by
  constructor
  · intro h
    cases h with
    | beta => rfl
    | appL _ _ hne => exact absurd rfl (hne _)
  · rintro rfl; exact Head.beta _ _

/-- `Statement:` CONTROL: `W3` does not step to itself only under head beta. -/
theorem W3_not_selfOnly_head : ¬ headMotion.SelfOnlyAt W3 := by
  intro h
  have := (head_W3_iff W3).1 h.1
  exact absurd this (by decide)

/-! ## § IV — One way: stepping to itself only excludes a head normal form -/

/-- `Statement:` `u` has no head step. -/
def HeadNF (u : Tm) : Prop := ∀ v, ¬ Head u v

/-- `Statement:` under head beta, a term stepping to itself only reaches no head normal form. One way:
    `W3` reaches none either (`W3_no_hnf`) and does not step to itself only (`W3_not_selfOnly_head`). -/
theorem no_hnf_of_selfOnly_head {t : Tm} (hs : headMotion.SelfOnlyAt t) :
    ¬ ∃ u, Relation.ReflTransGen Head t u ∧ HeadNF u := by
  rintro ⟨u, hr, hnf⟩
  rw [Motion.eq_of_reflTransGen_of_selfOnlyAt hs hr] at hnf
  exact hnf t hs.1

/-- `Statement:` `Ω` reaches no head normal form. -/
theorem Omega_no_hnf : ¬ ∃ u, Relation.ReflTransGen Head Omega u ∧ HeadNF u :=
  no_hnf_of_selfOnly_head Omega_selfOnly_head

/-- `Statement:` `W3` followed by `n` copies of the argument `w3`: `W3 w3 … w3`. -/
def w3chain : ℕ → Tm
  | 0 => W3
  | n + 1 => app (w3chain n) w3

/-- `Statement:` no `w3chain n` is an abstraction. -/
theorem w3chain_not_lam (n : ℕ) (t : Tm) : w3chain n ≠ lam t := by
  cases n <;> simp [w3chain, W3]

/-- `Statement:` the only head step from `w3chain n` goes to `w3chain (n + 1)`. -/
theorem head_w3chain (n : ℕ) (u : Tm) (h : Head (w3chain n) u) : u = w3chain (n + 1) := by
  induction n generalizing u with
  | zero => exact (head_W3_iff u).1 h
  | succ n ih =>
    have h1 : Head (app (w3chain n) w3) u := h
    generalize hc : w3chain n = c at h1
    cases h1 with
    | beta t v => exact absurd hc (w3chain_not_lam n t)
    | appL _ h' _ => subst hc; rw [ih _ h']; rfl

/-- `Statement:` `w3chain n` head-steps to `w3chain (n + 1)`. -/
theorem w3chain_step (n : ℕ) : Head (w3chain n) (w3chain (n + 1)) := by
  induction n with
  | zero => exact (head_W3_iff _).2 rfl
  | succ n ih => exact Head.appL _ ih (w3chain_not_lam n)

/-- `Statement:` `W3` reaches no head normal form under head beta. -/
theorem W3_no_hnf : ¬ ∃ u, Relation.ReflTransGen Head W3 u ∧ HeadNF u := by
  rintro ⟨u, hr, hnf⟩
  have key : ∀ u, Relation.ReflTransGen Head W3 u → ∃ n, u = w3chain n := by
    intro u hu
    induction hu with
    | refl => exact ⟨0, rfl⟩
    | tail _ hs ih => obtain ⟨n, rfl⟩ := ih; exact ⟨n + 1, head_w3chain n _ hs⟩
  obtain ⟨n, rfl⟩ := key u hr
  exact hnf _ (w3chain_step n)

-- `Reading:` CARRIER — on `Tm`, the Quine-atom role (`SelfOnlyAt`) is chart-dependent: full beta puts
-- the head normal form `λx. x Ω` in it, head beta does not. The step to "denotes the least element of
-- Scott's D-infinity" is cited in the ride-along `.md` and not checked here.

end ZeroParadox.Lam

section PurityCheck
open ZeroParadox.Lam

#print axioms Tm
#print axioms lift
#print axioms subst
#print axioms Beta
#print axioms Head
#print axioms omegaHalf
#print axioms Omega
#print axioms betaMotion
#print axioms headMotion
#print axioms xOmega
#print axioms w3
#print axioms W3
#print axioms HeadNF
#print axioms Omega_contractum
#print axioms beta_var_none
#print axioms beta_omegaHalf_none
#print axioms beta_Omega_iff
#print axioms head_Omega_iff
#print axioms Omega_selfOnly_beta
#print axioms Omega_selfOnly_head
#print axioms beta_xOmega_iff
#print axioms xOmega_selfOnly_beta
#print axioms head_var_none
#print axioms xOmega_no_head
#print axioms xOmega_not_selfOnly_head
#print axioms head_W3_iff
#print axioms W3_not_selfOnly_head
#print axioms no_hnf_of_selfOnly_head
#print axioms Omega_no_hnf
#print axioms w3chain
#print axioms w3chain_not_lam
#print axioms head_w3chain
#print axioms w3chain_step
#print axioms W3_no_hnf

end PurityCheck
