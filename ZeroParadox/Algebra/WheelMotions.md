# WheelMotions: add one, times c and the reciprocal on the wheel of fractions

Ride-along companion to `ZeroParadox/Algebra/WheelMotions.lean`. Curated results are indexed in `ZeroParadox/DieCannotBe.lean` § XIV.

## Setting

`K` is a commutative ring and `S` a submonoid of it; `a ≠ 0` is the denial of `a = 0` (*denial inequality*). Three hypotheses are named: `hS`, that `S` is the
nonzero elements of `K`; `hc`, that a nonzero factor cancels (`a ≠ 0` and `a * b = 0` give `b = 0`); `hr`, that a square is zero only at zero. In § II,
`common_fixed_iff` and `eq_bot_iff_of_map`, the second for `c` in `S`, need none of them, and `den_eq_zero` assumes all three. In § III, the two equivalences
assume `hS` and `hc`, `double_inf_ne` assumes `hS`, and `addOne_inf_bot` none. That the nonzero elements form a submonoid and `hc` both
hold when `K` is nontrivial and *without zerodivisors*, that is, `a * b = 0` gives `a = 0` or `b = 0` (an `example`). *Without zerodivisors* is not assumed, because the field of reals does not
satisfy it constructively (Lombardi and Quitté, below). By Ruitenburg (below), the reals with denial inequality have such an `S` and satisfy `hc`; that is cited, not
proved in Lean here. `hc` also follows from `hS` and stable equality (an `example`).

## What is proved

- § II. For every `K` and `S`, `0·/0` is the only element fixed by both add one and the reciprocal (`common_fixed_iff`). For `c` in `S`, none of add
  one, times `c`, reciprocal sends another element to `0·/0` (`eq_bot_iff_of_map`). Under `hS`, `hc` and `hr`, if add one fixes `[a, b]`, then `b = 0` (`den_eq_zero`).
- § III, the cost of a test for zero. Add one fixes `/0` and `0·/0` always (`addOne_inf_bot`). That *every* fixed point is one of the two holds iff
  every element of `K` is zero or not: `K` is *discrete* (`addOne_fixed_iff_discrete`). For `1 + 1 ≠ 0`, `x + x` and `x · (1 + 1)` differ at
  `/0` always (`double_inf_ne`). That they differ *only* there holds iff `¬¬ b = 0` gives `b = 0` in `K`: equality on `K` is *stable*
  (`double_differ_iff_stable`).

With excluded middle, `K` is discrete and its equality stable, so both sides of each equivalence hold. The content is that the proofs use no
excluded middle and no `Classical.choice` (the `PurityCheck` section). Neither equivalence shows that some `K` lacks a test.

`Reading:` `0·/0` is a trap for the three maps, and for `c` in `S` none of them leads into it. Two other ways in: times `0`, and `/0 + /0` (an `example` each).

## Controls

- Times `0` sends `/0` to `0·/0`, so the hypothesis on `c` is used (an `example`).
- If `1 + 1 = 0`, the two doublings agree at `/0` (an `example`).
- In the integers modulo 6, `2 * 3 = 0`, so the nonzero elements are not a submonoid. The statements that take `S` to be the nonzero elements
  do not apply there; `common_fixed_iff`, `eq_bot_iff_of_map` and `addOne_inf_bot` hold for every `S`.

## Sources

- The wheel of fractions, and that a term containing `0/0` equals `0/0`: J. Carlström, "Wheels — On Division by Zero", 2001:11, printed pp. 4-5 and 24.
- That nothing else enters `0·/0` is a short consequence of his definitions, pp. 4-5: for `c` in `S`, each of the three maps fixes `0/0` and can be undone,
  by adding `[-1, 1]`, by times `[1, c]`, and by the reciprocal (the `example` after `eq_bot_iff_of_map`, whose own proof works on pairs).
- `x + x` and `2x` differ by `0x`: his axiom (3), printed p. 5. That they differ at infinity is stated over the real and complex numbers by Dorogi, MSc thesis,
  ELTE, 2026, p. 36.
- A total inverse on a field with the inverse of `0` equal to `0` is constructive only if `x = 0` is decidable: Carlström, *Partiality and
  Choice*, thesis, Stockholm 2005, printed p. 8, and 2001:11, printed p. 8. That is about defining an inverse, not about fixed points.
- *Discrete*, *without zerodivisors*: H. Lombardi and C. Quitté, *Commutative algebra: Constructive methods*, arXiv:1605.04832v4, printed pp. 34 and
  458; the reals, printed p. 459, Remark 6.
- *Stable* equality, *denial inequality*: W. Ruitenburg, "Inequality in constructive mathematics", Notre Dame J. Formal Logic 32 (1991), 533-553,
  doi:10.1305/ndjfl/1093635926; pages 21 (Proposition 2.4) and 1 of the author's copy. His *integral domain with difference*, p. 20, has among its conditions
  that `S` is a submonoid and `hc`; p. 21, after Proposition 2.4, has that the reals with denial inequality are one.
- On the projective line over a field with `2 ≠ 0`, a parabolic map has one fixed point: Mathlib, `IsParabolic.smul_eq_self_iff`.

## Search

Not located as of 2026-12-29: the two equivalences of § III; and, for the wheel, that `0·/0` is the only common fixed point.
Searched as follows: this corpus; the pinned Mathlib; local papers; theoremsearch, informal and formal phrasings; LeanExplore; GitHub code search for Lean,
Rocq, Agda and Isabelle; pinned public repositories; Metamath; Reservoir; the open web; the works citing Carlström's 2004 journal version, as OpenAlex
lists them, by title. A null result says nothing about what exists.
