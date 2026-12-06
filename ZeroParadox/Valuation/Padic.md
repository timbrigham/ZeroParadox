# Why Q₂ rather than a discrete two-point space

Argument for the modelling choice in `ZeroParadox/Valuation/Padic.lean`. The Lean file holds the
declarations, the Engineer's Take and the per-declaration glosses.

## The three reasons

T0 fixes the representational base at p = 2. The full Q₂ structure (p-adic field,
ultrametric, clopen ball hierarchy) is not uniquely forced by AX-B1 alone — a
discrete two-point space {0, 1} would also satisfy the binary distinction. Q₂ is
chosen for three motivated reasons beyond the binary count:

- **Hierarchical approximation**: Q₂ contains nested clopen balls B(0, 2⁻ⁿ) ↘ {0}
  — a countably infinite depth hierarchy converging to 0 of Q₂. A two-point
  discrete space has no such hierarchy. This is the geometric substrate for ZPC's
  surprisal field (depth n ↦ n bits) and for L-INF (surprisal unbounded in depth).
- **Ultrametric geometry**: The strong triangle inequality (T1) and clopen ball
  structure (T2) give non-trivial topology — disjoint balls cannot be continuously
  connected (C2). Discrete spaces make this claim vacuous (no non-constant paths exist).
- **Irreversibility content**: C3 (no continuous path from x ≠ 0 to 0) uses the
  genuine total disconnectedness of Q₂ via the ultrametric; in a finite discrete
  space the argument carries no structural weight.

The formal connection from Q₂'s topology to ZPC's surprisal field and ZPD's basis
assignment is a design identification — those layers do not import ZPB as a Lean
dependency. The choice of Q₂ is a motivated modelling commitment, not a uniquely
forced consequence of AX-B1.

## Prior art for p = 2

T0's two readings of MP-1 are `t0_mp1_faithful_nonredundant` and `t0_mp1_least_prime_unique`
(with `t0_mp1_least_prime`) in `ZeroParadox/Valuation/Padic.lean`. Shannon names the base-2 unit of
information the bit, a word he credits to J. W. Tukey, and a device with two stable positions can
store one bit (C. E. Shannon, "A Mathematical Theory of Communication", Bell System Technical
Journal 27 (1948), Introduction). MP-1 minimises the number of digit values without redundancy. It
does not use the cost measure that prices a base by the number of digit values times the number of
digits it needs, whose optimum is e, so that 3 is almost always the most economical integer base
(B. Hayes, "Third Base", American Scientist 89(6), November-December 2001, doi:10.1511/2001.6.490;
the page, 490, is from the print record and was not checked against a paginated copy). For a given
range rounding can tie or reverse that ranking (two values cost 2 in base 2 and 3 in base 3).
