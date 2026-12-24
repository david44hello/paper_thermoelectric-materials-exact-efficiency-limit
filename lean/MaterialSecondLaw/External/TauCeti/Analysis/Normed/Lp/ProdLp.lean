/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti.git at 040e460d13a5, module TauCeti.Analysis.Normed.Lp.ProdLp. Shortened: declarations that are not needed here are left out.
module

public import Mathlib

/-!
# The `ℓ^p` product: coordinate bounds, components of indicators, and block sums

Mathlib bounds each factor of `WithLp p (α × β)` by the whole (`WithLp.norm_fst_le` and
`WithLp.norm_snd_le`) and computes the norm exactly for `p = 1` and `p = 2`.  This file records
the opposite bound, valid for every exponent `1 ≤ p ≤ ∞`: the `ℓ^p` norm of a pair is at most the
sum of the norms of its two components.  For `p = 1` the bound is an identity for every pair.
It also records that the `ℓ^p` norm is monotone and positively homogeneous in the component norms.

It also records that taking a component of `WithLp p (α × β)` commutes with `Set.indicator`, as
Mathlib's `norm_indicator_eq_indicator_norm` does for the norm.

Finally, it bundles the componentwise action of two continuous linear maps `f` and `g` on
`WithLp p (α × β)` as a continuous linear map `f.withLpProdMap p g`, the continuous counterpart of
Mathlib's `LinearIsometry.withLpProdMap`. For `p = 2` and inner product spaces this is the
orthogonal block sum `f ⊕ g`. It is additive in the pair `(f, g)`, its rank is the sum of the
ranks of `f` and `g`, and its operator norm is the larger of the two operator norms.

## Main statements

* `WithLp.prod_norm_le_norm_fst_add_norm_snd` — the bound `‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖`.
* `WithLp.prod_mul_norm_le_mul_norm` — componentwise bounds `c * ‖x.i‖ ≤ d * ‖y.i‖` give
  `c * ‖x‖ ≤ d * ‖y‖`.
* `TauCeti.snd_lt_one` — a unit vector in `E × ℝ` other than `(0, 1)` has last coordinate
  strictly less than `1`.
* `WithLp.fst_indicator`, `WithLp.snd_indicator` — a component of an indicator is the indicator
  of the component.
* `ContinuousLinearMap.withLpProdMap` — the block sum `f ⊕ g` on `WithLp p (α × β)`.
* `LinearMap.rank_withLpMap` — lifting a linear map to `WithLp` preserves its rank.
* `ContinuousLinearMap.rank_withLpProdMap` — `rank (f ⊕ g) = rank f + rank g`.
* `ContinuousLinearMap.norm_withLpProdMap` — `‖f ⊕ g‖ = max ‖f‖ ‖g‖`.
-/

public section

open scoped ENNReal NNReal

universe u v

namespace TauCeti

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β : Type*} [SeminormedAddCommGroup α]
  [SeminormedAddCommGroup β]

/-- The `ℓ^p` norm of a pair is at most the sum of the norms of its two components. -/
theorem _root_.WithLp.prod_norm_le_norm_fst_add_norm_snd (x : WithLp p (α × β)) :
    ‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖ :=
  calc ‖x‖ = ‖WithLp.idemFst x + WithLp.idemSnd x‖ :=
        congrArg norm ((DFunLike.congr_fun WithLp.idemFst_add_idemSnd x).trans
          (AddMonoid.End.one_apply x)).symm
    _ ≤ ‖WithLp.idemFst x‖ + ‖WithLp.idemSnd x‖ := norm_add_le _ _
    _ = ‖x.fst‖ + ‖x.snd‖ := by
        rw [WithLp.idemFst_apply, WithLp.idemSnd_apply, WithLp.norm_toLp_fst,
          WithLp.norm_toLp_snd]

end TauCeti


