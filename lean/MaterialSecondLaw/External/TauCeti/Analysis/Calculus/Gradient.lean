/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti.git at 040e460d13a5, module TauCeti.Analysis.Calculus.Gradient. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
-- Private: the derivative sum and scalar rules and the symmetry of second derivatives are used
-- only inside the proofs below.

/-!
# The gradient is an isometric conjugate-linear image of the Fréchet derivative

Mathlib defines `gradient f x`, written `∇ f x`, as the Riesz representative
`(InnerProductSpace.toDual 𝕜 F).symm (fderiv 𝕜 f x)` of the Fréchet derivative of a scalar
function on an inner product space, and develops its differential calculus. This file records the
three consequences of the defining formula that come from `toDual` being a *conjugate-linear
isometric equivalence*: the gradient has the same norm as the derivative, it is additive, and it
is conjugate-homogeneous. Since `toDual` is moreover continuous, the gradient of an arbitrary
function is Borel measurable, as the Fréchet derivative is.

These are exactly what is needed to see a family of gradients as a conjugate-linear,
norm-preserving image of the corresponding family of derivatives. Over `ℝ` it is linear; for
instance, `φ ↦ ∇ φ` is linear on real-valued test functions, and `‖∇ φ‖` may be estimated by any
theorem about `‖Dφ‖`.

## Main declarations

* `TauCeti.norm_gradient_eq_norm_fderiv`: `‖∇ f x‖ = ‖fderiv 𝕜 f x‖`.
* `TauCeti.gradient_add`: additivity of the gradient at a point of differentiability.
* `TauCeti.gradient_const_smul`: `∇ (c • f) x = conj c • ∇ f x`.
* `TauCeti.gradient_of_notMem_tsupport`: the gradient vanishes off the topological support.
* `HasCompactSupport.gradient`: the gradient of a compactly supported function is compactly
  supported.
* `TauCeti.measurable_gradient`: the gradient of any function is measurable.
* `ContDiff.gradient_right`: over `ℝ`, where `toDual` is linear, the gradient of a `C^{m+1}`
  function is `Cᵐ`; `HasCompactSupport.memLp_gradient`: the gradient of a compactly supported
  `C¹` function is in `Lᵖ(μ)` for every measure `μ` finite on compact sets;
  `ContDiffAt.continuousAt_fderiv_gradient` and
  `ContDiffAt.eventually_differentiableAt_gradient`: the Hessian of a function `C²` at `x` is
  continuous at `x`, and its gradient is differentiable near `x`.
* `TauCeti.isSymmetric_of_hasFDerivAt_gradient`: over `ℝ`, the derivative of the gradient (the
  Hessian as an endomorphism of `E`) is a symmetric operator wherever it exists, provided the
  function is differentiable nearby.
* `TauCeti.norm_gradient_fderiv_apply_le`: `‖∇ (∂ᵥ f) x‖ ≤ ‖v‖ ‖D²f x‖`.
* `TauCeti.norm_iteratedFDeriv_two_sub_le_sum`: the operator norm of `D²f x - D²f y` is at most
  the sum, over an orthonormal basis `(bᵢ)`, of `‖∇ (∂_{bᵢ} f) x - ∇ (∂_{bᵢ} f) y‖`.
-/

public section

namespace TauCeti

open InnerProductSpace

open Filter
open scoped ComplexConjugate Gradient Topology

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [CompleteSpace F] {f g : F → 𝕜} {x : F}

/-- The gradient is additive wherever both summands are differentiable. -/
theorem gradient_add (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) :
    ∇ (f + g) x = ∇ f x + ∇ g x := by
  apply (toDual 𝕜 F).injective
  simp only [toDual_gradient, map_add, fderiv_add hf hg]

/-- The gradient is conjugate-homogeneous: `toDual` is conjugate-linear, so scaling the function
by `c` scales the gradient by `conj c`. Over `ℝ` the conjugation is the identity. -/
theorem gradient_const_smul (c : 𝕜) :
    ∇ (c • f) x = conj c • ∇ f x := by
  apply (toDual 𝕜 F).injective
  simp only [toDual_gradient, map_smulₛₗ, RingHomCompTriple.comp_apply, RingHom.id_apply,
    fderiv_const_smul_field, Pi.smul_apply]

/-- The gradient vanishes off the topological support of the function, as the Fréchet derivative
does. -/
@[simp]
theorem gradient_of_notMem_tsupport (h : x ∉ tsupport f) : ∇ f x = 0 := by
  rw [gradient, fderiv_of_notMem_tsupport 𝕜 h, map_zero]

/-- The gradient of a compactly supported function is compactly supported, as is its Fréchet
derivative (`HasCompactSupport.fderiv`). -/
theorem _root_.HasCompactSupport.gradient (hf : HasCompactSupport f) : HasCompactSupport (∇ f) :=
  hf.mono' fun _ hx ↦ by_contra fun h ↦ hx (gradient_of_notMem_tsupport h)

/-- Over `ℝ` the Riesz isomorphism is a linear isometry, so the gradient of a `C^{m+1}` function
is `Cᵐ`, just as its Fréchet derivative is. -/
theorem _root_.ContDiff.gradient_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m n : WithTop ℕ∞} {f : E → ℝ} (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (∇ f) :=
  (toDual ℝ E).symm.contDiff.comp (hf.fderiv_right hmn)

end TauCeti
