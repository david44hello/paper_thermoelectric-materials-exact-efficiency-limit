/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti.git at 040e460d13a5, module TauCeti.Analysis.Sobolev.W1p.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Dual
public import MaterialSecondLaw.External.TauCeti.Analysis.Sobolev.TestFunctionLp
import MaterialSecondLaw.External.TauCeti.Analysis.Normed.Lp.ProdLp
import MaterialSecondLaw.External.TauCeti.MeasureTheory.Function.Lp.Norm
import MaterialSecondLaw.External.TauCeti.Analysis.Sobolev.GraphStep
import MaterialSecondLaw.External.TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# First-order weak Sobolev spaces

This file constructs the first-order, real-valued Sobolev space `W^{1,p}(Ω)` on an open subset
of a finite-dimensional real inner product space `E`. An element is an `Lᵖ` value-gradient jet
`(u, ∇u)` satisfying the distributional integration-by-parts pairing against test functions, and
this closed-subspace definition is identified with the weak Fréchet derivative predicate
`TauCeti.HasWeakFDerivOn`. The definitions do not assume finite dimension, but on an
infinite-dimensional `E` every compactly supported continuous function vanishes
(`HasCompactSupport.eq_zero_or_finiteDimensional`), so every test function is zero and every jet
is a member.

The quotient issue is handled at the definition boundary.  Both components of a jet are `Lp`
classes for `μ.restrict Ω`, and the weak relation is the one of the generic closed
weak-derivative graph `TauCeti.weakDerivStepSubmodule` over `Lᵖ(Ω)` with the identity base:
`TauCeti.w1pSubmodule` is its preimage under the continuous linear map that keeps the value and
reads the gradient as the field of functionals `⟪·, ∇u x⟫`.

Consequently the admissible jets form an intersection of kernels of continuous linear
functionals.  This makes `TauCeti.W1p` a closed subspace of the ambient Bochner `Lᵖ` space, and
hence complete when `E` is complete.
The theorem `TauCeti.mem_w1pSubmodule_iff_hasWeakFDerivOn` identifies this closed subspace
definition with the weak-derivative predicate, so the construction does not replace the
distributional condition by a merely formal closedness assumption.

The pointwise jet uses the Euclidean product norm on `ℝ × E`.  Thus at `p = 2` the inherited norm
is the usual Hilbert norm

`(‖u‖²₂ + ‖∇u‖²₂)¹⁄²`,

which is the space needed for energy methods in PDE.  No boundedness or
boundary regularity of `Ω` is used.

The ambient jet projections and component norm estimates only require `E` to be a real normed
space. The inner product is needed to interpret the gradient as a weak derivative.

## Main declarations

* `TauCeti.Sobolev1Jet`: the value-gradient fibre `ℝ × E` with its Euclidean product norm.
* `TauCeti.w1pSubmodule`: the closed subspace of jets annihilating every weak-derivative test.
* `TauCeti.W1p`: the corresponding normed space (complete when `E` is complete).
* `TauCeti.mem_w1pSubmodule_iff_hasWeakFDerivOn`: membership is exactly weak
  differentiability of the value component with the recorded gradient.
* `TauCeti.W1p.valueL` and `TauCeti.W1p.gradientL`: the two components as continuous linear
  projections from the Sobolev space, with `TauCeti.W1p.value_coe` and
  `TauCeti.W1p.gradient_coe` identifying them with the components of the ambient jet.
* `TauCeti.W1p.locallyIntegrableOn_gradient`: the weak gradient is locally integrable on `Ω`.
* `TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero`: the weak gradient vanishes wherever
  the value vanishes on an open subset.
* `TauCeti.W1p.const`: on a domain of finite measure, a constant function is an element of
  `W^{1,p}(Ω)` with weak gradient `0`.
* `TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn`: a `C¹` function on `Ω` with `u` and
  `∇u` in `Lᵖ(Ω)` is an element of `W^{1,p}(Ω)`.
* `TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact`: a function of class
  `C¹` on an open set `U` is an element of `W^{1,p}(Ω)` for every `Ω` inside a compact subset
  of `U`.
* `TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap`: on a bounded `Ω`, a continuous
  linear functional is an element of `W^{1,p}(Ω)` whose weak gradient is its dual vector.
* `TauCeti.W1p.ofExponentLE`: on a domain of finite measure, `W^{1,q}(Ω) ⊆ W^{1,p}(Ω)` for
  `p ≤ q`.

## References

The graph-space construction and completeness argument follow L. C. Evans, *Partial Differential
Equations*, Chapter 5, §5.2.  The continuous annihilator presentation is the quotient-respecting
version of the standard proof that weak differentiation is a closed operator on `Lᵖ`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped Distributions InnerProductSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
variable {mu : Measure E} {Omega : Opens E} {p : ENNReal}

/-! ### Bochner `Lᵖ` Sobolev jets -/

/-- The fibre of a first-order scalar Sobolev jet: a value and its gradient, with the Euclidean
product norm. -/
abbrev Sobolev1Jet (E : Type*) :=
  WithLp 2 (ℝ × E)

/-- The ambient Bochner `Lᵖ` space of value-gradient jets on `Ω`. -/
abbrev Sobolev1JetLp (mu : Measure E) (Omega : Opens E) (p : ENNReal) :=
  Lp (Sobolev1Jet E) p (mu.restrict Omega)

private theorem memLp_assembleSobolev1Jet (u : Lp ℝ p (mu.restrict Omega))
    (g : Lp E p (mu.restrict Omega)) :
    MemLp (fun x => WithLp.toLp 2 (u x, g x)) p (mu.restrict Omega) := by
  apply MemLp.of_fst_of_snd_prodLp
  exact ⟨by simpa only [WithLp.toLp_fst] using Lp.memLp u,
    by simpa only [WithLp.toLp_snd] using Lp.memLp g⟩

private def assembleSobolev1JetLp (u : Lp ℝ p (mu.restrict Omega))
    (g : Lp E p (mu.restrict Omega)) : Sobolev1JetLp mu Omega p :=
  (memLp_assembleSobolev1Jet u g).toLp fun x => WithLp.toLp 2 (u x, g x)

private theorem assembleSobolev1JetLp_apply_ae (u : Lp ℝ p (mu.restrict Omega))
    (g : Lp E p (mu.restrict Omega)) :
    ∀ᵐ x ∂mu.restrict Omega,
      assembleSobolev1JetLp u g x = WithLp.toLp 2 (u x, g x) := by
  exact (memLp_assembleSobolev1Jet u g).coeFn_toLp

section NormedSpace

variable [NormedSpace ℝ E] [Fact (1 <= p)]

/-- The continuous linear projection from an `Lᵖ` Sobolev jet to its value component. -/
def Sobolev1JetLp.valueL :
    Sobolev1JetLp mu Omega p →L[ℝ] Lp ℝ p (mu.restrict Omega) :=
  (WithLp.fstL 2 ℝ ℝ E).compLpL p (mu.restrict Omega)

/-- The value component of an `Lᵖ` Sobolev jet. -/
def Sobolev1JetLp.value (J : Sobolev1JetLp mu Omega p) : Lp ℝ p (mu.restrict Omega) :=
  Sobolev1JetLp.valueL J

/-- Applying the bundled value projection gives the value component of a Sobolev jet. -/
@[simp]
theorem Sobolev1JetLp.valueL_apply (J : Sobolev1JetLp mu Omega p) :
    Sobolev1JetLp.valueL J = Sobolev1JetLp.value J := (rfl)

/-- The bundled value projection is postcomposition with the first projection of the fibre. -/
theorem Sobolev1JetLp.valueL_eq_compLpL :
    Sobolev1JetLp.valueL (mu := mu) (Omega := Omega) (p := p) =
      (WithLp.fstL 2 ℝ ℝ E).compLpL p (mu.restrict Omega) := (rfl)

/-- The continuous linear projection from an `Lᵖ` Sobolev jet to its gradient component. -/
def Sobolev1JetLp.gradientL :
    Sobolev1JetLp mu Omega p →L[ℝ] Lp E p (mu.restrict Omega) :=
  (WithLp.sndL 2 ℝ ℝ E).compLpL p (mu.restrict Omega)

/-- The gradient component of an `Lᵖ` Sobolev jet. -/
def Sobolev1JetLp.gradient (J : Sobolev1JetLp mu Omega p) : Lp E p (mu.restrict Omega) :=
  Sobolev1JetLp.gradientL J

/-- Applying the bundled gradient projection gives the gradient component of a Sobolev jet. -/
@[simp]
theorem Sobolev1JetLp.gradientL_apply (J : Sobolev1JetLp mu Omega p) :
    Sobolev1JetLp.gradientL J = Sobolev1JetLp.gradient J := (rfl)

/-- The bundled gradient projection is postcomposition with the second projection of the fibre. -/
theorem Sobolev1JetLp.gradientL_eq_compLpL :
    Sobolev1JetLp.gradientL (mu := mu) (Omega := Omega) (p := p) =
      (WithLp.sndL 2 ℝ ℝ E).compLpL p (mu.restrict Omega) := (rfl)

/-- The value component of a Sobolev jet is, almost everywhere on `Ω`, the first coordinate of the
jet. -/
@[simp]
theorem Sobolev1JetLp.value_apply_ae (J : Sobolev1JetLp mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      Sobolev1JetLp.value J x = WithLp.fst (J x) := by
  rw [← Sobolev1JetLp.valueL_apply, Sobolev1JetLp.valueL_eq_compLpL]
  filter_upwards [(WithLp.fstL 2 ℝ ℝ E).coeFn_compLpL J] with x hx
  simpa only [WithLp.fstL_apply] using hx

/-- The gradient component of a Sobolev jet is, almost everywhere on `Ω`, the second coordinate of
the jet. -/
@[simp]
theorem Sobolev1JetLp.gradient_apply_ae (J : Sobolev1JetLp mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      Sobolev1JetLp.gradient J x = WithLp.snd (J x) := by
  rw [← Sobolev1JetLp.gradientL_apply, Sobolev1JetLp.gradientL_eq_compLpL]
  filter_upwards [(WithLp.sndL 2 ℝ ℝ E).coeFn_compLpL J] with x hx
  simpa only [WithLp.sndL_apply] using hx

-- `Sobolev1JetLp` abbreviates an `Lp` space, and Mathlib's `MeasureTheory.Lp.ext` is `@[ext high]`;
-- the priority puts this lemma before it.
/-- Two Sobolev jets are equal when their value and gradient components are equal. -/
@[ext high + 1]
theorem Sobolev1JetLp.ext {J K : Sobolev1JetLp mu Omega p}
    (hvalue : Sobolev1JetLp.value J = Sobolev1JetLp.value K)
    (hgradient : Sobolev1JetLp.gradient J = Sobolev1JetLp.gradient K) : J = K := by
  apply Lp.ext
  have hvalue_ae : Sobolev1JetLp.value J =ᵐ[mu.restrict Omega]
      Sobolev1JetLp.value K := by
    rwa [← Lp.ext_iff]
  have hgradient_ae : Sobolev1JetLp.gradient J =ᵐ[mu.restrict Omega]
      Sobolev1JetLp.gradient K := by
    rwa [← Lp.ext_iff]
  filter_upwards [Sobolev1JetLp.value_apply_ae J, Sobolev1JetLp.value_apply_ae K,
    Sobolev1JetLp.gradient_apply_ae J, Sobolev1JetLp.gradient_apply_ae K,
    hvalue_ae, hgradient_ae] with x hJvalue hKvalue hJgradient hKgradient hvalue hgradient
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).injective
  apply Prod.ext
  · simpa only [WithLp.prodContinuousLinearEquiv_apply, WithLp.fst, hJvalue, hKvalue] using hvalue
  · simpa only [WithLp.prodContinuousLinearEquiv_apply, WithLp.snd, hJgradient, hKgradient]
      using hgradient

/-- The norm of a Sobolev jet is at most the sum of the norms of its value and gradient
components. -/
theorem Sobolev1JetLp.norm_le_norm_value_add_norm_gradient (J : Sobolev1JetLp mu Omega p) :
    ‖J‖ ≤ ‖Sobolev1JetLp.value J‖ + ‖Sobolev1JetLp.gradient J‖ := by
  have hle : ∀ᵐ x ∂mu.restrict Omega,
      ‖J x‖ ≤ 1 * ‖Sobolev1JetLp.value J x‖ + 1 * ‖Sobolev1JetLp.gradient J x‖ := by
    filter_upwards [Sobolev1JetLp.value_apply_ae J, Sobolev1JetLp.gradient_apply_ae J]
      with x hv hg
    rw [one_mul, one_mul, hv, hg]
    exact WithLp.prod_norm_le_norm_fst_add_norm_snd (J x)
  simpa using Lp.norm_le_add_of_ae_norm_le zero_le_one zero_le_one hle

@[simp]
private theorem value_assembleSobolev1JetLp (u : Lp ℝ p (mu.restrict Omega))
    (g : Lp E p (mu.restrict Omega)) :
    Sobolev1JetLp.value (assembleSobolev1JetLp u g) = u := by
  apply Lp.ext
  filter_upwards [Sobolev1JetLp.value_apply_ae (assembleSobolev1JetLp u g),
    assembleSobolev1JetLp_apply_ae u g] with x hvalue hassemble
  simpa only [hassemble, WithLp.toLp_fst] using hvalue

@[simp]
private theorem gradient_assembleSobolev1JetLp (u : Lp ℝ p (mu.restrict Omega))
    (g : Lp E p (mu.restrict Omega)) :
    Sobolev1JetLp.gradient (assembleSobolev1JetLp u g) = g := by
  apply Lp.ext
  filter_upwards [Sobolev1JetLp.gradient_apply_ae (assembleSobolev1JetLp u g),
    assembleSobolev1JetLp_apply_ae u g] with x hgradient hassemble
  simpa only [hassemble, WithLp.toLp_snd] using hgradient

end NormedSpace

variable [InnerProductSpace ℝ E] [Fact (1 <= p)]

/-- The candidate weak Fréchet derivative recorded by the gradient component of a Sobolev jet. -/
def Sobolev1JetLp.candidateWeakFDeriv (J : Sobolev1JetLp mu Omega p) : E → E →L[ℝ] ℝ :=
  fun x => innerSL ℝ (Sobolev1JetLp.gradient J x)

@[simp]
theorem Sobolev1JetLp.candidateWeakFDeriv_apply (J : Sobolev1JetLp mu Omega p) (x v : E) :
    Sobolev1JetLp.candidateWeakFDeriv J x v = ⟪v, Sobolev1JetLp.gradient J x⟫_ℝ := by
  rw [Sobolev1JetLp.candidateWeakFDeriv, innerSL_apply_apply, real_inner_comm]

/-! ### The weak Sobolev space `W^{1,p}(Ω)` -/

variable [OpensMeasurableSpace E] [mu.IsAddHaarMeasure]

/-- A value-gradient jet as a jet of `TauCeti.weakDerivStepSubmodule` over `Lᵖ(Ω)`: the value is
kept, and the `E`-valued gradient becomes the field of continuous linear functionals
`x ↦ ⟪·, ∇u x⟫`. -/
private def toWeakDerivStepJet :
    Sobolev1JetLp mu Omega p →L[ℝ]
      WeakDerivStepJetLp mu Omega p (Lp ℝ p (mu.restrict Omega)) ℝ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (Sobolev1JetLp.valueL.prod
      (((innerSL ℝ (E := E)).compLpL p (mu.restrict Omega)).comp Sobolev1JetLp.gradientL))

omit [OpensMeasurableSpace E] [mu.IsAddHaarMeasure] in
/-- The first component of `toWeakDerivStepJet J` is the value of `J`. -/
private theorem fst_toWeakDerivStepJet (J : Sobolev1JetLp mu Omega p) :
    WithLp.fst (toWeakDerivStepJet J) = Sobolev1JetLp.value J := by
  simp only [toWeakDerivStepJet, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.prod_apply,
    WithLp.toLp_fst, Sobolev1JetLp.valueL_apply]

omit [OpensMeasurableSpace E] [mu.IsAddHaarMeasure] in
/-- The second component of `toWeakDerivStepJet J` is the gradient of `J`, read as the field of
functionals `x ↦ ⟪·, ∇u x⟫`. -/
private theorem snd_toWeakDerivStepJet (J : Sobolev1JetLp mu Omega p) :
    WithLp.snd (toWeakDerivStepJet J) =
      (innerSL ℝ (E := E)).compLpL p (mu.restrict Omega) (Sobolev1JetLp.gradient J) := by
  simp only [toWeakDerivStepJet, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.prod_apply,
    WithLp.toLp_snd, Sobolev1JetLp.gradientL_apply]

/-- The first-order weak Sobolev subspace: the preimage of the closed weak-derivative graph
`TauCeti.weakDerivStepSubmodule` over `Lᵖ(Ω)`, with the identity base, under the map reading the
gradient of a jet as a field of functionals.  Its members are the `Lᵖ` value-gradient jets
satisfying the weak integration-by-parts identity against every test function
(`TauCeti.mem_w1pSubmodule_iff`). -/
def w1pSubmodule (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ENNReal)
    [Fact (1 <= p)] : ClosedSubmodule ℝ (Sobolev1JetLp mu Omega p) :=
  (weakDerivStepSubmodule mu Omega p
    (ContinuousLinearMap.id ℝ (Lp ℝ p (mu.restrict Omega)))).comap toWeakDerivStepJet

/-- The first-order, real-valued weak Sobolev space `W^{1,p}(Ω)`, represented by its value and
weak gradient. -/
abbrev W1p (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ENNReal)
    [Fact (1 <= p)] := (w1pSubmodule mu Omega p).toSubmodule

/-- `W^{1,p}(Ω)` is complete in its value-gradient graph norm. -/
instance [CompleteSpace E] : CompleteSpace (W1p mu Omega p) :=
  (w1pSubmodule mu Omega p).isClosed.completeSpace_coe

/-- The continuous linear projection from `W1p` to its `Lᵖ` value component. -/
def W1p.valueL : W1p mu Omega p →L[ℝ] Lp ℝ p (mu.restrict Omega) :=
  Sobolev1JetLp.valueL.comp (w1pSubmodule mu Omega p).toSubmodule.subtypeL

/-- The `Lᵖ` value component of a Sobolev function. -/
def W1p.value (u : W1p mu Omega p) : Lp ℝ p (mu.restrict Omega) :=
  W1p.valueL u

@[simp]
theorem W1p.valueL_apply (u : W1p mu Omega p) : W1p.valueL u = W1p.value u := (rfl)

/-- The continuous linear projection from `W1p` to its `Lᵖ` weak-gradient component. -/
def W1p.gradientL : W1p mu Omega p →L[ℝ] Lp E p (mu.restrict Omega) :=
  Sobolev1JetLp.gradientL.comp (w1pSubmodule mu Omega p).toSubmodule.subtypeL

/-- The `Lᵖ` weak-gradient component of a Sobolev function. -/
def W1p.gradient (u : W1p mu Omega p) : Lp E p (mu.restrict Omega) :=
  W1p.gradientL u

@[simp]
theorem W1p.gradientL_apply (u : W1p mu Omega p) : W1p.gradientL u = W1p.gradient u := (rfl)

/-- `W1p.valueL` is the ambient jet projection precomposed with the inclusion, so the Sobolev
value component *is* the value component of the underlying ambient jet. -/
theorem W1p.value_coe (u : W1p mu Omega p) :
    W1p.value u = Sobolev1JetLp.value (u : Sobolev1JetLp mu Omega p) := (rfl)

/-- The Sobolev value component agrees almost everywhere with the first component of its
ambient value-gradient jet. -/
theorem W1p.value_apply_ae (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      W1p.value u x = WithLp.fst ((u : Sobolev1JetLp mu Omega p) x) := by
  rw [W1p.value_coe]
  exact Sobolev1JetLp.value_apply_ae (u : Sobolev1JetLp mu Omega p)

/-- As for `TauCeti.W1p.value_coe`: the Sobolev gradient component is the gradient component of
the underlying ambient jet. -/
theorem W1p.gradient_coe (u : W1p mu Omega p) :
    W1p.gradient u = Sobolev1JetLp.gradient (u : Sobolev1JetLp mu Omega p) := (rfl)

/-- The Sobolev gradient component agrees almost everywhere with the second component of its
ambient value-gradient jet. -/
theorem W1p.gradient_apply_ae (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      W1p.gradient u x = WithLp.snd ((u : Sobolev1JetLp mu Omega p) x) := by
  rw [W1p.gradient_coe]
  exact Sobolev1JetLp.gradient_apply_ae (u : Sobolev1JetLp mu Omega p)

/-- Two Sobolev functions are equal when their value and weak-gradient components are equal. -/
@[ext]
theorem W1p.ext {u v : W1p mu Omega p}
    (hvalue : W1p.value u = W1p.value v)
    (hgradient : W1p.gradient u = W1p.gradient v) : u = v :=
  Subtype.ext (Sobolev1JetLp.ext hvalue hgradient)

/-- The norm of a Sobolev function is at most the sum of the norms of its value and its weak
gradient. -/
theorem W1p.norm_le_norm_value_add_norm_gradient (u : W1p mu Omega p) :
    ‖u‖ ≤ ‖W1p.value u‖ + ‖W1p.gradient u‖ :=
  Sobolev1JetLp.norm_le_norm_value_add_norm_gradient u.1

/-- Convergence in the first-order Sobolev norm is equivalent to convergence of both the
value and the weak gradient in `Lᵖ`. -/
theorem W1p.tendsto_iff_value_gradient {I : Type*} {l : Filter I}
    {v : I → W1p mu Omega p} {u : W1p mu Omega p} :
    Filter.Tendsto v l (nhds u) ↔
      Filter.Tendsto (fun i => W1p.value (v i)) l (nhds (W1p.value u)) ∧
      Filter.Tendsto (fun i => W1p.gradient (v i)) l (nhds (W1p.gradient u)) := by
  refine ⟨fun h => ⟨(W1p.valueL.continuous.tendsto u).comp h,
    (W1p.gradientL.continuous.tendsto u).comp h⟩, fun ⟨hv, hg⟩ => ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hv hg ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) (by simpa using hv.add hg)
  simpa only [← W1p.valueL_apply, ← W1p.gradientL_apply, map_sub] using
    W1p.norm_le_norm_value_add_norm_gradient (v i - u)

/-! ### Identification with weak Fréchet derivatives -/

section WeakDerivIdentification

variable [FiniteDimensional ℝ E]

/-- A jet belongs to `w1pSubmodule` exactly when its value component has the recorded gradient as
its weak Fréchet derivative. -/
theorem mem_w1pSubmodule_iff_hasWeakFDerivOn (J : Sobolev1JetLp mu Omega p) :
    J ∈ w1pSubmodule mu Omega p ↔
      HasWeakFDerivOn mu Omega (Sobolev1JetLp.value J)
        (Sobolev1JetLp.candidateWeakFDeriv J) := by
  rw [w1pSubmodule, ClosedSubmodule.mem_comap,
    mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn, fst_toWeakDerivStepJet,
    ContinuousLinearMap.id_apply]
  have hderiv : (WithLp.snd (toWeakDerivStepJet J) :
      Lp (E →L[ℝ] ℝ) p (mu.restrict Omega)) =ᵐ[mu.restrict Omega]
      Sobolev1JetLp.candidateWeakFDeriv J := by
    rw [snd_toWeakDerivStepJet]
    exact (innerSL ℝ (E := E)).coeFn_compLpL (Sobolev1JetLp.gradient J)
  exact ⟨fun h => h.congr_ae_deriv hderiv, fun h => h.congr_ae_deriv hderiv.symm⟩

/-- Construct a Sobolev function from its `Lᵖ` value and weak-gradient components. -/
def W1p.mk (u : Lp ℝ p (mu.restrict Omega)) (g : Lp E p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega u (fun x => innerSL ℝ (g x))) : W1p mu Omega p :=
  ⟨assembleSobolev1JetLp u g, (mem_w1pSubmodule_iff_hasWeakFDerivOn _).mpr (by
    rw [value_assembleSobolev1JetLp]
    convert h using 1
    funext x
    rw [Sobolev1JetLp.candidateWeakFDeriv, gradient_assembleSobolev1JetLp])⟩

/-- The value component of `W1p.mk u g h` is `u`. -/
@[simp]
theorem W1p.value_mk (u : Lp ℝ p (mu.restrict Omega)) (g : Lp E p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega u (fun x => innerSL ℝ (g x))) :
    W1p.value (W1p.mk u g h) = u :=
  value_assembleSobolev1JetLp u g

/-- The gradient component of `W1p.mk u g h` is `g`. -/
@[simp]
theorem W1p.gradient_mk (u : Lp ℝ p (mu.restrict Omega)) (g : Lp E p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega u (fun x => innerSL ℝ (g x))) :
    W1p.gradient (W1p.mk u g h) = g :=
  gradient_assembleSobolev1JetLp u g

/-- The value-gradient pair represented by an element of `W1p` satisfies the weak derivative
identity. -/
theorem W1p.hasWeakFDerivOn (u : W1p mu Omega p) :
    HasWeakFDerivOn mu Omega (W1p.value u)
      (fun x => innerSL ℝ (W1p.gradient u x)) :=
  (mem_w1pSubmodule_iff_hasWeakFDerivOn u.1).mp u.2

section
variable [BorelSpace E]

/-- Two Sobolev functions are equal when their `Lᵖ` value components are equal.  Uniqueness of
weak derivatives determines the gradient component. -/
@[ext]
theorem W1p.ext_value {u v : W1p mu Omega p} (hvalue : W1p.value u = W1p.value v) : u = v := by
  apply W1p.ext hvalue
  apply Lp.ext
  have hderiv :
      (fun x => innerSL ℝ (W1p.gradient u x)) =ᵐ[mu.restrict Omega]
        fun x => innerSL ℝ (W1p.gradient v x) := by
    apply (W1p.hasWeakFDerivOn u).ae_eq
    simpa only [hvalue] using W1p.hasWeakFDerivOn v
  filter_upwards [hderiv] with x hx
  exact innerSL_inj.mp hx

end

end WeakDerivIdentification

end TauCeti
