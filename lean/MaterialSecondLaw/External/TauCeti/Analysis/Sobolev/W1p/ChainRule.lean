/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti.git at 040e460d13a5, module TauCeti.Analysis.Sobolev.W1p.ChainRule. Shortened: declarations that are not needed here are left out.
module

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import MaterialSecondLaw.External.TauCeti.Analysis.Sobolev.Wkp.LocalApproximation
public import MaterialSecondLaw.External.TauCeti.Analysis.Sobolev.WeakDeriv.Limit
public import MaterialSecondLaw.External.TauCeti.Analysis.Sobolev.WeakDeriv.Local
public import MaterialSecondLaw.External.TauCeti.MeasureTheory.Function.Lp.L1Convergence

/-!
# The chain rule and the positive part in `W^{1,p}(Ω)` for `p < ∞`

For `1 ≤ p < ∞`, `W^{1,p}(Ω)` is stable under composition with a Lipschitz `C¹` function `F`
vanishing at `0`, and the weak gradient obeys the classical chain rule

`∇(F ∘ u) = F'(u) ∇u`.

In the same exponent range, its limiting case is the **truncation** property:
`u⁺ ∈ W^{1,p}(Ω)`, with

`∇(u⁺) = 1_{u > 0} ∇u`,

which is the starting point of the truncation arguments of elliptic regularity: the Caccioppoli
inequality for the truncations `(u − k)⁺` of a subsolution, and the weak maximum principle for a
weak solution, both test the equation against a truncation of the solution itself.

## The two limits

Neither statement can be read off from the definition, because a weak derivative is only defined
by integration against test functions and `F ∘ u` has no reason to be smooth.  Both are obtained
by approximation, and the *order* of the two limits matters.

* First, `u` is approximated. On a subdomain `V` relatively compact in `Ω`, test functions on `Ω`
  are dense in `W^{1,p}(V)` (`TauCeti.W1p.restrictL_mem_closure_range_ofTestFunctionₗ`), the
  chain rule is classical for them, and it passes to the limit because `V` has finite measure
  and weak derivatives are stable under `L¹` limits
  (`TauCeti.hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub`).  Here `F'` must be *continuous*: the
  convergence `F'(uₖ) → F'(u)` is what carries the derivative.  Locality of the weak derivative
  then returns the statement to `Ω`.
* Only then is the nonlinearity approximated.  The positive part is the limit of the `C¹`
  functions `Fδ t = ∫₀ᵗ χ(s / δ)`, where `χ` is `Real.smoothTransition`; the point of that choice
  is that `Fδ' = χ(· / δ)` vanishes identically on `(−∞, 0]`, so `Fδ'(t) → 1_{t > 0}` *including*
  at `t = 0`.  Taking the two limits in the other order would instead produce the factor
  `Fδ'(0)`, and the identification of the limit would need the separate fact that `∇u = 0` almost
  everywhere on `{u = 0}`.

## Main declarations

* `TauCeti.W1p.hasWeakFDerivOn_comp`: the chain rule, as a weak-derivative statement.
* `TauCeti.W1p.contDiffComp`: `F ∘ u` as an element of `W^{1,p}(Ω)`.
* `TauCeti.W1p.exists_value_gradient_ae_eq_comp_of_le`: the chain rule for `φ ∘ u` when `u` is
  bounded below by a positive constant `ε` and `φ` is only `C¹` on some `(δ, ∞)` with `δ < ε`,
  as for `log u` and `u⁻¹`.
* `TauCeti.W1p.exists_value_gradient_ae_eq_log`: its instance `log u`, with gradient `u⁻¹ ∇u`.
* `TauCeti.W1p.exists_value_gradient_ae_eq_rpow`: its instance `u ^ r` for `r ≤ 1`, with gradient
  `r u ^ (r - 1) ∇u`.
* `TauCeti.W1p.hasWeakFDerivOn_posPart`: the weak gradient of the positive part.
* `TauCeti.W1p.posPartAboveOfMemLp`: the shifted truncation `(u - k)⁺` at an arbitrary
  level, assuming its value is globally in `Lᵖ`.
* `TauCeti.W1p.posPartAbove`: the shifted truncation `(u - k)⁺` for `k ≥ 0`, and
  `TauCeti.W1p.posPartAbove_posPartAbove`: truncating twice adds the levels.
* `TauCeti.W1p.posPart`: the positive part `u⁺` as an element of `W^{1,p}(Ω)`, with its value
  `TauCeti.W1p.value_posPart` and its weak gradient `TauCeti.W1p.gradient_posPart_ae`.
* `TauCeti.W1p.posPart_eq_self_of_ae_nonneg`: the positive part of a nonnegative function is the
  function itself.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 7.6.
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, §4.2.2.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Proposition 9.5.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem enorm_innerSL_sub (x y : E) :
    ‖innerSL ℝ x - innerSL ℝ y‖ₑ = ‖x - y‖ₑ := by
  rw [← map_sub, ← ofReal_norm, ← ofReal_norm, innerSL_apply_norm]

/-! ### The classical chain rule for a test function -/

section TestFunction

variable [FiniteDimensional ℝ E] {Omega : Opens E}

private theorem hasFDerivAt_comp_testFunction {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (phi : 𝓓(Omega, ℝ)) (x : E) :
    HasFDerivAt (fun y => F (phi y)) (innerSL ℝ (deriv F (phi x) • ∇ (phi : E → ℝ) x)) x := by
  have hd : HasFDerivAt (fun y => F (phi y))
      (deriv F (phi x) • fderiv ℝ (phi : E → ℝ) x) x :=
    HasDerivAt.comp_hasFDerivAt x ((hF.differentiable one_ne_zero).differentiableAt.hasDerivAt)
      ((phi.contDiff.differentiable (by simp)) x).hasFDerivAt
  refine hd.congr_fderiv ?_
  ext y
  simp [inner_gradient_left (𝕜 := ℝ) (f := (phi : E → ℝ)) (x := x) (y := y)]

variable [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

private theorem hasWeakFDerivOn_comp_testFunction {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (phi : 𝓓(Omega, ℝ)) :
    HasWeakFDerivOn mu Omega (fun x => F (phi x))
      fun x => innerSL ℝ (deriv F (phi x) • ∇ (phi : E → ℝ) x) := by
  have heq : fderiv ℝ (fun y => F (phi y)) =
      fun x => innerSL ℝ (deriv F (phi x) • ∇ (phi : E → ℝ) x) :=
    funext fun x => (hasFDerivAt_comp_testFunction hF phi x).fderiv
  have hcd : ContDiff ℝ 1 fun y => F (phi y) := hF.comp (phi.contDiff.of_le (by simp))
  rw [← heq]
  refine hasWeakFDerivOn_of_differentiableOn ?_ ?_ fun x _ =>
    (hasFDerivAt_comp_testFunction hF phi x).differentiableAt
  · exact (hcd.continuous.locallyIntegrable).locallyIntegrableOn _
  · exact ((hcd.continuous_fderiv one_ne_zero).locallyIntegrable).locallyIntegrableOn _

end TestFunction

/-! ### The chain rule in `W^{1,p}(Ω)` for `p < ∞` -/

section ChainRule

variable [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]
variable {F : ℝ → ℝ} {M : ℝ≥0}

private theorem memLp_comp_value (hlip : LipschitzWith M F) (hF0 : F 0 = 0)
    (u : W1p mu Omega p) :
    MemLp (fun x => F (W1p.value u x)) p (mu.restrict Omega) :=
  hlip.comp_memLp hF0 (Lp.memLp (W1p.value u))

private theorem memLp_deriv_smul_gradient (hF : ContDiff ℝ 1 F) (hM : ∀ t, ‖deriv F t‖₊ ≤ M)
    (u : W1p mu Omega p) :
    MemLp (fun x => deriv F (W1p.value u x) • W1p.gradient u x) p (mu.restrict Omega) := by
  have hcont : Continuous (deriv F) := (contDiff_one_iff_deriv.mp hF).2
  refine MemLp.of_le ((Lp.memLp (W1p.gradient u)).const_smul (M : ℝ)) ?_ ?_
  · exact ((hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).smul
      (Lp.aestronglyMeasurable _))
  · filter_upwards with x
    have hb : ‖deriv F (W1p.value u x)‖ ≤ (M : ℝ) := by
      simpa [← NNReal.coe_le_coe] using hM (W1p.value u x)
    rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg M.coe_nonneg]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

variable [FiniteDimensional ℝ E]

private theorem locallyIntegrableOn_comp_value (hlip : LipschitzWith M F)
    (u : W1p mu Omega p) :
    LocallyIntegrableOn (fun x => F (W1p.value u x)) Omega mu := by
  have hzero : LipschitzWith M (fun t => F t - F 0) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa only [dist_sub_right] using hlip.dist_le_mul x y
  have hloc : LocallyIntegrableOn (fun x => F (W1p.value u x) - F 0) Omega mu :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((memLp_comp_value hzero (by simp) u).locallyIntegrable Fact.out)
  have heq : (fun x => F (W1p.value u x)) =
      (fun x => F (W1p.value u x) - F 0) + fun _ => F 0 := by
    funext x
    simp
  rw [heq]
  exact hloc.add (locallyIntegrableOn_const (F 0))

private theorem locallyIntegrableOn_deriv_smul_gradient (hF : ContDiff ℝ 1 F)
    (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (u : W1p mu Omega p) (v : E) :
    LocallyIntegrableOn
      (fun x => innerSL ℝ (deriv F (W1p.value u x) • W1p.gradient u x) v) Omega mu := by
  refine locallyIntegrableOn_of_locallyIntegrable_restrict
    (((memLp_deriv_smul_gradient hF hM u).const_inner (𝕜 := ℝ) v).locallyIntegrable Fact.out
      |>.congr ?_)
  filter_upwards with x
  simp [real_inner_comm, real_inner_smul_right]

/-- The chain rule on a subdomain relatively compact in `Ω`, where test functions on `Ω` are
dense and the measure is finite. -/
private theorem hasWeakFDerivOn_comp_aux (hp : p ≠ ∞) (hF : ContDiff ℝ 1 F)
    (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (u : W1p mu Omega p)
    {V : Opens E} (hVc : IsCompact (closure (V : Set E)))
    (hVO : closure (V : Set E) ⊆ (Omega : Set E)) :
    HasWeakFDerivOn mu V (fun x => F (W1p.value u x))
      fun x => innerSL ℝ (deriv F (W1p.value u x) • W1p.gradient u x) := by
  classical
  have hlip : LipschitzWith M F :=
    lipschitzWith_of_nnnorm_deriv_le (hF.differentiable one_ne_zero) hM
  have hcont : Continuous (deriv F) := (contDiff_one_iff_deriv.mp hF).2
  have hMr : ∀ t, ‖deriv F t‖ ≤ (M : ℝ) := fun t => by simpa [← NNReal.coe_le_coe] using hM t
  have hVΩ : V ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hVO)
  have hVsub : (V : Set E) ⊆ (Omega : Set E) := SetLike.coe_subset_coe.mpr hVΩ
  have hres : mu.restrict (V : Set E) ≤ mu.restrict (Omega : Set E) :=
    Measure.restrict_mono_set mu hVsub
  have hfin : IsFiniteMeasure (mu.restrict (V : Set E)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono subset_closure) hVc.measure_lt_top⟩
  -- the value and the gradient of the limit, as functions
  set fu : E → ℝ := ⇑(W1p.value u)
  set gu : E → E := ⇑(W1p.gradient u)
  have hfu_meas : AEStronglyMeasurable fu (mu.restrict (V : Set E)) :=
    (Lp.aestronglyMeasurable (W1p.value u)).mono_measure hres
  have hgu_meas : AEStronglyMeasurable gu (mu.restrict (V : Set E)) :=
    (Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure hres
  have hgu_int : ∫⁻ x in (V : Set E), ‖gu x‖ₑ ∂mu ≠ ∞ := by
    have h1 : MemLp gu 1 (mu.restrict (V : Set E)) :=
      ((Lp.memLp (W1p.gradient u)).mono_measure hres).mono_exponent Fact.out
    rw [← eLpNorm_one_eq_lintegral_enorm h1.aestronglyMeasurable]
    exact h1.ne
  -- approximation by test functions on `Ω`
  obtain ⟨a, ha_mem, ha_tendsto⟩ := mem_closure_iff_seq_limit.mp
    (W1p.restrictL_mem_closure_range_ofTestFunctionₗ hp hVc hVO u)
  choose phi hphi using ha_mem
  have hval : Tendsto (fun n => W1p.value (a n)) atTop (𝓝 (W1p.value (W1p.restrictL hVΩ u))) := by
    simpa only [Function.comp_def, W1p.valueL_apply] using
      (W1p.valueL.continuous.tendsto (W1p.restrictL hVΩ u)).comp ha_tendsto
  have hgrad : Tendsto (fun n => W1p.gradient (a n))
      atTop (𝓝 (W1p.gradient (W1p.restrictL hVΩ u))) := by
    simpa only [Function.comp_def, W1p.gradientL_apply] using
      (W1p.gradientL.continuous.tendsto (W1p.restrictL hVΩ u)).comp ha_tendsto
  have hval1 : Tendsto (fun n => ∫⁻ x in (V : Set E), ‖W1p.value (a n) x - fu x‖ₑ ∂mu)
      atTop (𝓝 0) := by
    refine (tendsto_lintegral_enorm_sub_of_tendsto_Lp hval).congr fun n => ?_
    refine lintegral_congr_ae ?_
    filter_upwards [W1p.value_restrictL_ae hVΩ u] with x hx
    rw [hx]
  have hgrad1 : Tendsto (fun n => ∫⁻ x in (V : Set E), ‖W1p.gradient (a n) x - gu x‖ₑ ∂mu)
      atTop (𝓝 0) := by
    refine (tendsto_lintegral_enorm_sub_of_tendsto_Lp hgrad).congr fun n => ?_
    refine lintegral_congr_ae ?_
    filter_upwards [W1p.gradient_restrictL_ae hVΩ u] with x hx
    rw [hx]
  -- an almost-everywhere convergent subsequence of the values
  have hInMeas : TendstoInMeasure (mu.restrict (V : Set E))
      (fun n => ⇑(W1p.value (a n))) atTop fu := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero (hval1.congr fun n => ?_)
    rw [eLpNorm_one_eq_lintegral_enorm ((Lp.aestronglyMeasurable _).sub hfu_meas)]
    simp only [Pi.sub_apply]
  obtain ⟨ns, hns, hns_ae⟩ := hInMeas.exists_seq_tendsto_ae
  have hsub : ∀ h : ℕ → ℝ≥0∞, Tendsto h atTop (𝓝 0) → Tendsto (fun i => h (ns i)) atTop (𝓝 0) :=
    fun h hh => hh.comp hns.tendsto_atTop
  -- the chain rule holds for each approximant, because it is smooth
  have hchain : ∀ i, HasWeakFDerivOn mu V (fun x => F (W1p.value (a (ns i)) x))
      fun x => innerSL ℝ (deriv F (W1p.value (a (ns i)) x) • W1p.gradient (a (ns i)) x) := by
    intro i
    have hv : ⇑(W1p.value (a (ns i))) =ᵐ[mu.restrict (V : Set E)] (phi (ns i) : E → ℝ) := by
      rw [← hphi (ns i)]
      refine (W1p.value_restrictL_ae hVΩ _).trans ?_
      rw [W1p.value_ofTestFunctionₗ]
      exact (testFunctionLp_apply_ae (mu := mu) p (phi (ns i))).filter_mono (ae_mono hres)
    have hg : ⇑(W1p.gradient (a (ns i))) =ᵐ[mu.restrict (V : Set E)]
        fun x => ∇ ((phi (ns i) : E → ℝ)) x := by
      rw [← hphi (ns i)]
      refine (W1p.gradient_restrictL_ae hVΩ _).trans ?_
      rw [W1p.gradient_ofTestFunctionₗ]
      exact (gradientTestFunctionLp_apply_ae (mu := mu) p (phi (ns i))).filter_mono (ae_mono hres)
    refine ((((hasWeakFDerivOn_comp_testFunction (mu := mu) hF (phi (ns i))).mono hVΩ).congr_ae
      ?_).congr_ae_deriv ?_)
    · filter_upwards [hv] with x hx; rw [hx]
    · filter_upwards [hv, hg] with x hx hgx; rw [hx, hgx]
  -- the values converge in `L¹(V)`, because `F` is Lipschitz
  have hconv1 : Tendsto (fun i => ∫⁻ x in (V : Set E),
      ‖F (W1p.value (a (ns i)) x) - F (fu x)‖ₑ ∂mu) atTop (𝓝 0) := by
    have hb : ∀ i, ∫⁻ x in (V : Set E), ‖F (W1p.value (a (ns i)) x) - F (fu x)‖ₑ ∂mu ≤
        (M : ℝ≥0∞) * ∫⁻ x in (V : Set E), ‖W1p.value (a (ns i)) x - fu x‖ₑ ∂mu := by
      intro i
      rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine lintegral_mono fun x => ?_
      rw [← edist_eq_enorm_sub, ← edist_eq_enorm_sub]
      exact hlip _ _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hb
    simpa using ENNReal.Tendsto.const_mul (hsub _ hval1) (Or.inr ENNReal.coe_ne_top)
  -- the gradients converge in `L¹(V)`: the coefficient is bounded and continuous
  have hconv2 : Tendsto (fun i => ∫⁻ x in (V : Set E),
      ‖innerSL ℝ (deriv F (W1p.value (a (ns i)) x) • W1p.gradient (a (ns i)) x) -
        innerSL ℝ (deriv F (fu x) • gu x)‖ₑ ∂mu) atTop (𝓝 0) := by
    have hnorm : ∀ i, ∀ x, ‖innerSL ℝ (deriv F (W1p.value (a (ns i)) x) • W1p.gradient (a (ns i)) x)
        - innerSL ℝ (deriv F (fu x) • gu x)‖ₑ =
        ‖deriv F (W1p.value (a (ns i)) x) • W1p.gradient (a (ns i)) x -
          deriv F (fu x) • gu x‖ₑ := by
      intro i x
      exact enorm_innerSL_sub _ _
    have hpt : ∀ i, ∀ x, ‖deriv F (W1p.value (a (ns i)) x) • W1p.gradient (a (ns i)) x -
        deriv F (fu x) • gu x‖ₑ ≤
        (M : ℝ≥0∞) * ‖W1p.gradient (a (ns i)) x - gu x‖ₑ +
          ‖deriv F (W1p.value (a (ns i)) x) - deriv F (fu x)‖ₑ * ‖gu x‖ₑ := by
      intro i x
      have hsplit : deriv F (W1p.value (a (ns i)) x) • W1p.gradient (a (ns i)) x -
          deriv F (fu x) • gu x =
          deriv F (W1p.value (a (ns i)) x) • (W1p.gradient (a (ns i)) x - gu x) +
            (deriv F (W1p.value (a (ns i)) x) - deriv F (fu x)) • gu x := by
        rw [smul_sub, sub_smul]; abel
      rw [hsplit]
      refine le_trans (enorm_add_le _ _) (add_le_add ?_ ?_)
      · rw [enorm_smul]
        gcongr
        simpa [← ofReal_norm] using ENNReal.ofReal_le_ofReal (hMr (W1p.value (a (ns i)) x))
      · rw [enorm_smul]
    have hmeas : ∀ i, AEMeasurable (fun x => (M : ℝ≥0∞) * ‖W1p.gradient (a (ns i)) x - gu x‖ₑ)
        (mu.restrict (V : Set E)) := fun i =>
      (((Lp.aestronglyMeasurable (W1p.gradient (a (ns i)))).sub hgu_meas).enorm).const_mul _
    have hB : Tendsto (fun i => (M : ℝ≥0∞) *
        ∫⁻ x in (V : Set E), ‖W1p.gradient (a (ns i)) x - gu x‖ₑ ∂mu) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (hsub _ hgrad1) (Or.inr ENNReal.coe_ne_top)
    have hC : Tendsto (fun i => ∫⁻ x in (V : Set E),
        ‖deriv F (W1p.value (a (ns i)) x) - deriv F (fu x)‖ₑ * ‖gu x‖ₑ ∂mu) atTop (𝓝 0) := by
      have h0 : (0 : ℝ≥0∞) = ∫⁻ _x in (V : Set E), (0 : ℝ≥0∞) ∂mu := by simp
      rw [h0]
      refine tendsto_lintegral_of_dominated_convergence'
        (fun x => (2 * M : ℝ≥0∞) * ‖gu x‖ₑ)
        (fun i => ((((hcont.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (W1p.value (a (ns i))))).sub
          (hcont.comp_aestronglyMeasurable hfu_meas)).enorm).mul hgu_meas.enorm))
        (fun i => ?_) ?_ ?_
      · filter_upwards with x
        gcongr
        have h2 : ‖deriv F (W1p.value (a (ns i)) x) - deriv F (fu x)‖ ≤ 2 * (M : ℝ) :=
          le_trans (norm_sub_le _ _) (by linarith [hMr (W1p.value (a (ns i)) x), hMr (fu x)])
        calc ‖deriv F (W1p.value (a (ns i)) x) - deriv F (fu x)‖ₑ
            ≤ ENNReal.ofReal (2 * (M : ℝ)) := by
              simpa [← ofReal_norm] using ENNReal.ofReal_le_ofReal h2
          _ = (2 * M : ℝ≥0∞) := by
              rw [ENNReal.ofReal_mul (by norm_num)]
              simp [ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
      · have h2M : (2 * M : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top
        rw [lintegral_const_mul' _ _ h2M]
        exact ENNReal.mul_ne_top h2M hgu_int
      · filter_upwards [hns_ae] with x hx
        have hd : Tendsto (fun i => deriv F (W1p.value (a (ns i)) x) - deriv F (fu x)) atTop
            (𝓝 0) := by
          have h1 : Tendsto (fun i => deriv F (W1p.value (a (ns i)) x)) atTop
              (𝓝 (deriv F (fu x))) := (hcont.tendsto (fu x)).comp hx
          simpa using h1.sub (tendsto_const_nhds (x := deriv F (fu x)))
        have h2 : Tendsto (fun i => ‖deriv F (W1p.value (a (ns i)) x) - deriv F (fu x)‖ₑ) atTop
            (𝓝 0) := by
          simpa [Function.comp_def] using (continuous_enorm.tendsto (0 : ℝ)).comp hd
        simpa using ENNReal.Tendsto.mul_const h2 (Or.inr enorm_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hB.add hC)
      (fun _ => zero_le) fun i => ?_
    calc ∫⁻ x in (V : Set E), ‖innerSL ℝ (deriv F (W1p.value (a (ns i)) x) •
            W1p.gradient (a (ns i)) x) - innerSL ℝ (deriv F (fu x) • gu x)‖ₑ ∂mu
        = ∫⁻ x in (V : Set E), ‖deriv F (W1p.value (a (ns i)) x) • W1p.gradient (a (ns i)) x -
            deriv F (fu x) • gu x‖ₑ ∂mu := by
          exact lintegral_congr fun x => hnorm i x
      _ ≤ ∫⁻ x in (V : Set E), ((M : ℝ≥0∞) * ‖W1p.gradient (a (ns i)) x - gu x‖ₑ +
            ‖deriv F (W1p.value (a (ns i)) x) - deriv F (fu x)‖ₑ * ‖gu x‖ₑ) ∂mu :=
          lintegral_mono fun x => hpt i x
      _ = (M : ℝ≥0∞) * (∫⁻ x in (V : Set E), ‖W1p.gradient (a (ns i)) x - gu x‖ₑ ∂mu) +
            ∫⁻ x in (V : Set E), ‖deriv F (W1p.value (a (ns i)) x) - deriv F (fu x)‖ₑ *
              ‖gu x‖ₑ ∂mu := by
          rw [lintegral_add_left' (hmeas i), lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub
    ((locallyIntegrableOn_comp_value hlip u).mono_set hVsub)
    (fun v => (locallyIntegrableOn_deriv_smul_gradient hF hM u v).mono_set hVsub)
    hchain hconv1 hconv2

/-- **The local chain rule for `W^{1,p}(Ω)` when `1 ≤ p < ∞`.** If `F` is `C¹` with
derivative bounded by `M`, then `F ∘ u` has the weak gradient `F'(u) ∇u` on `Ω`. No boundary
regularity of `Ω` is needed: the statement is local, and the approximation happens on subdomains
relatively compact in `Ω`. -/
theorem W1p.hasWeakFDerivOn_comp (hp : p ≠ ∞) (hF : ContDiff ℝ 1 F)
    (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (u : W1p mu Omega p) :
    HasWeakFDerivOn mu Omega (fun x => F (W1p.value u x))
      fun x => innerSL ℝ (deriv F (W1p.value u x) • W1p.gradient u x) :=
  hasWeakFDerivOn_iff_forall_isCompact_closure.2 fun _ hVc hVO =>
    hasWeakFDerivOn_comp_aux hp hF hM u hVc hVO

end ChainRule

/-! ### Composition with a function that is `C¹` near the range -/

/-! ### The positive part -/

/-! ### The positive part of a Sobolev function -/

end TauCeti
