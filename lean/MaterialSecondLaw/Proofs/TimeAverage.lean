/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.Weight
public import MaterialSecondLaw.Proofs.Chain
public import MaterialSecondLaw.Proofs.TimeAverageTrace

/-! # Averages in time as test functions (Theorem 3, step 2) -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

open scoped ContDiff ENNReal

namespace MaterialSecondLaw

variable {Ω : Set Space} {τ : ℝ}

/-- The average of a function over the times between `t` and `t - δ` (for `δ < 0` over the times between `t` and `t + |δ|`). -/
def timeAverage {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (δ : ℝ) (u : Space → ℝ → F) (x : Space) (t : ℝ) : F :=
  δ⁻¹ • ∫ s in (0 : ℝ)..δ, u x (t - s)

namespace TimeAvg

section Avg

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u w : Space → ℝ → F}

theorem timeAverage_eq (δ : ℝ) (u : Space → ℝ → F) (x : Space) (t : ℝ) : timeAverage δ u x t = ∫ s, u x (t - s) ∂unif δ := avg_eq δ fun s => u x (t - s)

theorem timeAverage_periodic (δ : ℝ) (hper : ∀ x t, u x (t + τ) = u x t) (x : Space) (t : ℝ) : timeAverage δ u x (t + τ) = timeAverage δ u x t := by
  unfold timeAverage
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  show u x (t + τ - s) = u x (t - s)
  rw [← hper x (t - s)]
  congr 1
  ring

theorem norm_timeAverage_le {δ C : ℝ} (hδ : δ ≠ 0) (hC : ∀ x t, ‖u x t‖ ≤ C) (x : Space) (t : ℝ) : ‖timeAverage δ u x t‖ ≤ C := by
  have := unif_prob hδ
  rw [timeAverage_eq]
  have h := norm_integral_le_of_norm_le_const (μ := unif δ) (ae_of_all _ fun s => hC x (t - s))
  simpa using h

variable [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]

omit [NormedSpace ℝ F] in
theorem stronglyMeasurable_shift (hum : Measurable fun p : Space × ℝ => u p.1 p.2) :
    StronglyMeasurable (Function.uncurry fun (z : Space × ℝ) (s : ℝ) => u z.1 (z.2 - s)) := by
  refine Measurable.stronglyMeasurable ?_
  exact hum.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).sub measurable_snd))

theorem measurable_timeAverage {δ : ℝ} (hδ : δ ≠ 0) (hum : Measurable fun p : Space × ℝ => u p.1 p.2) : Measurable fun p : Space × ℝ => timeAverage δ u p.1 p.2 := by
  have := unif_prob hδ
  have e : (fun p : Space × ℝ => timeAverage δ u p.1 p.2) = fun p => ∫ s, u p.1 (p.2 - s) ∂unif δ := funext fun p => timeAverage_eq δ u p.1 p.2
  rw [e]
  exact (stronglyMeasurable_shift hum).integral_prod_right.measurable

/-- An average in time has at most the `L²` norm of the function. -/
theorem eLpNorm_timeAverage_le (hτ : 0 < τ) (μ : Measure Space) [SFinite μ] (hper : ∀ x t, u x (t + τ) = u x t) (hum : Measurable fun p : Space × ℝ => u p.1 p.2)
    {δ : ℝ} (hδ : δ ≠ 0) : eLpNorm (fun p : Space × ℝ => timeAverage δ u p.1 p.2) 2 (μ.prod (volume.restrict (Ioc 0 τ))) ≤
      eLpNorm (fun p : Space × ℝ => u p.1 p.2) 2 (μ.prod (volume.restrict (Ioc 0 τ))) := by
  have := unif_prob hδ
  have e : (fun p : Space × ℝ => timeAverage δ u p.1 p.2) = fun p => ∫ s, u p.1 (p.2 - s) ∂unif δ := funext fun p => timeAverage_eq δ u p.1 p.2
  rw [e]
  exact eLpNorm_integral_le _ (unif δ) (stronglyMeasurable_shift hum) (ae_of_all _ fun s => (eLpNorm_shift hτ μ hper hum 2 s).le)

/-- The averages of two functions are at most as far apart in `L²` as the functions. -/
theorem eLpNorm_timeAverage_sub_le (hτ : 0 < τ) (μ : Measure Space) [SFinite μ] (hperu : ∀ x t, u x (t + τ) = u x t) (hperw : ∀ x t, w x (t + τ) = w x t)
    (hum : Measurable fun p : Space × ℝ => u p.1 p.2) (hwm : Measurable fun p : Space × ℝ => w p.1 p.2)
    {δ : ℝ} (hδ : δ ≠ 0) (hui : ∀ᵐ x ∂μ, ∀ t, IntervalIntegrable (fun s => u x (t - s)) volume 0 δ) (hwi : ∀ᵐ x ∂μ, ∀ t, IntervalIntegrable (fun s => w x (t - s)) volume 0 δ) :
    eLpNorm (fun p : Space × ℝ => timeAverage δ u p.1 p.2 - timeAverage δ w p.1 p.2) 2 (μ.prod (volume.restrict (Ioc 0 τ))) ≤
      eLpNorm (fun p : Space × ℝ => u p.1 p.2 - w p.1 p.2) 2 (μ.prod (volume.restrict (Ioc 0 τ))) := by
  have h := eLpNorm_timeAverage_le (u := fun x t => u x t - w x t) hτ μ (fun x t => by rw [hperu, hperw]) (hum.sub hwm) hδ
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) h
  have h2 : ∀ᵐ p ∂(μ.prod (volume.restrict (Ioc 0 τ))), (∀ t, IntervalIntegrable (fun s => u p.1 (t - s)) volume 0 δ) ∧ ∀ t, IntervalIntegrable (fun s => w p.1 (t - s)) volume 0 δ :=
    Measure.quasiMeasurePreserving_fst.ae (hui.and hwi)
  filter_upwards [h2] with p hp
  show δ⁻¹ • (∫ s in (0 : ℝ)..δ, u p.1 (p.2 - s)) - δ⁻¹ • (∫ s in (0 : ℝ)..δ, w p.1 (p.2 - s)) = δ⁻¹ • ∫ s in (0 : ℝ)..δ, (u p.1 (p.2 - s) - w p.1 (p.2 - s))
  rw [intervalIntegral.integral_sub (hp.1 _) (hp.2 _), smul_sub]

end Avg

/-! ### Averages of the smooth approximations -/

theorem continuous_timeAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space → ℝ → E} (hf : Continuous fun p : Space × ℝ => f p.1 p.2) (δ : ℝ) :
    Continuous fun p : Space × ℝ => timeAverage δ f p.1 p.2 := by
  refine Continuous.const_smul ?_ _
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun (p : Space × ℝ) s => f p.1 (p.2 - s)) ?_ 0 δ
  exact hf.comp ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).sub continuous_snd))

theorem hasFDerivAt_timeAverage {φ : Space → ℝ → ℝ} (h1 : Continuous fun p : Space × ℝ => φ p.1 p.2) (h2 : ∀ t, ContDiff ℝ 1 fun x => φ x t)
    (h3 : Continuous fun p : Space × ℝ => fderiv ℝ (fun x => φ x p.2) p.1) (δ : ℝ) (x : Space) (t : ℝ) :
    HasFDerivAt (fun y => timeAverage δ φ y t) (timeAverage δ (fun y s => fderiv ℝ (fun z => φ z s) y) x t) x := by
  have hc : Continuous fun p : Space × ℝ => fderiv ℝ (fun z => φ z (t - p.2)) p.1 := h3.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))
  have hcφ : Continuous fun p : Space × ℝ => φ p.1 (t - p.2) := h1.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))
  obtain ⟨B, hB⟩ := ((isCompact_closedBall x 1).prod (isCompact_uIcc (a := (0 : ℝ)) (b := δ))).exists_bound_of_continuousOn hc.continuousOn
  have key := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume) (a := 0) (b := δ) (F := fun y s => φ y (t - s))
    (F' := fun y s => fderiv ℝ (fun z => φ z (t - s)) y) (x₀ := x) (bound := fun _ => B) (Metric.closedBall_mem_nhds x one_pos)
    (Eventually.of_forall fun y => (hcφ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hcφ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 δ)
    (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun s hs y hy => hB (y, s) ⟨hy, uIoc_subset_uIcc hs⟩) intervalIntegrable_const
    (ae_of_all _ fun s _ y _ => (((h2 (t - s)).differentiable one_ne_zero) y).hasFDerivAt)
  exact key.const_smul δ⁻¹

theorem grad_timeAverage {φ : Space → ℝ → ℝ} (h1 : Continuous fun p : Space × ℝ => φ p.1 p.2) (h2 : ∀ t, ContDiff ℝ 1 fun x => φ x t)
    (h3 : Continuous fun p : Space × ℝ => fderiv ℝ (fun x => φ x p.2) p.1) (δ : ℝ) (x : Space) (t : ℝ) :
    grad (fun y => timeAverage δ φ y t) x = timeAverage δ (fun y s => grad (fun z => φ z s) y) x t := by
  let L : (Space →L[ℝ] ℝ) →L[ℝ] Vec := ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
  have hc : Continuous fun s : ℝ => fderiv ℝ (fun z => φ z (t - s)) x := h3.comp (continuous_const.prodMk (continuous_const.sub continuous_id))
  have e1 : grad (fun y => timeAverage δ φ y t) x = L (fderiv ℝ (fun y => timeAverage δ φ y t) x) := rfl
  rw [e1, (hasFDerivAt_timeAverage h1 h2 h3 δ x t).fderiv]
  show L (δ⁻¹ • ∫ s in (0 : ℝ)..δ, fderiv ℝ (fun z => φ z (t - s)) x) = δ⁻¹ • ∫ s in (0 : ℝ)..δ, L (fderiv ℝ (fun z => φ z (t - s)) x)
  rw [map_smul, L.intervalIntegral_comp_comm (hc.intervalIntegrable 0 δ)]

/-! ### The parts of `isTestFunction_timeAverage` -/

theorem timeAverage_deriv {f : ℝ → ℝ} (hfm : Measurable f) {C : ℝ} (hC : ∀ t, |f t| ≤ C) (δ s t : ℝ) :
    δ⁻¹ * (∫ σ in (0 : ℝ)..δ, f (t - σ)) - δ⁻¹ * (∫ σ in (0 : ℝ)..δ, f (s - σ)) = ∫ σ in s..t, δ⁻¹ * (f σ - f (σ - δ)) := by
  have hi : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => by
    rw [intervalIntegrable_iff]
    exact Measure.integrableOn_of_bounded (M := C) (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top) hfm.aestronglyMeasurable (ae_of_all _ hC)
  have hi2 : IntervalIntegrable (fun σ => f (σ - δ)) volume s t := by
    rw [intervalIntegrable_iff]
    exact Measure.integrableOn_of_bounded (M := C) (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)
      (hfm.comp (measurable_id.sub_const δ)).aestronglyMeasurable (ae_of_all _ fun σ => hC _)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hi s t) hi2, intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_comp_sub_left, sub_zero, sub_zero, ← mul_sub]
  congr 1
  have a1 := intervalIntegral.integral_add_adjacent_intervals (hi (s - δ) (t - δ)) (hi (t - δ) t)
  have a2 := intervalIntegral.integral_add_adjacent_intervals (hi (s - δ) s) (hi s t)
  linarith

theorem hasWeakGrad_timeAverage [IsFiniteMeasure ((volume : Measure Space).restrict Ω)] (hτ : 0 < τ) {v : Space → ℝ → ℝ} {G : Space → ℝ → Vec}
    (hperv : ∀ x t, v x (t + τ) = v x t) (hperG : ∀ x t, G x (t + τ) = G x t)
    (hvm : Measurable fun p : Space × ℝ => v p.1 p.2) (hGm : Measurable fun p : Space × ℝ => G p.1 p.2)
    (hv : Integrable (fun p : Space × ℝ => v p.1 p.2) (bodyMeasure Ω τ)) (hG : Integrable (fun p : Space × ℝ => G p.1 p.2) (bodyMeasure Ω τ))
    (hweak : ∀ᵐ t ∂(volume : Measure ℝ), HasWeakGrad Ω (fun x => v x t) (fun x => G x t)) {δ : ℝ} (hδ : δ ≠ 0) (t : ℝ) :
    HasWeakGrad Ω (fun x => timeAverage δ v x t) (fun x => timeAverage δ G x t) := by
  have := unif_prob hδ
  intro φ hφ hcomp hsupp i
  have hvi := integrable_unif hτ _ hperv hvm hv hδ t
  have hGi := integrable_unif hτ _ hperG hGm hG hδ t
  have hD : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDc : HasCompactSupport fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) := hcomp.fderiv_apply ℝ _
  obtain ⟨B1, hB1⟩ := hDc.exists_bound_of_continuous hD
  obtain ⟨B2, hB2⟩ := hcomp.exists_bound_of_continuous hφ.continuous
  have hGi' : Integrable (fun p : Space × ℝ => G p.1 (t - p.2) i) (((volume : Measure Space).restrict Ω).prod (unif δ)) := hGi.eval i
  have i1 : Integrable (Function.uncurry fun x s => v x (t - s) * fderiv ℝ φ x (EuclideanSpace.single i 1)) (((volume : Measure Space).restrict Ω).prod (unif δ)) :=
    hvi.mul_bdd (c := B1) (hD.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun p => hB1 p.1)
  have i2 : Integrable (Function.uncurry fun x s => G x (t - s) i * φ x) (((volume : Measure Space).restrict Ω).prod (unif δ)) :=
    hGi'.mul_bdd (c := B2) (hφ.continuous.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun p => hB2 p.1)
  have hweak' : ∀ᵐ s ∂unif δ, HasWeakGrad Ω (fun x => v x (t - s)) (fun x => G x (t - s)) :=
    ae_unif (ae_restrict_of_ae ((Measure.measurePreserving_sub_left (volume : Measure ℝ) t).quasiMeasurePreserving.ae hweak))
  calc ∫ x in Ω, timeAverage δ v x t * fderiv ℝ φ x (EuclideanSpace.single i 1)
      = ∫ x in Ω, ∫ s, v x (t - s) * fderiv ℝ φ x (EuclideanSpace.single i 1) ∂unif δ := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        beta_reduce
        rw [timeAverage_eq, integral_mul_const]
    _ = ∫ s, (∫ x in Ω, v x (t - s) * fderiv ℝ φ x (EuclideanSpace.single i 1)) ∂unif δ := integral_integral_swap i1
    _ = ∫ s, -(∫ x in Ω, G x (t - s) i * φ x) ∂unif δ := integral_congr_ae (hweak'.mono fun s hs => hs φ hφ hcomp hsupp i)
    _ = -∫ s, (∫ x in Ω, G x (t - s) i * φ x) ∂unif δ := integral_neg _
    _ = -∫ x in Ω, (∫ s, G x (t - s) i * φ x ∂unif δ) := by rw [integral_integral_swap i2]
    _ = -∫ x in Ω, timeAverage δ G x t i * φ x := by
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [hGi.prod_right_ae] with x hx
        rw [integral_mul_const, timeAverage_eq]
        congr 1
        exact (eval_integral (fun j => Integrable.eval hx j) i).symm

theorem Adm.timeAverage {φ : Space → ℝ → ℝ} (h : Adm τ φ) (δ : ℝ) : Adm τ (timeAverage δ φ) := by
  have hd := hasFDerivAt_timeAverage h.cont h.smooth h.cont_fderiv δ
  have hc : Continuous fun p : Space × ℝ => MaterialSecondLaw.timeAverage δ (fun y s => fderiv ℝ (fun z => φ z s) y) p.1 p.2 :=
    continuous_timeAverage (f := fun y s => fderiv ℝ (fun z => φ z s) y) h.cont_fderiv δ
  refine ⟨continuous_timeAverage h.cont δ, fun t => ?_, ?_, timeAverage_periodic δ h.per⟩
  · exact contDiff_one_iff_hasFDerivAt.2 ⟨_, hc.comp (continuous_id.prodMk continuous_const), fun x => hd x t⟩
  · have e : (fun p : Space × ℝ => fderiv ℝ (fun x => MaterialSecondLaw.timeAverage δ φ x p.2) p.1) =
        fun p => MaterialSecondLaw.timeAverage δ (fun y s => fderiv ℝ (fun z => φ z s) y) p.1 p.2 := funext fun p => (hd p.1 p.2).fderiv
    rw [e]
    exact hc

/-- The average of the trace is the trace of the average. -/
theorem isTrace_timeAverage (hΩ : IsBoundedLipschitzDomain Ω) (hτ : 0 < τ) {v : Space → ℝ → ℝ} {G : Space → ℝ → Vec} {γ : Space → ℝ → ℝ}
    (hper : ∀ x t, v x (t + τ) = v x t ∧ G x (t + τ) = G x t ∧ γ x (t + τ) = γ x t)
    (hvm : Measurable fun p : Space × ℝ => v p.1 p.2) (hGm : Measurable fun p : Space × ℝ => G p.1 p.2) (hγm : Measurable fun p : Space × ℝ => γ p.1 p.2)
    (hv : Integrable (fun p : Space × ℝ => v p.1 p.2) (bodyMeasure Ω τ)) (hG : Integrable (fun p : Space × ℝ => G p.1 p.2) (bodyMeasure Ω τ))
    (hγ : Integrable (fun p : Space × ℝ => γ p.1 p.2) (surfaceMeasure Ω τ)) (h : IsTrace Ω τ v G γ) {δ : ℝ} (hδ : δ ≠ 0) :
    IsTrace Ω τ (timeAverage δ v) (timeAverage δ G) (timeAverage δ γ) := by
  have hf1 := finite_body hΩ
  have hf2 := finite_surface hΩ
  obtain ⟨φ, hφ', h1, h2, h3⟩ := h
  have hφ : ∀ k, Adm τ (φ k) := fun k => ⟨(hφ' k).1, (hφ' k).2.1, (hφ' k).2.2.1, (hφ' k).2.2.2⟩
  have hgper : ∀ k x t, grad (fun z => φ k z (t + τ)) x = grad (fun z => φ k z t) x := fun k x t => by simp only [(hφ k).per]
  have hφi : ∀ k x t, IntervalIntegrable (fun s => φ k x (t - s)) volume 0 δ := fun k x t =>
    ((hφ k).cont.comp (continuous_const.prodMk (continuous_const.sub continuous_id))).intervalIntegrable 0 δ
  have hgi : ∀ k x t, IntervalIntegrable (fun s => grad (fun z => φ k z (t - s)) x) volume 0 δ := fun k x t =>
    ((hφ k).cont_grad.comp (continuous_const.prodMk (continuous_const.sub continuous_id))).intervalIntegrable 0 δ
  refine ⟨fun k => timeAverage δ (φ k), fun k => ?_, ?_, ?_, ?_⟩
  · have ha := (hφ k).timeAverage δ
    exact ⟨ha.cont, ha.smooth, ha.cont_fderiv, ha.per⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun k => ?_
    exact eLpNorm_timeAverage_sub_le hτ _ (hφ k).per (fun x t => (hper x t).1) (hφ k).cont.measurable hvm hδ (ae_of_all _ (hφi k))
      (ae_intervalIntegrable hτ _ (fun x t => (hper x t).1) hvm hv δ)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) fun k => ?_
    have e : (fun p : Space × ℝ => grad (fun x => timeAverage δ (φ k) x p.2) p.1 - timeAverage δ G p.1 p.2) =
        fun p : Space × ℝ => timeAverage δ (fun y s => grad (fun z => φ k z s) y) p.1 p.2 - timeAverage δ G p.1 p.2 := by
      funext p
      rw [grad_timeAverage (hφ k).cont (hφ k).smooth (hφ k).cont_fderiv]
    show eLpNorm (fun p : Space × ℝ => grad (fun x => timeAverage δ (φ k) x p.2) p.1 - timeAverage δ G p.1 p.2) 2 (bodyMeasure Ω τ) ≤ _
    rw [e]
    exact eLpNorm_timeAverage_sub_le (u := fun y s => grad (fun z => φ k z s) y) hτ _ (hgper k) (fun x t => (hper x t).2.1) (hφ k).cont_grad.measurable hGm hδ
      (ae_of_all _ (hgi k)) (ae_intervalIntegrable hτ _ (fun x t => (hper x t).2.1) hGm hG δ)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) fun k => ?_
    exact eLpNorm_timeAverage_sub_le hτ _ (hφ k).per (fun x t => (hper x t).2.2) (hφ k).cont.measurable hγm hδ (ae_of_all _ (hφi k))
      (ae_intervalIntegrable hτ _ (fun x t => (hper x t).2.2) hγm hγ δ)

end TimeAvg

open TimeAvg

/-- If `γ` is the trace of `T`, then `w(γ)` is the trace of `w(T)`, for Lipschitz functions `w`. -/
theorem IsTrace.comp_lipschitz (hΩ : IsBoundedLipschitzDomain Ω) (hτ : 0 < τ) {Tmin Tmax : ℝ} (hlt : Tmin ≤ Tmax) {T : Space → ℝ → ℝ} {G : Space → ℝ → Vec}
    {γ : Space → ℝ → ℝ} (hTm : Measurable fun p : Space × ℝ => T p.1 p.2) (hGm : Measurable fun p : Space × ℝ => G p.1 p.2)
    (hγm : Measurable fun p : Space × ℝ => γ p.1 p.2) (hT : ∀ x t, T x t ∈ Icc Tmin Tmax) (hγ : ∀ x t, γ x t ∈ Icc Tmin Tmax)
    (hG : MemLp (fun p : Space × ℝ => G p.1 p.2) 2 (bodyMeasure Ω τ)) (hweak : ∀ᵐ t ∂(volume : Measure ℝ), HasWeakGrad Ω (fun x => T x t) (fun x => G x t))
    (h : IsTrace Ω τ T G γ) {w ψ : ℝ → ℝ} {K : NNReal} (hw : LipschitzOnWith K w (Icc Tmin Tmax)) (hψ : Measurable ψ) {C : ℝ}
    (hC : ∀ s ∈ Icc Tmin Tmax, |ψ s| ≤ C) (hderiv : ∀ᵐ s ∂volume.restrict (Icc Tmin Tmax), HasDerivAt w (ψ s) s) :
    IsTrace Ω τ (fun x t => w (T x t)) (fun x t => ψ (T x t) • G x t) (fun x t => w (γ x t)) := by
  exact isTrace_comp_lipschitz hΩ hTm hGm hγm hT hγ hG hweak h hw hψ hC hderiv

/-- The average in time of a bounded periodic function with a weak gradient and a trace is a test function. Its time derivative is a difference quotient. -/
theorem isTestFunction_timeAverage (hΩ : IsBoundedLipschitzDomain Ω) (hτ : 0 < τ) {v : Space → ℝ → ℝ} {G : Space → ℝ → Vec} {γ : Space → ℝ → ℝ}
    (hper : ∀ x t, v x (t + τ) = v x t ∧ G x (t + τ) = G x t ∧ γ x (t + τ) = γ x t)
    (hvm : Measurable fun p : Space × ℝ => v p.1 p.2) (hGm : Measurable fun p : Space × ℝ => G p.1 p.2) (hγm : Measurable fun p : Space × ℝ => γ p.1 p.2)
    {C : ℝ} (hC : ∀ x t, |v x t| ≤ C ∧ |γ x t| ≤ C) (hG : MemLp (fun p : Space × ℝ => G p.1 p.2) 2 (bodyMeasure Ω τ))
    (hweak : ∀ᵐ t ∂(volume : Measure ℝ), HasWeakGrad Ω (fun x => v x t) (fun x => G x t)) (h : IsTrace Ω τ v G γ) {δ : ℝ} (hδ : δ ≠ 0) :
    IsTestFunction Ω τ (timeAverage δ v) (timeAverage δ G) (fun x t => δ⁻¹ * (v x t - v x (t - δ))) (timeAverage δ γ) := by
  have hf1 := finite_body hΩ
  have hf2 := finite_surface hΩ
  have hfb : IsFiniteMeasure (bodyMeasure Ω τ) := by unfold bodyMeasure; infer_instance
  have hfs : IsFiniteMeasure (surfaceMeasure Ω τ) := by unfold surfaceMeasure; infer_instance
  have hvi : Integrable (fun p : Space × ℝ => v p.1 p.2) (bodyMeasure Ω τ) := Integrable.of_bound hvm.aestronglyMeasurable C (ae_of_all _ fun p => (hC p.1 p.2).1)
  have hγi : Integrable (fun p : Space × ℝ => γ p.1 p.2) (surfaceMeasure Ω τ) := Integrable.of_bound hγm.aestronglyMeasurable C (ae_of_all _ fun p => (hC p.1 p.2).2)
  have hGi : Integrable (fun p : Space × ℝ => G p.1 p.2) (bodyMeasure Ω τ) := hG.integrable one_le_two
  have hdm : Measurable fun p : Space × ℝ => δ⁻¹ * (v p.1 p.2 - v p.1 (p.2 - δ)) :=
    (hvm.sub (hvm.comp (measurable_fst.prodMk (measurable_snd.sub_const δ)))).const_mul _
  refine ⟨fun x t => ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, hdm, ?_⟩, ⟨C, fun x t => ⟨?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact timeAverage_periodic δ (fun x t => (hper x t).1) x t
  · exact timeAverage_periodic δ (fun x t => (hper x t).2.1) x t
  · have e : t + τ - δ = t - δ + τ := by ring
    rw [e, (hper x t).1, (hper x (t - δ)).1]
  · exact timeAverage_periodic δ (fun x t => (hper x t).2.2) x t
  · exact measurable_timeAverage hδ hvm
  · exact measurable_timeAverage hδ hGm
  · exact measurable_timeAverage hδ hγm
  · exact norm_timeAverage_le (u := v) (C := C) hδ (fun x t => (hC x t).1) x t
  · exact norm_timeAverage_le (u := γ) (C := C) hδ (fun x t => (hC x t).2) x t
  · exact lt_of_le_of_lt (eLpNorm_timeAverage_le hτ _ (fun x t => (hper x t).2.1) hGm hδ) hG
  · refine MemLp.of_bound hdm.aestronglyMeasurable (|δ⁻¹| * (C + C)) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (abs_sub _ _).trans (add_le_add (hC _ _).1 (hC _ _).1)
  · exact ae_of_all _ fun t => hasWeakGrad_timeAverage hτ (fun x t => (hper x t).1) (fun x t => (hper x t).2.1) hvm hGm hvi hGi hweak hδ t
  · exact ae_of_all _ fun x s t => timeAverage_deriv (hvm.comp measurable_prodMk_left) (fun t => (hC x t).1) δ s t
  · exact isTrace_timeAverage hΩ hτ hper hvm hGm hγm hvi hGi hγi h hδ

/-- The averages in time converge in `L²` over one period, for every measure on the places. -/
theorem tendsto_timeAverage {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    (hτ : 0 < τ) (μ : Measure Space) [IsFiniteMeasure μ] {u : Space → ℝ → F} (hper : ∀ x t, u x (t + τ) = u x t) (hum : Measurable fun p : Space × ℝ => u p.1 p.2)
    (hu : MemLp (fun p : Space × ℝ => u p.1 p.2) 2 (μ.prod (volume.restrict (Ioc 0 τ)))) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝[≠] 0)) :
    Tendsto (fun k => eLpNorm (fun p : Space × ℝ => timeAverage (δ k) u p.1 p.2 - u p.1 p.2) 2 (μ.prod (volume.restrict (Ioc 0 τ)))) atTop (𝓝 0) := by
  have : Fact (0 < τ) := ⟨hτ⟩
  have hT := tendsto_translate μ hper hum hu
  have hint : Integrable (fun p : Space × ℝ => u p.1 p.2) (μ.prod (volume.restrict (Ioc 0 τ))) := hu.integrable one_le_two
  rw [ENNReal.tendsto_nhds_zero] at hT ⊢
  intro ε hε
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (hT ε hε)
  obtain ⟨hδ0, hδne⟩ := tendsto_nhdsWithin_iff.1 hδ
  filter_upwards [hδne, (Metric.tendsto_nhds.1 hδ0) η hη] with k hk1 hk2
  have hk1' : δ k ≠ 0 := hk1
  have := unif_prob hk1'
  have hsm : StronglyMeasurable (Function.uncurry fun (z : Space × ℝ) (s : ℝ) => u z.1 (z.2 - s) - u z.1 z.2) :=
    (stronglyMeasurable_shift hum).sub (hum.comp measurable_fst).stronglyMeasurable
  have hle := eLpNorm_integral_le (μ.prod (volume.restrict (Ioc 0 τ))) (unif (δ k)) hsm (c := ε) (ae_unif ((ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun s hs => hball ?_)))
  · refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) hle
    have h2 : ∀ᵐ p ∂(μ.prod (volume.restrict (Ioc 0 τ))), ∀ t, IntervalIntegrable (fun s => u p.1 (t - s)) volume 0 (δ k) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_intervalIntegrable hτ μ hper hum hint (δ k))
    filter_upwards [h2] with p hp
    have e := avg_eq (δ k) fun s => u p.1 (p.2 - s) - u p.1 p.2
    rw [← e, intervalIntegral.integral_sub (hp _) intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_sub, inv_smul_smul₀ hk1']
    rfl
  · have hs' : min 0 (δ k) < s ∧ s ≤ max 0 (δ k) := hs
    have h1 : -|δ k| ≤ min 0 (δ k) := le_min (neg_nonpos.2 (abs_nonneg _)) (neg_abs_le _)
    have h2 : max 0 (δ k) ≤ |δ k| := max_le (abs_nonneg _) (le_abs_self _)
    rw [dist_zero_right, Real.norm_eq_abs] at hk2 ⊢
    exact lt_of_le_of_lt (abs_le.2 ⟨h1.trans hs'.1.le, hs'.2.trans h2⟩) hk2

end MaterialSecondLaw
