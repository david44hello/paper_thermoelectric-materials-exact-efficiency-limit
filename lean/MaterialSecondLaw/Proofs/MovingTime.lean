/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.TimeAverage

/-! # Averages in time of functions that are periodic only up to a return map -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace MaterialSecondLaw

namespace Moving

variable {τ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Jensen for one function of the time. -/
theorem lintegral_average_sq_le {g : ℝ → E} (hg : StronglyMeasurable g) {δ : ℝ} (hδ : δ ≠ 0) (hδτ : |δ| ≤ τ) :
    ∫⁻ t in Ioc 0 τ, ‖δ⁻¹ • ∫ s in (0 : ℝ)..δ, g (t - s)‖ₑ ^ 2 ≤ ∫⁻ t in Ioc (-τ) (2 * τ), ‖g t‖ₑ ^ 2 := by
  set N := ∫⁻ t in Ioc (-τ) (2 * τ), ‖g t‖ₑ ^ 2 with hN
  have hvol : volume (uIoc 0 δ) = ENNReal.ofReal |δ| := by rw [Real.volume_uIoc, sub_zero]
  have hδ0 : ENNReal.ofReal |δ| ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.2 hδ
  have hmeas : Measurable fun p : ℝ × ℝ => ‖g (p.1 - p.2)‖ₑ :=
    (hg.comp_measurable (measurable_fst.sub measurable_snd)).enorm
  have h1 : ∀ t, ‖δ⁻¹ • ∫ s in (0 : ℝ)..δ, g (t - s)‖ₑ ^ 2 ≤ (ENNReal.ofReal |δ|)⁻¹ * ∫⁻ s in uIoc 0 δ, ‖g (t - s)‖ₑ ^ 2 := by
    intro t
    have hm : Measurable fun s : ℝ => ‖g (t - s)‖ₑ := hmeas.comp (measurable_const.prodMk measurable_id)
    have a1 : ‖∫ s in (0 : ℝ)..δ, g (t - s)‖ₑ ≤ ∫⁻ s in uIoc 0 δ, ‖g (t - s)‖ₑ := by
      rw [← ofReal_norm, intervalIntegral.norm_intervalIntegral_eq, ofReal_norm]
      exact enorm_integral_le_lintegral_enorm _
    have a2 : (∫⁻ s in uIoc 0 δ, ‖g (t - s)‖ₑ) ^ 2 ≤ ENNReal.ofReal |δ| * ∫⁻ s in uIoc 0 δ, ‖g (t - s)‖ₑ ^ 2 := by
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (uIoc 0 δ)) (Real.HolderConjugate.two_two) (f := fun _ => (1 : ℝ≥0∞))
        (g := fun s => ‖g (t - s)‖ₑ) aemeasurable_const hm.aemeasurable
      simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ, hvol] at h
      calc (∫⁻ s in uIoc 0 δ, ‖g (t - s)‖ₑ) ^ 2 ≤ (ENNReal.ofReal |δ| ^ (1 / 2 : ℝ) * (∫⁻ s in uIoc 0 δ, ‖g (t - s)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := by
            gcongr
        _ = _ := by
            rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
            norm_num
    rw [enorm_smul, mul_pow]
    have a3 : ‖δ⁻¹‖ₑ = (ENNReal.ofReal |δ|)⁻¹ := by
      rw [← ofReal_norm, norm_inv, Real.norm_eq_abs, ENNReal.ofReal_inv_of_pos (abs_pos.2 hδ)]
    rw [a3]
    calc (ENNReal.ofReal |δ|)⁻¹ ^ 2 * ‖∫ s in (0 : ℝ)..δ, g (t - s)‖ₑ ^ 2
        ≤ (ENNReal.ofReal |δ|)⁻¹ ^ 2 * (ENNReal.ofReal |δ| * ∫⁻ s in uIoc 0 δ, ‖g (t - s)‖ₑ ^ 2) := by
          gcongr
          exact (pow_le_pow_left' a1 2).trans a2
      _ = ((ENNReal.ofReal |δ|)⁻¹ * ENNReal.ofReal |δ|) * ((ENNReal.ofReal |δ|)⁻¹ * ∫⁻ s in uIoc 0 δ, ‖g (t - s)‖ₑ ^ 2) := by ring
      _ = _ := by rw [ENNReal.inv_mul_cancel hδ0 ENNReal.ofReal_ne_top, one_mul]
  have h2 : ∀ s ∈ uIoc 0 δ, ∫⁻ t in Ioc 0 τ, ‖g (t - s)‖ₑ ^ 2 ≤ N := by
    intro s hs
    have hs' : |s| ≤ τ := by
      have := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)
      simpa using this.trans (by simpa using hδτ)
    have hs1 := abs_le.1 hs'
    have e : ∫⁻ t in Ioc 0 τ, ‖g (t - s)‖ₑ ^ 2 = ∫⁻ t in Ioc (0 - s) (τ - s), ‖g t‖ₑ ^ 2 := by
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
        ← lintegral_sub_right_eq_self (fun t => (Ioc (0 - s) (τ - s)).indicator (fun t => ‖g t‖ₑ ^ 2) t) s]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ Ioc 0 τ
      · rw [indicator_of_mem ht, indicator_of_mem (by constructor <;> linarith [ht.1, ht.2])]
      · rw [indicator_of_notMem ht, indicator_of_notMem fun h => ht (by constructor <;> linarith [h.1, h.2])]
    rw [e]
    exact lintegral_mono_set (Ioc_subset_Ioc (by linarith) (by linarith))
  calc ∫⁻ t in Ioc 0 τ, ‖δ⁻¹ • ∫ s in (0 : ℝ)..δ, g (t - s)‖ₑ ^ 2
      ≤ ∫⁻ t in Ioc 0 τ, (ENNReal.ofReal |δ|)⁻¹ * ∫⁻ s in uIoc 0 δ, ‖g (t - s)‖ₑ ^ 2 := lintegral_mono fun t => h1 t
    _ = (ENNReal.ofReal |δ|)⁻¹ * ∫⁻ t in Ioc 0 τ, ∫⁻ s in uIoc 0 δ, ‖g (t - s)‖ₑ ^ 2 := by
        rw [lintegral_const_mul]
        exact (hmeas.pow_const 2).lintegral_prod_right'
    _ = (ENNReal.ofReal |δ|)⁻¹ * ∫⁻ s in uIoc 0 δ, ∫⁻ t in Ioc 0 τ, ‖g (t - s)‖ₑ ^ 2 := by
        rw [lintegral_lintegral_swap]
        exact (hmeas.pow_const 2).aemeasurable
    _ ≤ (ENNReal.ofReal |δ|)⁻¹ * ∫⁻ _ in uIoc 0 δ, N := by
        exact mul_le_mul_right (setLIntegral_mono measurable_const h2) _
    _ = N := by
        rw [lintegral_const, Measure.restrict_apply_univ, hvol, mul_comm N, ← mul_assoc, ENNReal.inv_mul_cancel hδ0 ENNReal.ofReal_ne_top, one_mul]

omit [NormedSpace ℝ E] in
theorem eLpNorm_two_sq {X : Type*} [MeasurableSpace X] (μ : Measure X) {f : X → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

omit [NormedSpace ℝ E] in
theorem eLpNorm_two_le {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup F] {μ : Measure X} {ν : Measure Y} {f : X → E} {g : Y → F}
    (hf : AEStronglyMeasurable f μ) (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≤ ∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν) : eLpNorm f 2 μ ≤ eLpNorm g 2 ν := by
  by_cases hg : AEStronglyMeasurable g ν
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hg]
    exact le_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  exact ENNReal.rpow_le_rpow h (by norm_num)

theorem stronglyMeasurable_timeAverage {f : Space → ℝ → E} (hf : StronglyMeasurable fun p : Space × ℝ => f p.1 p.2) (δ : ℝ) :
    StronglyMeasurable fun p : Space × ℝ => timeAverage δ f p.1 p.2 := by
  have h : StronglyMeasurable fun q : (Space × ℝ) × ℝ => f q.1.1 (q.1.2 - q.2) :=
    hf.comp_measurable ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).sub measurable_snd))
  unfold timeAverage intervalIntegral
  exact ((h.integral_prod_right' (ν := volume.restrict (Ioc 0 δ))).sub (h.integral_prod_right' (ν := volume.restrict (Ioc δ 0)))).const_smul _

/-- The average over a time `δ` with `|δ| ≤ τ` is bounded in `L²` over the times in `(0, τ]` by the function on the times in `(-τ, 2 τ]`. -/
theorem eLpNorm_timeAverage_le {f : Space → ℝ → E} (hf : StronglyMeasurable fun p : Space × ℝ => f p.1 p.2) (μ : Measure Space) [IsFiniteMeasure μ]
    {δ : ℝ} (hδ : δ ≠ 0) (hδτ : |δ| ≤ τ) :
    eLpNorm (fun p : Space × ℝ => timeAverage δ f p.1 p.2) 2 (μ.prod (volume.restrict (Ioc 0 τ))) ≤
      eLpNorm (fun p : Space × ℝ => f p.1 p.2) 2 (μ.prod (volume.restrict (Ioc (-τ) (2 * τ)))) := by
  refine eLpNorm_two_le (stronglyMeasurable_timeAverage hf δ).aestronglyMeasurable ?_
  rw [lintegral_prod _ ((stronglyMeasurable_timeAverage hf δ).enorm.pow_const 2).aemeasurable, lintegral_prod _ (hf.enorm.pow_const 2).aemeasurable]
  exact lintegral_mono fun y => lintegral_average_sq_le (hf.comp_measurable (measurable_const.prodMk measurable_id)) hδ hδτ

theorem measurable_toIocMod_zero {c : ℝ} (hc : 0 < c) : Measurable (toIocMod hc 0) := by
  have e : toIocMod hc 0 = fun t => t + ⌊(0 + c - t) / c⌋ • c := by
    funext t
    rw [toIocMod, toIocDiv_eq_neg_floor, neg_smul, sub_neg_eq_add]
  rw [e]
  have h1 : Measurable fun t : ℝ => ⌊(0 + c - t) / c⌋ := Int.measurable_floor.comp ((measurable_const.sub measurable_id).div_const _)
  have h2 : Measurable fun t : ℝ => ((⌊(0 + c - t) / c⌋ : ℤ) : ℝ) := measurable_from_top.comp h1
  simp only [zsmul_eq_mul]
  exact measurable_id.add (h2.mul_const _)

/-- Averages in time converge in `L²`, if the function is square integrable over a longer time. -/
theorem tendsto_timeAverage_long [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (hτ : 0 < τ) (μ : Measure Space) [IsFiniteMeasure μ]
    {f : Space → ℝ → E} (hf : Measurable fun p : Space × ℝ => f p.1 p.2)
    (hL : MemLp (fun p : Space × ℝ => f p.1 p.2) 2 (μ.prod (volume.restrict (Ioc (-τ) (2 * τ))))) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝[≠] 0)) (hδτ : ∀ k, |δ k| ≤ τ) :
    Tendsto (fun k => eLpNorm (fun p : Space × ℝ => timeAverage (δ k) f p.1 p.2 - f p.1 p.2) 2 (μ.prod (volume.restrict (Ioc 0 τ)))) atTop (𝓝 0) := by
  have h3 : (0 : ℝ) < 3 * τ := by linarith
  set u : Space → ℝ → E := fun y t => f y (toIocMod h3 0 t - τ) with hu
  have hmod : Measurable (toIocMod h3 0) := measurable_toIocMod_zero h3
  have hum : Measurable fun p : Space × ℝ => u p.1 p.2 := hf.comp (measurable_fst.prodMk ((hmod.comp measurable_snd).sub_const τ))
  have hper : ∀ x t, u x (t + 3 * τ) = u x t := fun x t => by
    show f x _ = f x _
    rw [toIocMod_add_right]
  have hval : ∀ x, ∀ t ∈ Ioc 0 (3 * τ), u x t = f x (t - τ) := fun x t ht => by
    show f x _ = f x _
    rw [(toIocMod_eq_self h3).2 (by simpa using ht)]
  have hshift : ∀ a b : ℝ, MeasurePreserving (fun p : Space × ℝ => (p.1, p.2 - τ)) (μ.prod (volume.restrict (Ioc (a + τ) (b + τ)))) (μ.prod (volume.restrict (Ioc a b))) := by
    intro a b
    have h := (measurePreserving_sub_right (volume : Measure ℝ) τ).restrict_preimage (s := Ioc a b) measurableSet_Ioc
    have e : (fun t : ℝ => t - τ) ⁻¹' Ioc a b = Ioc (a + τ) (b + τ) := by
      rw [Set.preimage_sub_const_Ioc]
    rw [e] at h
    exact (MeasurePreserving.id μ).prod h
  have huL : MemLp (fun p : Space × ℝ => u p.1 p.2) 2 (μ.prod (volume.restrict (Ioc 0 (3 * τ)))) := by
    have hs := hshift (-τ) (2 * τ)
    have e : -τ + τ = 0 := by ring
    have e' : 2 * τ + τ = 3 * τ := by ring
    rw [e, e'] at hs
    have h := hL.comp_measurePreserving hs
    refine (memLp_congr_ae ?_).1 h
    have hmem : ∀ᵐ p ∂μ.prod (volume.restrict (Ioc 0 (3 * τ))), p.2 ∈ Ioc 0 (3 * τ) :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hmem] with p hp
    exact (hval p.1 p.2 hp).symm
  have key := tendsto_timeAverage h3 μ hper hum huL hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds key (fun _ => zero_le) fun k => ?_
  have hm : AEStronglyMeasurable (fun p : Space × ℝ => timeAverage (δ k) f p.1 p.2 - f p.1 p.2) (μ.prod (volume.restrict (Ioc 0 τ))) :=
    ((stronglyMeasurable_timeAverage hf.stronglyMeasurable (δ k)).sub hf.stronglyMeasurable).aestronglyMeasurable
  have hs := hshift 0 τ
  rw [zero_add] at hs
  have h0 := eLpNorm_comp_measurePreserving hm (p := 2) hs
  rw [← h0]
  have hsub : Ioc τ (τ + τ) ⊆ Ioc 0 (3 * τ) := Ioc_subset_Ioc hτ.le (by linarith)
  refine le_trans (le_of_eq ?_) (eLpNorm_mono_measure _ (Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl)))
  refine eLpNorm_congr_ae ?_
  have hmem : ∀ᵐ p ∂μ.prod (volume.restrict (Ioc τ (τ + τ))), p.2 ∈ Ioc τ (τ + τ) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hmem] with p hp
  show timeAverage (δ k) f p.1 (p.2 - τ) - f p.1 (p.2 - τ) = timeAverage (δ k) u p.1 p.2 - u p.1 p.2
  have hp2 : p.2 ∈ Ioc 0 (3 * τ) := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  rw [hval p.1 p.2 hp2]
  congr 1
  unfold timeAverage
  congr 1
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
  have hs' : |s| ≤ τ := by
    have := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)
    simpa using this.trans (by simpa using hδτ k)
  have hs1 := abs_le.1 hs'
  have hmem2 : p.2 - s ∈ Ioc 0 (3 * τ) := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  show f p.1 (p.2 - τ - s) = u p.1 (p.2 - s)
  rw [hval p.1 _ hmem2]
  congr 1
  ring

end Moving

end MaterialSecondLaw
