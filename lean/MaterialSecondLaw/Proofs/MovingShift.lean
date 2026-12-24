/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.MovingMeasure
public import MaterialSecondLaw.Proofs.MovingTime

/-! # Shifts of the time for functions on a moving body -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace MaterialSecondLaw

open Moving

namespace Motion

variable {τ : ℝ} (M : Motion τ) {E : Type*} [NormedAddCommGroup E]

/-- A function on the body at the time `0` and all times that is periodic up to the return map. -/
structure Quasi (f : Space → ℝ → E) : Prop where
  meas : StronglyMeasurable fun p : Space × ℝ => f p.1 p.2
  add : ∀ y ∈ closure (M.Ω 0), ∀ t, f y (t + τ) = f (M.Z τ 0 y) t
  sub : ∀ y ∈ closure (M.Ω 0), ∀ t, f y (t - τ) = f (M.Z (-τ) 0 y) t

theorem quasi_mpull [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {f : Space → ℝ → E} (hf : Measurable fun p : Space × ℝ => f p.1 p.2)
    (hper : ∀ x t, f x (t + τ) = f x t) : M.Quasi (M.mpull f) :=
  ⟨(M.measurable_mpull hf).stronglyMeasurable, fun _ hy t => M.mpull_add hper hy t, fun _ hy t => M.mpull_sub hper hy t⟩

theorem setLIntegral_shift (g : ℝ → ℝ≥0∞) (a b c : ℝ) : ∫⁻ t in Ioc a b, g (t + c) = ∫⁻ t in Ioc (a + c) (b + c), g t := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_add_right_eq_self (fun t => (Ioc (a + c) (b + c)).indicator g t) c]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Ioc a b
  · rw [indicator_of_mem ht, indicator_of_mem (by constructor <;> linarith [ht.1, ht.2])]
  · rw [indicator_of_notMem ht, indicator_of_notMem fun h => ht (by constructor <;> linarith [h.1, h.2])]

/-- The square integral over the times in `(-τ, 2 τ]` is bounded by the one over a period. -/
theorem Quasi.lintegral_long {f : Space → ℝ → E} (hf : M.Quasi f) (hτ : 0 < τ) {μ : Measure Space} {c : ℝ≥0} (hμ : M.Good μ c) :
    ∫⁻ p, ‖f p.1 p.2‖ₑ ^ 2 ∂μ.prod (volume.restrict (Ioc (-τ) (2 * τ))) ≤ (1 + 2 * c) * ∫⁻ p, ‖f p.1 p.2‖ₑ ^ 2 ∂μ.prod (volume.restrict (Ioc 0 τ)) := by
  have := hμ.finite
  have hm : Measurable fun p : Space × ℝ => ‖f p.1 p.2‖ₑ ^ 2 := hf.meas.enorm.pow_const 2
  rw [lintegral_prod_symm' _ hm, lintegral_prod_symm' _ hm]
  set m : ℝ → ℝ≥0∞ := fun t => ∫⁻ y, ‖f y t‖ₑ ^ 2 ∂μ with hmdef
  have hmm : Measurable m := hm.lintegral_prod_left'
  have hslice : ∀ t, Measurable fun y => ‖f y t‖ₑ ^ 2 := fun t => hm.comp (measurable_id.prodMk measurable_const)
  have key : ∀ (P : Space → Space), Measurable P → μ.map P ≤ c • μ → ∀ t, ∫⁻ y, ‖f (P y) t‖ₑ ^ 2 ∂μ ≤ c * m t := by
    intro P hP hle t
    calc ∫⁻ y, ‖f (P y) t‖ₑ ^ 2 ∂μ = ∫⁻ y, ‖f y t‖ₑ ^ 2 ∂(μ.map P) := (lintegral_map (hslice t) hP).symm
      _ ≤ ∫⁻ y, ‖f y t‖ₑ ^ 2 ∂(c • μ) := lintegral_mono' hle le_rfl
      _ = c * m t := by rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  have h1 : ∀ t, m (t + τ) ≤ c * m t := by
    intro t
    refine le_trans (le_of_eq ?_) (key _ (M.measurable_Z' τ 0) hμ.back t)
    refine lintegral_congr_ae ?_
    filter_upwards [hμ.carried] with y hy
    rw [hf.add y hy t]
  have h2 : ∀ t, m (t + -τ) ≤ c * m t := by
    intro t
    refine le_trans (le_of_eq ?_) (key _ (M.measurable_Z' (-τ) 0) hμ.forth t)
    refine lintegral_congr_ae ?_
    filter_upwards [hμ.carried] with y hy
    rw [← sub_eq_add_neg, hf.sub y hy t]
  have e1 : Ioc (-τ) (2 * τ) = Ioc (-τ) 0 ∪ (Ioc 0 τ ∪ Ioc τ (2 * τ)) := by
    rw [Ioc_union_Ioc_eq_Ioc hτ.le (by linarith), Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)]
  have e2 : ∫⁻ t in Ioc (-τ) 0, m t ≤ c * ∫⁻ t in Ioc 0 τ, m t := by
    have h := setLIntegral_shift m 0 τ (-τ)
    rw [zero_add, add_neg_cancel] at h
    rw [← h, ← lintegral_const_mul _ hmm]
    exact lintegral_mono fun t => h2 t
  have e3 : ∫⁻ t in Ioc τ (2 * τ), m t ≤ c * ∫⁻ t in Ioc 0 τ, m t := by
    have h := setLIntegral_shift m 0 τ τ
    rw [zero_add, ← two_mul] at h
    rw [← h, ← lintegral_const_mul _ hmm]
    exact lintegral_mono fun t => h1 t
  have e4 : ∫⁻ t in Ioc (-τ) (2 * τ), m t ≤ (∫⁻ t in Ioc (-τ) 0, m t) + ((∫⁻ t in Ioc 0 τ, m t) + ∫⁻ t in Ioc τ (2 * τ), m t) := by
    rw [e1]
    exact (lintegral_union_le _ _ _).trans (add_le_add_right (lintegral_union_le _ _ _) _)
  generalize (∫⁻ t in Ioc (-τ) 0, m t) = a1 at *
  generalize (∫⁻ t in Ioc 0 τ, m t) = a2 at *
  generalize (∫⁻ t in Ioc τ (2 * τ), m t) = a3 at *
  calc _ ≤ a1 + (a2 + a3) := e4
    _ ≤ c * a2 + (a2 + c * a2) := by gcongr
    _ = (1 + 2 * c) * a2 := by ring

theorem Quasi.eLpNorm_long {f : Space → ℝ → E} (hf : M.Quasi f) (hτ : 0 < τ) {μ : Measure Space} {c : ℝ≥0} (hμ : M.Good μ c) :
    eLpNorm (fun p : Space × ℝ => f p.1 p.2) 2 (μ.prod (volume.restrict (Ioc (-τ) (2 * τ)))) ≤
      (1 + 2 * c) * eLpNorm (fun p : Space × ℝ => f p.1 p.2) 2 (μ.prod (volume.restrict (Ioc 0 τ))) := by
  have h := hf.lintegral_long M hτ hμ
  rw [← eLpNorm_two_sq _ hf.meas.aestronglyMeasurable, ← eLpNorm_two_sq _ hf.meas.aestronglyMeasurable] at h
  have h1 : (1 : ℝ≥0∞) ≤ 1 + 2 * c := le_self_add
  refine (ENNReal.rpow_le_rpow_iff (z := 2) two_pos).1 ?_
  rw [ENNReal.rpow_ofNat, ENNReal.rpow_ofNat]
  refine h.trans ?_
  rw [mul_pow]
  exact mul_le_mul_left (le_self_pow h1 (by norm_num)) _

theorem Quasi.memLp_long {f : Space → ℝ → E} (hf : M.Quasi f) (hτ : 0 < τ) {μ : Measure Space} {c : ℝ≥0} (hμ : M.Good μ c)
    (h : MemLp (fun p : Space × ℝ => f p.1 p.2) 2 (μ.prod (volume.restrict (Ioc 0 τ)))) :
    MemLp (fun p : Space × ℝ => f p.1 p.2) 2 (μ.prod (volume.restrict (Ioc (-τ) (2 * τ)))) := by
  rw [memLp_iff] at h ⊢
  refine (hf.eLpNorm_long M hτ hμ).trans_lt (ENNReal.mul_lt_top ?_ h)
  exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top (by norm_num) ENNReal.coe_lt_top⟩

/-- An average over a time `δ` with `|δ| ≤ τ` is bounded in `L²` over one period. -/
theorem Quasi.average_le [NormedSpace ℝ E] {f : Space → ℝ → E} (hf : M.Quasi f) (hτ : 0 < τ) {μ : Measure Space} {c : ℝ≥0} (hμ : M.Good μ c) {δ : ℝ} (hδ : δ ≠ 0) (hδτ : |δ| ≤ τ) :
    eLpNorm (fun p : Space × ℝ => timeAverage δ f p.1 p.2) 2 (μ.prod (volume.restrict (Ioc 0 τ))) ≤
      (1 + 2 * c) * eLpNorm (fun p : Space × ℝ => f p.1 p.2) 2 (μ.prod (volume.restrict (Ioc 0 τ))) := by
  have := hμ.finite
  exact (eLpNorm_timeAverage_le hf.meas μ hδ hδτ).trans (hf.eLpNorm_long M hτ hμ)

/-- The averages converge in `L²`. -/
theorem Quasi.tendsto_average [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {f : Space → ℝ → E} (hf : M.Quasi f) (hτ : 0 < τ)
    {μ : Measure Space} {c : ℝ≥0} (hμ : M.Good μ c) (h : MemLp (fun p : Space × ℝ => f p.1 p.2) 2 (μ.prod (volume.restrict (Ioc 0 τ))))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝[≠] 0)) (hδτ : ∀ k, |δ k| ≤ τ) :
    Tendsto (fun k => eLpNorm (fun p : Space × ℝ => timeAverage (δ k) f p.1 p.2 - f p.1 p.2) 2 (μ.prod (volume.restrict (Ioc 0 τ)))) atTop (𝓝 0) := by
  have := hμ.finite
  exact tendsto_timeAverage_long hτ μ hf.meas.measurable (hf.memLp_long M hτ hμ h) hδ hδτ

/-- Integrals over the body and one period do not change if the time is shifted. -/
theorem integral_shift {f : Space → ℝ → ℝ} (hm : StronglyMeasurable fun p : Space × ℝ => f p.1 p.2) (hadd : ∀ y ∈ M.Ω 0, ∀ t, f y (t + τ) = f (M.Z τ 0 y) t) {σ : ℝ}
    (h0 : Integrable (fun p : Space × ℝ => f p.1 p.2) (bodyMeasure (M.Ω 0) τ))
    (hσ : Integrable (fun p : Space × ℝ => f p.1 (p.2 + σ)) (bodyMeasure (M.Ω 0) τ)) (hτ : 0 < τ) :
    ∫ p, f p.1 (p.2 + σ) ∂bodyMeasure (M.Ω 0) τ = ∫ p, f p.1 p.2 ∂bodyMeasure (M.Ω 0) τ := by
  unfold bodyMeasure at *
  have := M.good_volume.finite
  rw [integral_prod_symm _ h0, integral_prod_symm _ hσ]
  have hper : Function.Periodic (fun t => ∫ y in M.Ω 0, f y t) τ := by
    intro t
    have hP := M.measurePreserving_Z τ 0
    rw [M.Ω_τ] at hP
    have e1 : ∫ y in M.Ω 0, f y (t + τ) = ∫ y in M.Ω 0, f (M.Z τ 0 y) t := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (M.isOpen 0).measurableSet] with y hy using hadd y hy t
    show ∫ y in M.Ω 0, f y (t + τ) = ∫ y in M.Ω 0, f y t
    rw [e1]
    have hs : StronglyMeasurable fun y => f y t := hm.comp_measurable (measurable_id.prodMk measurable_const)
    conv_rhs => rw [← hP.map_eq]
    exact (integral_map hP.measurable.aemeasurable hs.aestronglyMeasurable).symm
  rw [← intervalIntegral.integral_of_le hτ.le, ← intervalIntegral.integral_of_le hτ.le,
    intervalIntegral.integral_comp_add_right (fun t => ∫ y in M.Ω 0, f y t) σ, zero_add, add_comm τ σ]
  have h := hper.intervalIntegral_add_eq σ 0
  rwa [zero_add] at h

end Motion

end MaterialSecondLaw
