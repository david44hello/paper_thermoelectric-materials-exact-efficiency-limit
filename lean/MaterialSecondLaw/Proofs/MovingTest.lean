/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.MovingLimit

/-! # Averages along the paths as test functions on a moving body -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

open scoped ENNReal NNReal ContDiff

namespace MaterialSecondLaw

namespace Moving

/-- The gradient in space of a function of place and time. -/
def gradx (F : Space → ℝ → ℝ) (x : Space) (t : ℝ) : Vec := grad (fun z => F z t) x

end Moving

open Moving

namespace Motion

variable {τ : ℝ} (M : Motion τ) {E : Type*} [NormedAddCommGroup E]

theorem isFinite_body : IsFiniteMeasure (bodyMeasure (M.Ω 0) τ) := by
  have := M.good_volume.finite
  unfold bodyMeasure
  infer_instance

theorem Good.ae_mem {μ : Measure Space} {c : ℝ≥0} (hμ : M.Good μ c) (ν : Measure ℝ) [SFinite ν] : ∀ᵐ p ∂μ.prod ν, p.1 ∈ closure (M.Ω 0) :=
  Measure.quasiMeasurePreserving_fst.ae hμ.carried

/-- The two ways to write a field in the coordinates of the particles agree almost everywhere. -/
theorem Good.pull_ae {μ : Measure Space} {c : ℝ≥0} (hμ : M.Good μ c) (ν : Measure ℝ) [SFinite ν] {F : Type*} (f : Space → ℝ → F) :
    ∀ᵐ p ∂μ.prod ν, M.pull f p.1 p.2 = M.mpull f p.1 p.2 := by
  filter_upwards [hμ.ae_mem M ν] with p hp
  rw [M.mpull_eq f hp]

theorem Quasi.of_mpull_sub {f g : Space → ℝ → E} (hf : M.Quasi f) (hg : M.Quasi g) : M.Quasi fun y t => f y t - g y t :=
  ⟨hf.meas.sub hg.meas, fun y hy t => by rw [hf.add y hy, hg.add y hy], fun y hy t => by rw [hf.sub y hy, hg.sub y hy]⟩

/-- Differences of averages are bounded by the differences of the functions. -/
theorem Quasi.average_sub_le [NormedSpace ℝ E] {f g : Space → ℝ → E} (hf : M.Quasi f) (hg : M.Quasi g) (hτ : 0 < τ) {μ : Measure Space} {c : ℝ≥0} (hμ : M.Good μ c)
    (hfL : MemLp (fun p : Space × ℝ => f p.1 p.2) 2 (μ.prod (volume.restrict (Ioc 0 τ)))) (hgL : MemLp (fun p : Space × ℝ => g p.1 p.2) 2 (μ.prod (volume.restrict (Ioc 0 τ))))
    {δ : ℝ} (hδ : δ ≠ 0) (hδτ : |δ| ≤ τ) :
    eLpNorm (fun p : Space × ℝ => timeAverage δ f p.1 p.2 - timeAverage δ g p.1 p.2) 2 (μ.prod (volume.restrict (Ioc 0 τ))) ≤
      (1 + 2 * c) * eLpNorm (fun p : Space × ℝ => f p.1 p.2 - g p.1 p.2) 2 (μ.prod (volume.restrict (Ioc 0 τ))) := by
  have := hμ.finite
  refine le_trans (le_of_eq ?_) ((hf.of_mpull_sub M hg).average_le M hτ hμ hδ hδτ)
  refine eLpNorm_congr_ae ?_
  filter_upwards [timeAverage_sub_ae μ (hf.memLp_long M hτ hμ hfL) (hg.memLp_long M hτ hμ hgL) hδτ] with p hp using hp.symm

/-- A property of the places of the moving body that holds at almost every place at each time holds at almost every particle and time. -/
theorem ae_body_of_forall {p : Space → ℝ → Prop} (hp : MeasurableSet {q : Space × ℝ | p (M.Z q.2 0 q.1) q.2}) (h : ∀ t, ∀ᵐ x ∂volume.restrict (M.Ω t), p x t) (ν : Measure ℝ) [SFinite ν] :
    ∀ᵐ q ∂(volume.restrict (M.Ω 0)).prod ν, p (M.Z q.2 0 q.1) q.2 := by
  have h1 : ∀ᵐ t ∂ν, ∀ᵐ y ∂volume.restrict (M.Ω 0), p (M.Z t 0 y) t := ae_of_all _ fun t => (M.measurePreserving_Z t 0).quasiMeasurePreserving.ae (h t)
  exact (Measure.ae_prod_iff_ae_ae (p := fun q : Space × ℝ => p (M.Z q.2 0 q.1) q.2) hp).2 ((Measure.ae_ae_comm hp).2 h1)

/-- The gradient of the average along the paths is near the average of the gradients, in `L²`. -/
theorem grad_average_L2 (hτ : 0 < τ) {F : Space → ℝ → ℝ} (hF : Continuous fun p : Space × ℝ => F p.1 p.2) {L : ℝ≥0} (hL : ∀ t, LipschitzWith L fun x => F x t)
    (hper : ∀ x t, F x (t + τ) = F x t) {δ : ℝ} (hδ : δ ≠ 0) (hδτ : |δ| ≤ τ) {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ t s, |t - s| ≤ |δ| → ∀ x ∈ closure (M.Ω s), ∀ x' ∈ closure (M.Ω s),
      ‖M.X t s x - M.X t s x'‖ ≤ A * ‖x - x'‖ ∧ ‖(M.X t s x - x) - (M.X t s x' - x')‖ ≤ A * |t - s| * ‖x - x'‖)
    {g : Space → ℝ → ℝ} (hgc : Continuous fun p : Space × ℝ => g p.1 p.2) {L' : ℝ≥0} (hg : ∀ t, LipschitzWith L' fun x => g x t)
    (hgeq : ∀ t, ∀ x ∈ closure (M.Ω t), g x t = M.push (timeAverage δ (M.mpull F)) x t) :
    eLpNorm (fun p : Space × ℝ => M.mpull (gradx g) p.1 p.2 - timeAverage δ (M.mpull (gradx F)) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ) ≤
      ENNReal.ofReal (3 * A * |δ|) * (3 * eLpNorm (fun p : Space × ℝ => M.mpull (gradx F) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ)) := by
  have hGm : Measurable fun p : Space × ℝ => (gradx g) p.1 p.2 := measurable_grad hgc
  have hFm : Measurable fun p : Space × ℝ => (gradx F) p.1 p.2 := measurable_grad hF
  have hFper : ∀ x t, (gradx F) x (t + τ) = (gradx F) x t := fun x t => by
    show grad (fun z => F z (t + τ)) x = grad (fun z => F z t) x
    simp only [hper]
  have hQ := M.quasi_mpull hFm hFper
  have hQn : M.Quasi fun y t => 3 * A * |δ| * ‖M.mpull (gradx F) y t‖ :=
    ⟨hQ.meas.norm.const_mul _, fun y hy t => by rw [hQ.add y hy], fun y hy t => by rw [hQ.sub y hy]⟩
  have hAδ : 0 ≤ 3 * A * |δ| := by positivity
  have hGm' := (M.measurable_mpull hGm).stronglyMeasurable
  have hdm := hGm'.sub (stronglyMeasurable_timeAverage hQ.meas δ)
  have hQnm := stronglyMeasurable_timeAverage (f := fun y t => 3 * A * |δ| * ‖M.mpull (gradx F) y t‖) hQn.meas δ
  have hpt : ∀ t, ∀ᵐ y ∂volume.restrict (M.Ω 0), ‖M.mpull (gradx g) y t - timeAverage δ (M.mpull (gradx F)) y t‖ ≤
      ‖timeAverage δ (fun y t => 3 * A * |δ| * ‖M.mpull (gradx F) y t‖) y t‖ := by
    intro t
    have h1 := (M.measurePreserving_Z t 0).quasiMeasurePreserving.ae (M.grad_average hF hL hδ hA0 hA t (hg t) (hgeq t))
    filter_upwards [h1, M.good_volume.carried] with y hy hyc
    have e1 : ∀ s, M.Z (t - s) t (M.Z t 0 y) = M.Z (t - s) 0 y := by
      intro s
      rw [M.Z_eq hyc, M.Z_eq hyc, M.Z_eq ((M.mapsTo t 0).2.1 hyc), M.comp _ _ _ _ hyc]
    simp only [e1] at hy
    unfold timeAverage
    rw [Moving.average_eq, Moving.average_eq]
    refine hy.trans ?_
    rw [← smul_eq_mul]
    exact le_abs_self _
  have hae : ∀ᵐ p ∂bodyMeasure (M.Ω 0) τ, ‖M.mpull (gradx g) p.1 p.2 - timeAverage δ (M.mpull (gradx F)) p.1 p.2‖ ≤
      ‖timeAverage δ (fun y t => 3 * A * |δ| * ‖M.mpull (gradx F) y t‖) p.1 p.2‖ := by
    have hms := measurableSet_le hdm.measurable.norm hQnm.measurable.norm
    exact (Measure.ae_prod_iff_ae_ae hms).2 ((Measure.ae_ae_comm hms).2 (ae_of_all _ hpt))
  refine (eLpNorm_mono_ae hdm.aestronglyMeasurable hae).trans ?_
  refine (hQn.average_le M hτ M.good_volume hδ hδτ).trans ?_
  have e2 : eLpNorm (fun p : Space × ℝ => 3 * A * |δ| * ‖M.mpull (gradx F) p.1 p.2‖) 2 ((volume.restrict (M.Ω 0)).prod (volume.restrict (Ioc 0 τ))) =
      ENNReal.ofReal (3 * A * |δ|) * eLpNorm (fun p : Space × ℝ => M.mpull (gradx F) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ) := by
    have h3 := eLpNorm_const_smul (3 * A * |δ|) (fun p : Space × ℝ => ‖M.mpull (gradx F) p.1 p.2‖) 2 (bodyMeasure (M.Ω 0) τ)
    rw [eLpNorm_norm _ hQ.meas.aestronglyMeasurable, Real.enorm_of_nonneg hAδ] at h3
    exact h3
  rw [e2, ENNReal.coe_one, mul_one, ← mul_assoc, ← mul_assoc, mul_comm (1 + 2 : ℝ≥0∞), show (1 + 2 : ℝ≥0∞) = 3 by norm_num]

end Motion

end MaterialSecondLaw
