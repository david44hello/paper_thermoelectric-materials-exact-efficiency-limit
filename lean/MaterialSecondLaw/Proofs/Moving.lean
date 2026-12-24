/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Defs.Main
public import MaterialSecondLaw.Proofs.TimeAverage
public import MaterialSecondLaw.Proofs.MovingSmooth

/-! # The balance of heat for a moving body (Proposition 2, part (d)) -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

namespace MaterialSecondLaw

open Moving

variable {ι : Type*} {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ}

/-- The chain rule along a moving body: `Λ(T)` has the weak gradient `Λ'(T) ∇T` at almost every time, for Lipschitz functions `Λ` of the temperature. -/
theorem MovingBody.chain (s : MovingBody mat Tmin Tmax τ) (hle : Tmin ≤ Tmax) {Λ ψ : ℝ → ℝ} {K : NNReal} (hΛ : LipschitzOnWith K Λ (Icc Tmin Tmax)) (hψ : Measurable ψ) {C : ℝ}
    (hC : ∀ s ∈ Icc Tmin Tmax, |ψ s| ≤ C) (hderiv : ∀ᵐ s ∂volume.restrict (Icc Tmin Tmax), HasDerivAt Λ (ψ s) s) :
    ∀ᵐ t ∂(volume : Measure ℝ), HasWeakGrad (s.Ω t) (fun x => Λ (s.T x t)) (fun x => ψ (s.T x t) • -s.g x t) := by
  filter_upwards [s.memH1] with t ht
  exact (prove_chain (s.isOpen t) (s.isBounded t) hle ht (ae_of_all _ fun x => s.T_mem x t) hΛ hψ hC hderiv).weak

/-- Limits of integrals of functions that are bounded by one integrable function. -/
private lemma integrable_and_tendsto {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : ℕ → X → ℝ} {g b : X → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) ν)
    (hb : Integrable b ν) (hfb : ∀ n x, |f n x| ≤ b x) (hl : ∀ᵐ x ∂ν, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Integrable g ν ∧ Tendsto (fun n => ∫ x, f n x ∂ν) atTop (𝓝 (∫ x, g x ∂ν)) := by
  refine ⟨hb.mono' (aestronglyMeasurable_of_tendsto_ae atTop hf hl) ?_, tendsto_integral_of_dominated_convergence b hf hb (fun n => ae_of_all _ (hfb n)) hl⟩
  filter_upwards [hl] with x hx
  exact le_of_tendsto' hx.norm fun n => hfb n x

/-- The heat that a moving body takes in at its surface and inside, weighted with `w_r(T)`, is minus the integral of `w_r(T) M_r(J, g)`. -/
theorem MovingBody.balance (s : MovingBody mat Tmin Tmax τ) (hpos : 0 < Tmin) {r : ℝ → ℝ} (hr : GoodRatio Tmin Tmax r) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) :
    ∫ p, wr r T0 (s.pull s.Tb p.1 p.2) * s.j p.1 p.2 ∂surfaceMeasure (s.Ω 0) τ + ∫ p, wr r T0 (s.pull s.T p.1 p.2) * s.pull s.f p.1 p.2 ∂bodyMeasure (s.Ω 0) τ =
      -∫ p, wr r T0 (s.pull s.T p.1 p.2) *
        (mat (s.pull s.entry p.1 p.2) (s.pull s.T p.1 p.2)).M (s.pull s.T p.1 p.2) (r (s.pull s.T p.1 p.2)) (s.pull s.J p.1 p.2) (s.pull s.g p.1 p.2) ∂bodyMeasure (s.Ω 0) τ := by
  have hle := hT0.1.trans hT0.2
  obtain ⟨K, hK⟩ := hr.wr_lipschitz hpos hT0
  obtain ⟨W, ψ', B, C, hW, hψc, hψC, hWB, hWanti, hWlim, hψlim⟩ := exists_smooth_weights hle hK (hr.wr_antitone hpos hT0) (hr.wr_deriv hpos hT0)
  have hbal := fun n => s.balance_smooth (hW n) (hψc n) (hψC n) (hWB n) (hWanti n)
  simp only [dotProduct_smul, smul_eq_mul] at hbal
  have hWc : ∀ n, Continuous (W n) := fun n => continuous_iff_continuousAt.2 fun x => (hW n x).continuousAt
  have hTm : Measurable fun p : Space × ℝ => s.mpull s.T p.1 p.2 := s.measurable_mpull s.measurable.1
  have hTbm : Measurable fun p : Space × ℝ => s.mpull s.Tb p.1 p.2 := s.measurable_mpull s.measurable.2.2.2
  have iJE : Integrable (fun p : Space × ℝ => s.pull s.J p.1 p.2 ⬝ᵥ s.pull s.E p.1 p.2) (bodyMeasure (s.Ω 0) τ) := integrable_dot s.mem.2.1 s.mem.2.2.1
  have iqg : Integrable (fun p : Space × ℝ => s.pull s.q p.1 p.2 ⬝ᵥ -s.mpull s.g p.1 p.2) (bodyMeasure (s.Ω 0) τ) := integrable_dot s.mem.2.2.2.1 s.memLp_g.neg
  -- integrals with the weight
  have L : ∀ {ν : Measure (Space × ℝ)} {u a : Space × ℝ → ℝ}, Measurable u → (∀ p, u p ∈ Icc Tmin Tmax) → Integrable a ν →
      Integrable (fun p => wr r T0 (u p) * a p) ν ∧ Tendsto (fun n => ∫ p, W n (u p) * a p ∂ν) atTop (𝓝 (∫ p, wr r T0 (u p) * a p ∂ν)) := by
    intro ν u a hu hmem ha
    refine integrable_and_tendsto (b := fun p => B * |a p|) (fun n => ((hWc n).measurable.comp hu).aestronglyMeasurable.mul ha.aestronglyMeasurable) (ha.abs.const_mul B)
      (fun n p => ?_) (ae_of_all _ fun p => (hWlim _ (hmem p)).mul_const _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hWB n _) (abs_nonneg _)
  have L1 := (L hTbm (fun p => s.Tb_mem _ _) s.integrable_j).2
  have L2 := (L hTm (fun p => s.T_mem _ _) s.integrable_f).2
  have L4 := L hTm (fun p => s.T_mem _ _) iJE
  -- the integral with the derivative of the weight
  have L3 : Integrable (fun p : Space × ℝ => -(r (s.mpull s.T p.1 p.2) * wr r T0 (s.mpull s.T p.1 p.2) / s.mpull s.T p.1 p.2) * (s.pull s.q p.1 p.2 ⬝ᵥ -s.mpull s.g p.1 p.2)) (bodyMeasure (s.Ω 0) τ) ∧
      Tendsto (fun n => ∫ p, ψ' n (s.mpull s.T p.1 p.2) * (s.pull s.q p.1 p.2 ⬝ᵥ -s.mpull s.g p.1 p.2) ∂bodyMeasure (s.Ω 0) τ) atTop
        (𝓝 (∫ p, -(r (s.mpull s.T p.1 p.2) * wr r T0 (s.mpull s.T p.1 p.2) / s.mpull s.T p.1 p.2) * (s.pull s.q p.1 p.2 ⬝ᵥ -s.mpull s.g p.1 p.2) ∂bodyMeasure (s.Ω 0) τ)) := by
    refine integrable_and_tendsto (b := fun p => C * |s.pull s.q p.1 p.2 ⬝ᵥ -s.mpull s.g p.1 p.2|) (fun n => ((hψc n).measurable.comp hTm).aestronglyMeasurable.mul iqg.aestronglyMeasurable)
      (iqg.abs.const_mul C) (fun n p => ?_) ?_
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hψC n _) (abs_nonneg _)
    · have hN := ae_iff.1 ((ae_restrict_iff' measurableSet_Icc).1 hψlim)
      filter_upwards [s.grad_zero hN] with p hp
      by_cases hmem : s.mpull s.T p.1 p.2 ∈ {a | ¬(a ∈ Icc Tmin Tmax → Tendsto (fun n => ψ' n a) atTop (𝓝 (-(r a * wr r T0 a / a))))}
      · rw [hp hmem, neg_zero, dotProduct_zero]
        simp only [mul_zero]
        exact tendsto_const_nhds
      · exact ((not_not.1 hmem) (s.T_mem _ _)).mul_const _
  have hsum := ((L1.add L2).add L3.2).add L4.2
  have h0 := tendsto_nhds_unique hsum (tendsto_const_nhds.congr fun n => (hbal n).symm)
  -- back to the given form
  obtain ⟨c, hgood⟩ := s.good_area
  have e1 : ∫ p, wr r T0 (s.pull s.Tb p.1 p.2) * s.j p.1 p.2 ∂surfaceMeasure (s.Ω 0) τ = ∫ p, wr r T0 (s.mpull s.Tb p.1 p.2) * s.j p.1 p.2 ∂surfaceMeasure (s.Ω 0) τ := by
    refine integral_congr_ae ?_
    filter_upwards [hgood.pull_ae s.toMotion (volume.restrict (Ioc 0 τ)) s.Tb] with p hp
    rw [hp]
  have hT := s.good_volume.pull_ae s.toMotion (volume.restrict (Ioc 0 τ)) s.T
  have hg := s.good_volume.pull_ae s.toMotion (volume.restrict (Ioc 0 τ)) s.g
  have e2 : ∫ p, wr r T0 (s.pull s.T p.1 p.2) * s.pull s.f p.1 p.2 ∂bodyMeasure (s.Ω 0) τ = ∫ p, wr r T0 (s.mpull s.T p.1 p.2) * s.pull s.f p.1 p.2 ∂bodyMeasure (s.Ω 0) τ := by
    refine integral_congr_ae ?_
    filter_upwards [hT] with p hp
    rw [hp]
  have e3 : ∫ p, wr r T0 (s.pull s.T p.1 p.2) *
        (mat (s.pull s.entry p.1 p.2) (s.pull s.T p.1 p.2)).M (s.pull s.T p.1 p.2) (r (s.pull s.T p.1 p.2)) (s.pull s.J p.1 p.2) (s.pull s.g p.1 p.2) ∂bodyMeasure (s.Ω 0) τ =
      ∫ p, -(r (s.mpull s.T p.1 p.2) * wr r T0 (s.mpull s.T p.1 p.2) / s.mpull s.T p.1 p.2) * (s.pull s.q p.1 p.2 ⬝ᵥ -s.mpull s.g p.1 p.2) ∂bodyMeasure (s.Ω 0) τ +
        ∫ p, wr r T0 (s.mpull s.T p.1 p.2) * (s.pull s.J p.1 p.2 ⬝ᵥ s.pull s.E p.1 p.2) ∂bodyMeasure (s.Ω 0) τ := by
    rw [← integral_add L3.1 L4.1]
    refine integral_congr_ae ?_
    filter_upwards [hT, hg, s.transport] with p h1 h2 h3
    rw [Coeffs.M, ← h3.1, ← h3.2, h1, h2, dotProduct_neg]
    ring
  rw [e1, e2, e3]
  linarith

end MaterialSecondLaw
