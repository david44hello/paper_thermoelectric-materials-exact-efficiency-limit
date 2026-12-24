/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.MovingAverage

/-! # Smooth approximations of a weight, and limits of integrals -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

open scoped ENNReal NNReal ContDiff

namespace MaterialSecondLaw

namespace Moving

/-- A nonincreasing Lipschitz function on an interval is the limit of nonincreasing bounded functions of class `C¹`, together with the derivative. -/
theorem exists_smooth_weights {a b : ℝ} (hab : a ≤ b) {w ψ : ℝ → ℝ} {K : ℝ≥0} (hw : LipschitzOnWith K w (Icc a b)) (hanti : AntitoneOn w (Icc a b))
    (hderiv : ∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt w (ψ s) s) :
    ∃ (W ψ' : ℕ → ℝ → ℝ) (B C : ℝ), (∀ n x, HasDerivAt (W n) (ψ' n x) x) ∧ (∀ n, Continuous (ψ' n)) ∧ (∀ n x, |ψ' n x| ≤ C) ∧ (∀ n x, |W n x| ≤ B) ∧ (∀ n, Antitone (W n)) ∧
      (∀ s ∈ Icc a b, Tendsto (fun n => W n s) atTop (𝓝 (w s))) ∧ ∀ᵐ s ∂volume.restrict (Icc a b), Tendsto (fun n => ψ' n s) atTop (𝓝 (ψ s)) := by
  set v : ℝ → ℝ := fun s => w (projIcc a b hab s) with hv
  have hvL : LipschitzWith K v := by
    have h1 : LipschitzWith K (fun x : Icc a b => w x) := fun x y => hw x.2 y.2
    have h2 := h1.comp (LipschitzWith.projIcc hab)
    rwa [mul_one] at h2
  have hvc : Continuous v := hvL.continuous
  have hveq : ∀ s ∈ Icc a b, v s = w s := fun s hs => by simp only [hv, projIcc_of_mem hab hs]
  have hvanti : Antitone v := fun x y hxy => hanti (projIcc a b hab x).2 (projIcc a b hab y).2 (monotone_projIcc hab hxy)
  obtain ⟨B, hB⟩ : ∃ B, ∀ s, |v s| ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hw.continuousOn
    exact ⟨B, fun s => hB _ (projIcc a b hab s).2⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set I : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, v s with hI
  have hId : ∀ x, HasDerivAt I (v x) x := fun x => (hvc.integral_hasStrictDerivAt 0 x).hasDerivAt
  set c : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹ with hc
  have hc0 : ∀ n, 0 < c n := fun n => by positivity
  have hclim : Tendsto c atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hc0 n⟩
    simpa [hc, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hWd : ∀ n x, HasDerivAt (fun x => (c n)⁻¹ * (I (x + c n) - I x)) ((c n)⁻¹ * (v (x + c n) - v x)) x := by
    intro n x
    have h1 : HasDerivAt (fun x => I (x + c n)) (v (x + c n)) x := (hId (x + c n)).comp_add_const x (c n)
    exact (h1.sub (hId x)).const_mul _
  have hdiff : ∀ n x, |v (x + c n) - v x| ≤ K * c n := by
    intro n x
    have h := hvL.dist_le_mul (x + c n) x
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos (hc0 n)] at h
    exact h
  have hψ0 : ∀ n x, (c n)⁻¹ * (v (x + c n) - v x) ≤ 0 := fun n x =>
    mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 (hc0 n)).le (sub_nonpos.2 (hvanti (by linarith [hc0 n])))
  refine ⟨fun n x => (c n)⁻¹ * (I (x + c n) - I x), fun n x => (c n)⁻¹ * (v (x + c n) - v x), B, K, hWd, fun n => by fun_prop, fun n x => ?_, fun n x => ?_, fun n => ?_, fun s hs => ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (inv_pos.2 (hc0 n))]
    calc (c n)⁻¹ * |v (x + c n) - v x| ≤ (c n)⁻¹ * (K * c n) := mul_le_mul_of_nonneg_left (hdiff n x) (inv_pos.2 (hc0 n)).le
      _ = K := by field_simp [(hc0 n).ne']
  · have h1 : I (x + c n) - I x = ∫ s in x..(x + c n), v s :=
      intervalIntegral.integral_interval_sub_left (hvc.intervalIntegrable _ _) (hvc.intervalIntegrable _ _)
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + c n) (f := v) (C := B) fun s _ => hB s
    rw [add_sub_cancel_left, abs_of_pos (hc0 n), Real.norm_eq_abs, ← h1] at h2
    rw [abs_mul, abs_of_pos (inv_pos.2 (hc0 n))]
    calc (c n)⁻¹ * |I (x + c n) - I x| ≤ (c n)⁻¹ * (B * c n) := mul_le_mul_of_nonneg_left h2 (inv_pos.2 (hc0 n)).le
      _ = B := by field_simp [(hc0 n).ne']
  · refine antitone_of_deriv_nonpos (fun x => (hWd n x).differentiableAt) fun x => ?_
    rw [(hWd n x).deriv]
    exact hψ0 n x
  · have h := ((hId s).tendsto_slope_zero_right).comp hclim
    rw [hveq s hs] at h
    exact h
  · have h1 : ∀ᵐ s ∂volume.restrict (Icc a b), s ∈ Ioo a b := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hderiv, h1] with s hs hs1
    have h2 : HasDerivAt v (ψ s) s := by
      refine hs.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs1.1 hs1.2] with x hx using hveq x (Ioo_subset_Icc_self hx)
    exact (h2.tendsto_slope_zero_right).comp hclim

/-- Convergence in `L²` and a common bound give convergence of the integrals against integrable functions. -/
theorem tendsto_integral_mul_L1 {X : Type*} [MeasurableSpace X] {ν : Measure X} {u : ℕ → X → ℝ} {v a : X → ℝ} (hu : ∀ k, AEStronglyMeasurable (u k) ν) {B : ℝ}
    (hB : ∀ k, ∀ᵐ x ∂ν, |u k x| ≤ B) (ha : Integrable a ν) (h : Tendsto (fun k => eLpNorm (fun x => u k x - v x) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, u k x * a x ∂ν) atTop (𝓝 (∫ x, v x * a x ∂ν)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, -, hms⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (f := fun k => u (ns k)) (g := v) (by norm_num) (h.comp hns)).exists_seq_tendsto_ae
  refine ⟨ms, tendsto_integral_of_dominated_convergence (fun x => B * |a x|) (fun k => (hu _).mul ha.aestronglyMeasurable) (ha.abs.const_mul B) (fun k => ?_) ?_⟩
  · filter_upwards [hB (ns (ms k))] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  · filter_upwards [hms] with x hx using hx.mul_const _

theorem integrable_dot {X : Type*} [MeasurableSpace X] {ν : Measure X} {a b : X → Vec} (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) : Integrable (fun x => a x ⬝ᵥ b x) ν := by
  unfold dotProduct
  exact integrable_finset_sum _ fun i _ => (ha.eval i).integrable_mul (hb.eval i)

theorem tendsto_integral_dot {X : Type*} [MeasurableSpace X] {ν : Measure X} {u : ℕ → X → Vec} {v a : X → Vec} (hu : ∀ k, MemLp (u k) 2 ν) (hv : MemLp v 2 ν)
    (ha : MemLp a 2 ν) (h : Tendsto (fun k => eLpNorm (fun x => u k x - v x) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, a x ⬝ᵥ u k x ∂ν) atTop (𝓝 (∫ x, a x ⬝ᵥ v x ∂ν)) := by
  have e : ∀ {w : X → Vec}, MemLp w 2 ν → ∫ x, a x ⬝ᵥ w x ∂ν = ∑ i, ∫ x, w x i * a x i ∂ν := by
    intro w hw
    have hi : ∀ i ∈ Finset.univ, Integrable (fun x => w x i * a x i) ν := fun i _ => (hw.eval i).integrable_mul (ha.eval i)
    rw [← integral_finset_sum _ hi]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [e hv]
  refine (tendsto_finset_sum _ fun i _ => ?_).congr fun k => (e (hu k)).symm
  refine tendsto_integral_mul_L2 (fun k => (hu k).eval i) (hv.eval i) (ha.eval i) (tendsto_zero_of_le h fun k => ?_)
  exact eLpNorm_mono (((hu k).eval i).sub (hv.eval i)).aestronglyMeasurable fun x => norm_le_pi_norm (u k x - v x) i

end Moving

end MaterialSecondLaw
