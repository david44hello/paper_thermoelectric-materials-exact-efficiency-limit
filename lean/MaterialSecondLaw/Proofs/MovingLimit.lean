/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.MovingGrad

/-! # Limits in `L²` and weak gradients -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

open scoped ENNReal NNReal ContDiff

namespace MaterialSecondLaw

namespace Moving

/-- A sequence with small distances in `L²` has a limit. -/
theorem exists_L2_limit {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [CompleteSpace E] {μ : Measure X} {u : ℕ → X → E}
    (hu : ∀ k, MemLp (u k) 2 μ) {b : ℕ → ℝ≥0∞} (hb : Tendsto b atTop (𝓝 0)) (h : ∀ k l, eLpNorm (fun x => u k x - u l x) 2 μ ≤ b k + b l) :
    ∃ U : X → E, StronglyMeasurable U ∧ MemLp U 2 μ ∧ Tendsto (fun k => eLpNorm (fun x => u k x - U x) 2 μ) atTop (𝓝 0) := by
  have h2 : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hc : CauchySeq fun k => (hu k).toLp (u k) := by
    rw [EMetric.cauchySeq_iff]
    intro ε hε
    have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hb.eventually_lt_const hε2)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Lp.edist_toLp_toLp]
    calc eLpNorm (u m - u n) 2 μ ≤ b m + b n := h m n
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (hN m hm) (hN n hn)
      _ = ε := ENNReal.add_halves ε
  obtain ⟨U, hU⟩ := cauchySeq_tendsto_of_complete hc
  have hUm := Lp.memLp U
  refine ⟨U, Lp.stronglyMeasurable U, hUm, ?_⟩
  have e : U = hUm.toLp U := (Lp.toLp_coeFn U hUm).symm
  rw [e] at hU
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu U hUm).1 hU

/-- Convergence in `L²` of the product gives convergence in `L²` at almost every time, for a subsequence. -/
theorem exists_slices {E : Type*} [NormedAddCommGroup E] {μ : Measure Space} [SFinite μ] {ν : Measure ℝ} [SFinite ν] {D : ℕ → Space → ℝ → E}
    (hD : ∀ k, StronglyMeasurable fun p : Space × ℝ => D k p.1 p.2) (h : Tendsto (fun k => eLpNorm (fun p : Space × ℝ => D k p.1 p.2) 2 (μ.prod ν)) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ t ∂ν, Tendsto (fun k => eLpNorm (fun y => D (ns k) y t) 2 μ) atTop (𝓝 0) := by
  have hm : ∀ k, Measurable fun p : Space × ℝ => ‖D k p.1 p.2‖ₑ ^ 2 := fun k => (hD k).enorm.pow_const 2
  set f : ℕ → ℝ → ℝ≥0∞ := fun k t => ∫⁻ y, ‖D k y t‖ₑ ^ 2 ∂μ with hf
  have hfm : ∀ k, Measurable (f k) := fun k => (hm k).lintegral_prod_left'
  have h1 : Tendsto (fun k => ∫⁻ t, f k t ∂ν) atTop (𝓝 0) := by
    have h2 := ((ENNReal.continuous_pow 2).tendsto 0).comp h
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
    refine h2.congr fun k => ?_
    show eLpNorm (fun p : Space × ℝ => D k p.1 p.2) 2 (μ.prod ν) ^ 2 = _
    rw [eLpNorm_two_sq _ (hD k).aestronglyMeasurable, lintegral_prod_symm' _ (hm k)]
  have h3 : ∀ n : ℕ, ∀ᶠ k in atTop, ∫⁻ t, f k t ∂ν < (1 / 2 : ℝ≥0∞) ^ n := fun n =>
    h1.eventually_lt_const (ENNReal.pow_pos (by norm_num) n)
  obtain ⟨ns, hns, hns'⟩ := extraction_forall_of_eventually h3
  refine ⟨ns, hns, ?_⟩
  have h4 : ∫⁻ t, ∑' n, f (ns n) t ∂ν ≠ ⊤ := by
    rw [lintegral_tsum fun n => (hfm _).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => (hns' n).le)
    rw [ENNReal.tsum_geometric]
    norm_num
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun n => (hfm (ns n)).aemeasurable) h4] with t ht
  have h5 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top ht.ne
  have h6 : Tendsto (fun n => f (ns n) t ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have h7 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp h5
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h7
    exact h7
  refine h6.congr fun n => ?_
  have hs : StronglyMeasurable fun y => D (ns n) y t := (hD _).comp_measurable (measurable_id.prodMk measurable_const)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hs.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  rfl

/-- A property that is periodic in time and holds at almost every time of a period holds at almost every time. -/
theorem ae_of_periodic {τ : ℝ} (hτ : 0 < τ) {p : ℝ → Prop} (hp : ∀ t, p (t + τ) ↔ p t) (h : ∀ᵐ t ∂volume.restrict (Ioc 0 τ), p t) : ∀ᵐ t ∂(volume : Measure ℝ), p t := by
  have hper : Function.Periodic p τ := fun t => propext (hp t)
  rw [ae_restrict_iff' measurableSet_Ioc] at h
  have h1 : ∀ n : ℤ, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioc (n • τ) ((n + 1) • τ) → p t := by
    intro n
    have h2 := (measurePreserving_sub_right (volume : Measure ℝ) (n • τ)).quasiMeasurePreserving.ae h
    filter_upwards [h2] with t ht hmem
    have h3 := ht ⟨by linarith [hmem.1], by have := hmem.2; rw [add_smul, one_smul] at this; linarith⟩
    rwa [hper.sub_zsmul_eq] at h3
  filter_upwards [ae_all_iff.2 h1] with t ht
  have h2 : t ∈ ⋃ n : ℤ, Ioc (n • τ) ((n + 1) • τ) := by rw [iUnion_Ioc_zsmul hτ]; exact mem_univ t
  obtain ⟨n, hn⟩ := mem_iUnion.1 h2
  exact ht n hn

/-- The gradient of a Lipschitz function is its weak gradient. -/
theorem hasWeakGrad_of_lipschitz {U : Set Space} {f : Space → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) : HasWeakGrad U f (grad f) := by
  intro φ hφ hcs hsupp i
  obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcs (hφ.of_le (by exact_mod_cast le_top) : ContDiff ℝ 1 φ) one_ne_zero
  have h := LipschitzWith.integral_lineDeriv_mul_eq (μ := volume) hf hD hcs (EuclideanSpace.single i (1 : ℝ))
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have e1 : ∫ x in U, f x * fderiv ℝ φ x (EuclideanSpace.single i 1) = ∫ x, f x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have h1 : x ∉ tsupport φ := fun h2 => hx (hsupp h2)
    have h2 : fderiv ℝ φ x = 0 := by
      by_contra h3
      exact h1 (support_fderiv_subset ℝ h3)
    rw [h2]
    simp
  have e2 : ∫ x in U, grad f x i * φ x = ∫ x, grad f x i * φ x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport fun h2 => hx (hsupp h2), mul_zero]
  have e3 : ∫ x, lineDeriv ℝ f x (EuclideanSpace.single i 1) * φ x = ∫ x, grad f x i * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [hf.ae_differentiableAt] with x hx
    rw [hx.lineDeriv_eq_fderiv, grad]
  have e4 : ∫ x, lineDeriv ℝ φ x (-EuclideanSpace.single i 1) * f x = -∫ x, f x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show lineDeriv ℝ φ x (-EuclideanSpace.single i 1) * f x = -(f x * fderiv ℝ φ x (EuclideanSpace.single i 1))
    rw [(hφd x).lineDeriv_eq_fderiv, map_neg]
    ring
  rw [e1, e2, ← e3, h, e4, neg_neg]

/-- Products of functions of `L²` converge. -/
theorem tendsto_integral_mul_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : ℕ → X → ℝ} {v a : X → ℝ} (hu : ∀ k, MemLp (u k) 2 μ) (hv : MemLp v 2 μ)
    (ha : MemLp a 2 μ) (h : Tendsto (fun k => eLpNorm (fun x => u k x - v x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, u k x * a x ∂μ) atTop (𝓝 (∫ x, v x * a x ∂μ)) := by
  refine tendsto_integral_of_L1' _ (Eventually.of_forall fun k => (hu k).integrable_mul ha) ?_
  have h1 : Tendsto (fun k => eLpNorm (fun x => u k x - v x) 2 μ * eLpNorm a 2 μ) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (b := eLpNorm a 2 μ) h (Or.inr ha.eLpNorm_ne_top)
    rwa [zero_mul] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun k => ?_
  have h2 : (fun x => u k x * a x) - (fun x => v x * a x) = (fun x => u k x - v x) • a := by
    funext x
    show u k x * a x - v x * a x = (u k x - v x) * a x
    ring
  rw [h2]
  exact eLpNorm_smul_le_mul_eLpNorm ((hu k).sub hv).aestronglyMeasurable ha.aestronglyMeasurable

theorem memLp_two_of_bound {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X} [IsFiniteMeasure μ] {f : X → E} (hf : AEStronglyMeasurable f μ) (C : ℝ)
    (hC : ∀ x, ‖f x‖ ≤ C) : MemLp f 2 μ := MemLp.of_bound hf C (ae_of_all _ hC)

/-- Weak gradients pass to limits in `L²`. -/
theorem hasWeakGrad_limit {U : Set Space} (hU : Bornology.IsBounded U) {u : ℕ → Space → ℝ} {G : ℕ → Space → Vec} {u0 : Space → ℝ} {G0 : Space → Vec}
    (h : ∀ k, HasWeakGrad U (u k) (G k)) (hu : ∀ k, MemLp (u k) 2 (volume.restrict U)) (hG : ∀ k, MemLp (G k) 2 (volume.restrict U))
    (hu0 : MemLp u0 2 (volume.restrict U)) (hG0 : MemLp G0 2 (volume.restrict U))
    (h1 : Tendsto (fun k => eLpNorm (fun x => u k x - u0 x) 2 (volume.restrict U)) atTop (𝓝 0))
    (h2 : Tendsto (fun k => eLpNorm (fun x => G k x - G0 x) 2 (volume.restrict U)) atTop (𝓝 0)) : HasWeakGrad U u0 G0 := by
  intro φ hφ hcs hsupp i
  have hfin : IsFiniteMeasure (volume.restrict U) := ⟨by rw [Measure.restrict_apply_univ]; exact hU.measure_lt_top⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hdc : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) := (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdcs : HasCompactSupport fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) := hcs.fderiv_apply ℝ _
  have m1 : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) 2 (volume.restrict U) := (hdc.memLp_of_hasCompactSupport hdcs).restrict U
  have m2 : MemLp φ 2 (volume.restrict U) := (hφ.continuous.memLp_of_hasCompactSupport hcs).restrict U
  have t1 := tendsto_integral_mul_L2 hu hu0 m1 h1
  have hGi : ∀ {H : Space → Vec}, MemLp H 2 (volume.restrict U) → MemLp (fun x => H x i) 2 (volume.restrict U) := fun hH => hH.eval i
  have h3 : Tendsto (fun k => eLpNorm (fun x => G k x i - G0 x i) 2 (volume.restrict U)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) fun k => ?_
    exact eLpNorm_mono ((hGi (hG k)).sub (hGi hG0)).aestronglyMeasurable fun x => norm_le_pi_norm (G k x - G0 x) i
  have t2 := (tendsto_integral_mul_L2 (fun k => hGi (hG k)) (hGi hG0) m2 h3).neg
  exact tendsto_nhds_unique t1 (t2.congr fun k => (h k φ hφ hcs hsupp i).symm)

variable {τ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Averages in time are linear, at almost every place and time. -/
theorem timeAverage_sub_ae (μ : Measure Space) [IsFiniteMeasure μ] {f g : Space → ℝ → E}
    (hf : MemLp (fun p : Space × ℝ => f p.1 p.2) 2 (μ.prod (volume.restrict (Ioc (-τ) (2 * τ))))) (hg : MemLp (fun p : Space × ℝ => g p.1 p.2) 2 (μ.prod (volume.restrict (Ioc (-τ) (2 * τ)))))
    {δ : ℝ} (hδτ : |δ| ≤ τ) :
    ∀ᵐ p ∂μ.prod (volume.restrict (Ioc 0 τ)), timeAverage δ (fun y t => f y t - g y t) p.1 p.2 = timeAverage δ f p.1 p.2 - timeAverage δ g p.1 p.2 := by
  have key : ∀ {f : Space → ℝ → E}, MemLp (fun p : Space × ℝ => f p.1 p.2) 2 (μ.prod (volume.restrict (Ioc (-τ) (2 * τ)))) →
      ∀ᵐ p ∂μ.prod (volume.restrict (Ioc 0 τ)), IntervalIntegrable (fun s => f p.1 (p.2 - s)) volume 0 δ := by
    intro f hf
    have h1 := (hf.integrable (by norm_num)).prod_right_ae
    have h2 : ∀ᵐ p ∂μ.prod (volume.restrict (Ioc 0 τ)), Integrable (fun t => f p.1 t) (volume.restrict (Ioc (-τ) (2 * τ))) :=
      Measure.quasiMeasurePreserving_fst.ae h1
    have h3 : ∀ᵐ p ∂μ.prod (volume.restrict (Ioc 0 τ)), p.2 ∈ Ioc 0 τ := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h2, h3] with p hp hp2
    have hδ1 := abs_le.1 hδτ
    have h4 : IntervalIntegrable (f p.1) volume (p.2 - 0) (p.2 - δ) := by
      rw [intervalIntegrable_iff]
      refine IntegrableOn.mono_set hp fun σ hσ => ?_
      rcases mem_uIoc.1 hσ with h | h
      · exact ⟨by linarith [h.1, hp2.1], by linarith [h.2, hp2.2]⟩
      · exact ⟨by linarith [h.1, hp2.1], by linarith [h.2, hp2.2]⟩
    simpa using h4.comp_sub_left p.2
  filter_upwards [key hf, key hg] with p h1 h2
  unfold timeAverage
  rw [intervalIntegral.integral_sub h1 h2, smul_sub]

end Moving

end MaterialSecondLaw
