/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.ChainSmooth

/-! # Lemma 8: the chain rule for Lipschitz functions of a Sobolev function -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

open scoped ContDiff

namespace MaterialSecondLaw

variable {Ω : Set Space} {Tmin Tmax : ℝ}

private lemma isFiniteMeasure_restrict_of_isBounded (hb : Bornology.IsBounded Ω) :
    IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩

private lemma integrable_grad_coord (hb : Bornology.IsBounded Ω) {T : Space → ℝ} {G : Space → Vec}
    (h : MemH1 Ω T G) (i : Fin 3) :
    Integrable (fun x => G x i) (volume.restrict Ω) := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_of_isBounded hb
  have hG1 : Integrable G (volume.restrict Ω) :=
    memLp_one_iff_integrable.mp (h.mem_grad.mono_exponent one_le_two)
  have hGi_asm : AEStronglyMeasurable (fun x => G x i) (volume.restrict Ω) :=
    (continuous_apply i).comp_aestronglyMeasurable h.mem_grad.aestronglyMeasurable
  exact hG1.mono hGi_asm (ae_of_all _ fun x => norm_le_pi_norm (G x) i)

private lemma integrable_mul_of_ae_bdd {μ : Measure Space} {u v : Space → ℝ} {B : ℝ}
    (hu : AEStronglyMeasurable u μ) (hB : ∀ᵐ x ∂μ, |u x| ≤ B) (hv : Integrable v μ) :
    Integrable (fun x => u x * v x) μ := by
  refine (hv.norm.const_mul B).mono' (hu.mul hv.aestronglyMeasurable) ?_
  filter_upwards [hB] with x hx
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private lemma aestronglyMeasurable_comp_Icc (hlt : Tmin ≤ Tmax)
    {T : Space → ℝ} (hT_asm : AEStronglyMeasurable T (volume.restrict Ω))
    (hT : ∀ᵐ x ∂volume.restrict Ω, T x ∈ Icc Tmin Tmax)
    {Ψ : ℝ → ℝ} (hΨ_cont : ContinuousOn Ψ (Icc Tmin Tmax)) :
    AEStronglyMeasurable (fun x => Ψ (T x)) (volume.restrict Ω) := by
  have hcont : Continuous (fun s : ℝ => Ψ (Set.projIcc Tmin Tmax hlt s)) :=
    (continuousOn_iff_continuous_restrict.mp hΨ_cont).comp continuous_projIcc
  refine (hcont.comp_aestronglyMeasurable hT_asm).congr ?_
  filter_upwards [hT] with x hx
  simp [Set.projIcc_of_mem hlt hx]

private lemma abs_sub_clamp_le {C a b : ℝ} (ha : |a| ≤ C) :
    |a - max (-C) (min C b)| ≤ |a - b| := by
  have ⟨ha1, ha2⟩ := abs_le.mp ha
  rcases le_total b C with hbC | hCb
  · rw [min_eq_right hbC]
    rcases le_total (-C) b with hCb' | hbC'
    · rw [max_eq_right hCb']
    · rw [max_eq_left hbC', abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  · rw [min_eq_left hCb, max_eq_right (by linarith),
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

private lemma eq_zero_of_abs_le_mul {L M : ℝ} (hM : 0 < M) (h : ∀ δ : ℝ, 0 < δ → |L| ≤ δ * M) :
    L = 0 := by
  have hL0 : |L| ≤ 0 := by
    by_contra hpos
    push_neg at hpos
    have h1 := h (|L| / (2 * M)) (div_pos hpos (by linarith only [hM]))
    have h2 : |L| / (2 * M) * M = |L| / 2 := by
      have hM0 : M ≠ 0 := hM.ne'
      field_simp
    linarith only [hpos, h1, h2]
  exact abs_nonpos_iff.mp hL0

private lemma hasDerivAt_antideriv {g : ℝ → ℝ} (hg : Continuous g) (c a s : ℝ) :
    HasDerivAt (fun t => c + ∫ u in a..t, g u) (g s) s := by
  have h2 := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a s)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  exact h2.const_add c

private lemma contDiff_one_antideriv {g : ℝ → ℝ} (hg : Continuous g) (c a : ℝ) :
    ContDiff ℝ 1 (fun t => c + ∫ u in a..t, g u) := by
  have hderiv : deriv (fun t => c + ∫ u in a..t, g u) = g :=
    funext fun s => (hasDerivAt_antideriv hg c a s).deriv
  refine contDiff_one_iff_deriv.mpr ⟨fun s => (hasDerivAt_antideriv hg c a s).differentiableAt, ?_⟩
  rw [hderiv]
  exact hg

private lemma exists_clamped_continuous_approx (μ : Measure ℝ) [IsFiniteMeasure μ]
    {ψ₀ : ℝ → ℝ} (hψ₀_meas : Measurable ψ₀) {C : ℝ} (hC0 : 0 ≤ C) (hψ₀_bd : ∀ s, |ψ₀ s| ≤ C)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ s, |g s| ≤ C) ∧ ∫ s, |ψ₀ s - g s| ∂μ ≤ δ := by
  have hψ₀_int : Integrable ψ₀ μ :=
    memLp_one_iff_integrable.mp
      (MemLp.of_bound hψ₀_meas.aestronglyMeasurable C
        (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact hψ₀_bd s))
  obtain ⟨g₀, -, hg₀_bound, hg₀_cont, hg₀_int⟩ :=
    hψ₀_int.exists_hasCompactSupport_integral_sub_le hδ
  let g : ℝ → ℝ := fun s => max (-C) (min C (g₀ s))
  have hg_cont : Continuous g := continuous_const.max (continuous_const.min hg₀_cont)
  have hg_bd : ∀ s, |g s| ≤ C := fun s =>
    abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hC0) (min_le_left _ _)⟩
  have h_diff_meas : Measurable (fun s => |ψ₀ s - g s|) :=
    (hψ₀_meas.sub hg_cont.measurable).abs
  have h_diff_bd : ∀ s, ‖|ψ₀ s - g s|‖ ≤ 2 * C := fun s => by
    rw [Real.norm_eq_abs, abs_abs, sub_eq_add_neg]
    have h1 := abs_add_le (ψ₀ s) (-g s)
    rw [abs_neg] at h1
    linarith only [h1, hψ₀_bd s, hg_bd s]
  have h_diff_int : Integrable (fun s => |ψ₀ s - g s|) μ :=
    memLp_one_iff_integrable.mp
      (MemLp.of_bound h_diff_meas.aestronglyMeasurable (2 * C) (ae_of_all _ h_diff_bd))
  refine ⟨g, hg_cont, hg_bd, ?_⟩
  calc ∫ s, |ψ₀ s - g s| ∂μ
      ≤ ∫ s, ‖ψ₀ s - g₀ s‖ ∂μ := by
        refine integral_mono h_diff_int (hψ₀_int.sub hg₀_int).norm fun s => ?_
        rw [Real.norm_eq_abs]
        exact abs_sub_clamp_le (hψ₀_bd s)
    _ ≤ δ := hg₀_bound

private lemma exists_continuous_approx_pair (ν : Measure ℝ) [IsFiniteMeasure ν]
    {ψ₀ : ℝ → ℝ} (hψ₀_meas : Measurable ψ₀) {C : ℝ} (hC0 : 0 ≤ C) (hψ₀_bd : ∀ s, |ψ₀ s| ≤ C)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ s, |g s| ≤ C) ∧
      (∫ s, |ψ₀ s - g s| ∂ν) ≤ δ ∧
      (∫ u in Icc Tmin Tmax, |ψ₀ u - g u|) ≤ δ ∧
      IntegrableOn (fun u => |ψ₀ u - g u|) (Icc Tmin Tmax) volume := by
  haveI : IsFiniteMeasure (volume.restrict (Icc Tmin Tmax)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  obtain ⟨g, hg_cont, hg_bd, h_le_δ⟩ :=
    exists_clamped_continuous_approx (ν + volume.restrict (Icc Tmin Tmax)) hψ₀_meas hC0 hψ₀_bd hδ
  have h_diff_meas : Measurable (fun s => |ψ₀ s - g s|) :=
    (hψ₀_meas.sub hg_cont.measurable).abs
  have h_diff_bd : ∀ s, ‖|ψ₀ s - g s|‖ ≤ 2 * C := fun s => by
    rw [Real.norm_eq_abs, abs_abs, sub_eq_add_neg]
    have h1 := abs_add_le (ψ₀ s) (-g s)
    rw [abs_neg] at h1
    linarith only [h1, hψ₀_bd s, hg_bd s]
  have h_diff_int_ν : Integrable (fun s => |ψ₀ s - g s|) ν :=
    memLp_one_iff_integrable.mp
      (MemLp.of_bound h_diff_meas.aestronglyMeasurable (2 * C) (ae_of_all _ h_diff_bd))
  have h_diff_int_vol : IntegrableOn (fun s => |ψ₀ s - g s|) (Icc Tmin Tmax) volume :=
    memLp_one_iff_integrable.mp
      (MemLp.of_bound h_diff_meas.aestronglyMeasurable (2 * C) (ae_of_all _ h_diff_bd))
  have h_split :
      ∫ s, |ψ₀ s - g s| ∂(ν + volume.restrict (Icc Tmin Tmax)) =
        (∫ s, |ψ₀ s - g s| ∂ν) + ∫ u in Icc Tmin Tmax, |ψ₀ u - g u| :=
    integral_add_measure h_diff_int_ν h_diff_int_vol
  have hnn_vol : 0 ≤ ∫ u in Icc Tmin Tmax, |ψ₀ u - g u| := integral_nonneg fun _ => abs_nonneg _
  have hnn_ν : 0 ≤ ∫ s, |ψ₀ s - g s| ∂ν := integral_nonneg fun _ => abs_nonneg _
  refine ⟨g, hg_cont, hg_bd, ?_, ?_, h_diff_int_vol⟩
  · exact le_trans (le_add_of_nonneg_right hnn_vol) (h_split ▸ h_le_δ)
  · exact le_trans (le_add_of_nonneg_left hnn_ν) (h_split ▸ h_le_δ)

private lemma abs_sub_antideriv_le
    {Ψ ψ g : ℝ → ℝ} (hψ_meas : Measurable ψ) (hg_cont : Continuous g)
    {C : ℝ} (hC : ∀ s ∈ Icc Tmin Tmax, |ψ s| ≤ C)
    (hrep : ∀ s ∈ Icc Tmin Tmax, Ψ s = Ψ Tmin + ∫ u in Tmin..s, ψ u)
    {δ : ℝ}
    (h_diff_int_vol : IntegrableOn (fun u => |(Icc Tmin Tmax).indicator ψ u - g u|) (Icc Tmin Tmax) volume)
    (h_int_vol : ∫ u in Icc Tmin Tmax, |(Icc Tmin Tmax).indicator ψ u - g u| ≤ δ)
    {s : ℝ} (hs : s ∈ Icc Tmin Tmax) :
    |Ψ s - (Ψ Tmin + ∫ u in Tmin..s, g u)| ≤ δ := by
  haveI : IsFiniteMeasure (volume.restrict (Icc Tmin Tmax)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have hψ_Icc : IntegrableOn ψ (Icc Tmin Tmax) volume := by
    refine memLp_one_iff_integrable.mp (MemLp.of_bound hψ_meas.aestronglyMeasurable C ?_)
    rw [ae_restrict_iff' measurableSet_Icc]
    exact ae_of_all _ fun u hu => by rw [Real.norm_eq_abs]; exact hC u hu
  have hψ_ii : IntervalIntegrable ψ volume Tmin s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr
      (hψ_Icc.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)))
  have hsub_eq : Ψ s - (Ψ Tmin + ∫ u in Tmin..s, g u) = ∫ u in Tmin..s, (ψ u - g u) := by
    rw [hrep s hs, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub hψ_ii (hg_cont.intervalIntegrable Tmin s)]
  rw [hsub_eq]
  calc |∫ u in Tmin..s, (ψ u - g u)|
      ≤ ∫ u in Tmin..s, |ψ u - g u| := intervalIntegral.abs_integral_le_integral_abs hs.1
    _ = ∫ u in Ioc Tmin s, |ψ u - g u| := intervalIntegral.integral_of_le hs.1
    _ = ∫ u in Ioc Tmin s, |(Icc Tmin Tmax).indicator ψ u - g u| := by
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
        change |ψ u - g u| = |(Icc Tmin Tmax).indicator ψ u - g u|
        rw [Set.indicator_of_mem (show u ∈ Icc Tmin Tmax from ⟨le_of_lt hu.1, hu.2.trans hs.2⟩)]
    _ ≤ ∫ u in Icc Tmin Tmax, |(Icc Tmin Tmax).indicator ψ u - g u| := by
        refine setIntegral_mono_set h_diff_int_vol (ae_of_all _ fun _ => abs_nonneg _) ?_
        exact ae_of_all _ fun u hu => ⟨le_of_lt hu.1, hu.2.trans hs.2⟩
    _ ≤ δ := h_int_vol

private lemma integral_abs_sub_mul_eq_map
    {T T' f f' : Space → ℝ} (hT'_meas : Measurable T') (hf'_meas : Measurable f')
    (hTT' : T =ᵐ[volume.restrict Ω] T') (hff' : f =ᵐ[volume.restrict Ω] f')
    (hT : ∀ᵐ x ∂volume.restrict Ω, T x ∈ Icc Tmin Tmax)
    {ψ g : ℝ → ℝ} (hψ_meas : Measurable ψ) (hg_cont : Continuous g) :
    ∫ x in Ω, |ψ (T x) - g (T x)| * |f x| =
      ∫ s, |(Icc Tmin Tmax).indicator ψ s - g s| ∂
        (((volume.restrict Ω).withDensity (fun x => ENNReal.ofReal |f' x|)).map T') := by
  have h_diff_meas : Measurable (fun s => |(Icc Tmin Tmax).indicator ψ s - g s|) :=
    ((hψ_meas.indicator measurableSet_Icc).sub hg_cont.measurable).abs
  rw [integral_map hT'_meas.aemeasurable h_diff_meas.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (f := fun x => ENNReal.ofReal |f' x|)
      hf'_meas.abs.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hTT', hff', hT] with x hxT hxf hxmem
  rw [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, ← hxT, ← hxf,
    Set.indicator_of_mem hxmem, mul_comm]

private lemma weak_grad_step_bound (hΩ : IsOpen Ω)
    {T : Space → ℝ} {G : Space → Vec} (h : MemH1 Ω T G)
    (hT : ∀ᵐ x ∂volume.restrict Ω, T x ∈ Icc Tmin Tmax)
    {Ψ ψ g : ℝ → ℝ} (hψ_meas : Measurable ψ) (hg_cont : Continuous g)
    {C : ℝ} (hC : ∀ s ∈ Icc Tmin Tmax, |ψ s| ≤ C) (hg_bd : ∀ s, |g s| ≤ C)
    (hrep : ∀ s ∈ Icc Tmin Tmax, Ψ s = Ψ Tmin + ∫ u in Tmin..s, ψ u)
    {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) (htsupp : tsupport φ ⊆ Ω)
    (i : Fin 3)
    (hdφ_int : Integrable (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) (volume.restrict Ω))
    (hf_int : Integrable (fun x => G x i * φ x) (volume.restrict Ω))
    (hΨdφ_int : Integrable (fun x => Ψ (T x) * fderiv ℝ φ x (EuclideanSpace.single i 1)) (volume.restrict Ω))
    (hψf_int : Integrable (fun x => ψ (T x) * (G x i * φ x)) (volume.restrict Ω))
    {δ : ℝ}
    (h_diff_int_vol : IntegrableOn (fun u => |(Icc Tmin Tmax).indicator ψ u - g u|) (Icc Tmin Tmax) volume)
    (h_int_vol : ∫ u in Icc Tmin Tmax, |(Icc Tmin Tmax).indicator ψ u - g u| ≤ δ)
    (h_int_Ω : ∫ x in Ω, |ψ (T x) - g (T x)| * |G x i * φ x| ≤ δ) :
    |(∫ x in Ω, Ψ (T x) * fderiv ℝ φ x (EuclideanSpace.single i 1)) +
        ∫ x in Ω, ψ (T x) * (G x i * φ x)| ≤
      δ * ((∫ x in Ω, |fderiv ℝ φ x (EuclideanSpace.single i 1)|) + 1) := by
  let dφ : Space → ℝ := fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)
  let f : Space → ℝ := fun x => G x i * φ x
  let F : ℝ → ℝ := fun s => Ψ Tmin + ∫ u in Tmin..s, g u
  have hderivF : deriv F = g := funext fun s => (hasDerivAt_antideriv hg_cont (Ψ Tmin) Tmin s).deriv
  have hF_contDiff : ContDiff ℝ 1 F := contDiff_one_antideriv hg_cont (Ψ Tmin) Tmin
  have h_chain : ∫ x in Ω, F (T x) * dφ x = -∫ x in Ω, g (T x) * f x := by
    have hcr := chain_rule_smooth hΩ h hF_contDiff (by rw [hderivF]; exact hg_bd) φ hφ hsupp htsupp i
    simpa only [hderivF, Pi.smul_apply, smul_eq_mul, mul_assoc, f, dφ] using hcr
  obtain ⟨BF, hBF⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_contDiff.continuous.continuousOn
  have hFdφ_int : Integrable (fun x => F (T x) * dφ x) (volume.restrict Ω) :=
    integrable_mul_of_ae_bdd
      (hF_contDiff.continuous.comp_aestronglyMeasurable h.mem.aestronglyMeasurable)
      (hT.mono fun x hx => by simpa only [Real.norm_eq_abs] using hBF (T x) hx) hdφ_int
  have hgf_int : Integrable (fun x => g (T x) * f x) (volume.restrict Ω) :=
    integrable_mul_of_ae_bdd
      (hg_cont.comp_aestronglyMeasurable h.mem.aestronglyMeasurable)
      (ae_of_all _ fun x => hg_bd (T x)) hf_int
  have h1 : (∫ x in Ω, Ψ (T x) * dφ x) - ∫ x in Ω, F (T x) * dφ x =
      ∫ x in Ω, (Ψ (T x) - F (T x)) * dφ x := by
    rw [← integral_sub hΨdφ_int hFdφ_int]
    exact integral_congr_ae (ae_of_all _ fun x => (sub_mul _ _ _).symm)
  have h2 : (∫ x in Ω, ψ (T x) * f x) - ∫ x in Ω, g (T x) * f x =
      ∫ x in Ω, (ψ (T x) - g (T x)) * f x := by
    rw [← integral_sub hψf_int hgf_int]
    exact integral_congr_ae (ae_of_all _ fun x => (sub_mul _ _ _).symm)
  have hL_eq : (∫ x in Ω, Ψ (T x) * dφ x) + (∫ x in Ω, ψ (T x) * f x) =
      (∫ x in Ω, (Ψ (T x) - F (T x)) * dφ x) + ∫ x in Ω, (ψ (T x) - g (T x)) * f x := by
    rw [← h1, ← h2, h_chain]
    ring
  have hsub_int : Integrable (fun x => (Ψ (T x) - F (T x)) * dφ x) (volume.restrict Ω) := by
    have heq : (fun x => (Ψ (T x) - F (T x)) * dφ x) =
        (fun x => Ψ (T x) * dφ x - F (T x) * dφ x) := funext fun x => sub_mul _ _ _
    rw [heq]
    exact hΨdφ_int.sub hFdφ_int
  have hterm1 : |∫ x in Ω, (Ψ (T x) - F (T x)) * dφ x| ≤ δ * ∫ x in Ω, |dφ x| := by
    calc |∫ x in Ω, (Ψ (T x) - F (T x)) * dφ x|
        ≤ ∫ x in Ω, |(Ψ (T x) - F (T x)) * dφ x| := norm_integral_le_integral_norm (fun x => (Ψ (T x) - F (T x)) * dφ x)
      _ ≤ ∫ x in Ω, δ * |dφ x| := by
          refine integral_mono_ae hsub_int.abs (hdφ_int.abs.const_mul δ) ?_
          filter_upwards [hT] with x hx
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right
            (abs_sub_antideriv_le hψ_meas hg_cont hC hrep h_diff_int_vol h_int_vol hx)
            (abs_nonneg _)
      _ = δ * ∫ x in Ω, |dφ x| := integral_const_mul δ _
  have hterm2 : |∫ x in Ω, (ψ (T x) - g (T x)) * f x| ≤ δ := by
    calc |∫ x in Ω, (ψ (T x) - g (T x)) * f x|
        ≤ ∫ x in Ω, |(ψ (T x) - g (T x)) * f x| := norm_integral_le_integral_norm (fun x => (ψ (T x) - g (T x)) * f x)
      _ = ∫ x in Ω, |ψ (T x) - g (T x)| * |f x| := by simp_rw [abs_mul]
      _ ≤ δ := h_int_Ω
  change |(∫ x in Ω, Ψ (T x) * dφ x) + ∫ x in Ω, ψ (T x) * f x| ≤ δ * ((∫ x in Ω, |dφ x|) + 1)
  rw [hL_eq]
  calc |(∫ x in Ω, (Ψ (T x) - F (T x)) * dφ x) + ∫ x in Ω, (ψ (T x) - g (T x)) * f x|
      ≤ |∫ x in Ω, (Ψ (T x) - F (T x)) * dφ x| + |∫ x in Ω, (ψ (T x) - g (T x)) * f x| :=
        abs_add_le _ _
    _ ≤ δ * (∫ x in Ω, |dφ x|) + δ := add_le_add hterm1 hterm2
    _ = δ * ((∫ x in Ω, |dφ x|) + 1) := by ring

private lemma weak_grad_of_integral_rep (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hlt : Tmin ≤ Tmax)
    {T : Space → ℝ} {G : Space → Vec} (h : MemH1 Ω T G)
    (hT : ∀ᵐ x ∂volume.restrict Ω, T x ∈ Icc Tmin Tmax)
    {Ψ ψ : ℝ → ℝ} (hΨ_cont : ContinuousOn Ψ (Icc Tmin Tmax))
    (hψ_meas : Measurable ψ) {C : ℝ} (hC : ∀ s ∈ Icc Tmin Tmax, |ψ s| ≤ C)
    (hrep : ∀ s ∈ Icc Tmin Tmax, Ψ s = Ψ Tmin + ∫ u in Tmin..s, ψ u) :
    HasWeakGrad Ω (fun x => Ψ (T x)) (fun x => ψ (T x) • G x) := by
  intro φ hφ hsupp htsupp i
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC Tmin ⟨le_rfl, hlt⟩)
  let dφ : Space → ℝ := fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)
  let f : Space → ℝ := fun x => G x i * φ x
  have hdφ_cont : Continuous dφ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ_supp : HasCompactSupport dφ :=
    hsupp.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
  have hdφ_int : Integrable dφ (volume.restrict Ω) :=
    (hdφ_cont.integrable_of_hasCompactSupport hdφ_supp).integrableOn
  obtain ⟨Bφ, hBφ⟩ := hsupp.exists_bound_of_continuous hφ.continuous
  have hf_int : Integrable f (volume.restrict Ω) := by
    have h1 := integrable_mul_of_ae_bdd hφ.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hBφ x)
      (integrable_grad_coord hb h i)
    simpa only [mul_comm] using h1
  obtain ⟨BΨ, hBΨ⟩ := isCompact_Icc.exists_bound_of_continuousOn hΨ_cont
  have hΨdφ_int : Integrable (fun x => Ψ (T x) * dφ x) (volume.restrict Ω) :=
    integrable_mul_of_ae_bdd (aestronglyMeasurable_comp_Icc hlt h.mem.aestronglyMeasurable hT hΨ_cont)
      (hT.mono fun x hx => by simpa only [Real.norm_eq_abs] using hBΨ (T x) hx) hdφ_int
  have hψT_asm : AEStronglyMeasurable (fun x => ψ (T x)) (volume.restrict Ω) :=
    (hψ_meas.comp_aemeasurable h.mem.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hψf_int : Integrable (fun x => ψ (T x) * f x) (volume.restrict Ω) :=
    integrable_mul_of_ae_bdd hψT_asm (hT.mono fun x hx => hC (T x) hx) hf_int
  let T' : Space → ℝ := h.mem.aestronglyMeasurable.mk T
  have hT'_meas : Measurable T' := h.mem.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hTT' : T =ᵐ[volume.restrict Ω] T' := h.mem.aestronglyMeasurable.ae_eq_mk
  let f' : Space → ℝ := hf_int.aestronglyMeasurable.mk f
  have hf'_meas : Measurable f' := hf_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hff' : f =ᵐ[volume.restrict Ω] f' := hf_int.aestronglyMeasurable.ae_eq_mk
  have hf'_int : Integrable f' (volume.restrict Ω) := hf_int.congr hff'
  let ψ₀ : ℝ → ℝ := (Icc Tmin Tmax).indicator ψ
  have hψ₀_meas : Measurable ψ₀ := hψ_meas.indicator measurableSet_Icc
  have hψ₀_bd : ∀ s, |ψ₀ s| ≤ C := by
    intro s
    by_cases hs : s ∈ Icc Tmin Tmax
    · simpa [ψ₀, hs] using hC s hs
    · simpa [ψ₀, hs] using hC0
  let ν₀ : Measure Space := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal |f' x|)
  haveI : IsFiniteMeasure ν₀ :=
    isFiniteMeasure_withDensity_ofReal (by simpa only [Real.norm_eq_abs] using hf'_int.norm.2)
  let ν : Measure ℝ := ν₀.map T'
  haveI : IsFiniteMeasure ν := inferInstance
  have hM_pos : 0 < (∫ x in Ω, |dφ x|) + 1 :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ => abs_nonneg _) zero_lt_one
  have hzero : (∫ x in Ω, Ψ (T x) * dφ x) + (∫ x in Ω, ψ (T x) * f x) = 0 := by
    refine eq_zero_of_abs_le_mul hM_pos fun δ hδ => ?_
    obtain ⟨g, hg_cont, hg_bd, h_int_ν, h_int_vol, h_diff_int_vol⟩ :=
      exists_continuous_approx_pair (Tmin := Tmin) (Tmax := Tmax) ν hψ₀_meas hC0 hψ₀_bd hδ
    have h_int_Ω : ∫ x in Ω, |ψ (T x) - g (T x)| * |f x| ≤ δ := by
      rw [integral_abs_sub_mul_eq_map hT'_meas hf'_meas hTT' hff' hT hψ_meas hg_cont]
      exact h_int_ν
    exact weak_grad_step_bound hΩ h hT hψ_meas hg_cont hC hg_bd hrep hφ hsupp htsupp i
      hdφ_int hf_int hΨdφ_int hψf_int h_diff_int_vol h_int_vol h_int_Ω
  simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc, f, dφ] using
    eq_neg_of_add_eq_zero_left hzero

private lemma lipschitzOnWith_integral_eq_sub {Ψ ψ : ℝ → ℝ} {K : NNReal}
    (hΨ : LipschitzOnWith K Ψ (Icc Tmin Tmax))
    (hderiv : ∀ᵐ s ∂volume.restrict (Icc Tmin Tmax), HasDerivAt Ψ (ψ s) s)
    {s : ℝ} (hs : s ∈ Icc Tmin Tmax) :
    Ψ s = Ψ Tmin + ∫ u in Tmin..s, ψ u := by
  have hsub : uIcc Tmin s ⊆ Icc Tmin Tmax := by
    rw [uIcc_of_le hs.1]
    exact Icc_subset_Icc_right hs.2
  have hac : AbsolutelyContinuousOnInterval Ψ Tmin s :=
    (hΨ.mono hsub).absolutelyContinuousOnInterval
  have hftc : ∫ u in Tmin..s, deriv Ψ u = Ψ s - Ψ Tmin := hac.integral_deriv_eq_sub
  have hcongr : ∫ u in Tmin..s, deriv Ψ u = ∫ u in Tmin..s, ψ u := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [ae_restrict_iff' measurableSet_Icc] at hderiv
    filter_upwards [hderiv] with u hu hmem
    rw [uIoc_of_le hs.1] at hmem
    exact (hu ⟨le_of_lt hmem.1, hmem.2.trans hs.2⟩).deriv
  linarith

/-- The gradient of `T` vanishes almost everywhere where the values of `T` lie in a null set. -/
theorem grad_eq_zero_on_null (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {T : Space → ℝ} {G : Space → Vec} (h : MemH1 Ω T G)
    (hT : ∀ᵐ x ∂volume.restrict Ω, T x ∈ Icc Tmin Tmax) {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ x ∂volume.restrict Ω, T x ∈ N → G x = 0 := by
  by_cases hlt : Tmin ≤ Tmax
  · set M := toMeasurable volume N
    have hM_meas : MeasurableSet M := measurableSet_toMeasurable volume N
    have hM_vol : volume M = 0 := by rw [measure_toMeasurable]; exact hN
    have hNM : N ⊆ M := subset_toMeasurable volume N
    let ψ : ℝ → ℝ := M.indicator (fun _ => (1 : ℝ))
    have hψ_meas : Measurable ψ := measurable_const.indicator hM_meas
    have hψ_bd : ∀ s, |ψ s| ≤ 1 := by
      intro s
      by_cases hs : s ∈ M <;> simp [ψ, hs]
    have hψ_ae : ∀ᵐ u ∂volume, ψ u = 0 := by
      rw [ae_iff]
      refine measure_mono_null (fun u hu => ?_) hM_vol
      by_contra huM
      simp [ψ, huM] at hu
    have hweak : HasWeakGrad Ω (fun _ => (0 : ℝ)) (fun x => ψ (T x) • G x) :=
      weak_grad_of_integral_rep hΩ hb hlt h hT continuousOn_const hψ_meas (fun s _ => hψ_bd s)
        fun s _ => by
          have hint0 : ∫ u in Tmin..s, ψ u = 0 := by
            rw [intervalIntegral.integral_congr_ae (hψ_ae.mono fun u hu _ => hu),
              intervalIntegral.integral_zero]
          simp [hint0]
    have hcoord : ∀ i : Fin 3, ∀ᵐ x ∂volume.restrict Ω, T x ∈ M → G x i = 0 := by
      intro i
      let fi : Space → ℝ := fun x => ψ (T x) * G x i
      have hfi_int : IntegrableOn fi Ω volume :=
        integrable_mul_of_ae_bdd
          (hψ_meas.comp_aemeasurable h.mem.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
          (ae_of_all _ fun x => hψ_bd (T x))
          (integrable_grad_coord hb h i)
      have hfi_zero : ∀ᵐ x ∂volume.restrict Ω, fi x = 0 := by
        refine (ae_restrict_iff' hΩ.measurableSet).2 (hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hfi_int.locallyIntegrableOn
          fun φ hφ hsupp htsupp => ?_)
        have hset : ∫ x in Ω, φ x • fi x = 0 := by
          have hw := hweak φ hφ hsupp htsupp i
          simp only [zero_mul, integral_zero] at hw
          have h1 : ∫ x in Ω, (ψ (T x) • G x) i * φ x = 0 := neg_eq_zero.mp hw.symm
          simpa only [fi, Pi.smul_apply, smul_eq_mul, mul_comm] using h1
        have hcompl : ∀ x, x ∉ Ω → φ x • fi x = 0 := fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (fun hmem => hx (htsupp hmem)), zero_smul]
        have hfull : ∫ x, φ x • fi x = 0 := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
          exact hset
        first | exact hset | exact hfull
      filter_upwards [hfi_zero] with x hx hxM
      simp only [fi, ψ, Set.indicator_of_mem hxM, one_mul] at hx
      exact hx
    rw [← ae_all_iff] at hcoord
    filter_upwards [hcoord] with x hx hxN
    ext i
    exact hx i (hNM hxN)
  · filter_upwards [hT] with x hx _
    exact (hlt (hx.1.trans hx.2)).elim

/-- The chain rule: `Ψ` is Lipschitz on `[Tmin, Tmax]` and `ψ` is a bounded measurable function with `Ψ' = ψ` almost everywhere there. -/
theorem prove_chain (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hlt : Tmin ≤ Tmax) {T : Space → ℝ} {G : Space → Vec} (h : MemH1 Ω T G)
    (hT : ∀ᵐ x ∂volume.restrict Ω, T x ∈ Icc Tmin Tmax) {Ψ ψ : ℝ → ℝ} {K : NNReal} (hΨ : LipschitzOnWith K Ψ (Icc Tmin Tmax)) (hψ : Measurable ψ) {C : ℝ}
    (hC : ∀ s ∈ Icc Tmin Tmax, |ψ s| ≤ C) (hderiv : ∀ᵐ s ∂volume.restrict (Icc Tmin Tmax), HasDerivAt Ψ (ψ s) s) :
    MemH1 Ω (fun x => Ψ (T x)) (fun x => ψ (T x) • G x) where
  mem := by
    haveI : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_of_isBounded hb
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hΨ.continuousOn
    refine MemLp.of_bound
      (aestronglyMeasurable_comp_Icc hlt h.mem.aestronglyMeasurable hT hΨ.continuousOn) B ?_
    filter_upwards [hT] with x hx
    exact hB (T x) hx
  mem_grad := by
    have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC Tmin ⟨le_rfl, hlt⟩)
    have hψT_asm : AEStronglyMeasurable (fun x => ψ (T x)) (volume.restrict Ω) :=
      (hψ.comp_aemeasurable h.mem.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    refine (h.mem_grad.const_smul C).mono (hψT_asm.smul h.mem_grad.aestronglyMeasurable) ?_
    filter_upwards [hT] with x hx
    rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hC0]
    exact mul_le_mul_of_nonneg_right (hC (T x) hx) (norm_nonneg _)
  weak :=
    weak_grad_of_integral_rep hΩ hb hlt h hT hΨ.continuousOn hψ hC fun s hs =>
      lipschitzOnWith_integral_eq_sub hΨ hderiv hs

end MaterialSecondLaw
