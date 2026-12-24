/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.TimeAverage

/-! # Theorem 3: the law for weak periodic states -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

namespace MaterialSecondLaw

variable {ι : Type*} {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ} {Ω : Set Space}

/-! ### Auxiliary lemmas -/

private def clamp (a b x : ℝ) : ℝ := max a (min b x)

private lemma clamp_mem {a b : ℝ} (h : a ≤ b) (x : ℝ) : clamp a b x ∈ Icc a b :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

private lemma clamp_eq_self {a b x : ℝ} (hx : x ∈ Icc a b) : clamp a b x = x := by
  simp [clamp, min_eq_right hx.2, max_eq_right hx.1]

private lemma clamp_monotone (a b : ℝ) : Monotone (clamp a b) :=
  fun _ _ h => max_le_max_left _ (min_le_min_left _ h)

private lemma clamp_continuous (a b : ℝ) : Continuous (clamp a b) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma isFiniteMeasure_restrict_domain (hΩ : IsBoundedLipschitzDomain Ω) :
    IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩

private lemma isFiniteMeasure_restrict_Ioc (τ : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioc 0 τ)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_restrict_frontier (hΩ : IsBoundedLipschitzDomain Ω) :
    IsFiniteMeasure (area.restrict (frontier Ω)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.area_frontier_lt_top⟩

private lemma isFiniteMeasure_bodyMeasure (hΩ : IsBoundedLipschitzDomain Ω) (τ : ℝ) :
    IsFiniteMeasure (bodyMeasure Ω τ) := by
  haveI := isFiniteMeasure_restrict_domain hΩ
  haveI := isFiniteMeasure_restrict_Ioc τ
  refine ⟨?_⟩
  rw [bodyMeasure, ← univ_prod_univ, Measure.prod_prod]
  exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)

private lemma isFiniteMeasure_surfaceMeasure (hΩ : IsBoundedLipschitzDomain Ω) (τ : ℝ) :
    IsFiniteMeasure (surfaceMeasure Ω τ) := by
  haveI := isFiniteMeasure_restrict_frontier hΩ
  haveI := isFiniteMeasure_restrict_Ioc τ
  refine ⟨?_⟩
  rw [surfaceMeasure, ← univ_prod_univ, Measure.prod_prod]
  exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)

private lemma ae_mem_domain_bodyMeasure (hΩ : IsBoundedLipschitzDomain Ω) (τ : ℝ) :
    ∀ᵐ p ∂bodyMeasure Ω τ, p.1 ∈ Ω := by
  haveI := isFiniteMeasure_restrict_Ioc τ
  rw [ae_iff]
  have heq : {p : Space × ℝ | ¬ p.1 ∈ Ω} = Ωᶜ ×ˢ (univ : Set ℝ) := by
    ext ⟨x, t⟩; simp
  rw [heq, bodyMeasure, Measure.prod_prod,
    Measure.restrict_apply hΩ.isOpen.measurableSet.compl,
    compl_inter_self, measure_empty, zero_mul]

private lemma memLp_apply {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → Vec} (hu : MemLp u 2 μ) (i : Fin 3) : MemLp (fun p => u p i) 2 μ :=
  hu.mono ((continuous_apply i).comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (Eventually.of_forall fun p => norm_le_pi_norm (u p) i)

private lemma integrable_sq_of_memLp2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) : Integrable (fun x => f x ^ 2) μ := by
  have h := hf.integrable_norm_rpow (by norm_num) (by norm_num)
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2] at h
  refine h.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma integrable_mul_of_memLp2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * g x) μ := by
  refine ((integrable_sq_of_memLp2 hf).add (integrable_sq_of_memLp2 hg)).mono'
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x),
    mul_nonneg (abs_nonneg (f x)) (abs_nonneg (g x))]

private lemma integrable_dotProduct_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → Vec} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun p => u p ⬝ᵥ v p) μ := by
  simp only [dotProduct]
  exact integrable_finset_sum _ fun i _ => integrable_mul_of_memLp2 (memLp_apply hu i) (memLp_apply hv i)

private lemma integrable_mul_of_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u g : α → ℝ} {C : ℝ} (hu : Measurable u) (hub : ∀ x, |u x| ≤ C)
    (hg : Integrable g μ) : Integrable (fun x => u x * g x) μ := by
  refine (hg.norm.const_mul C).mono' (hu.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hub x) (abs_nonneg _)

private lemma abs_integral_mul_le_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have hinner : inner ℝ (hg.toLp g) (hf.toLp f) = ∫ x, f x * g x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    rw [hfx, hgx]
    simp [RCLike.inner_apply]
  rw [← hinner]
  have h1 : ‖hg.toLp g‖ = (eLpNorm g 2 μ).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hg.coeFn_toLp]
  have h2 : ‖hf.toLp f‖ = (eLpNorm f 2 μ).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp]
  calc |inner ℝ (hg.toLp g) (hf.toLp f)|
      ≤ ‖hg.toLp g‖ * ‖hf.toLp f‖ := abs_real_inner_le_norm _ _
    _ = (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by rw [h1, h2, mul_comm]

private lemma tendsto_integral_dotProduct_of_tendsto_eLpNorm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {q G : α → Vec} {u : ℕ → α → Vec}
    (hq : MemLp q 2 μ) (hG : MemLp G 2 μ) (hu : ∀ k, MemLp (u k) 2 μ)
    (ht : Tendsto (fun k => eLpNorm (fun x => u k x - G x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, q x ⬝ᵥ u k x ∂μ) atTop (𝓝 (∫ x, q x ⬝ᵥ G x ∂μ)) := by
  have ht_real : Tendsto (fun k => (eLpNorm (fun x => u k x - G x) 2 μ).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  set C : ℝ := ∑ i : Fin 3, (eLpNorm (fun x => q x i) 2 μ).toReal
  have hC_lim : Tendsto (fun k => C * (eLpNorm (fun x => u k x - G x) 2 μ).toReal) atTop (𝓝 0) := by
    simpa using ht_real.const_mul C
  have hdist : Tendsto (fun k => |∫ x, q x ⬝ᵥ u k x ∂μ - ∫ x, q x ⬝ᵥ G x ∂μ|) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => abs_nonneg _) (fun k => ?_) hC_lim
    have hdiff_k : MemLp (fun x => u k x - G x) 2 μ := (hu k).sub hG
    have hdiff : ∫ x, q x ⬝ᵥ u k x ∂μ - ∫ x, q x ⬝ᵥ G x ∂μ =
        ∑ i : Fin 3, ∫ x, q x i * (u k x - G x) i ∂μ := by
      rw [← integral_sub (integrable_dotProduct_of_memLp hq (hu k)) (integrable_dotProduct_of_memLp hq hG)]
      have hpt : (fun x => q x ⬝ᵥ u k x - q x ⬝ᵥ G x) =
          fun x => ∑ i : Fin 3, q x i * (u k x - G x) i := by
        ext x
        rw [← dotProduct_sub]; rfl
      rw [hpt, integral_finset_sum _ fun i _ =>
        integrable_mul_of_memLp2 (memLp_apply hq i) (memLp_apply hdiff_k i)]
    rw [hdiff]
    calc |∑ i : Fin 3, ∫ x, q x i * (u k x - G x) i ∂μ|
        ≤ ∑ i : Fin 3, |∫ x, q x i * (u k x - G x) i ∂μ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, (eLpNorm (fun x => q x i) 2 μ).toReal *
            (eLpNorm (fun x => (u k x - G x) i) 2 μ).toReal :=
          Finset.sum_le_sum fun i _ =>
            abs_integral_mul_le_eLpNorm (memLp_apply hq i) (memLp_apply hdiff_k i)
      _ ≤ ∑ i : Fin 3, (eLpNorm (fun x => q x i) 2 μ).toReal *
            (eLpNorm (fun x => u k x - G x) 2 μ).toReal := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          refine ENNReal.toReal_mono hdiff_k.eLpNorm_lt_top.ne ?_
          exact eLpNorm_mono_ae (memLp_apply hdiff_k i).aestronglyMeasurable (Eventually.of_forall fun x => norm_le_pi_norm (u k x - G x) i)
      _ = C * (eLpNorm (fun x => u k x - G x) 2 μ).toReal := by
          rw [← Finset.sum_mul]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hdist)

private lemma tendsto_integral_mul_of_tendsto_eLpNorm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {u : ℕ → α → ℝ} {u₀ g : α → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hum : ∀ k, Measurable (u k)) (hu₀m : Measurable u₀)
    (hub : ∀ k x, |u k x| ≤ M) (hu₀b : ∀ x, |u₀ x| ≤ M)
    (hg : Integrable g μ)
    (ht : Tendsto (fun k => eLpNorm (fun x => u k x - u₀ x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, u k x * g x ∂μ) atTop (𝓝 (∫ x, u₀ x * g x ∂μ)) := by
  have hdiff_mem : ∀ k, MemLp (fun x => u k x - u₀ x) 2 μ := fun k =>
    MemLp.of_bound ((hum k).sub hu₀m).aestronglyMeasurable (2 * M)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        calc |u k x - u₀ x| ≤ |u k x| + |u₀ x| := abs_sub _ _
          _ ≤ M + M := add_le_add (hub k x) (hu₀b x)
          _ = 2 * M := by ring)
  have hl1 : Tendsto (fun k => ∫ x, |u k x - u₀ x| ∂μ) atTop (𝓝 0) := by
    have hone : MemLp (fun _ : α => (1 : ℝ)) 2 μ := memLp_const (1 : ℝ)
    have ht_real : Tendsto (fun k => (eLpNorm (fun x => u k x - u₀ x) 2 μ).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    have hC_lim : Tendsto (fun k => (eLpNorm (fun _ : α => (1 : ℝ)) 2 μ).toReal *
        (eLpNorm (fun x => u k x - u₀ x) 2 μ).toReal) atTop (𝓝 0) := by
      simpa using ht_real.const_mul (eLpNorm (fun _ : α => (1 : ℝ)) 2 μ).toReal
    refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun k => ?_) hC_lim
    have habs_mem : MemLp (fun x => |u k x - u₀ x|) 2 μ := by
      simpa [Real.norm_eq_abs] using (hdiff_mem k).norm
    have hle := abs_integral_mul_le_eLpNorm hone habs_mem
    have hnn : 0 ≤ ∫ x, |u k x - u₀ x| ∂μ := integral_nonneg fun _ => abs_nonneg _
    have heq1 : ∫ x, (1 : ℝ) * |u k x - u₀ x| ∂μ = ∫ x, |u k x - u₀ x| ∂μ := by
      simp only [one_mul]
    rw [heq1, abs_of_nonneg hnn] at hle
    have hle2 : (eLpNorm (fun x => |u k x - u₀ x|) 2 μ).toReal ≤
        (eLpNorm (fun x => u k x - u₀ x) 2 μ).toReal :=
      ENNReal.toReal_mono (hdiff_mem k).eLpNorm_lt_top.ne
        (eLpNorm_mono_ae (hdiff_mem k).aestronglyMeasurable.norm (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]))
    exact hle.trans (mul_le_mul_of_nonneg_left hle2 ENNReal.toReal_nonneg)
  let tail : ℕ → α → ℝ := fun n x => max (|g x| - (n : ℝ)) 0
  have htail_nn : ∀ n x, 0 ≤ tail n x := fun _ _ => le_max_right _ _
  have htail_le : ∀ n x, tail n x ≤ |g x| := fun n x =>
    max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (abs_nonneg _)
  have htail_meas : ∀ n, AEStronglyMeasurable (tail n) μ := fun n => by
    have hcont : Continuous (fun y : ℝ => max (y - (n : ℝ)) 0) :=
      (continuous_id.sub continuous_const).max continuous_const
    simpa [tail, Real.norm_eq_abs] using hcont.comp_aestronglyMeasurable hg.norm.aestronglyMeasurable
  have htail_int : ∀ n, Integrable (tail n) μ := fun n =>
    hg.norm.mono' (htail_meas n) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (htail_nn n x), Real.norm_eq_abs]
      exact htail_le n x)
  have htail_tendsto : Tendsto (fun n => ∫ x, tail n x ∂μ) atTop (𝓝 0) := by
    have hlim : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => tail n x) atTop (𝓝 (0 : ℝ)) :=
      Eventually.of_forall fun x => by
        obtain ⟨N, hN⟩ := exists_nat_ge |g x|
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
        have hle : |g x| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
        exact max_eq_right (by linarith)
    have hdom := tendsto_integral_of_dominated_convergence (fun x => |g x|) htail_meas
      (by simpa [Real.norm_eq_abs] using hg.norm)
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (htail_nn n x)]; exact htail_le n x)
      hlim
    simpa using hdom
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_mul : Tendsto (fun n => (2 * M + 1) * ∫ x, tail n x ∂μ) atTop (𝓝 0) := by
    simpa using htail_tendsto.const_mul (2 * M + 1)
  obtain ⟨n, hn⟩ := (htail_mul.eventually (Iio_mem_nhds (half_pos hε))).exists
  have hl1_mul : Tendsto (fun k => ((n : ℝ) + 1) * ∫ x, |u k x - u₀ x| ∂μ) atTop (𝓝 0) := by
    simpa using hl1.const_mul ((n : ℝ) + 1)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hl1_mul) (ε / 2) (half_pos hε)
  refine ⟨K, fun k hk => ?_⟩
  rw [Real.dist_eq]
  have hint_k : Integrable (fun x => u k x * g x) μ := integrable_mul_of_bounded (hum k) (hub k) hg
  have hint_0 : Integrable (fun x => u₀ x * g x) μ := integrable_mul_of_bounded hu₀m hu₀b hg
  rw [← integral_sub hint_k hint_0]
  have h1 : |∫ x, (u k x * g x - u₀ x * g x) ∂μ| ≤ ∫ x, |(u k x - u₀ x) * g x| ∂μ := by
    have hsub : (fun x => u k x * g x - u₀ x * g x) = fun x => (u k x - u₀ x) * g x := by
      ext x; ring
    rw [hsub]
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => (u k x - u₀ x) * g x)
  have h2 : ∫ x, |(u k x - u₀ x) * g x| ∂μ ≤
      ((n : ℝ) + 1) * (∫ x, |u k x - u₀ x| ∂μ) + (2 * M + 1) * (∫ x, tail n x ∂μ) := by
    have hl1_int : Integrable (fun x => |u k x - u₀ x|) μ := by
      simpa [Real.norm_eq_abs] using ((hdiff_mem k).integrable one_le_two).norm
    have hpt : ∀ x, |(u k x - u₀ x) * g x| ≤
        ((n : ℝ) + 1) * |u k x - u₀ x| + (2 * M + 1) * tail n x := by
      intro x
      rw [abs_mul]
      have hdu : |u k x - u₀ x| ≤ 2 * M := by
        calc |u k x - u₀ x| ≤ |u k x| + |u₀ x| := abs_sub _ _
          _ ≤ M + M := add_le_add (hub k x) (hu₀b x)
          _ = 2 * M := by ring
      have hdu_nn : 0 ≤ |u k x - u₀ x| := abs_nonneg _
      by_cases hgn : |g x| ≤ (n : ℝ)
      · have := htail_nn n x
        nlinarith
      · push_neg at hgn
        have hteq : tail n x = |g x| - (n : ℝ) := max_eq_left (by linarith)
        rw [hteq]
        nlinarith
    have hsub_int : Integrable (fun x => |(u k x - u₀ x) * g x|) μ := by
      have hsub : Integrable (fun x => (u k x - u₀ x) * g x) μ :=
        (hint_k.sub hint_0).congr (Eventually.of_forall fun x => by dsimp only [Pi.sub_apply]; ring)
      exact hsub.norm.congr (Eventually.of_forall fun x => by dsimp only; exact Real.norm_eq_abs _)
    have hrhs_int : Integrable (fun x => ((n : ℝ) + 1) * |u k x - u₀ x| + (2 * M + 1) * tail n x) μ :=
      (hl1_int.const_mul ((n : ℝ) + 1)).add ((htail_int n).const_mul (2 * M + 1))
    have hmono := integral_mono hsub_int hrhs_int hpt
    rw [integral_add (hl1_int.const_mul _) ((htail_int n).const_mul _),
      integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hKk := hK k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _))] at hKk
  change (2 * M + 1) * ∫ x, tail n x ∂μ < ε / 2 at hn
  linarith

private lemma abs_timeAverage_le {u : Space → ℝ → ℝ} {C : ℝ}
    (hu : ∀ x t, |u x t| ≤ C) {δ : ℝ} (hδ : δ ≠ 0) (x : Space) (t : ℝ) :
    |timeAverage δ u x t| ≤ C := by
  unfold timeAverage
  rw [smul_eq_mul, abs_mul, abs_inv]
  have hint : |∫ s in (0 : ℝ)..δ, u x (t - s)| ≤ C * |δ - 0| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := δ)
        (f := fun s => u x (t - s)) (C := C)
        (fun s _ => by simpa [Real.norm_eq_abs] using hu x (t - s))
  rw [sub_zero] at hint
  calc |δ|⁻¹ * |∫ s in (0 : ℝ)..δ, u x (t - s)|
      ≤ |δ|⁻¹ * (C * |δ|) := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (abs_nonneg _))
    _ = C := by field_simp [abs_ne_zero.mpr hδ]

private lemma periodic_add_int_mul {α : Type*} {τ : ℝ} {f : ℝ → α}
    (hper : ∀ t, f (t + τ) = f t) (k : ℤ) (t : ℝ) : f (t + (k : ℝ) * τ) = f t := by
  have hsub : ∀ s, f (s - τ) = f s := fun s => by rw [← hper (s - τ), sub_add_cancel]
  refine Int.induction_on k ?_ ?_ ?_
  · simp
  · intro n ih
    rw [show t + (((n : ℤ) + 1 : ℤ) : ℝ) * τ = (t + ((n : ℤ) : ℝ) * τ) + τ by push_cast; ring,
      hper, ih]
  · intro n ih
    rw [show t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * τ = (t + ((-(n : ℤ) : ℤ) : ℝ) * τ) - τ by push_cast; ring,
      hsub, ih]

private lemma memLp_g_ae_time (s : WeakBody mat Tmin Tmax τ Ω) :
    ∀ᵐ t ∂(volume : Measure ℝ), MemLp (fun x => s.g x t) 2 (volume.restrict Ω) := by
  haveI := isFiniteMeasure_restrict_domain s.domain
  haveI := isFiniteMeasure_restrict_Ioc τ
  have hg_sq : Integrable (fun p : Space × ℝ => ‖s.g p.1 p.2‖ ^ 2) (bodyMeasure Ω τ) := by
    have h := s.mem_g.integrable_norm_rpow (by norm_num) (by norm_num)
    have h2 : (2 : ENNReal).toReal = 2 := by norm_num
    rw [h2] at h
    exact h.congr (Eventually.of_forall fun p => by dsimp only; exact Real.rpow_two _)
  have hIoc : ∀ᵐ t ∂volume.restrict (Ioc 0 τ),
      MemLp (fun x => s.g x t) 2 (volume.restrict Ω) := by
    filter_upwards [hg_sq.prod_left_ae] with t ht
    have hmeas : Measurable (fun x => s.g x t) :=
      s.measurable_g.comp (measurable_id.prodMk measurable_const)
    exact (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr ht
  let S : Set ℝ := {t | MemLp (fun x => s.g x t) 2 (volume.restrict Ω)}
  have hS0 : volume (Sᶜ ∩ Ioc 0 τ) = 0 := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc] at hIoc
    exact hIoc
  have hSper : ∀ (n : ℤ) (t : ℝ), t + (n : ℝ) * τ ∈ S ↔ t ∈ S := by
    intro n t
    have hfun : (fun x => s.g x (t + (n : ℝ) * τ)) = fun x => s.g x t := by
      funext x; exact periodic_add_int_mul (fun u => (s.periodic x u).2.1) n t
    simp only [S, mem_setOf_eq, hfun]
  have hcover : Sᶜ = ⋃ n : ℤ, Sᶜ ∩ Ioc ((n : ℝ) * τ) (((n : ℝ) + 1) * τ) := by
    ext t
    simp only [mem_iUnion, mem_inter_iff, mem_Ioc]
    constructor
    · intro ht
      refine ⟨⌈t / τ⌉ - 1, ht, ?_, ?_⟩
      · have h1 : (⌈t / τ⌉ : ℝ) < t / τ + 1 := Int.ceil_lt_add_one (t / τ)
        have h2 : ((⌈t / τ⌉ - 1 : ℤ) : ℝ) < t / τ := by push_cast; linarith
        exact (lt_div_iff₀ s.τ_pos).mp h2
      · have h1 : t / τ ≤ (⌈t / τ⌉ : ℝ) := Int.le_ceil (t / τ)
        have h2 : t / τ ≤ ((⌈t / τ⌉ - 1 : ℤ) : ℝ) + 1 := by push_cast; linarith
        exact (div_le_iff₀ s.τ_pos).mp h2
    · rintro ⟨_, ht, _⟩; exact ht
  rw [ae_iff]
  change volume Sᶜ = 0
  rw [hcover]
  refine measure_iUnion_null fun n => ?_
  have hshift : Sᶜ ∩ Ioc ((n : ℝ) * τ) (((n : ℝ) + 1) * τ) =
      (· + (-(n : ℝ) * τ)) ⁻¹' (Sᶜ ∩ Ioc 0 τ) := by
    ext t
    simp only [mem_inter_iff, mem_compl_iff, mem_preimage, mem_Ioc]
    have hmem : t + -(n : ℝ) * τ ∈ S ↔ t ∈ S := by
      simpa [neg_mul] using hSper (-n) t
    constructor
    · rintro ⟨ht, h1, h2⟩
      exact ⟨mt hmem.mp ht, by linarith, by linarith⟩
    · rintro ⟨ht, h1, h2⟩
      exact ⟨mt hmem.mpr ht, by linarith, by linarith⟩
  rw [hshift, measure_preimage_add_right, hS0]

/-! ### Periodicity and time-shift invariance on `bodyMeasure` -/

private def shiftCircle (τ r t : ℝ) : ℝ :=
  if t ≤ τ - r then t + r else t + r - τ

private lemma measurePreserving_shiftCircle {τ r : ℝ} (hr : r ∈ Ico 0 τ) :
    MeasurePreserving (shiftCircle τ r) (volume.restrict (Ioc 0 τ)) (volume.restrict (Ioc 0 τ)) := by
  have hm : Measurable (shiftCircle τ r) :=
    Measurable.ite measurableSet_Iic (measurable_id.add_const r)
      ((measurable_id.add_const r).sub_const τ)
  refine ⟨hm, ?_⟩
  ext A hA
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), Measure.restrict_apply hA]
  have hsplit : Ioc 0 τ = Ioc 0 (τ - r) ∪ Ioc (τ - r) τ :=
    (Ioc_union_Ioc_eq_Ioc (sub_nonneg.mpr hr.2.le) (sub_le_self τ hr.1)).symm
  have hdisj : Disjoint (shiftCircle τ r ⁻¹' A ∩ Ioc 0 (τ - r))
      (shiftCircle τ r ⁻¹' A ∩ Ioc (τ - r) τ) :=
    disjoint_left.2 fun _ h1 h2 => not_lt_of_ge h1.2.2 h2.2.1
  have h1 : shiftCircle τ r ⁻¹' A ∩ Ioc 0 (τ - r) = (· + r) ⁻¹' (A ∩ Ioc r τ) := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Ioc, shiftCircle]
    constructor
    · rintro ⟨hA', h0, hle⟩
      rw [if_pos hle] at hA'
      exact ⟨hA', by linarith, by linarith⟩
    · rintro ⟨hA', h0, hle⟩
      have hle' : t ≤ τ - r := by linarith
      exact ⟨by rwa [if_pos hle'], by linarith, hle'⟩
  have h2 : shiftCircle τ r ⁻¹' A ∩ Ioc (τ - r) τ = (· + (r - τ)) ⁻¹' (A ∩ Ioc 0 r) := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Ioc, shiftCircle]
    constructor
    · rintro ⟨hA', hgt, hle⟩
      rw [if_neg (not_le.mpr hgt)] at hA'
      exact ⟨by convert hA' using 1; ring, by linarith, by linarith⟩
    · rintro ⟨hA', h0, hle⟩
      have hgt : τ - r < t := by linarith
      exact ⟨by rw [if_neg (not_le.mpr hgt)]; convert hA' using 1; ring, hgt, by linarith⟩
  have hm2 : MeasurableSet (shiftCircle τ r ⁻¹' A ∩ Ioc (τ - r) τ) :=
    (hm hA).inter measurableSet_Ioc
  rw [hsplit, inter_union_distrib_left, measure_union hdisj hm2, h1, h2,
    measure_preimage_add_right, measure_preimage_add_right, add_comm]
  have hdisj' : Disjoint (A ∩ Ioc 0 r) (A ∩ Ioc r τ) :=
    disjoint_left.2 fun _ h1 h2 => not_lt_of_ge h1.2.2 h2.2.1
  rw [← measure_union hdisj' (hA.inter measurableSet_Ioc), ← inter_union_distrib_left,
    Ioc_union_Ioc_eq_Ioc hr.1 hr.2.le, ← hsplit]

private lemma shift_time_eq_shiftCircle {F : Space × ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hper : ∀ x t, F (x, t + τ) = F (x, t)) (δ : ℝ) :
    ∃ r ∈ Ico 0 τ, ∀ p : Space × ℝ, F (p.1, p.2 + δ) = F (Prod.map id (shiftCircle τ r) p) := by
  let k : ℤ := ⌊δ / τ⌋
  let r : ℝ := δ - (k : ℝ) * τ
  have hr0 : 0 ≤ r := by
    have : (k : ℝ) ≤ δ / τ := Int.floor_le (δ / τ)
    have : (k : ℝ) * τ ≤ δ := (le_div_iff₀ hτ).mp this
    linarith
  have hrτ : r < τ := by
    have : δ / τ < (k : ℝ) + 1 := Int.lt_floor_add_one (δ / τ)
    have : δ < ((k : ℝ) + 1) * τ := (div_lt_iff₀ hτ).mp this
    linarith
  refine ⟨r, ⟨hr0, hrτ⟩, fun ⟨x, t⟩ => ?_⟩
  have h1 : F (x, t + δ) = F (x, t + r) := by
    have heq : t + δ = (t + r) + (k : ℝ) * τ := by simp [r]; ring
    rw [heq]
    exact periodic_add_int_mul (f := fun u => F (x, u)) (hper x) k (t + r)
  rw [h1]
  simp only [Prod.map, id_eq, shiftCircle]
  split_ifs with h
  · rfl
  · rw [← hper x (t + r - τ), sub_add_cancel]

private lemma integrable_shift_time (hΩ : IsBoundedLipschitzDomain Ω) (hτ : 0 < τ)
    {F : Space × ℝ → ℝ} (hper : ∀ x t, F (x, t + τ) = F (x, t))
    (hF : Integrable F (bodyMeasure Ω τ)) (δ : ℝ) :
    Integrable (fun p : Space × ℝ => F (p.1, p.2 + δ)) (bodyMeasure Ω τ) := by
  haveI := isFiniteMeasure_restrict_Ioc τ
  obtain ⟨r, hr, heq⟩ := shift_time_eq_shiftCircle hτ hper δ
  have hmp : MeasurePreserving (Prod.map id (shiftCircle τ r)) (bodyMeasure Ω τ) (bodyMeasure Ω τ) :=
    (MeasurePreserving.id (volume.restrict Ω)).prod (measurePreserving_shiftCircle hr)
  have hcomp : Integrable (F ∘ Prod.map id (shiftCircle τ r)) (bodyMeasure Ω τ) :=
    (integrable_map_measure (by rw [hmp.map_eq]; exact hF.aestronglyMeasurable)
      hmp.measurable.aemeasurable).mp (by rw [hmp.map_eq]; exact hF)
  exact hcomp.congr (Eventually.of_forall fun p => (heq p).symm)

private lemma integral_shift_time (hΩ : IsBoundedLipschitzDomain Ω) (hτ : 0 < τ)
    {F : Space × ℝ → ℝ} (hper : ∀ x t, F (x, t + τ) = F (x, t))
    (hF : Integrable F (bodyMeasure Ω τ)) (δ : ℝ) :
    ∫ p, F (p.1, p.2 + δ) ∂bodyMeasure Ω τ = ∫ p, F p ∂bodyMeasure Ω τ := by
  haveI := isFiniteMeasure_restrict_Ioc τ
  obtain ⟨r, hr, heq⟩ := shift_time_eq_shiftCircle hτ hper δ
  have hmp : MeasurePreserving (Prod.map id (shiftCircle τ r)) (bodyMeasure Ω τ) (bodyMeasure Ω τ) :=
    (MeasurePreserving.id (volume.restrict Ω)).prod (measurePreserving_shiftCircle hr)
  have h1 : (fun p : Space × ℝ => F (p.1, p.2 + δ)) = fun p => F (Prod.map id (shiftCircle τ r) p) :=
    funext heq
  rw [h1, ← integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hF.aestronglyMeasurable),
    hmp.map_eq]

private lemma memLp_shift_time (hΩ : IsBoundedLipschitzDomain Ω) (hτ : 0 < τ)
    {F : Space × ℝ → ℝ} (hper : ∀ x t, F (x, t + τ) = F (x, t))
    (hF : MemLp F 2 (bodyMeasure Ω τ)) (δ : ℝ) :
    MemLp (fun p : Space × ℝ => F (p.1, p.2 + δ)) 2 (bodyMeasure Ω τ) := by
  haveI := isFiniteMeasure_restrict_Ioc τ
  obtain ⟨r, hr, heq⟩ := shift_time_eq_shiftCircle hτ hper δ
  have hmp : MeasurePreserving (Prod.map id (shiftCircle τ r)) (bodyMeasure Ω τ) (bodyMeasure Ω τ) :=
    (MeasurePreserving.id (volume.restrict Ω)).prod (measurePreserving_shiftCircle hr)
  have hcomp : MemLp (F ∘ Prod.map id (shiftCircle τ r)) 2 (bodyMeasure Ω τ) :=
    (memLp_map_measure_iff (by rw [hmp.map_eq]; exact hF.aestronglyMeasurable)
      hmp.measurable.aemeasurable).mp (by rw [hmp.map_eq]; exact hF)
  have h1 : (fun p : Space × ℝ => F (p.1, p.2 + δ)) = F ∘ Prod.map id (shiftCircle τ r) :=
    funext heq
  rwa [h1]

/-! ### Antiderivative `H(x, η)` and Carathéodory measurability -/

private lemma antideriv_sub_le {φ : ℝ → ℝ} (hcont : Continuous φ) (hanti : Antitone φ) (η η' : ℝ) :
    (∫ ζ in (0 : ℝ)..η', φ ζ) - (∫ ζ in (0 : ℝ)..η, φ ζ) ≤ φ η * (η' - η) := by
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 η) (hcont.intervalIntegrable (μ := volume) η η')
  have hdiff : (∫ ζ in (0 : ℝ)..η', φ ζ) - (∫ ζ in (0 : ℝ)..η, φ ζ) = ∫ ζ in η..η', φ ζ := by
    linarith
  rw [hdiff]
  rcases le_total η η' with hle | hle
  · have hm := intervalIntegral.integral_mono_on hle (hcont.intervalIntegrable (μ := volume) η η')
      intervalIntegrable_const (fun ζ hζ => hanti hζ.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  · rw [intervalIntegral.integral_symm]
    have hm := intervalIntegral.integral_mono_on hle intervalIntegrable_const
      (hcont.intervalIntegrable (μ := volume) η' η) (fun ζ hζ => hanti hζ.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith

private lemma tendsto_riemannSum_intervalIntegral {φ : ℝ → ℝ} (hφ : Continuous φ) (η : ℝ) :
    Tendsto (fun n : ℕ => (η / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1), φ (η * (k : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 (∫ ζ in (0 : ℝ)..η, φ ζ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < ε / (|η| + 1) := div_pos hε (by positivity)
  have huc : UniformContinuousOn φ (uIcc 0 η) :=
    isCompact_uIcc.uniformContinuousOn_of_continuous hφ.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (|η| + 1)) hε'
  obtain ⟨N, hN⟩ := exists_nat_gt (|η| / δ)
  refine ⟨N, fun n hn => ?_⟩
  let m : ℝ := (n : ℝ) + 1
  have hm_pos : 0 < m := by positivity
  let a : ℕ → ℝ := fun k => η * (k : ℝ) / m
  have ha0 : a 0 = 0 := by simp [a]
  have han : a (n + 1) = η := by
    simp only [a, Nat.cast_add, Nat.cast_one]
    exact mul_div_cancel_right₀ η hm_pos.ne'
  have hadiff : ∀ k : ℕ, a (k + 1) - a k = η / m := fun k => by
    simp only [a, Nat.cast_add, Nat.cast_one]; ring
  have hint_sum : ∑ k ∈ Finset.range (n + 1), ∫ ζ in a k..a (k + 1), φ ζ = ∫ ζ in (0 : ℝ)..η, φ ζ := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hφ.intervalIntegrable (μ := volume) _ _),
      ha0, han]
  have hconst_sum : (η / m) * ∑ k ∈ Finset.range (n + 1), φ (a k) =
      ∑ k ∈ Finset.range (n + 1), ∫ _ in a k..a (k + 1), φ (a k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, hadiff k]
  rw [Real.dist_eq]
  change |(η / m) * ∑ k ∈ Finset.range (n + 1), φ (a k) - ∫ ζ in (0 : ℝ)..η, φ ζ| < ε
  rw [hconst_sum, ← hint_sum, ← Finset.sum_sub_distrib]
  have hstep : |η| / m < δ := by
    have h1 : |η| / δ < m := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    exact (div_lt_iff₀ hm_pos).mpr (by have := (div_lt_iff₀ hδ_pos).mp h1; linarith)
  have hmem_a : ∀ k ≤ n + 1, a k ∈ uIcc 0 η := by
    intro k hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
    have hk1 : (k : ℝ) / m ≤ 1 := by
      rw [div_le_one hm_pos]
      have : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hk
      simpa [m] using this
    have haeq : a k = η * ((k : ℝ) / m) := by simp [a, mul_div_assoc]
    rw [haeq]
    rcases le_total 0 η with hη | hη
    · rw [uIcc_of_le hη]
      exact ⟨mul_nonneg hη hk0, by nlinarith⟩
    · rw [uIcc_of_ge hη]
      exact ⟨by nlinarith, mul_nonpos_of_nonpos_of_nonneg hη hk0⟩
  have hterm : ∀ k ∈ Finset.range (n + 1),
      |∫ ζ in a k..a (k + 1), (φ (a k) - φ ζ)| ≤ (ε / (|η| + 1)) * (|η| / m) := by
    intro k hk
    have hk_le : k < n + 1 := Finset.mem_range.mp hk
    have hsub : uIcc (a k) (a (k + 1)) ⊆ uIcc 0 η :=
      uIcc_subset_uIcc (hmem_a k hk_le.le) (hmem_a (k + 1) hk_le)
    have hbd : ∀ ζ ∈ uIoc (a k) (a (k + 1)), ‖φ (a k) - φ ζ‖ ≤ ε / (|η| + 1) := by
      intro ζ hζ
      have hζ_uIcc : ζ ∈ uIcc (a k) (a (k + 1)) := uIoc_subset_uIcc hζ
      have hdist : dist (a k) ζ < δ := by
        rw [Real.dist_eq]
        have hle : |a k - ζ| ≤ |a (k + 1) - a k| := by
          rcases le_total (a k) (a (k + 1)) with h | h
          · rw [uIcc_of_le h] at hζ_uIcc
            rw [abs_of_nonneg (sub_nonneg.mpr h), abs_le]
            exact ⟨by linarith [hζ_uIcc.2], by linarith [hζ_uIcc.1]⟩
          · rw [uIcc_of_ge h] at hζ_uIcc
            rw [abs_of_nonpos (sub_nonpos.mpr h), abs_le]
            exact ⟨by linarith [hζ_uIcc.2], by linarith [hζ_uIcc.1]⟩
        rw [hadiff k, abs_div, abs_of_pos hm_pos] at hle
        exact hle.trans_lt hstep
      have := hδ (a k) (hmem_a k hk_le.le) ζ (hsub hζ_uIcc) hdist
      rw [Real.dist_eq] at this
      rw [Real.norm_eq_abs]
      exact this.le
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, hadiff k, abs_div, abs_of_pos hm_pos] at hint
    exact hint
  have hsum_le : |∑ k ∈ Finset.range (n + 1), ((∫ _ in a k..a (k + 1), φ (a k)) -
      ∫ ζ in a k..a (k + 1), φ ζ)| ≤ (ε / (|η| + 1)) * |η| := by
    calc |∑ k ∈ Finset.range (n + 1), ((∫ _ in a k..a (k + 1), φ (a k)) -
            ∫ ζ in a k..a (k + 1), φ ζ)|
        ≤ ∑ k ∈ Finset.range (n + 1), |(∫ _ in a k..a (k + 1), φ (a k)) -
            ∫ ζ in a k..a (k + 1), φ ζ| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range (n + 1), |∫ ζ in a k..a (k + 1), (φ (a k) - φ ζ)| := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [intervalIntegral.integral_sub intervalIntegrable_const (hφ.intervalIntegrable (μ := volume) _ _)]
      _ ≤ ∑ _k ∈ Finset.range (n + 1), ((ε / (|η| + 1)) * (|η| / m)) := Finset.sum_le_sum hterm
      _ = m * ((ε / (|η| + 1)) * (|η| / m)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; simp [m]
      _ = (ε / (|η| + 1)) * |η| := by field_simp [hm_pos.ne']
  have hfinal : (ε / (|η| + 1)) * |η| < ε := by
    have hden : 0 < |η| + 1 := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  exact hsum_le.trans_lt hfinal

private lemma measurable_uncurry_of_continuous_of_measurable_aux
    {f : Space → ℝ → ℝ} (hc : ∀ x, Continuous (f x)) (hm : ∀ η, Measurable fun x => f x η) :
    Measurable (fun p : Space × ℝ => f p.1 p.2) := by
  have hfloor : Measurable (Int.floor : ℝ → ℤ) := by
    intro s _
    have heq : (Int.floor : ℝ → ℤ) ⁻¹' s = ⋃ k ∈ s, (Int.floor : ℝ → ℤ) ⁻¹' {k} := by
      ext y
      simp only [mem_preimage, mem_iUnion, mem_singleton_iff]
      exact ⟨fun h => ⟨⌊y⌋, h, rfl⟩, fun ⟨_, hk, hkeq⟩ => hkeq ▸ hk⟩
    rw [heq]
    refine MeasurableSet.biUnion (to_countable s) fun k _ => ?_
    have hk : (Int.floor : ℝ → ℤ) ⁻¹' {k} = Ico (k : ℝ) ((k : ℝ) + 1) := by
      ext y; simp [Int.floor_eq_iff]
    rw [hk]
    exact measurableSet_Ico
  have happrox : ∀ n : ℕ,
      Measurable (fun p : Space × ℝ => f p.1 ((⌊(2 : ℝ) ^ n * p.2⌋ : ℝ) / (2 : ℝ) ^ n)) := by
    intro n
    let g : Space × ℤ → ℝ := fun q => f q.1 ((q.2 : ℝ) / (2 : ℝ) ^ n)
    have hg : Measurable g := by
      intro s hs
      have heq : g ⁻¹' s = ⋃ k : ℤ, ((fun x => f x ((k : ℝ) / (2 : ℝ) ^ n)) ⁻¹' s) ×ˢ ({k} : Set ℤ) := by
        ext ⟨x, k⟩; simp [g]
      rw [heq]
      exact MeasurableSet.iUnion fun k => (hm _ hs).prod (MeasurableSet.singleton k)
    exact hg.comp (measurable_fst.prodMk (hfloor.comp (measurable_const.mul measurable_snd)))
  refine measurable_of_tendsto_metrizable happrox (tendsto_pi_nhds.mpr fun p => ?_)
  have ht : Tendsto (fun n : ℕ => (⌊(2 : ℝ) ^ n * p.2⌋ : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 p.2) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h1 : (⌊(2 : ℝ) ^ n * p.2⌋ : ℝ) / (2 : ℝ) ^ n ≤ p.2 :=
      (div_le_iff₀ hpos2).mpr (by simpa [mul_comm] using Int.floor_le ((2 : ℝ) ^ n * p.2))
    have h2 : p.2 - 1 / (2 : ℝ) ^ n < (⌊(2 : ℝ) ^ n * p.2⌋ : ℝ) / (2 : ℝ) ^ n := by
      have hlt : (2 : ℝ) ^ n * p.2 < (⌊(2 : ℝ) ^ n * p.2⌋ : ℝ) + 1 :=
        Int.lt_floor_add_one ((2 : ℝ) ^ n * p.2)
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hpos2]
      linarith
    have habs : |(⌊(2 : ℝ) ^ n * p.2⌋ : ℝ) / (2 : ℝ) ^ n - p.2| < 1 / (2 : ℝ) ^ n := by
      rw [abs_lt]
      exact ⟨by linarith, by linarith [one_div_pos.mpr hpos2]⟩
    have hpow : 1 / (2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N := by
      rw [← _root_.one_div_pow]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) hn
    exact habs.trans_le hpow |>.trans hN
  exact (hc p.1).continuousAt.tendsto.comp ht

/-! ### Main theorems -/

/-- Steps 1 to 6 for one body: the heat taken in at the surface and inside, weighted with `w_r(T)`, is minus the integral of `w_r(T) M_r(J, g)`. -/
theorem WeakBody.balance (s : WeakBody mat Tmin Tmax τ Ω) (hpos : 0 < Tmin) {r : ℝ → ℝ} (hr : GoodRatio Tmin Tmax r) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) :
    ∫ p, wr r T0 (s.Tb p.1 p.2) * s.j p.1 p.2 ∂surfaceMeasure Ω τ + ∫ p, wr r T0 (s.T p.1 p.2) * s.f p.1 p.2 ∂bodyMeasure Ω τ =
      -∫ p, wr r T0 (s.T p.1 p.2) * (mat (s.entry p.1 p.2) (s.T p.1 p.2)).M (s.T p.1 p.2) (r (s.T p.1 p.2)) (s.J p.1 p.2) (s.g p.1 p.2) ∂bodyMeasure Ω τ := by
  have hlt : Tmin ≤ Tmax := hT0.1.trans hT0.2
  haveI := isFiniteMeasure_restrict_domain s.domain
  haveI := isFiniteMeasure_restrict_Ioc τ
  haveI := isFiniteMeasure_restrict_frontier s.domain
  haveI := isFiniteMeasure_bodyMeasure s.domain τ
  haveI := isFiniteMeasure_surfaceMeasure s.domain τ
  -- Step 1: properties of w, its clamped extension, weak gradient and trace of w(T)
  obtain ⟨Kw, hw_lip⟩ := hr.wr_lipschitz hpos hT0
  have hw_anti := hr.wr_antitone hpos hT0
  let w : ℝ → ℝ := fun t => wr r T0 (clamp Tmin Tmax t)
  let Wmax : ℝ := wr r T0 Tmin
  have hWmax_pos : 0 < Wmax := wr_pos r T0 Tmin
  have hw_cont : Continuous w :=
    hw_lip.continuousOn.comp_continuous (clamp_continuous Tmin Tmax) (clamp_mem hlt)
  have hw_meas : Measurable w := hw_cont.measurable
  have hw_anti' : Antitone w := fun a b hab =>
    hw_anti (clamp_mem hlt a) (clamp_mem hlt b) (clamp_monotone Tmin Tmax hab)
  have hw_bound : ∀ t, |w t| ≤ Wmax := fun t => by
    rw [abs_of_pos (wr_pos r T0 _)]
    exact hw_anti (left_mem_Icc.mpr hlt) (clamp_mem hlt t) (clamp_mem hlt t).1
  obtain ⟨Cr, hCr⟩ := hr.bounded
  have hCr_nn : 0 ≤ Cr := (abs_nonneg (r T0)).trans (hCr T0 hT0)
  let ψ : ℝ → ℝ := fun t => -(r t * w t / t)
  let Cψ : ℝ := Cr * Wmax / Tmin
  have hCψ_nn : 0 ≤ Cψ := by positivity
  have hψ_meas : Measurable ψ := ((hr.measurable.mul hw_meas).div measurable_id).neg
  have hψ_bound : ∀ t ∈ Icc Tmin Tmax, |ψ t| ≤ Cψ := fun t ht => by
    have ht_pos : 0 < t := hpos.trans_le ht.1
    simp only [ψ, abs_neg, abs_div, abs_mul, abs_of_pos ht_pos]
    calc |r t| * |w t| / t
        ≤ (Cr * Wmax) / t := div_le_div_of_nonneg_right
          (mul_le_mul (hCr t ht) (hw_bound t) (abs_nonneg _) hCr_nn) ht_pos.le
      _ ≤ (Cr * Wmax) / Tmin := div_le_div_of_nonneg_left (by positivity) hpos ht.1
  have hderiv : ∀ᵐ t ∂volume.restrict (Icc Tmin Tmax), HasDerivAt (wr r T0) (ψ t) t := by
    filter_upwards [hr.wr_deriv hpos hT0, ae_restrict_mem measurableSet_Icc] with t hd ht
    simpa [ψ, w, clamp_eq_self ht] using hd
  let v : Space → ℝ → ℝ := fun x t => wr r T0 (s.T x t)
  let G : Space → ℝ → Vec := fun x t => ψ (s.T x t) • (-s.g x t)
  let γ : Space → ℝ → ℝ := fun x t => wr r T0 (s.Tb x t)
  have hv_eq : ∀ x t, v x t = w (s.T x t) := fun x t => by
    simp [v, w, clamp_eq_self (s.T_mem x t)]
  have hγ_eq : ∀ x t, γ x t = w (s.Tb x t) := fun x t => by
    simp [γ, w, clamp_eq_self (s.Tb_mem x t)]
  have hvm : Measurable (fun p : Space × ℝ => v p.1 p.2) := by
    have : (fun p : Space × ℝ => v p.1 p.2) = fun p => w (s.T p.1 p.2) := funext fun p => hv_eq p.1 p.2
    rw [this]; exact hw_meas.comp s.measurable_T
  have hγm : Measurable (fun p : Space × ℝ => γ p.1 p.2) := by
    have : (fun p : Space × ℝ => γ p.1 p.2) = fun p => w (s.Tb p.1 p.2) := funext fun p => hγ_eq p.1 p.2
    rw [this]; exact hw_meas.comp s.measurable_Tb
  have hGm : Measurable (fun p : Space × ℝ => G p.1 p.2) :=
    (hψ_meas.comp s.measurable_T).smul s.measurable_g.neg
  have hv_bound : ∀ x t, |v x t| ≤ Wmax := fun x t => by rw [hv_eq]; exact hw_bound _
  have hγ_bound : ∀ x t, |γ x t| ≤ Wmax := fun x t => by rw [hγ_eq]; exact hw_bound _
  have hv_mem : MemLp (fun p : Space × ℝ => v p.1 p.2) 2 (bodyMeasure Ω τ) :=
    MemLp.of_bound hvm.aestronglyMeasurable Wmax (Eventually.of_forall fun p => by
      simpa [Real.norm_eq_abs] using hv_bound p.1 p.2)
  have hγ_mem : MemLp (fun p : Space × ℝ => γ p.1 p.2) 2 (surfaceMeasure Ω τ) :=
    MemLp.of_bound hγm.aestronglyMeasurable Wmax (Eventually.of_forall fun p => by
      simpa [Real.norm_eq_abs] using hγ_bound p.1 p.2)
  have hG_mem : MemLp (fun p : Space × ℝ => G p.1 p.2) 2 (bodyMeasure Ω τ) := by
    refine (s.mem_g.const_smul Cψ).mono hGm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    change ‖ψ (s.T p.1 p.2) • (-s.g p.1 p.2)‖ ≤ ‖Cψ • s.g p.1 p.2‖
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hCψ_nn, show ‖-s.g p.1 p.2‖ = ‖s.g p.1 p.2‖ from norm_neg _]
    exact mul_le_mul_of_nonneg_right (hψ_bound _ (s.T_mem p.1 p.2)) (norm_nonneg (s.g p.1 p.2))
  have hweak_v : ∀ᵐ t ∂(volume : Measure ℝ), HasWeakGrad Ω (fun x => v x t) (fun x => G x t) := by
    filter_upwards [s.weak_grad, memLp_g_ae_time s] with t hwt hgt
    have hT_memLp : MemLp (fun x => s.T x t) 2 (volume.restrict Ω) :=
      MemLp.of_bound (s.measurable_T.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (max |Tmin| |Tmax|) (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          have hmem := s.T_mem x t
          exact abs_le.mpr ⟨by linarith [neg_abs_le Tmin, le_max_left |Tmin| |Tmax|, hmem.1],
            by linarith [le_abs_self Tmax, le_max_right |Tmin| |Tmax|, hmem.2]⟩)
    have hH1 : MemH1 Ω (fun x => s.T x t) (fun x => -s.g x t) :=
      ⟨hT_memLp, hgt.neg, hwt⟩
    exact (prove_chain s.domain.isOpen s.domain.isBounded hlt hH1
      (Eventually.of_forall fun x => s.T_mem x t) hw_lip hψ_meas hψ_bound hderiv).weak
  have htrace_v : IsTrace Ω τ v G γ :=
    s.trace.comp_lipschitz s.domain s.τ_pos hlt s.measurable_T s.measurable_g.neg s.measurable_Tb
      s.T_mem s.Tb_mem s.mem_g.neg s.weak_grad hw_lip hψ_meas hψ_bound hderiv
  have hper_v : ∀ x t, v x (t + τ) = v x t ∧ G x (t + τ) = G x t ∧ γ x (t + τ) = γ x t := fun x t => by
    have hp := s.periodic x t
    refine ⟨?_, ?_, ?_⟩
    · simp [v, hp.1]
    · simp [G, hp.1, hp.2.1]
    · simp [γ, hp.2.2.2.2.2.2.1]
  -- Step 2: time-averaged test function and energy identity
  have htf : ∀ {δ : ℝ}, δ ≠ 0 →
      IsTestFunction Ω τ (timeAverage δ v) (timeAverage δ G)
        (fun x t => δ⁻¹ * (v x t - v x (t - δ))) (timeAverage δ γ) := fun hδ =>
    isTestFunction_timeAverage s.domain s.τ_pos hper_v hvm hGm hγm
      (fun x t => ⟨hv_bound x t, hγ_bound x t⟩) hG_mem hweak_v htrace_v hδ
  let Θ : ℝ → ℝ := fun δ =>
    -∫ p, s.h p.1 p.2 * (δ⁻¹ * (v p.1 p.2 - v p.1 (p.2 - δ))) ∂bodyMeasure Ω τ
  have hJE_int : Integrable (fun p : Space × ℝ => s.J p.1 p.2 ⬝ᵥ s.E p.1 p.2) (bodyMeasure Ω τ) :=
    integrable_dotProduct_of_memLp s.mem_J s.mem_E
  have hΘ_eq : ∀ {δ : ℝ}, δ ≠ 0 →
      Θ δ = ∫ p, s.q p.1 p.2 ⬝ᵥ timeAverage δ G p.1 p.2 ∂bodyMeasure Ω τ +
        ∫ p, (s.J p.1 p.2 ⬝ᵥ s.E p.1 p.2) * timeAverage δ v p.1 p.2 ∂bodyMeasure Ω τ +
        ∫ p, timeAverage δ γ p.1 p.2 * s.j p.1 p.2 ∂surfaceMeasure Ω τ +
        ∫ p, timeAverage δ v p.1 p.2 * s.f p.1 p.2 ∂bodyMeasure Ω τ := by
    intro δ hδ
    have htest := htf hδ
    have hen := s.energy _ _ _ _ htest
    have hint1 : Integrable (fun p : Space × ℝ => s.h p.1 p.2 * (δ⁻¹ * (v p.1 p.2 - v p.1 (p.2 - δ))))
        (bodyMeasure Ω τ) := integrable_mul_of_memLp2 s.mem_h htest.mem_dt
    have hint2 : Integrable (fun p : Space × ℝ => s.q p.1 p.2 ⬝ᵥ timeAverage δ G p.1 p.2)
        (bodyMeasure Ω τ) := integrable_dotProduct_of_memLp s.mem_q htest.mem_grad
    have hint12 : Integrable (fun p : Space × ℝ =>
        s.h p.1 p.2 * (δ⁻¹ * (v p.1 p.2 - v p.1 (p.2 - δ))) +
        s.q p.1 p.2 ⬝ᵥ timeAverage δ G p.1 p.2) (bodyMeasure Ω τ) := hint1.add hint2
    have hint3 : Integrable (fun p : Space × ℝ => (s.J p.1 p.2 ⬝ᵥ s.E p.1 p.2) * timeAverage δ v p.1 p.2)
        (bodyMeasure Ω τ) := by
      have := integrable_mul_of_bounded htest.measurable.1
        (fun p => abs_timeAverage_le hv_bound hδ p.1 p.2) hJE_int
      exact this.congr (Eventually.of_forall fun p => mul_comm _ _)
    rw [integral_add hint12 hint3, integral_add hint1 hint2] at hen
    dsimp only [Θ]
    linarith
  -- Step 3: limit of Θ(δ_k) as δ_k → 0
  let L : ℝ :=
    ∫ p, s.q p.1 p.2 ⬝ᵥ G p.1 p.2 ∂bodyMeasure Ω τ +
    ∫ p, (s.J p.1 p.2 ⬝ᵥ s.E p.1 p.2) * v p.1 p.2 ∂bodyMeasure Ω τ +
    ∫ p, γ p.1 p.2 * s.j p.1 p.2 ∂surfaceMeasure Ω τ +
    ∫ p, v p.1 p.2 * s.f p.1 p.2 ∂bodyMeasure Ω τ
  have hΘ_lim : ∀ (δ : ℕ → ℝ), (∀ k, δ k ≠ 0) → Tendsto δ atTop (𝓝[≠] 0) →
      Tendsto (fun k => Θ (δ k)) atTop (𝓝 L) := by
    intro δ hδ_ne hδ
    have htG := tendsto_timeAverage s.τ_pos (volume.restrict Ω) (fun x t => (hper_v x t).2.1) hGm hG_mem hδ
    have htv := tendsto_timeAverage s.τ_pos (volume.restrict Ω) (fun x t => (hper_v x t).1) hvm hv_mem hδ
    have htγ := tendsto_timeAverage s.τ_pos (area.restrict (frontier Ω)) (fun x t => (hper_v x t).2.2) hγm hγ_mem hδ
    have hlim1 : Tendsto (fun k => ∫ p, s.q p.1 p.2 ⬝ᵥ timeAverage (δ k) G p.1 p.2 ∂bodyMeasure Ω τ)
        atTop (𝓝 (∫ p, s.q p.1 p.2 ⬝ᵥ G p.1 p.2 ∂bodyMeasure Ω τ)) :=
      tendsto_integral_dotProduct_of_tendsto_eLpNorm s.mem_q hG_mem
        (fun k => (htf (hδ_ne k)).mem_grad) htG
    have hlim2 : Tendsto (fun k => ∫ p, (s.J p.1 p.2 ⬝ᵥ s.E p.1 p.2) * timeAverage (δ k) v p.1 p.2 ∂bodyMeasure Ω τ)
        atTop (𝓝 (∫ p, (s.J p.1 p.2 ⬝ᵥ s.E p.1 p.2) * v p.1 p.2 ∂bodyMeasure Ω τ)) := by
      have h := tendsto_integral_mul_of_tendsto_eLpNorm hWmax_pos.le
        (fun k => (htf (hδ_ne k)).measurable.1) hvm
        (fun k p => abs_timeAverage_le hv_bound (hδ_ne k) p.1 p.2)
        (fun p => hv_bound p.1 p.2) hJE_int htv
      have h' := h.congr fun k => integral_congr_ae (Eventually.of_forall fun p => mul_comm _ _)
      have hlim_eq : ∫ p, v p.1 p.2 * (s.J p.1 p.2 ⬝ᵥ s.E p.1 p.2) ∂bodyMeasure Ω τ =
          ∫ p, (s.J p.1 p.2 ⬝ᵥ s.E p.1 p.2) * v p.1 p.2 ∂bodyMeasure Ω τ :=
        integral_congr_ae (Eventually.of_forall fun p => mul_comm _ _)
      rwa [hlim_eq] at h'
    have hlim3 : Tendsto (fun k => ∫ p, timeAverage (δ k) γ p.1 p.2 * s.j p.1 p.2 ∂surfaceMeasure Ω τ)
        atTop (𝓝 (∫ p, γ p.1 p.2 * s.j p.1 p.2 ∂surfaceMeasure Ω τ)) :=
      tendsto_integral_mul_of_tendsto_eLpNorm hWmax_pos.le
        (fun k => (htf (hδ_ne k)).measurable.2.2.2) hγm
        (fun k p => abs_timeAverage_le hγ_bound (hδ_ne k) p.1 p.2)
        (fun p => hγ_bound p.1 p.2) s.integrable_j htγ
    have hlim4 : Tendsto (fun k => ∫ p, timeAverage (δ k) v p.1 p.2 * s.f p.1 p.2 ∂bodyMeasure Ω τ)
        atTop (𝓝 (∫ p, v p.1 p.2 * s.f p.1 p.2 ∂bodyMeasure Ω τ)) :=
      tendsto_integral_mul_of_tendsto_eLpNorm hWmax_pos.le
        (fun k => (htf (hδ_ne k)).measurable.1) hvm
        (fun k p => abs_timeAverage_le hv_bound (hδ_ne k) p.1 p.2)
        (fun p => hv_bound p.1 p.2) s.integrable_f htv
    have hfun : (fun k => Θ (δ k)) = fun k =>
        ∫ p, s.q p.1 p.2 ⬝ᵥ timeAverage (δ k) G p.1 p.2 ∂bodyMeasure Ω τ +
        ∫ p, (s.J p.1 p.2 ⬝ᵥ s.E p.1 p.2) * timeAverage (δ k) v p.1 p.2 ∂bodyMeasure Ω τ +
        ∫ p, timeAverage (δ k) γ p.1 p.2 * s.j p.1 p.2 ∂surfaceMeasure Ω τ +
        ∫ p, timeAverage (δ k) v p.1 p.2 * s.f p.1 p.2 ∂bodyMeasure Ω τ :=
      funext fun k => hΘ_eq (hδ_ne k)
    rw [hfun]
    exact ((hlim1.add hlim2).add hlim3).add hlim4
  -- Step 4 & 5: H(x, η) and the sign of Θ(δ)
  let H : Space → ℝ → ℝ := fun x η => ∫ ζ in (0 : ℝ)..η, w (s.θ x ζ)
  have hH_cont : ∀ x, Continuous (H x) := fun x => by
    rw [Metric.continuous_iff]
    intro η ε hε
    refine ⟨ε / Wmax, div_pos hε hWmax_pos, fun η' hη' => ?_⟩
    rw [Real.dist_eq] at hη' ⊢
    have hφ : Continuous (fun ζ => w (s.θ x ζ)) := hw_cont.comp (s.θ_continuous x)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable (μ := volume) 0 η) (hφ.intervalIntegrable (μ := volume) η η')
    have hdiff : H x η' - H x η = ∫ ζ in η..η', w (s.θ x ζ) := by
      dsimp only [H]; linarith
    rw [hdiff]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := η) (b := η')
      (f := fun ζ => w (s.θ x ζ)) (C := Wmax)
      (fun ζ _ => by simpa [Real.norm_eq_abs] using hw_bound (s.θ x ζ))
    rw [Real.norm_eq_abs] at hbd
    have hmul : Wmax * |η' - η| < ε := by
      have := (lt_div_iff₀ hWmax_pos).mp hη'
      linarith [mul_comm Wmax |η' - η|]
    exact hbd.trans_lt hmul
  have hH_meas_x : ∀ η, Measurable (fun x => H x η) := fun η => by
    have hrm : ∀ n : ℕ, Measurable (fun x =>
        (η / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1), w (s.θ x (η * (k : ℝ) / ((n : ℝ) + 1)))) :=
      fun n => measurable_const.mul (Finset.measurable_sum _ fun k _ => hw_meas.comp (s.θ_measurable _))
    exact measurable_of_tendsto_metrizable hrm
      (tendsto_pi_nhds.mpr fun x => tendsto_riemannSum_intervalIntegral (hw_cont.comp (s.θ_continuous x)) η)
  have hH_meas : Measurable (fun p : Space × ℝ => H p.1 p.2) :=
    measurable_uncurry_of_continuous_of_measurable_aux hH_cont hH_meas_x
  have hHh_int : Integrable (fun p : Space × ℝ => H p.1 (s.h p.1 p.2)) (bodyMeasure Ω τ) := by
    have hm : Measurable (fun p : Space × ℝ => H p.1 (s.h p.1 p.2)) :=
      hH_meas.comp (measurable_fst.prodMk s.measurable_h)
    refine ((s.mem_h.integrable one_le_two).norm.const_mul Wmax).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s.h p.1 p.2)
      (f := fun ζ => w (s.θ p.1 ζ)) (C := Wmax)
      (fun ζ _ => by simpa [Real.norm_eq_abs] using hw_bound (s.θ p.1 ζ))
    simpa [H, Real.norm_eq_abs, sub_zero] using hbd
  have hI_nonneg : ∀ δ : ℝ, 0 ≤ ∫ p, v p.1 p.2 * (s.h p.1 (p.2 + δ) - s.h p.1 p.2) ∂bodyMeasure Ω τ := by
    intro δ
    have hHh_per : ∀ x t, H x (s.h x (t + τ)) = H x (s.h x t) := fun x t => by
      rw [(s.periodic x t).2.2.2.2.2.1]
    have hHh_shift_int := integrable_shift_time (F := fun p : Space × ℝ => H p.1 (s.h p.1 p.2))
      s.domain s.τ_pos hHh_per hHh_int δ
    have hHh_shift_eq := integral_shift_time (F := fun p : Space × ℝ => H p.1 (s.h p.1 p.2))
      s.domain s.τ_pos hHh_per hHh_int δ
    have hh_shift_mem : MemLp (fun p : Space × ℝ => s.h p.1 (p.2 + δ)) 2 (bodyMeasure Ω τ) :=
      memLp_shift_time (F := fun p : Space × ℝ => s.h p.1 p.2)
        s.domain s.τ_pos (fun x t => (s.periodic x t).2.2.2.2.2.1) s.mem_h δ
    have hh_diff_mem : MemLp (fun p : Space × ℝ => s.h p.1 (p.2 + δ) - s.h p.1 p.2) 2 (bodyMeasure Ω τ) :=
      hh_shift_mem.sub s.mem_h
    have hrhs_int : Integrable (fun p : Space × ℝ => v p.1 p.2 * (s.h p.1 (p.2 + δ) - s.h p.1 p.2))
        (bodyMeasure Ω τ) :=
      integrable_mul_of_memLp2 hv_mem hh_diff_mem
    have hHh_diff_int : Integrable (fun p : Space × ℝ =>
        H p.1 (s.h p.1 (p.2 + δ)) - H p.1 (s.h p.1 p.2)) (bodyMeasure Ω τ) :=
      hHh_shift_int.sub hHh_int
    have hae : (fun p : Space × ℝ => H p.1 (s.h p.1 (p.2 + δ)) - H p.1 (s.h p.1 p.2)) ≤ᵐ[bodyMeasure Ω τ]
        fun p => v p.1 p.2 * (s.h p.1 (p.2 + δ) - s.h p.1 p.2) := by
      filter_upwards [ae_mem_domain_bodyMeasure s.domain τ] with p hp
      have hφ_cont : Continuous (fun ζ => w (s.θ p.1 ζ)) := hw_cont.comp (s.θ_continuous p.1)
      have hφ_anti : Antitone (fun ζ => w (s.θ p.1 ζ)) := fun a b hab =>
        hw_anti' (s.θ_monotone p.1 hab)
      have hineq := antideriv_sub_le hφ_cont hφ_anti (s.h p.1 p.2) (s.h p.1 (p.2 + δ))
      have hval : w (s.θ p.1 (s.h p.1 p.2)) = v p.1 p.2 := by
        rw [← s.storage p.1 hp p.2, hv_eq]
      rw [hval] at hineq
      exact hineq
    have hmono := integral_mono_ae hHh_diff_int hrhs_int hae
    rw [integral_sub hHh_shift_int hHh_int, hHh_shift_eq, sub_self] at hmono
    exact hmono
  have hΘ_rewrite : ∀ {δ : ℝ}, δ ≠ 0 →
      Θ δ = δ⁻¹ * ∫ p, v p.1 p.2 * (s.h p.1 (p.2 + δ) - s.h p.1 p.2) ∂bodyMeasure Ω τ := by
    intro δ _
    have hv_shift_mem : MemLp (fun p : Space × ℝ => v p.1 (p.2 + (-δ))) 2 (bodyMeasure Ω τ) :=
      memLp_shift_time (F := fun p : Space × ℝ => v p.1 p.2)
        s.domain s.τ_pos (fun x t => (hper_v x t).1) hv_mem (-δ)
    have hh_shift_mem : MemLp (fun p : Space × ℝ => s.h p.1 (p.2 + δ)) 2 (bodyMeasure Ω τ) :=
      memLp_shift_time (F := fun p : Space × ℝ => s.h p.1 p.2)
        s.domain s.τ_pos (fun x t => (s.periodic x t).2.2.2.2.2.1) s.mem_h δ
    have hhv_int : Integrable (fun p : Space × ℝ => s.h p.1 p.2 * v p.1 p.2) (bodyMeasure Ω τ) :=
      integrable_mul_of_memLp2 s.mem_h hv_mem
    have hhv_sub_int : Integrable (fun p : Space × ℝ => s.h p.1 p.2 * v p.1 (p.2 - δ)) (bodyMeasure Ω τ) := by
      simpa only [sub_eq_add_neg] using integrable_mul_of_memLp2 s.mem_h hv_shift_mem
    have hhv_add_int : Integrable (fun p : Space × ℝ => s.h p.1 (p.2 + δ) * v p.1 p.2) (bodyMeasure Ω τ) :=
      integrable_mul_of_memLp2 hh_shift_mem hv_mem
    have hshift : ∫ p, s.h p.1 p.2 * v p.1 (p.2 - δ) ∂bodyMeasure Ω τ =
        ∫ p, s.h p.1 (p.2 + δ) * v p.1 p.2 ∂bodyMeasure Ω τ := by
      have hper_hv : ∀ x t, s.h x (t + τ) * v x ((t + τ) - δ) = s.h x t * v x (t - δ) := fun x t => by
        rw [(s.periodic x t).2.2.2.2.2.1, show (t + τ) - δ = (t - δ) + τ by ring, (hper_v x (t - δ)).1]
      have h := (integral_shift_time (F := fun p : Space × ℝ => s.h p.1 p.2 * v p.1 (p.2 - δ))
        s.domain s.τ_pos hper_hv hhv_sub_int δ).symm
      simpa only [add_sub_cancel_right] using h
    have h1 : (fun p : Space × ℝ => s.h p.1 p.2 * (δ⁻¹ * (v p.1 p.2 - v p.1 (p.2 - δ)))) =
        fun p => δ⁻¹ * (s.h p.1 p.2 * v p.1 p.2 - s.h p.1 p.2 * v p.1 (p.2 - δ)) := by
      ext p; ring
    have h2 : (fun p : Space × ℝ => v p.1 p.2 * (s.h p.1 (p.2 + δ) - s.h p.1 p.2)) =
        fun p => s.h p.1 (p.2 + δ) * v p.1 p.2 - s.h p.1 p.2 * v p.1 p.2 := by
      ext p; ring
    dsimp only [Θ]
    rw [h1, integral_const_mul, integral_sub hhv_int hhv_sub_int, hshift,
      h2, integral_sub hhv_add_int hhv_int]
    ring
  have hL_nonneg : 0 ≤ L := by
    let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have hδ_pos : ∀ k, 0 < δ k := fun k => by positivity
    have hδ_lim : Tendsto δ atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun k => (hδ_pos k).ne')
    refine ge_of_tendsto' (hΘ_lim δ (fun k => (hδ_pos k).ne') hδ_lim) fun k => ?_
    rw [hΘ_rewrite (hδ_pos k).ne']
    exact mul_nonneg (inv_nonneg.mpr (hδ_pos k).le) (hI_nonneg (δ k))
  have hL_nonpos : L ≤ 0 := by
    let δ : ℕ → ℝ := fun k => -(1 / ((k : ℝ) + 1))
    have hδ_neg : ∀ k, δ k < 0 := fun k => by
      dsimp only [δ]; exact neg_lt_zero.mpr (by positivity)
    have hδ_lim : Tendsto δ atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
          rw [neg_zero] at h0
          exact h0)
        (Eventually.of_forall fun k => (hδ_neg k).ne)
    refine le_of_tendsto' (hΘ_lim δ (fun k => (hδ_neg k).ne) hδ_lim) fun k => ?_
    rw [hΘ_rewrite (hδ_neg k).ne]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (hδ_neg k).le) (hI_nonneg (δ k))
  have hL_zero : L = 0 := le_antisymm hL_nonpos hL_nonneg
  -- Step 6: rewrite using the transport law and Coeffs.M
  have hqG_int : Integrable (fun p : Space × ℝ => s.q p.1 p.2 ⬝ᵥ G p.1 p.2) (bodyMeasure Ω τ) :=
    integrable_dotProduct_of_memLp s.mem_q hG_mem
  have hJEv_int : Integrable (fun p : Space × ℝ => (s.J p.1 p.2 ⬝ᵥ s.E p.1 p.2) * v p.1 p.2) (bodyMeasure Ω τ) := by
    have := integrable_mul_of_bounded hvm (fun p => hv_bound p.1 p.2) hJE_int
    exact this.congr (Eventually.of_forall fun p => mul_comm _ _)
  have hsum_eq :
      ∫ p, s.q p.1 p.2 ⬝ᵥ G p.1 p.2 ∂bodyMeasure Ω τ +
        ∫ p, (s.J p.1 p.2 ⬝ᵥ s.E p.1 p.2) * v p.1 p.2 ∂bodyMeasure Ω τ =
      ∫ p, wr r T0 (s.T p.1 p.2) * (mat (s.entry p.1 p.2) (s.T p.1 p.2)).M
        (s.T p.1 p.2) (r (s.T p.1 p.2)) (s.J p.1 p.2) (s.g p.1 p.2) ∂bodyMeasure Ω τ := by
    rw [← integral_add hqG_int hJEv_int]
    refine integral_congr_ae ?_
    filter_upwards [s.transport] with p hp
    have hG_simp : G p.1 p.2 = (r (s.T p.1 p.2) * wr r T0 (s.T p.1 p.2) / s.T p.1 p.2) • s.g p.1 p.2 := by
      simp only [G, ψ, w, clamp_eq_self (s.T_mem p.1 p.2), neg_smul, smul_neg, neg_neg]
    rw [hG_simp, dotProduct_smul, smul_eq_mul, hp.1, hp.2]
    simp only [v, Coeffs.M]
    ring
  dsimp only [v] at hsum_eq
  dsimp only [L, γ, v] at hL_zero
  linarith

/-- The loss formula and the law for weak periodic states. -/
theorem prove_weak (s : WeakPeriodicState mat Tmin Tmax τ Ω) (hpos : 0 < Tmin) {r lam : ℝ → ℝ} (hr : Measurable r) (hrb : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |r T| ≤ C)
    (hr0 : ∀ T ∈ Icc Tmin Tmax, 0 ≤ r T) (hlam : Measurable lam) (hlamb : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |lam T| ≤ C)
    (hadm : ∀ T ∈ Icc Tmin Tmax, Admissible mat T (r T) (lam T)) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) :
    s.exchange.weighted (wr r T0) = -∫ p, s.loss r lam T0 p.1 p.2 ∂bodyMeasure Ω τ ∧ s.exchange.weighted (wr r T0) ≤ 0 := by
  have hlt : Tmin ≤ Tmax := hT0.1.trans hT0.2
  have hgr : GoodRatio Tmin Tmax r := ⟨hr, hrb, hr0⟩
  haveI := isFiniteMeasure_restrict_domain s.domain
  haveI := isFiniteMeasure_restrict_Ioc τ
  haveI := isFiniteMeasure_restrict_frontier s.domain
  haveI := isFiniteMeasure_bodyMeasure s.domain τ
  haveI := isFiniteMeasure_surfaceMeasure s.domain τ
  obtain ⟨Kw, hw_lip⟩ := hgr.wr_lipschitz hpos hT0
  have hw_anti := hgr.wr_antitone hpos hT0
  let w : ℝ → ℝ := fun t => wr r T0 (clamp Tmin Tmax t)
  let Wmax : ℝ := wr r T0 Tmin
  have hWmax_pos : 0 < Wmax := wr_pos r T0 Tmin
  have hw_cont : Continuous w :=
    hw_lip.continuousOn.comp_continuous (clamp_continuous Tmin Tmax) (clamp_mem hlt)
  have hw_meas : Measurable w := hw_cont.measurable
  have hw_bound : ∀ t, |w t| ≤ Wmax := fun t => by
    rw [abs_of_pos (wr_pos r T0 _)]
    exact hw_anti (left_mem_Icc.mpr hlt) (clamp_mem hlt t) (clamp_mem hlt t).1
  -- Step 1: evaluate s.exchange.weighted (wr r T0) using weighted_ofDensity
  have hweight_eq : s.exchange.weighted (wr r T0) = s.exchange.weighted w := by
    have hae : ∀ (μ' : Measure (Space × ℝ)),
        ∀ᵐ T ∂(μ'.map fun p => s.Tb p.1 p.2), wr r T0 T = w T := by
      intro μ'
      have hnull : (μ'.map fun p => s.Tb p.1 p.2) (Icc Tmin Tmax)ᶜ = 0 := by
        rw [Measure.map_apply s.measurable_Tb measurableSet_Icc.compl]
        have hemp : (fun p : Space × ℝ => s.Tb p.1 p.2) ⁻¹' (Icc Tmin Tmax)ᶜ = ∅ := by
          ext p; simp [s.Tb_mem p.1 p.2]
        rw [hemp, measure_empty]
      have hmem : ∀ᵐ T ∂(μ'.map fun p => s.Tb p.1 p.2), T ∈ Icc Tmin Tmax := by
        rwa [ae_iff]
      exact hmem.mono fun T hT => by simp [w, clamp_eq_self hT]
    simp only [HeatExchange.weighted, WeakPeriodicState.exchange, HeatExchange.ofDensity]
    rw [integral_congr_ae (hae _), integral_congr_ae (hae _)]
  have hsurf : s.exchange.weighted (wr r T0) =
      ∫ p, wr r T0 (s.Tb p.1 p.2) * s.j p.1 p.2 ∂surfaceMeasure Ω τ := by
    rw [hweight_eq, WeakPeriodicState.exchange,
      HeatExchange.weighted_ofDensity s.measurable_Tb s.integrable_j hw_meas
        (fun p => hw_bound (s.Tb p.1 p.2))]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp [w, clamp_eq_self (s.Tb_mem p.1 p.2)]
  -- Step 2: apply WeakBody.balance with f = 0
  have hbal := s.toWeakBody.balance hpos hgr hT0
  have hf0 : ∫ p, wr r T0 (s.T p.1 p.2) * s.f p.1 p.2 ∂bodyMeasure Ω τ = 0 := by
    have : (fun p : Space × ℝ => wr r T0 (s.T p.1 p.2) * s.f p.1 p.2) = fun _ => 0 := by
      ext p; simp [s.no_supply p.1 p.2]
    rw [this, integral_zero]
  rw [hf0, add_zero, ← hsurf] at hbal
  -- Step 3: construct Lipschitz Λ with Λ' = w * lam a.e. using GoodRatio.wr_deriv
  obtain ⟨Clam, hClam⟩ := hlamb
  have hClam_nn : 0 ≤ Clam := (abs_nonneg (lam T0)).trans (hClam T0 hT0)
  let φ : ℝ → ℝ := fun t => w t * lam t
  let Cφ : ℝ := Wmax * Clam
  have hCφ_nn : 0 ≤ Cφ := mul_nonneg hWmax_pos.le hClam_nn
  have hφ_meas : Measurable φ := hw_meas.mul hlam
  have hφ_bound : ∀ t ∈ Icc Tmin Tmax, |φ t| ≤ Cφ := fun t ht => by
    simp only [φ, abs_mul]
    exact mul_le_mul (hw_bound t) (hClam t ht) (abs_nonneg _) hWmax_pos.le
  let r' : ℝ → ℝ := fun t => t * (φ t + Cφ)
  have hr' : GoodRatio Tmin Tmax r' := by
    refine ⟨measurable_id.mul (hφ_meas.add measurable_const), ⟨Tmax * (2 * Cφ), ?_⟩, ?_⟩
    · intro t ht
      have ht_pos : 0 < t := hpos.trans_le ht.1
      simp only [r', abs_mul, abs_of_pos ht_pos]
      have h1 : |φ t + Cφ| ≤ 2 * Cφ := by
        calc |φ t + Cφ| ≤ |φ t| + |Cφ| := abs_add_le _ _
          _ ≤ Cφ + Cφ := add_le_add (hφ_bound t ht) (abs_of_nonneg hCφ_nn).le
          _ = 2 * Cφ := by ring
      exact mul_le_mul ht.2 h1 (abs_nonneg _) (hpos.le.trans hlt)
    · intro t ht
      exact mul_nonneg (hpos.le.trans ht.1) (by linarith [(abs_le.mp (hφ_bound t ht)).1])
  let Λ : ℝ → ℝ := fun t => -Real.log (wr r' Tmin t) - Cφ * (t - Tmin)
  let KΛ : NNReal := ⟨3 * Cφ, by positivity⟩
  have hΛ_lip : LipschitzOnWith KΛ Λ (Icc Tmin Tmax) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro a ha b hb
    rw [Real.dist_eq, Real.dist_eq]
    have hlog : ∀ t, -Real.log (wr r' Tmin t) = ∫ u in Tmin..t, r' u / u := fun t => by
      simp [wr, Real.log_exp]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hr'.intervalIntegrable hpos (left_mem_Icc.mpr hlt) ha)
      (hr'.intervalIntegrable hpos ha hb)
    have hdiff : Λ b - Λ a = (∫ u in a..b, r' u / u) - Cφ * (b - a) := by
      simp only [Λ, hlog]; linarith
    have hint : |∫ u in a..b, r' u / u| ≤ (2 * Cφ) * |b - a| := by
      have hbd : ∀ u ∈ uIoc a b, ‖r' u / u‖ ≤ 2 * Cφ := by
        intro u hu
        have hu_mem : u ∈ Icc Tmin Tmax := uIcc_subset_Icc ha hb (uIoc_subset_uIcc hu)
        have hu_pos : 0 < u := hpos.trans_le hu_mem.1
        have heq : r' u / u = φ u + Cφ := by
          simp only [r']; exact mul_div_cancel_left₀ _ hu_pos.ne'
        rw [heq, Real.norm_eq_abs]
        calc |φ u + Cφ| ≤ |φ u| + |Cφ| := abs_add_le _ _
          _ ≤ Cφ + Cφ := add_le_add (hφ_bound u hu_mem) (abs_of_nonneg hCφ_nn).le
          _ = 2 * Cφ := by ring
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have habs : |Λ a - Λ b| = |Λ b - Λ a| := abs_sub_comm _ _
    rw [habs, hdiff]
    calc |(∫ u in a..b, r' u / u) - Cφ * (b - a)|
        ≤ |∫ u in a..b, r' u / u| + |Cφ * (b - a)| := abs_sub _ _
      _ ≤ (2 * Cφ) * |b - a| + Cφ * |b - a| := by
          rw [abs_mul, abs_of_nonneg hCφ_nn]; exact add_le_add hint le_rfl
      _ = (KΛ : ℝ) * |a - b| := by
          rw [abs_sub_comm b a]
          change 2 * Cφ * |a - b| + Cφ * |a - b| = 3 * Cφ * |a - b|
          ring
  have hΛ_deriv : ∀ᵐ t ∂volume.restrict (Icc Tmin Tmax), HasDerivAt Λ (φ t) t := by
    filter_upwards [hr'.wr_deriv hpos (left_mem_Icc.mpr hlt), ae_restrict_mem measurableSet_Icc] with t hd ht
    have h1 := (hd.log (wr_pos r' Tmin t).ne').neg
    have h2 := ((hasDerivAt_id t).sub_const Tmin).const_mul Cφ
    have ht_ne : t ≠ 0 := (hpos.trans_le ht.1).ne'
    have hw_ne : wr r' Tmin t ≠ 0 := (wr_pos r' Tmin t).ne'
    refine (h1.sub h2).congr_deriv ?_
    change -(-(t * (φ t + Cφ) * wr r' Tmin t / t) / wr r' Tmin t) - Cφ * 1 = φ t
    field_simp
    ring
  -- Step 4: apply prove_chain and no_net_current
  let GΛ : Space → ℝ → Vec := fun x t => φ (s.T x t) • (-s.g x t)
  have hGΛm : Measurable (fun p : Space × ℝ => GΛ p.1 p.2) :=
    (hφ_meas.comp s.measurable_T).smul s.measurable_g.neg
  have hGΛ_mem : MemLp (fun p : Space × ℝ => GΛ p.1 p.2) 2 (bodyMeasure Ω τ) := by
    refine (s.mem_g.const_smul Cφ).mono hGΛm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    change ‖φ (s.T p.1 p.2) • (-s.g p.1 p.2)‖ ≤ ‖Cφ • s.g p.1 p.2‖
    rw [norm_smul, norm_neg, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hCφ_nn]
    exact mul_le_mul_of_nonneg_right (hφ_bound _ (s.T_mem p.1 p.2)) (norm_nonneg (s.g p.1 p.2))
  have hweak_Λ : ∀ᵐ t ∂volume.restrict (Ioc 0 τ),
      HasWeakGrad Ω (fun x => Λ (s.T x t)) (fun x => GΛ x t) := by
    filter_upwards [ae_restrict_of_ae s.weak_grad, ae_restrict_of_ae (memLp_g_ae_time s.toWeakBody)]
      with t hwt hgt
    have hT_memLp : MemLp (fun x => s.T x t) 2 (volume.restrict Ω) :=
      MemLp.of_bound (s.measurable_T.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (max |Tmin| |Tmax|) (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          have hmem := s.T_mem x t
          exact abs_le.mpr ⟨by linarith [neg_abs_le Tmin, le_max_left |Tmin| |Tmax|, hmem.1],
            by linarith [le_abs_self Tmax, le_max_right |Tmin| |Tmax|, hmem.2]⟩)
    exact (prove_chain s.domain.isOpen s.domain.isBounded hlt ⟨hT_memLp, hgt.neg, hwt⟩
      (Eventually.of_forall fun x => s.T_mem x t) hΛ_lip hφ_meas hφ_bound hΛ_deriv).weak
  have hcur : ∫ p, s.J p.1 p.2 ⬝ᵥ GΛ p.1 p.2 ∂bodyMeasure Ω τ = 0 :=
    s.no_net_current KΛ Λ hΛ_lip GΛ hGΛm hGΛ_mem hweak_Λ
  have hlam_zero : ∫ p, wr r T0 (s.T p.1 p.2) * (lam (s.T p.1 p.2) * (s.J p.1 p.2 ⬝ᵥ s.g p.1 p.2))
      ∂bodyMeasure Ω τ = 0 := by
    have hpt : (fun p : Space × ℝ => s.J p.1 p.2 ⬝ᵥ GΛ p.1 p.2) =
        fun p => -(wr r T0 (s.T p.1 p.2) * (lam (s.T p.1 p.2) * (s.J p.1 p.2 ⬝ᵥ s.g p.1 p.2))) := by
      ext p
      simp only [GΛ, φ, w, clamp_eq_self (s.T_mem p.1 p.2), dotProduct_smul, dotProduct_neg, smul_eq_mul]
      ring
    rw [hpt, integral_neg] at hcur
    linarith
  -- Step 5: combine into the loss formula and conclude ≤ 0
  have hlam_int : Integrable (fun p : Space × ℝ =>
      wr r T0 (s.T p.1 p.2) * (lam (s.T p.1 p.2) * (s.J p.1 p.2 ⬝ᵥ s.g p.1 p.2))) (bodyMeasure Ω τ) := by
    refine (integrable_dotProduct_of_memLp s.mem_J hGΛ_mem).neg.congr (Eventually.of_forall fun p => ?_)
    dsimp only [Pi.neg_apply]
    simp only [GΛ, φ, w, clamp_eq_self (s.T_mem p.1 p.2), dotProduct_smul, dotProduct_neg, smul_eq_mul]
    ring
  have hM_int : Integrable (fun p : Space × ℝ =>
      wr r T0 (s.T p.1 p.2) * (mat (s.entry p.1 p.2) (s.T p.1 p.2)).M
        (s.T p.1 p.2) (r (s.T p.1 p.2)) (s.J p.1 p.2) (s.g p.1 p.2)) (bodyMeasure Ω τ) := by
    obtain ⟨Cr, hCr⟩ := hrb
    have hCr_nn : 0 ≤ Cr := (abs_nonneg (r T0)).trans (hCr T0 hT0)
    let ψ : ℝ → ℝ := fun t => -(r t * w t / t)
    let Cψ : ℝ := Cr * Wmax / Tmin
    have hCψ_nn : 0 ≤ Cψ := by positivity
    have hψ_meas : Measurable ψ := ((hr.mul hw_meas).div measurable_id).neg
    have hψ_bound : ∀ t ∈ Icc Tmin Tmax, |ψ t| ≤ Cψ := fun t ht => by
      have ht_pos : 0 < t := hpos.trans_le ht.1
      simp only [ψ, abs_neg, abs_div, abs_mul, abs_of_pos ht_pos]
      calc |r t| * |w t| / t
          ≤ (Cr * Wmax) / t := div_le_div_of_nonneg_right
            (mul_le_mul (hCr t ht) (hw_bound t) (abs_nonneg _) hCr_nn) ht_pos.le
        _ ≤ (Cr * Wmax) / Tmin := div_le_div_of_nonneg_left (by positivity) hpos ht.1
    let G : Space → ℝ → Vec := fun x t => ψ (s.T x t) • (-s.g x t)
    have hG_mem : MemLp (fun p : Space × ℝ => G p.1 p.2) 2 (bodyMeasure Ω τ) := by
      refine (s.mem_g.const_smul Cψ).mono ((hψ_meas.comp s.measurable_T).smul s.measurable_g.neg).aestronglyMeasurable
        (Eventually.of_forall fun p => ?_)
      change ‖ψ (s.T p.1 p.2) • (-s.g p.1 p.2)‖ ≤ ‖Cψ • s.g p.1 p.2‖
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hCψ_nn, show ‖-s.g p.1 p.2‖ = ‖s.g p.1 p.2‖ from norm_neg _]
      exact mul_le_mul_of_nonneg_right (hψ_bound _ (s.T_mem p.1 p.2)) (norm_nonneg (s.g p.1 p.2))
    have h1 := integrable_dotProduct_of_memLp s.mem_q hG_mem
    have h2 : Integrable (fun p : Space × ℝ => (s.J p.1 p.2 ⬝ᵥ s.E p.1 p.2) * wr r T0 (s.T p.1 p.2))
        (bodyMeasure Ω τ) := by
      have hvm : Measurable (fun p : Space × ℝ => wr r T0 (s.T p.1 p.2)) := by
        have : (fun p : Space × ℝ => wr r T0 (s.T p.1 p.2)) = fun p => w (s.T p.1 p.2) :=
          funext fun p => by simp [w, clamp_eq_self (s.T_mem p.1 p.2)]
        rw [this]; exact hw_meas.comp s.measurable_T
      have := integrable_mul_of_bounded hvm (fun p => by
        simpa [w, clamp_eq_self (s.T_mem p.1 p.2)] using hw_bound (s.T p.1 p.2))
        (integrable_dotProduct_of_memLp s.mem_J s.mem_E)
      exact this.congr (Eventually.of_forall fun p => mul_comm _ _)
    refine (h1.add h2).congr ?_
    filter_upwards [s.transport] with p hp
    dsimp only [Pi.add_apply]
    have hG_simp : G p.1 p.2 = (r (s.T p.1 p.2) * wr r T0 (s.T p.1 p.2) / s.T p.1 p.2) • s.g p.1 p.2 := by
      simp only [G, ψ, w, clamp_eq_self (s.T_mem p.1 p.2), neg_smul, smul_neg, neg_neg]
    rw [hG_simp, dotProduct_smul, smul_eq_mul, hp.1, hp.2]
    simp only [Coeffs.M]
    ring
  have hloss_eq : s.exchange.weighted (wr r T0) = -∫ p, s.loss r lam T0 p.1 p.2 ∂bodyMeasure Ω τ := by
    have hsplit : (fun p : Space × ℝ => s.loss r lam T0 p.1 p.2) = fun p =>
        wr r T0 (s.T p.1 p.2) * (mat (s.entry p.1 p.2) (s.T p.1 p.2)).M
          (s.T p.1 p.2) (r (s.T p.1 p.2)) (s.J p.1 p.2) (s.g p.1 p.2) +
        wr r T0 (s.T p.1 p.2) * (lam (s.T p.1 p.2) * (s.J p.1 p.2 ⬝ᵥ s.g p.1 p.2)) := by
      ext p; simp only [WeakBody.loss]; ring
    rw [hsplit, integral_add hM_int hlam_int, hlam_zero, add_zero]
    exact hbal
  refine ⟨hloss_eq, ?_⟩
  rw [hloss_eq]
  have hnn : 0 ≤ ∫ p, s.loss r lam T0 p.1 p.2 ∂bodyMeasure Ω τ :=
    integral_nonneg fun p => mul_nonneg (wr_pos r T0 (s.T p.1 p.2)).le
      (hadm (s.T p.1 p.2) (s.T_mem p.1 p.2) (s.entry p.1 p.2) (s.J p.1 p.2) (s.g p.1 p.2))
  linarith

end MaterialSecondLaw
