/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.MovingTest

/-! # Smooth functions of the temperature on a moving body, approximated by Lipschitz functions -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

open scoped ENNReal NNReal ContDiff

namespace MaterialSecondLaw

namespace Moving

theorem eLpNorm_two_eq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] (μ : Measure X) {f : X → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]

/-- Bounded factors that tend to zero almost everywhere make a function of `L²` tend to zero. -/
theorem tendsto_smul_L2 {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {a : ℕ → X → ℝ} {g : X → E}
    (ha : ∀ k, AEStronglyMeasurable (a k) μ) (hg : MemLp g 2 μ) {C : ℝ} (hC : ∀ k x, |a k x| ≤ C) (h : ∀ᵐ x ∂μ, Tendsto (fun k => a k x) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => a k x • g x) 2 μ) atTop (𝓝 0) := by
  have hm : ∀ k, AEStronglyMeasurable (fun x => a k x • g x) μ := fun k => (ha k).smul hg.aestronglyMeasurable
  have h1 : Tendsto (fun k => ∫⁻ x, ‖a k x • g x‖ₑ ^ 2 ∂μ) atTop (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ENNReal.ofReal C ^ 2 * ‖g x‖ₑ ^ 2) (fun k => (hm k).enorm.pow_const 2) (fun k => ae_of_all _ fun x => ?_) ?_ ?_
    · show ‖a k x • g x‖ₑ ^ 2 ≤ ENNReal.ofReal C ^ 2 * ‖g x‖ₑ ^ 2
      rw [enorm_smul, mul_pow]
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hC k x)
    · rw [lintegral_const_mul'' _ (hg.aestronglyMeasurable.enorm.pow_const 2), ← eLpNorm_two_sq μ hg.aestronglyMeasurable]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top hg.eLpNorm_ne_top)
    · filter_upwards [h] with x hx
      have h2 : Tendsto (fun k => a k x • g x) atTop (𝓝 0) := by simpa using hx.smul_const (g x)
      have h3 : Tendsto (fun k => ‖a k x • g x‖ₑ) atTop (𝓝 0) := by simpa using h2.enorm
      have h4 := ((ENNReal.continuous_pow 2).tendsto 0).comp h3
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h4
      exact h4
  rw [lintegral_zero] at h1
  have h7 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp h1
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h7
  exact h7.congr fun k => (eLpNorm_two_eq μ (hm k)).symm

theorem eLpNorm_tri {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X} (f g h : X → E) :
    eLpNorm (fun x => f x - h x) 2 μ ≤ eLpNorm (fun x => f x - g x) 2 μ + eLpNorm (fun x => g x - h x) 2 μ := by
  have e : (fun x => f x - h x) = (fun x => f x - g x) + fun x => g x - h x := by
    funext x
    show f x - h x = f x - g x + (g x - h x)
    abel
  rw [e]
  exact eLpNorm_add_le (by norm_num)

theorem eLpNorm_symm {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X} (f g : X → E) :
    eLpNorm (fun x => f x - g x) 2 μ = eLpNorm (fun x => g x - f x) 2 μ := eLpNorm_sub_comm f g 2 μ

theorem tendsto_zero_of_le {a b : ℕ → ℝ≥0∞} (hb : Tendsto b atTop (𝓝 0)) (h : ∀ k, a k ≤ b k) : Tendsto a atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => zero_le) h

theorem tendsto_const_mul_zero {b : ℕ → ℝ≥0∞} (hb : Tendsto b atTop (𝓝 0)) {K : ℝ≥0∞} (hK : K ≠ ⊤) : Tendsto (fun k => K * b k) atTop (𝓝 0) := by
  have := ENNReal.Tendsto.const_mul (a := K) hb (Or.inr hK)
  rwa [mul_zero] at this

/-- Functions that approximate a function on a moving body: continuous, bounded, periodic, and Lipschitz in space. -/
structure Nice (τ : ℝ) (B : ℝ) (F : Space → ℝ → ℝ) : Prop where
  cont : Continuous fun p : Space × ℝ => F p.1 p.2
  lip : ∃ L : ℝ≥0, ∀ t, LipschitzWith L fun x => F x t
  bound : ∀ x t, |F x t| ≤ B
  per : ∀ x t, F x (t + τ) = F x t

end Moving

open Moving

namespace Motion

variable {τ : ℝ} (M : Motion τ)

/-- Smooth functions of a function with a trace have a trace. The approximations are bounded. -/
theorem compose_trace {w ψ : ℝ → ℝ} (hw : ∀ x, HasDerivAt w (ψ x) x) (hψ : Continuous ψ) {B C : ℝ} (hψC : ∀ x, |ψ x| ≤ C) (hwB : ∀ x, |w x| ≤ B)
    {T Tb : Space → ℝ → ℝ} {g : Space → ℝ → Vec} (hTm : Measurable fun p : Space × ℝ => T p.1 p.2) (hgm : Measurable fun p : Space × ℝ => g p.1 p.2)
    (hTbm : Measurable fun p : Space × ℝ => Tb p.1 p.2) (hgL : MemLp (fun p : Space × ℝ => M.mpull g p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ))
    (htr : M.IsTrace T g Tb) :
    ∃ F : ℕ → Space → ℝ → ℝ, (∀ k, Nice τ B (F k)) ∧
      Tendsto (fun k => eLpNorm (fun p : Space × ℝ => M.mpull (F k) p.1 p.2 - M.mpull (fun x t => w (T x t)) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun p : Space × ℝ => M.mpull (gradx (F k)) p.1 p.2 - M.mpull (fun x t => ψ (T x t) • g x t) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun p : Space × ℝ => M.mpull (F k) p.1 p.2 - M.mpull (fun x t => w (Tb x t)) p.1 p.2) 2 (surfaceMeasure (M.Ω 0) τ)) atTop (𝓝 0) := by
  obtain ⟨φ, H, hφ, h1, h2, h3⟩ := htr
  obtain ⟨c, hgood⟩ := M.good_area
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hψC 0)
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun x => (hw x).continuousAt
  have hwL : LipschitzWith ⟨C, hC0⟩ w := by
    refine lipschitzWith_of_nnnorm_deriv_le (fun x => (hw x).differentiableAt) fun x => ?_
    rw [(hw x).deriv]
    exact hψC x
  have hwL' : ∀ a b, |w a - w b| ≤ C * |a - b| := fun a b => by
    have := hwL.dist_le_mul a b
    rwa [Real.dist_eq, Real.dist_eq] at this
  have hbody : ∀ (F : Type) (f : Space → ℝ → F), ∀ᵐ p ∂bodyMeasure (M.Ω 0) τ, M.pull f p.1 p.2 = M.mpull f p.1 p.2 := fun F f => M.good_volume.pull_ae M _ f
  have hsurf : ∀ (F : Type) (f : Space → ℝ → F), ∀ᵐ p ∂surfaceMeasure (M.Ω 0) τ, M.pull f p.1 p.2 = M.mpull f p.1 p.2 := fun F f => hgood.pull_ae M _ f
  have h1' : Tendsto (fun k => eLpNorm (fun p : Space × ℝ => M.mpull (φ k) p.1 p.2 - M.mpull T p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ)) atTop (𝓝 0) := by
    refine h1.congr fun k => eLpNorm_congr_ae ?_
    filter_upwards [hbody _ (φ k), hbody _ T] with p e1 e2
    rw [e1, e2]
  have h2' : Tendsto (fun k => eLpNorm (fun p : Space × ℝ => M.mpull (H k) p.1 p.2 - M.mpull g p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ)) atTop (𝓝 0) := by
    refine h2.congr fun k => eLpNorm_congr_ae ?_
    filter_upwards [hbody _ (H k), hbody _ g] with p e1 e2
    rw [e1, e2]
  have h3' : Tendsto (fun k => eLpNorm (fun p : Space × ℝ => M.mpull (φ k) p.1 p.2 - M.mpull Tb p.1 p.2) 2 (surfaceMeasure (M.Ω 0) τ)) atTop (𝓝 0) := by
    refine h3.congr fun k => eLpNorm_congr_ae ?_
    filter_upwards [hsurf _ (φ k), hsurf _ Tb] with p e1 e2
    rw [e1, e2]
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) h1').exists_seq_tendsto_ae
  have hns' := hns.tendsto_atTop
  have hφm : ∀ k, Measurable fun p : Space × ℝ => M.mpull (φ k) p.1 p.2 := fun k => M.measurable_mpull (hφ k).1.measurable
  have hHm : ∀ k, Measurable fun p : Space × ℝ => M.mpull (H k) p.1 p.2 := fun k => M.measurable_mpull (hφ k).2.2.1
  have hTm' : Measurable fun p : Space × ℝ => M.mpull T p.1 p.2 := M.measurable_mpull hTm
  have hgm' : Measurable fun p : Space × ℝ => M.mpull g p.1 p.2 := M.measurable_mpull hgm
  have hTbm' : Measurable fun p : Space × ℝ => M.mpull Tb p.1 p.2 := M.measurable_mpull hTbm
  have hnice : ∀ k, Nice τ B fun x t => w (φ k x t) := by
    intro k
    obtain ⟨L, hL⟩ := (hφ k).2.1
    exact ⟨hwc.comp (hφ k).1, ⟨_, fun t => hwL.comp (hL t)⟩, fun x t => hwB _, fun x t => by rw [((hφ k).2.2.2.2 x t).1]⟩
  refine ⟨fun k x t => w (φ (ns k) x t), fun k => hnice _, ?_, ?_, ?_⟩
  · refine tendsto_zero_of_le (tendsto_const_mul_zero (h1'.comp hns') (K := ENNReal.ofReal C) ENNReal.ofReal_ne_top) fun k => ?_
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (((hwc.measurable.comp (hφm _)).sub (hwc.measurable.comp hTm')).aestronglyMeasurable) (ae_of_all _ fun p => hwL' _ _) 2
  · have hgrad : ∀ k, ∀ᵐ p ∂bodyMeasure (M.Ω 0) τ, M.mpull (gradx fun x t => w (φ k x t)) p.1 p.2 = ψ (M.mpull (φ k) p.1 p.2) • M.mpull (H k) p.1 p.2 := by
      intro k
      have hm1 : Measurable fun p : Space × ℝ => gradx (fun x t => w (φ k x t)) p.1 p.2 := measurable_grad (F := fun x t => w (φ k x t)) (hnice k).cont
      refine M.ae_body_of_forall (p := fun x t => gradx (fun x t => w (φ k x t)) x t = ψ (φ k x t) • H k x t) ?_ (fun t => ?_) _
      · exact measurableSet_eq_fun (M.measurable_mpull hm1) ((hψ.measurable.comp (hφm k)).smul (hHm k))
      · filter_upwards [(hφ k).2.2.2.1 t] with x hx
        have hd := (hw (φ k x t)).comp_hasFDerivAt x hx.1.hasFDerivAt
        rw [hx.2]
        funext i
        show fderiv ℝ (fun z => w (φ k z t)) x (EuclideanSpace.single i 1) = ψ (φ k x t) * fderiv ℝ (fun z => φ k z t) x (EuclideanSpace.single i 1)
        have e : fderiv ℝ (fun z => w (φ k z t)) x = ψ (φ k x t) • fderiv ℝ (fun z => φ k z t) x := hd.fderiv
        rw [e]
        rfl
    have t1 : Tendsto (fun k => eLpNorm (fun p : Space × ℝ => (ψ (M.mpull (φ (ns k)) p.1 p.2) - ψ (M.mpull T p.1 p.2)) • M.mpull g p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ)) atTop (𝓝 0) := by
      refine tendsto_smul_L2 (C := 2 * C) (fun k => ((hψ.measurable.comp (hφm _)).sub (hψ.measurable.comp hTm')).aestronglyMeasurable) hgL (fun k p => ?_) ?_
      · refine (abs_sub _ _).trans ?_
        linarith [hψC (M.mpull (φ (ns k)) p.1 p.2), hψC (M.mpull T p.1 p.2)]
      · filter_upwards [hae] with p hp
        have := ((hψ.tendsto _).comp hp).sub_const (ψ (M.mpull T p.1 p.2))
        simpa using this
    have t2 : Tendsto (fun k => ENNReal.ofReal C * eLpNorm (fun p : Space × ℝ => M.mpull (H (ns k)) p.1 p.2 - M.mpull g p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ)) atTop (𝓝 0) :=
      tendsto_const_mul_zero (h2'.comp hns') ENNReal.ofReal_ne_top
    have t3 := t2.add t1
    rw [add_zero] at t3
    refine tendsto_zero_of_le t3 fun k => ?_
    have e : eLpNorm (fun p : Space × ℝ => M.mpull (gradx fun x t => w (φ (ns k) x t)) p.1 p.2 - M.mpull (fun x t => ψ (T x t) • g x t) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ) =
        eLpNorm ((fun p : Space × ℝ => ψ (M.mpull (φ (ns k)) p.1 p.2) • (M.mpull (H (ns k)) p.1 p.2 - M.mpull g p.1 p.2)) +
          fun p : Space × ℝ => (ψ (M.mpull (φ (ns k)) p.1 p.2) - ψ (M.mpull T p.1 p.2)) • M.mpull g p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [hgrad (ns k)] with p hp
      rw [hp]
      show ψ (M.mpull (φ (ns k)) p.1 p.2) • M.mpull (H (ns k)) p.1 p.2 - ψ (M.mpull T p.1 p.2) • M.mpull g p.1 p.2 =
        ψ (M.mpull (φ (ns k)) p.1 p.2) • (M.mpull (H (ns k)) p.1 p.2 - M.mpull g p.1 p.2) + (ψ (M.mpull (φ (ns k)) p.1 p.2) - ψ (M.mpull T p.1 p.2)) • M.mpull g p.1 p.2
      rw [smul_sub, sub_smul]
      abel
    rw [e]
    refine (eLpNorm_add_le (by norm_num)).trans (add_le_add_left ?_ _)
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hψ.measurable.comp (hφm _)).smul ((hHm _).sub hgm')).aestronglyMeasurable (ae_of_all _ fun p => ?_) 2
    show ‖ψ (M.mpull (φ (ns k)) p.1 p.2) • (M.mpull (H (ns k)) p.1 p.2 - M.mpull g p.1 p.2)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hψC _) (norm_nonneg _)
  · refine tendsto_zero_of_le (tendsto_const_mul_zero (h3'.comp hns') (K := ENNReal.ofReal C) ENNReal.ofReal_ne_top) fun k => ?_
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (((hwc.measurable.comp (hφm _)).sub (hwc.measurable.comp hTbm')).aestronglyMeasurable) (ae_of_all _ fun p => hwL' _ _) 2

end Motion

end MaterialSecondLaw
