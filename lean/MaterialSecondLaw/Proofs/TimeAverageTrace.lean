/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.Weight
public import MaterialSecondLaw.Proofs.Chain
public import MaterialSecondLaw.Proofs.TimeAverageL2

/-! # Traces: limits, and functions of a function that has a trace -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

open scoped ENNReal

namespace MaterialSecondLaw

namespace TimeAvg

variable {Ω : Set Space} {τ : ℝ}

/-! ### `L²` tools -/

theorem tendsto_zero_of_le_mul {a b : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤) (h : Tendsto a atTop (𝓝 0)) (hle : ∀ n, b n ≤ c * a n) : Tendsto b atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => c * a n) atTop (𝓝 (c * 0)) := ENNReal.Tendsto.const_mul h (Or.inr hc)
  rw [mul_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) hle

/-- Dominated convergence in `L²`. -/
theorem tendsto_eLpNorm_dominated {F : Type*} [NormedAddCommGroup F] {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {f : ℕ → α → F} {g : α → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : MemLp g 2 μ) (hle : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ g x) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ∫⁻ x, ‖f n x‖ₑ ^ 2 ∂μ) atTop (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖g x‖ₑ ^ 2) (fun n => (hf n).enorm.pow_const 2) (fun n => ?_) ?_ ?_
    · filter_upwards [hle n] with x hx
      have : ‖f n x‖ₑ ≤ ‖g x‖ₑ := enorm_le_iff_norm_le.2 (hx.trans (le_abs_self _))
      gcongr
    · rw [← eLpNorm_two_sq hg.aestronglyMeasurable]
      exact ENNReal.pow_ne_top hg.ne
    · filter_upwards [hlim] with x hx
      have h2 := ((ENNReal.continuous_pow 2).tendsto _).comp hx.enorm
      simpa [Function.comp_def] using h2
  rw [lintegral_zero] at h1
  have h2 := h1.ennrpow_const ((2 : ℕ) : ℝ)⁻¹
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h2
  refine h2.congr fun n => ?_
  rw [← eLpNorm_two_sq (hf n), ENNReal.pow_rpow_inv_natCast two_ne_zero]

theorem finite_body (hΩ : IsBoundedLipschitzDomain Ω) : IsFiniteMeasure ((volume : Measure Space).restrict Ω) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact hΩ.isBounded.measure_lt_top

theorem finite_surface (hΩ : IsBoundedLipschitzDomain Ω) : IsFiniteMeasure (area.restrict (frontier Ω)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact hΩ.area_frontier_lt_top

/-! ### Approximations of a trace -/

/-- The functions that are allowed as approximations in the definition of a trace. -/
structure Adm (τ : ℝ) (φ : Space → ℝ → ℝ) : Prop where
  cont : Continuous (fun p : Space × ℝ => φ p.1 p.2)
  smooth : ∀ t, ContDiff ℝ 1 fun x => φ x t
  cont_fderiv : Continuous (fun p : Space × ℝ => fderiv ℝ (fun x => φ x p.2) p.1)
  per : ∀ x t, φ x (t + τ) = φ x t

theorem Adm.cont_grad {φ : Space → ℝ → ℝ} (h : Adm τ φ) : Continuous (fun p : Space × ℝ => grad (fun x => φ x p.2) p.1) := by
  refine continuous_pi fun i => ?_
  exact h.cont_fderiv.clm_apply continuous_const

/-- It is enough to approximate up to every positive error. -/
theorem isTrace_of_approx {v : Space → ℝ → ℝ} {G : Space → ℝ → Vec} {γ : Space → ℝ → ℝ}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ φ : Space → ℝ → ℝ, Adm τ φ ∧ eLpNorm (fun p : Space × ℝ => φ p.1 p.2 - v p.1 p.2) 2 (bodyMeasure Ω τ) ≤ ε ∧
      eLpNorm (fun p : Space × ℝ => grad (fun x => φ x p.2) p.1 - G p.1 p.2) 2 (bodyMeasure Ω τ) ≤ ε ∧
      eLpNorm (fun p : Space × ℝ => φ p.1 p.2 - γ p.1 p.2) 2 (surfaceMeasure Ω τ) ≤ ε) : IsTrace Ω τ v G γ := by
  have hpos : ∀ n : ℕ, (0 : ℝ≥0∞) < (n : ℝ≥0∞)⁻¹ := fun n => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose φ ha h1 h2 h3 using fun n : ℕ => h _ (hpos n)
  refine ⟨φ, fun k => ⟨(ha k).cont, (ha k).smooth, (ha k).cont_fderiv, (ha k).per⟩, ?_, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero (fun _ => zero_le) h1
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero (fun _ => zero_le) h2
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero (fun _ => zero_le) h3

theorem eLpNorm_triangle {F : Type*} [NormedAddCommGroup F] {α : Type*} {m : MeasurableSpace α} {μ : Measure α} (f g h : α → F) :
    eLpNorm (fun x => f x - h x) 2 μ ≤ eLpNorm (fun x => f x - g x) 2 μ + eLpNorm (fun x => g x - h x) 2 μ := by
  have e : (fun x => f x - h x) = (fun x => f x - g x) + fun x => g x - h x := by
    funext x
    simp
  rw [e]
  exact eLpNorm_add_le one_le_two

/-- Limits of functions with traces have traces. -/
theorem isTrace_limit {v : ℕ → Space → ℝ → ℝ} {G : ℕ → Space → ℝ → Vec} {γ : ℕ → Space → ℝ → ℝ} (h : ∀ j, IsTrace Ω τ (v j) (G j) (γ j))
    {v' : Space → ℝ → ℝ} {G' : Space → ℝ → Vec} {γ' : Space → ℝ → ℝ}
    (h1 : Tendsto (fun j => eLpNorm (fun p : Space × ℝ => v j p.1 p.2 - v' p.1 p.2) 2 (bodyMeasure Ω τ)) atTop (𝓝 0))
    (h2 : Tendsto (fun j => eLpNorm (fun p : Space × ℝ => G j p.1 p.2 - G' p.1 p.2) 2 (bodyMeasure Ω τ)) atTop (𝓝 0))
    (h3 : Tendsto (fun j => eLpNorm (fun p : Space × ℝ => γ j p.1 p.2 - γ' p.1 p.2) 2 (surfaceMeasure Ω τ)) atTop (𝓝 0)) : IsTrace Ω τ v' G' γ' := by
  refine isTrace_of_approx fun ε hε => ?_
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨j, hj1, hj2, hj3⟩ := ((ENNReal.tendsto_nhds_zero.1 h1 _ hε2).and ((ENNReal.tendsto_nhds_zero.1 h2 _ hε2).and (ENNReal.tendsto_nhds_zero.1 h3 _ hε2))).exists
  obtain ⟨φ, hφ, k1, k2, k3⟩ := h j
  obtain ⟨k, hk1, hk2, hk3⟩ := ((ENNReal.tendsto_nhds_zero.1 k1 _ hε2).and ((ENNReal.tendsto_nhds_zero.1 k2 _ hε2).and (ENNReal.tendsto_nhds_zero.1 k3 _ hε2))).exists
  refine ⟨φ k, ⟨(hφ k).1, (hφ k).2.1, (hφ k).2.2.1, (hφ k).2.2.2⟩, ?_, ?_, ?_⟩
  · refine (eLpNorm_triangle _ (fun p : Space × ℝ => v j p.1 p.2) _).trans ?_
    exact (add_le_add hk1 hj1).trans (ENNReal.add_halves ε).le
  · refine (eLpNorm_triangle _ (fun p : Space × ℝ => G j p.1 p.2) _).trans ?_
    exact (add_le_add hk2 hj2).trans (ENNReal.add_halves ε).le
  · refine (eLpNorm_triangle _ (fun p : Space × ℝ => γ j p.1 p.2) _).trans ?_
    exact (add_le_add hk3 hj3).trans (ENNReal.add_halves ε).le

/-! ### Smooth functions of a function that has a trace -/

theorem abs_sub_le_of_deriv {W ψ : ℝ → ℝ} (hW : ∀ s, HasDerivAt W (ψ s) s) {C : ℝ} (hC : ∀ s, |ψ s| ≤ C) (a b : ℝ) : |W a - W b| ≤ C * |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := W) (f' := ψ) (s := univ) (x := b) (y := a) (C := C)
    (fun s _ => (hW s).hasDerivWithinAt) (fun s _ => hC s) convex_univ (mem_univ _) (mem_univ _)
  simpa only [Real.norm_eq_abs] using h

theorem fderiv_comp_deriv {W ψ : ℝ → ℝ} (hW : ∀ s, HasDerivAt W (ψ s) s) {f : Space → ℝ} {x : Space} (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y => W (f y)) x = ψ (f x) • fderiv ℝ f x :=
  ((hW (f x)).comp_hasFDerivAt x hf.hasFDerivAt).fderiv

theorem Adm.comp {φ : Space → ℝ → ℝ} (h : Adm τ φ) {W ψ : ℝ → ℝ} (hW : ∀ s, HasDerivAt W (ψ s) s) (hψ : Continuous ψ) : Adm τ (fun x t => W (φ x t)) := by
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun s => (hW s).continuousAt
  have hW1 : ContDiff ℝ 1 W := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun s => (hW s).differentiableAt, ?_⟩
    have e : deriv W = ψ := funext fun s => (hW s).deriv
    rw [e]
    exact hψ
  refine ⟨hWc.comp h.cont, fun t => hW1.comp (h.smooth t), ?_, fun x t => by rw [h.per]⟩
  have e : (fun p : Space × ℝ => fderiv ℝ (fun x => W (φ x p.2)) p.1) = fun p => ψ (φ p.1 p.2) • fderiv ℝ (fun x => φ x p.2) p.1 := by
    funext p
    exact fderiv_comp_deriv hW ((h.smooth p.2).differentiable one_ne_zero p.1)
  rw [e]
  exact (hψ.comp h.cont).smul h.cont_fderiv

theorem Adm.grad_comp {φ : Space → ℝ → ℝ} (h : Adm τ φ) {W ψ : ℝ → ℝ} (hW : ∀ s, HasDerivAt W (ψ s) s) (x : Space) (t : ℝ) :
    grad (fun y => W (φ y t)) x = ψ (φ x t) • grad (fun y => φ y t) x := by
  funext i
  show fderiv ℝ (fun y => W (φ y t)) x (EuclideanSpace.single i 1) = ψ (φ x t) * fderiv ℝ (fun y => φ y t) x (EuclideanSpace.single i 1)
  rw [fderiv_comp_deriv hW ((h.smooth t).differentiable one_ne_zero x)]
  rfl

/-- If `γ` is the trace of `T`, then `W(γ)` is the trace of `W(T)`, for `C¹` functions `W` with a bounded derivative. -/
theorem isTrace_comp_smooth {T : Space → ℝ → ℝ} {G : Space → ℝ → Vec} {γ : Space → ℝ → ℝ} (hTm : Measurable fun p : Space × ℝ => T p.1 p.2)
    (hγm : Measurable fun p : Space × ℝ => γ p.1 p.2) (hG : MemLp (fun p : Space × ℝ => G p.1 p.2) 2 (bodyMeasure Ω τ)) (h : IsTrace Ω τ T G γ)
    {W ψ : ℝ → ℝ} (hW : ∀ s, HasDerivAt W (ψ s) s) (hψ : Continuous ψ) {C : ℝ} (hC : ∀ s, |ψ s| ≤ C) :
    IsTrace Ω τ (fun x t => W (T x t)) (fun x t => ψ (T x t) • G x t) (fun x t => W (γ x t)) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun s => (hW s).continuousAt
  obtain ⟨φ, hφ', h1, h2, h3⟩ := h
  have hφ : ∀ k, Adm τ (φ k) := fun k => ⟨(hφ' k).1, (hφ' k).2.1, (hφ' k).2.2.1, (hφ' k).2.2.2⟩
  have hmeas : TendstoInMeasure (bodyMeasure Ω τ) (fun k (p : Space × ℝ) => φ k p.1 p.2) atTop (fun p : Space × ℝ => T p.1 p.2) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero h1
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hnt := hns.tendsto_atTop
  refine ⟨fun k x t => W (φ (ns k) x t), fun k => ?_, ?_, ?_, ?_⟩
  · have ha := (hφ (ns k)).comp hW hψ
    exact ⟨ha.cont, ha.smooth, ha.cont_fderiv, ha.per⟩
  · refine tendsto_zero_of_le_mul (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top (h1.comp hnt) fun k => ?_
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (ae_of_all _ fun p => ?_) 2
    · exact ((hWc.comp (hφ (ns k)).cont).measurable.sub (hWc.measurable.comp hTm)).aestronglyMeasurable
    · exact abs_sub_le_of_deriv hW hC _ _
  · have hs1 : Tendsto (fun k => eLpNorm (fun p : Space × ℝ => ψ (φ (ns k) p.1 p.2) • (grad (fun x => φ (ns k) x p.2) p.1 - G p.1 p.2)) 2 (bodyMeasure Ω τ))
        atTop (𝓝 0) := by
      refine tendsto_zero_of_le_mul (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top (h2.comp hnt) fun k => ?_
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (ae_of_all _ fun p => ?_) 2
      · exact (hψ.comp (hφ (ns k)).cont).aestronglyMeasurable.smul ((hφ (ns k)).cont_grad.aestronglyMeasurable.sub hG.aestronglyMeasurable)
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    have hs2 : Tendsto (fun k => eLpNorm (fun p : Space × ℝ => (ψ (φ (ns k) p.1 p.2) - ψ (T p.1 p.2)) • G p.1 p.2) 2 (bodyMeasure Ω τ)) atTop (𝓝 0) := by
      refine tendsto_eLpNorm_dominated (g := fun p : Space × ℝ => (2 * C) * ‖G p.1 p.2‖) (fun k => ?_) (hG.norm.const_mul (2 * C)) (fun k => ae_of_all _ fun p => ?_) ?_
      · exact ((hψ.comp (hφ (ns k)).cont).measurable.sub (hψ.measurable.comp hTm)).aestronglyMeasurable.smul hG.aestronglyMeasurable
      · rw [norm_smul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (norm_sub_le _ _).trans ?_
        have a1 := hC (φ (ns k) p.1 p.2)
        have a2 := hC (T p.1 p.2)
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        linarith
      · filter_upwards [hae] with p hp
        have l1 : Tendsto (fun k => ψ (φ (ns k) p.1 p.2)) atTop (𝓝 (ψ (T p.1 p.2))) := (hψ.tendsto _).comp hp
        have l2 := (l1.sub_const (ψ (T p.1 p.2))).smul_const (G p.1 p.2)
        rw [sub_self, zero_smul] at l2
        exact l2
    have hs := hs1.add hs2
    rw [add_zero] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le) fun k => ?_
    have e : (fun p : Space × ℝ => grad (fun x => W (φ (ns k) x p.2)) p.1 - ψ (T p.1 p.2) • G p.1 p.2) =
        (fun p : Space × ℝ => ψ (φ (ns k) p.1 p.2) • (grad (fun x => φ (ns k) x p.2) p.1 - G p.1 p.2)) +
          fun p : Space × ℝ => (ψ (φ (ns k) p.1 p.2) - ψ (T p.1 p.2)) • G p.1 p.2 := by
      funext p
      rw [(hφ (ns k)).grad_comp hW, Pi.add_apply, smul_sub, sub_smul]
      abel
    show eLpNorm (fun p : Space × ℝ => grad (fun x => W (φ (ns k) x p.2)) p.1 - ψ (T p.1 p.2) • G p.1 p.2) 2 (bodyMeasure Ω τ) ≤ _
    rw [e]
    exact eLpNorm_add_le one_le_two
  · refine tendsto_zero_of_le_mul (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top (h3.comp hnt) fun k => ?_
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (ae_of_all _ fun p => ?_) 2
    · exact ((hWc.comp (hφ (ns k)).cont).measurable.sub (hWc.measurable.comp hγm)).aestronglyMeasurable
    · exact abs_sub_le_of_deriv hW hC _ _

/-! ### Lipschitz functions as limits of smooth functions -/

/-- A Lipschitz function on the line is approximated by its averages over short intervals. -/
theorem exists_smooth_approx {w : ℝ → ℝ} {K : NNReal} (hw : LipschitzWith K w) : ∃ W ψ : ℕ → ℝ → ℝ, (∀ j s, HasDerivAt (W j) (ψ j s) s) ∧ (∀ j, Continuous (ψ j)) ∧
    (∀ j s, |ψ j s| ≤ K) ∧ (∀ j s, |W j s - w s| ≤ K * (1 / ((j : ℝ) + 1))) ∧ ∀ s w', HasDerivAt w w' s → Tendsto (fun j => ψ j s) atTop (𝓝 w') := by
  have hwc : Continuous w := hw.continuous
  have hF : ∀ s, HasDerivAt (fun y => ∫ σ in (0 : ℝ)..y, w σ) (w s) s := fun s => (hwc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hpos : ∀ j : ℕ, 0 < 1 / ((j : ℝ) + 1) := fun j => Nat.one_div_pos_of_nat
  refine ⟨fun j s => (1 / ((j : ℝ) + 1))⁻¹ * ((∫ σ in (0 : ℝ)..(s + 1 / ((j : ℝ) + 1)), w σ) - ∫ σ in (0 : ℝ)..s, w σ),
    fun j s => (1 / ((j : ℝ) + 1))⁻¹ * (w (s + 1 / ((j : ℝ) + 1)) - w s), fun j s => ?_, fun j => ?_, fun j s => ?_, fun j s => ?_, fun s w' h => ?_⟩
  · have h1 : HasDerivAt (fun y => ∫ σ in (0 : ℝ)..(y + 1 / ((j : ℝ) + 1)), w σ) (w (s + 1 / ((j : ℝ) + 1))) s :=
      HasDerivAt.comp_add_const s (1 / ((j : ℝ) + 1)) (hF _)
    exact (h1.sub (hF s)).const_mul _
  · fun_prop
  · have h1 := hw.dist_le_mul (s + 1 / ((j : ℝ) + 1)) s
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos (hpos j)] at h1
    rw [abs_mul, abs_of_pos (inv_pos.2 (hpos j)), inv_mul_le_iff₀ (hpos j), mul_comm]
    exact h1
  · have hlt : s < s + 1 / ((j : ℝ) + 1) := lt_add_of_pos_right s (hpos j)
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun y => ∫ σ in (0 : ℝ)..y, w σ) w hlt
      (continuous_iff_continuousAt.2 fun y => (hF y).continuousAt).continuousOn (fun y _ => hF y)
    rw [add_sub_cancel_left, div_eq_inv_mul] at hceq
    beta_reduce
    rw [← hceq]
    have h1 := hw.dist_le_mul c s
    rw [Real.dist_eq, Real.dist_eq] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    rw [abs_of_pos (sub_pos.2 hc.1)]
    linarith [hc.2]
  · have h1 := h.tendsto_slope_zero_right
    have h2 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hpos⟩
    exact h1.comp h2

/-- At almost all places and times at which the temperature lies in a null set, the gradient is zero. -/
theorem ae_grad_zero (hΩ : IsBoundedLipschitzDomain Ω) {Tmin Tmax : ℝ} {T : Space → ℝ → ℝ} {G : Space → ℝ → Vec}
    (hTm : Measurable fun p : Space × ℝ => T p.1 p.2) (hGm : Measurable fun p : Space × ℝ => G p.1 p.2) (hT : ∀ x t, T x t ∈ Icc Tmin Tmax)
    (hG : MemLp (fun p : Space × ℝ => G p.1 p.2) 2 (bodyMeasure Ω τ)) (hweak : ∀ᵐ t ∂(volume : Measure ℝ), HasWeakGrad Ω (fun x => T x t) (fun x => G x t))
    {N : Set ℝ} (hN : volume N = 0) : ∀ᵐ p ∂bodyMeasure Ω τ, T p.1 p.2 ∈ N → G p.1 p.2 = 0 := by
  have := finite_body hΩ
  have hN' : volume (toMeasurable volume N) = 0 := by rw [measure_toMeasurable, hN]
  have hSm : MeasurableSet {p : Space × ℝ | T p.1 p.2 ∈ toMeasurable volume N ∧ G p.1 p.2 ≠ 0} :=
    (hTm (measurableSet_toMeasurable _ _)).inter (hGm (measurableSet_singleton 0).compl)
  have hsq : Integrable (fun p : Space × ℝ => ‖G p.1 p.2‖ ^ 2) (((volume : Measure Space).restrict Ω).prod (volume.restrict (Ioc 0 τ))) :=
    (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG
  have hslice : ∀ᵐ t ∂volume.restrict (Ioc 0 τ), ((volume : Measure Space).restrict Ω) {x | T x t ∈ toMeasurable volume N ∧ G x t ≠ 0} = 0 := by
    filter_upwards [hsq.prod_left_ae, ae_restrict_of_ae hweak] with t ht hw
    have hTt : Measurable fun x => T x t := hTm.comp measurable_prodMk_right
    have hGt : Measurable fun x => G x t := hGm.comp measurable_prodMk_right
    have hmem : MemH1 Ω (fun x => T x t) (fun x => G x t) := by
      refine ⟨MemLp.of_bound hTt.aestronglyMeasurable (max |Tmin| |Tmax|) (ae_of_all _ fun x => ?_), ?_, hw⟩
      · exact abs_le_max_abs_abs (hT x t).1 (hT x t).2
      · exact (memLp_two_iff_integrable_sq_norm hGt.aestronglyMeasurable).2 ht
    have hz := grad_eq_zero_on_null hΩ.isOpen hΩ.isBounded hmem (ae_of_all _ fun x => hT x t) hN'
    refine measure_mono_null ?_ (ae_iff.1 hz)
    intro x hx
    exact fun hcon => hx.2 (hcon hx.1)
  have hS0 : bodyMeasure Ω τ {p : Space × ℝ | T p.1 p.2 ∈ toMeasurable volume N ∧ G p.1 p.2 ≠ 0} = 0 := by
    unfold bodyMeasure
    rw [Measure.prod_apply_symm hSm]
    exact (lintegral_congr_ae (g := fun _ => 0) hslice).trans lintegral_zero
  refine ae_iff.2 (measure_mono_null ?_ hS0)
  intro p hp
  have hp' : ¬(T p.1 p.2 ∈ N → G p.1 p.2 = 0) := hp
  rw [Classical.not_imp] at hp'
  exact ⟨subset_toMeasurable _ _ hp'.1, hp'.2⟩

/-- If `γ` is the trace of `T`, then `w(γ)` is the trace of `w(T)`, for Lipschitz functions `w`. -/
theorem isTrace_comp_lipschitz (hΩ : IsBoundedLipschitzDomain Ω) {Tmin Tmax : ℝ} {T : Space → ℝ → ℝ} {G : Space → ℝ → Vec}
    {γ : Space → ℝ → ℝ} (hTm : Measurable fun p : Space × ℝ => T p.1 p.2) (hGm : Measurable fun p : Space × ℝ => G p.1 p.2)
    (hγm : Measurable fun p : Space × ℝ => γ p.1 p.2) (hT : ∀ x t, T x t ∈ Icc Tmin Tmax) (hγ : ∀ x t, γ x t ∈ Icc Tmin Tmax)
    (hG : MemLp (fun p : Space × ℝ => G p.1 p.2) 2 (bodyMeasure Ω τ)) (hweak : ∀ᵐ t ∂(volume : Measure ℝ), HasWeakGrad Ω (fun x => T x t) (fun x => G x t))
    (h : IsTrace Ω τ T G γ) {w ψ : ℝ → ℝ} {K : NNReal} (hw : LipschitzOnWith K w (Icc Tmin Tmax)) (hψ : Measurable ψ) {C : ℝ}
    (hC : ∀ s ∈ Icc Tmin Tmax, |ψ s| ≤ C) (hderiv : ∀ᵐ s ∂volume.restrict (Icc Tmin Tmax), HasDerivAt w (ψ s) s) :
    IsTrace Ω τ (fun x t => w (T x t)) (fun x t => ψ (T x t) • G x t) (fun x t => w (γ x t)) := by
  have hf1 := finite_body hΩ
  have hf2 := finite_surface hΩ
  have hfb : IsFiniteMeasure (bodyMeasure Ω τ) := by unfold bodyMeasure; infer_instance
  have hfs : IsFiniteMeasure (surfaceMeasure Ω τ) := by unfold surfaceMeasure; infer_instance
  obtain ⟨w', hw', heq⟩ := hw.extend_real
  have hw'm : Measurable w' := hw'.continuous.measurable
  have e1 : (fun x t => w (T x t)) = fun x t => w' (T x t) := funext fun x => funext fun t => heq (hT x t)
  have e2 : (fun x t => w (γ x t)) = fun x t => w' (γ x t) := funext fun x => funext fun t => heq (hγ x t)
  rw [e1, e2]
  obtain ⟨W, ψ', hW, hψ'c, hψ'b, hWw, hlim⟩ := exists_smooth_approx hw'
  have hWm : ∀ j, Measurable (W j) := fun j => (continuous_iff_continuousAt.2 fun s => (hW j s).continuousAt).measurable
  -- the bad temperatures
  have hbad : volume {s : ℝ | ¬(s ∈ Icc Tmin Tmax → HasDerivAt w' (ψ s) s)} = 0 := by
    rw [← ae_iff]
    have hne1 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ Tmin := by simp [ae_iff]
    have hne2 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ Tmax := by simp [ae_iff]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hderiv, hne1, hne2] with s hs h1 h2 hmem
    have hoo : Icc Tmin Tmax ∈ 𝓝 s := Icc_mem_nhds (lt_of_le_of_ne hmem.1 h1.symm) (lt_of_le_of_ne hmem.2 h2)
    exact (hs hmem).congr_of_eventuallyEq (Filter.eventually_of_mem hoo fun y hy => (heq hy).symm)
  have hzero := ae_grad_zero hΩ hTm hGm hT hG hweak hbad
  have hh : Tendsto (fun j : ℕ => (K : ℝ) * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (K : ℝ)
    rwa [mul_zero] at this
  have hWlim : ∀ s, Tendsto (fun j => W j s - w' s) atTop (𝓝 0) := fun s => squeeze_zero_norm (fun j => hWw j s) hh
  have hWb : ∀ j s, |W j s - w' s| ≤ K := by
    intro j s
    refine (hWw j s).trans (mul_le_of_le_one_right K.coe_nonneg ?_)
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  refine isTrace_limit (fun j => isTrace_comp_smooth hTm hγm hG h (hW j) (hψ'c j) (hψ'b j)) ?_ ?_ ?_
  · exact tendsto_eLpNorm_dominated (fun j => (((hWm j).comp hTm).sub (hw'm.comp hTm)).aestronglyMeasurable) (memLp_const (K : ℝ))
      (fun j => ae_of_all _ fun p => hWb j _) (ae_of_all _ fun p => hWlim _)
  · refine tendsto_eLpNorm_dominated (g := fun p : Space × ℝ => ((K : ℝ) + C) * ‖G p.1 p.2‖) (fun j => ?_) (hG.norm.const_mul _) (fun j => ae_of_all _ fun p => ?_) ?_
    · exact ((((hψ'c j).measurable.comp hTm).smul hGm).sub ((hψ.comp hTm).smul hGm)).aestronglyMeasurable
    · rw [← sub_smul, norm_smul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (norm_sub_le _ _).trans (add_le_add (hψ'b j _) (hC _ (hT _ _)))
    · filter_upwards [hzero] with p hp
      by_cases hgood : HasDerivAt w' (ψ (T p.1 p.2)) (T p.1 p.2)
      · have l := ((hlim _ _ hgood).smul_const (G p.1 p.2)).sub_const (ψ (T p.1 p.2) • G p.1 p.2)
        rwa [sub_self] at l
      · have h0 : G p.1 p.2 = 0 := hp fun hcon => hgood (hcon (hT _ _))
        simp only [h0, smul_zero, sub_zero]
        exact tendsto_const_nhds
  · exact tendsto_eLpNorm_dominated (fun j => (((hWm j).comp hγm).sub (hw'm.comp hγm)).aestronglyMeasurable) (memLp_const (K : ℝ))
      (fun j => ae_of_all _ fun p => hWb j _) (ae_of_all _ fun p => hWlim _)

end TimeAvg

end MaterialSecondLaw
