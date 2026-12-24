/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.MovingExtend
public import Mathlib.Analysis.Calculus.Rademacher

/-! # The gradient of an average along the paths of a moving body -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace MaterialSecondLaw

namespace Moving

/-- Limits of integrals of functions that are nearly within a distance `b` of `γ`. -/
theorem abs_sub_integral_le {ν : Measure ℝ} [IsFiniteMeasure ν] {D : ℕ → ℝ → ℝ} {γ b : ℝ → ℝ} {C ℓ : ℝ}
    (hD : ∀ n, AEStronglyMeasurable (D n) ν) (hγ : AEStronglyMeasurable γ ν) (hb : AEStronglyMeasurable b ν)
    (hDC : ∀ n, ∀ᵐ s ∂ν, |D n s| ≤ C) (hγC : ∀ᵐ s ∂ν, |γ s| ≤ C) (hbC : ∀ᵐ s ∂ν, |b s| ≤ C) (hb0 : ∀ s, 0 ≤ b s)
    (hlim : ∀ᵐ s ∂ν, ∀ ε > 0, ∀ᶠ n in atTop, |D n s - γ s| ≤ b s + ε) (hℓ : Tendsto (fun n => ∫ s, D n s ∂ν) atTop (𝓝 ℓ)) :
    |ℓ - ∫ s, γ s ∂ν| ≤ ∫ s, b s ∂ν := by
  have iD : ∀ n, Integrable (D n) ν := fun n => Integrable.of_bound (hD n) C (hDC n)
  have iγ : Integrable γ ν := Integrable.of_bound hγ C hγC
  have ib : Integrable b ν := Integrable.of_bound hb C hbC
  set e : ℕ → ℝ → ℝ := fun n s => max (|D n s - γ s| - b s) 0 with he
  have hem : ∀ n, AEStronglyMeasurable (e n) ν := fun n => ((((hD n).sub hγ).norm).sub hb).sup aestronglyMeasurable_const
  have heb : ∀ n, ∀ᵐ s ∂ν, ‖e n s‖ ≤ C + C := by
    intro n
    filter_upwards [hDC n, hγC] with s h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    have h3 := abs_sub (D n s) (γ s)
    have h4 := hb0 s
    refine max_le (by linarith) ?_
    linarith [abs_nonneg (D n s), abs_nonneg (γ s)]
  have ie : ∀ n, Integrable (e n) ν := fun n => Integrable.of_bound (hem n) _ (heb n)
  have h0 : Tendsto (fun n => ∫ s, e n s ∂ν) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (F := e) (f := fun _ => (0 : ℝ)) (μ := ν) (fun _ => C + C) hem (integrable_const _) heb ?_
    · simpa using h
    · filter_upwards [hlim] with s hs
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hs (ε / 2) (by linarith)] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)]
      exact max_lt (by linarith) hε
  have h1 : ∀ n, |∫ s, D n s ∂ν - ∫ s, γ s ∂ν| ≤ ∫ s, b s ∂ν + ∫ s, e n s ∂ν := by
    intro n
    rw [← integral_sub (iD n) iγ, ← integral_add ib (ie n)]
    refine (abs_integral_le_integral_abs).trans (integral_mono ((iD n).sub iγ).abs (ib.add (ie n)) fun s => ?_)
    show |D n s - γ s| ≤ b s + max (|D n s - γ s| - b s) 0
    linarith [le_max_left (|D n s - γ s| - b s) 0]
  have h2 : Tendsto (fun n => |∫ s, D n s ∂ν - ∫ s, γ s ∂ν|) atTop (𝓝 |ℓ - ∫ s, γ s ∂ν|) := (hℓ.sub_const _).abs
  have h3 : Tendsto (fun n => ∫ s, b s ∂ν + ∫ s, e n s ∂ν) atTop (𝓝 (∫ s, b s ∂ν + 0)) := h0.const_add _
  rw [add_zero] at h3
  exact le_of_tendsto_of_tendsto' h2 h3 h1

theorem fderiv_apply_le (f : Space → ℝ) (x v : Space) : |fderiv ℝ f x v| ≤ 3 * ‖grad f x‖ * ‖v‖ := by
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_three]
  have h1 : fderiv ℝ f x v = ∑ i, v i * grad f x i := by
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, grad]
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∀ i ∈ Finset.univ, |v i * grad f x i| ≤ ‖v‖ * ‖grad f x‖ := by
    intro i _
    rw [abs_mul]
    exact mul_le_mul (by simpa using PiLp.norm_apply_le v i) (norm_le_pi_norm (grad f x) i) (abs_nonneg _) (norm_nonneg _)
  refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
  simp
  ring

theorem norm_single_one (i : Fin 3) : ‖(EuclideanSpace.single i (1 : ℝ) : Space)‖ = 1 := by simp

theorem norm_grad_le {f : Space → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (x : Space) : ‖grad f x‖ ≤ L := by
  refine (pi_norm_le_iff_of_nonneg L.coe_nonneg).2 fun i => ?_
  have h := (fderiv ℝ f x).le_opNorm (EuclideanSpace.single i (1 : ℝ))
  rw [norm_single_one, mul_one] at h
  exact h.trans (norm_fderiv_le_of_lipschitz ℝ hf)

theorem measurable_grad {F : Space → ℝ → ℝ} (hF : Continuous fun p : Space × ℝ => F p.1 p.2) : Measurable fun p : Space × ℝ => grad (fun x => F x p.2) p.1 := by
  have hF' : Continuous (Function.uncurry fun (t : ℝ) (x : Space) => F x t) := hF.comp continuous_swap
  refine measurable_pi_iff.2 fun i => ?_
  exact (measurable_fderiv_apply_const_with_param ℝ hF' (EuclideanSpace.single i (1 : ℝ))).comp measurable_swap

theorem average_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) (δ : ℝ) : δ⁻¹ • ∫ s in (0 : ℝ)..δ, g s = |δ|⁻¹ • ∫ s in uIoc 0 δ, g s := by
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, smul_smul]
  congr 1
  split_ifs with h
  · rw [abs_of_nonneg h, mul_one]
  · rw [abs_of_neg (not_le.1 h)]
    simp

end Moving

open Moving

namespace Motion

variable {τ : ℝ} (M : Motion τ)

/-- The gradient of the average along the paths differs from the average of the gradients by a small part of the average of their norms. -/
theorem grad_average {F : Space → ℝ → ℝ} (hF : Continuous fun p : Space × ℝ => F p.1 p.2) {L : ℝ≥0} (hL : ∀ t, LipschitzWith L fun x => F x t)
    {δ : ℝ} (hδ : δ ≠ 0) {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ t s, |t - s| ≤ |δ| → ∀ x ∈ closure (M.Ω s), ∀ x' ∈ closure (M.Ω s),
      ‖M.X t s x - M.X t s x'‖ ≤ A * ‖x - x'‖ ∧ ‖(M.X t s x - x) - (M.X t s x' - x')‖ ≤ A * |t - s| * ‖x - x'‖)
    (t : ℝ) {g : Space → ℝ} {L' : ℝ≥0} (hg : LipschitzWith L' g) (hgeq : ∀ x ∈ closure (M.Ω t), g x = M.push (timeAverage δ (M.mpull F)) x t) :
    ∀ᵐ x ∂volume.restrict (M.Ω t), ‖grad g x - |δ|⁻¹ • ∫ s in uIoc 0 δ, grad (fun z => F z (t - s)) (M.Z (t - s) t x)‖ ≤
      |δ|⁻¹ * ∫ s in uIoc 0 δ, 3 * A * |δ| * ‖grad (fun z => F z (t - s)) (M.Z (t - s) t x)‖ := by
  have hδ' : 0 < |δ| := abs_pos.2 hδ
  have hF' : Continuous (Function.uncurry fun (t : ℝ) (x : Space) => F x t) := hF.comp continuous_swap
  have hpath : Measurable fun p : Space × ℝ => (t - p.2, M.Z (t - p.2) t p.1) :=
    (measurable_const.sub measurable_snd).prodMk (M.measurable_Z.comp ((measurable_const.sub measurable_snd).prodMk (measurable_const.prodMk measurable_fst)))
  have hset : MeasurableSet {p : Space × ℝ | DifferentiableAt ℝ (fun z => F z (t - p.2)) (M.Z (t - p.2) t p.1)} :=
    hpath (measurableSet_of_differentiableAt_with_param ℝ hF')
  have hdiff : ∀ᵐ x ∂volume.restrict (M.Ω t), ∀ᵐ s ∂volume.restrict (uIoc 0 δ), DifferentiableAt ℝ (fun z => F z (t - s)) (M.Z (t - s) t x) := by
    refine (Measure.ae_ae_comm hset).2 (ae_of_all _ fun s => ?_)
    exact (M.measurePreserving_Z (t - s) t).quasiMeasurePreserving.ae (ae_restrict_of_ae (hL (t - s)).ae_differentiableAt)
  have hbound : ∀ᵐ s ∂volume.restrict (uIoc 0 δ), |(t - s) - t| ≤ |δ| := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    have := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)
    rw [show t - s - t = -s by ring, abs_neg]
    simpa using this
  have : IsFiniteMeasure (volume.restrict (uIoc 0 δ)) := ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  filter_upwards [hdiff, ae_restrict_mem (M.isOpen t).measurableSet, ae_restrict_of_ae hg.ae_differentiableAt] with x hx1 hx hgx
  have hxc := subset_closure hx
  have hmF : ∀ x', Measurable fun s => F (M.Z (t - s) t x') (t - s) := fun x' => hF'.measurable.comp (hpath.comp (measurable_const.prodMk measurable_id))
  have hmG : Measurable fun s => grad (fun z => F z (t - s)) (M.Z (t - s) t x) :=
    (measurable_grad hF).comp (measurable_swap.comp (hpath.comp (measurable_const.prodMk measurable_id)))
  have hGb : ∀ s, ‖grad (fun z => F z (t - s)) (M.Z (t - s) t x)‖ ≤ L := fun s => norm_grad_le (hL _) _
  have iG : Integrable (fun s => grad (fun z => F z (t - s)) (M.Z (t - s) t x)) (volume.restrict (uIoc 0 δ)) :=
    Integrable.of_bound hmG.aestronglyMeasurable L (ae_of_all _ hGb)
  have hRHS : 0 ≤ |δ|⁻¹ * ∫ s in uIoc 0 δ, 3 * A * |δ| * ‖grad (fun z => F z (t - s)) (M.Z (t - s) t x)‖ :=
    mul_nonneg (inv_nonneg.2 hδ'.le) (integral_nonneg fun s => by positivity)
  refine (pi_norm_le_iff_of_nonneg hRHS).2 fun i => ?_
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (M.isOpen t) x hx
  set e : Space := EuclideanSpace.single i (1 : ℝ) with he
  have hen : ‖e‖ = 1 := Moving.norm_single_one i
  set c : ℕ → ℝ := fun n => (2 / ρ) * ((n : ℝ) + 1) with hc
  have hc0 : ∀ n, 0 < c n := fun n => by positivity
  have hcinv : ∀ n, (c n)⁻¹ < ρ := by
    intro n
    have h1 : (2 / ρ) ≤ c n := le_mul_of_one_le_right (by positivity) (by linarith [n.cast_nonneg (α := ℝ)])
    calc (c n)⁻¹ ≤ (2 / ρ)⁻¹ := inv_anti₀ (by positivity) h1
      _ = ρ / 2 := by rw [inv_div]
      _ < ρ := by linarith
  have hctop : Tendsto c atTop atTop := (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity)
  have hstep : ∀ n, ‖(c n)⁻¹ • e‖ = (c n)⁻¹ := fun n => by rw [norm_smul, hen, mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hc0 n))]
  have hxn : ∀ n, x + (c n)⁻¹ • e ∈ closure (M.Ω t) := fun n => subset_closure (hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hstep]
    exact hcinv n))
  have hdist : ∀ n s, |(t - s) - t| ≤ |δ| → ‖M.Z (t - s) t (x + (c n)⁻¹ • e) - M.Z (t - s) t x‖ ≤ A * (c n)⁻¹ := by
    intro n s hs
    have h := (hA (t - s) t hs _ (hxn n) x hxc).1
    rwa [add_sub_cancel_left, hstep, ← M.Z_eq (hxn n), ← M.Z_eq hxc] at h
  have hdist' : ∀ n s, |(t - s) - t| ≤ |δ| → ‖M.Z (t - s) t (x + (c n)⁻¹ • e) - M.Z (t - s) t x - (c n)⁻¹ • e‖ ≤ A * |δ| * (c n)⁻¹ := by
    intro n s hs
    have h := (hA (t - s) t hs _ (hxn n) x hxc).2
    rw [add_sub_cancel_left, hstep, ← M.Z_eq (hxn n), ← M.Z_eq hxc] at h
    have e1 : M.Z (t - s) t (x + (c n)⁻¹ • e) - M.Z (t - s) t x - (c n)⁻¹ • e = M.Z (t - s) t (x + (c n)⁻¹ • e) - (x + (c n)⁻¹ • e) - (M.Z (t - s) t x - x) := by abel
    rw [e1]
    refine h.trans ?_
    have := inv_pos.2 (hc0 n)
    gcongr
  have hval : ∀ x' ∈ closure (M.Ω t), g x' = |δ|⁻¹ * ∫ s in uIoc 0 δ, F (M.Z (t - s) t x') (t - s) := by
    intro x' hx'
    rw [hgeq x' hx', M.push_average F δ hx', Moving.average_eq, smul_eq_mul]
  set D : ℕ → ℝ → ℝ := fun n s => c n * (F (M.Z (t - s) t (x + (c n)⁻¹ • e)) (t - s) - F (M.Z (t - s) t x) (t - s)) with hDdef
  have hLA : 0 ≤ (L : ℝ) * A := mul_nonneg L.coe_nonneg hA0
  have hFdiff : ∀ n s, |(t - s) - t| ≤ |δ| → |F (M.Z (t - s) t (x + (c n)⁻¹ • e)) (t - s) - F (M.Z (t - s) t x) (t - s)| ≤ L * A * (c n)⁻¹ := by
    intro n s hs
    have h := (hL (t - s)).dist_le_mul (M.Z (t - s) t (x + (c n)⁻¹ • e)) (M.Z (t - s) t x)
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at h
    refine h.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hdist n s hs) L.coe_nonneg
  have key := abs_sub_integral_le (ν := volume.restrict (uIoc 0 δ)) (D := D) (γ := fun s => grad (fun z => F z (t - s)) (M.Z (t - s) t x) i)
    (b := fun s => 3 * A * |δ| * ‖grad (fun z => F z (t - s)) (M.Z (t - s) t x)‖) (C := L * A + L + 3 * A * |δ| * L) (ℓ := |δ| * grad g x i)
    (fun n => (((hmF _).sub (hmF _)).const_mul _).aestronglyMeasurable) ((measurable_pi_apply i).comp hmG).aestronglyMeasurable
    (hmG.norm.const_mul _).aestronglyMeasurable ?_ ?_ ?_ (fun s => by positivity) ?_ ?_
  · rw [integral_const_mul] at key ⊢
    have e1 : (grad g x - |δ|⁻¹ • ∫ s in uIoc 0 δ, grad (fun z => F z (t - s)) (M.Z (t - s) t x)) i =
        |δ|⁻¹ * (|δ| * grad g x i - ∫ s in uIoc 0 δ, grad (fun z => F z (t - s)) (M.Z (t - s) t x) i) := by
      rw [Pi.sub_apply, Pi.smul_apply, eval_integral (fun i => iG.eval i), smul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hδ'.ne', one_mul]
    rw [e1, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hδ')]
    exact mul_le_mul_of_nonneg_left key (inv_pos.2 hδ').le
  · intro n
    filter_upwards [hbound] with s hs
    have h1 := hFdiff n s hs
    show |c n * _| ≤ _
    rw [abs_mul, abs_of_pos (hc0 n)]
    have h2 : c n * |F (M.Z (t - s) t (x + (c n)⁻¹ • e)) (t - s) - F (M.Z (t - s) t x) (t - s)| ≤ c n * (L * A * (c n)⁻¹) := mul_le_mul_of_nonneg_left h1 (hc0 n).le
    have h3 : c n * (L * A * (c n)⁻¹) = L * A := by field_simp [(hc0 n).ne']
    have h4 : 0 ≤ 3 * A * |δ| * (L : ℝ) := by positivity
    linarith [L.coe_nonneg]
  · refine ae_of_all _ fun s => ?_
    have h1 := (norm_le_pi_norm (grad (fun z => F z (t - s)) (M.Z (t - s) t x)) i).trans (hGb s)
    rw [Real.norm_eq_abs] at h1
    have h4 : 0 ≤ 3 * A * |δ| * (L : ℝ) := by positivity
    linarith
  · refine ae_of_all _ fun s => ?_
    have h4 : 0 ≤ 3 * A * |δ| := by positivity
    have h5 := mul_le_mul_of_nonneg_left (hGb s) h4
    rw [abs_of_nonneg (by positivity)]
    linarith [L.coe_nonneg]
  · filter_upwards [hx1, hbound] with s hs hsδ ε hε
    set z := M.Z (t - s) t x with hz
    have h1 := (hs.hasFDerivAt.isLittleO).def (c := ε / (A + 1)) (by positivity)
    have hw : Tendsto (fun n => M.Z (t - s) t (x + (c n)⁻¹ • e)) atTop (𝓝 z) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => hdist n s hsδ) ?_
      simpa using (tendsto_inv_atTop_zero.comp hctop).const_mul A
    filter_upwards [hw.eventually h1] with n hn
    set w := M.Z (t - s) t (x + (c n)⁻¹ • e) with hwdef
    set dF := fderiv ℝ (fun z => F z (t - s)) z with hdF
    have hcn := hc0 n
    have h2 : D n s - grad (fun z => F z (t - s)) z i = c n * (F w (t - s) - F z (t - s) - dF (w - z)) + c n * dF (w - z - (c n)⁻¹ • e) := by
      have e2 : grad (fun z => F z (t - s)) z i = dF e := rfl
      rw [e2, map_sub dF (w - z), map_smul, smul_eq_mul]
      show c n * (F w (t - s) - F z (t - s)) - dF e = _
      field_simp
      ring
    rw [h2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (c n), abs_mul (c n), abs_of_pos hcn, add_comm]
    have h3 : |dF (w - z - (c n)⁻¹ • e)| ≤ 3 * ‖grad (fun z => F z (t - s)) z‖ * (A * |δ| * (c n)⁻¹) :=
      (fderiv_apply_le _ _ _).trans (mul_le_mul_of_nonneg_left (hdist' n s hsδ) (by positivity))
    have h4 : |F w (t - s) - F z (t - s) - dF (w - z)| ≤ ε / (A + 1) * (A * (c n)⁻¹) := by
      have h5 : ‖F w (t - s) - F z (t - s) - dF (w - z)‖ ≤ ε / (A + 1) * ‖w - z‖ := hn
      exact h5.trans (mul_le_mul_of_nonneg_left (hdist n s hsδ) (by positivity))
    have h6 : c n * |dF (w - z - (c n)⁻¹ • e)| ≤ 3 * A * |δ| * ‖grad (fun z => F z (t - s)) z‖ := by
      refine (mul_le_mul_of_nonneg_left h3 hcn.le).trans (le_of_eq ?_)
      field_simp
    have h7 : c n * |F w (t - s) - F z (t - s) - dF (w - z)| ≤ ε := by
      refine (mul_le_mul_of_nonneg_left h4 hcn.le).trans ?_
      have e3 : c n * (ε / (A + 1) * (A * (c n)⁻¹)) = ε * (A / (A + 1)) := by field_simp
      rw [e3]
      have h8 : A / (A + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      nlinarith
    exact add_le_add h6 h7
  · have h1 := hgx.hasFDerivAt.lim (v := e) (c := c) (l := atTop) (tendsto_norm_atTop_atTop.comp hctop)
    have h2 := h1.const_mul |δ|
    refine h2.congr fun n => ?_
    have i1 : ∀ x' ∈ closure (M.Ω t), Integrable (fun s => F (M.Z (t - s) t x') (t - s)) (volume.restrict (uIoc 0 δ)) := by
      intro x' hx'
      have hc1 : Continuous fun s => F (M.X (t - s) t x') (t - s) :=
        hF.comp (((M.continuous_path hx').comp (continuous_const.sub continuous_id)).prodMk (continuous_const.sub continuous_id))
      have h3 := (hc1.intervalIntegrable (μ := volume) 0 δ).def'
      refine h3.congr (ae_of_all _ fun s => ?_)
      show F (M.X (t - s) t x') (t - s) = F (M.Z (t - s) t x') (t - s)
      rw [M.Z_eq hx']
    show |δ| * (c n • (g (x + (c n)⁻¹ • e) - g x)) = ∫ s in uIoc 0 δ, c n * (F (M.Z (t - s) t (x + (c n)⁻¹ • e)) (t - s) - F (M.Z (t - s) t x) (t - s))
    rw [integral_const_mul, integral_sub (i1 _ (hxn n)) (i1 _ hxc), hval _ (hxn n), hval _ hxc, smul_eq_mul]
    field_simp

end Motion

end MaterialSecondLaw
