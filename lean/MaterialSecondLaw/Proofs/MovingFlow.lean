/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Defs.Main

/-! # Facts about the flow of a moving body -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

namespace MaterialSecondLaw

namespace Moving

/-- Gronwall's inequality in integral form. -/
theorem gronwall_int {f : ℝ → ℝ} (hf : Continuous f) {a K : ℝ} (hK : 0 ≤ K) (h : ∀ t, 0 ≤ t → f t ≤ a + K * ∫ x in (0 : ℝ)..t, f x) :
    ∀ t, 0 ≤ t → f t ≤ a * Real.exp (K * t) := by
  intro t ht
  have hd : ∀ x : ℝ, HasDerivAt (fun t => Real.exp (-(K * t)) * (a + K * ∫ x in (0 : ℝ)..t, f x))
      (Real.exp (-(K * x)) * (-(K * 1)) * (a + K * ∫ x in (0 : ℝ)..x, f x) + Real.exp (-(K * x)) * (K * f x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => ∫ x in (0 : ℝ)..t, f x) (f x) x := hf.integral_hasStrictDerivAt 0 x |>.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(K * t))) (Real.exp (-(K * x)) * (-(K * 1))) x := (((hasDerivAt_id x).const_mul K).neg).exp
    exact h2.mul ((h1.const_mul K).const_add a)
  have hanti : AntitoneOn (fun t => Real.exp (-(K * t)) * (a + K * ∫ x in (0 : ℝ)..t, f x)) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    have h3 := h x (le_of_lt hx)
    have h4 : 0 < Real.exp (-(K * x)) := Real.exp_pos _
    have h5 : K * (f x - (a + K * ∫ x in (0 : ℝ)..x, f x)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK (by linarith)
    have h6 : Real.exp (-(K * x)) * (K * (f x - (a + K * ∫ x in (0 : ℝ)..x, f x))) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h4.le h5
    nlinarith [h6]
  have h0 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [mul_zero, neg_zero, Real.exp_zero, intervalIntegral.integral_same, add_zero, one_mul] at h0
  have h1 := h t ht
  have h2 : Real.exp (K * t) * Real.exp (-(K * t)) = 1 := by rw [← Real.exp_add]; simp
  calc f t ≤ a + K * ∫ x in (0 : ℝ)..t, f x := h1
    _ = Real.exp (K * t) * (Real.exp (-(K * t)) * (a + K * ∫ x in (0 : ℝ)..t, f x)) := by rw [← mul_assoc, h2, one_mul]
    _ ≤ Real.exp (K * t) * a := mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
    _ = a * Real.exp (K * t) := mul_comm _ _

end Moving

open Moving

namespace Motion

variable {τ : ℝ} (M : Motion τ)

theorem dist_time {C : ℝ} (hC : ∀ x t, ‖M.u x t‖ ≤ C) {s : ℝ} {x : Space} (hx : x ∈ closure (M.Ω s)) (t t' : ℝ) :
    ‖M.X t s x - M.X t' s x‖ ≤ C * |t - t'| := by
  have h1 := M.path t t' (M.X t' s x) ((M.mapsTo t' s).2.1 hx)
  rw [M.comp t t' s x hx] at h1
  rw [h1, add_sub_cancel_left]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun σ _ => hC _ _

theorem continuous_path {s : ℝ} {x : Space} (hx : x ∈ closure (M.Ω s)) : Continuous fun t => M.X t s x := by
  obtain ⟨C, hC⟩ := M.bounded_u
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  refine LipschitzWith.continuous (K := ⟨C, hC0⟩) (LipschitzWith.of_dist_le_mul fun t t' => ?_)
  rw [dist_eq_norm, Real.dist_eq]
  exact M.dist_time hC hx t t'

theorem velocity_integrable {s : ℝ} {x : Space} (hx : x ∈ closure (M.Ω s)) (a b : ℝ) :
    IntervalIntegrable (fun σ => M.u (M.X σ s x) σ) volume a b := by
  obtain ⟨C, hC⟩ := M.bounded_u
  have hm : Measurable fun σ => M.u (M.X σ s x) σ :=
    M.measurable_u.comp ((M.continuous_path hx).measurable.prodMk measurable_id)
  refine (intervalIntegrable_const (c := C)).mono_fun hm.aestronglyMeasurable (ae_of_all _ fun σ => ?_)
  exact (hC _ _).trans (le_abs_self C)

theorem diff_path {s : ℝ} {x x' : Space} (hx : x ∈ closure (M.Ω s)) (hx' : x' ∈ closure (M.Ω s)) (t : ℝ) :
    (M.X t s x - x) - (M.X t s x' - x') = ∫ σ in s..t, (M.u (M.X σ s x) σ - M.u (M.X σ s x') σ) := by
  rw [intervalIntegral.integral_sub (M.velocity_integrable hx s t) (M.velocity_integrable hx' s t)]
  have h1 := M.path t s x hx
  have h2 := M.path t s x' hx'
  rw [sub_eq_iff_eq_add'.2 h1, sub_eq_iff_eq_add'.2 h2]

theorem diff_path_le {K : NNReal} (hK : ∀ t, LipschitzOnWith K (fun x => M.u x t) (closure (M.Ω t))) {s : ℝ} {x x' : Space}
    (hx : x ∈ closure (M.Ω s)) (hx' : x' ∈ closure (M.Ω s)) (t : ℝ) :
    ‖(M.X t s x - x) - (M.X t s x' - x')‖ ≤ |∫ σ in s..t, K * ‖M.X σ s x - M.X σ s x'‖| := by
  rw [M.diff_path hx hx' t]
  refine intervalIntegral.norm_integral_le_abs_of_norm_le (ae_of_all _ fun σ => ?_) ?_
  · have h := (hK σ).dist_le_mul (M.X σ s x) ((M.mapsTo σ s).2.1 hx) (M.X σ s x') ((M.mapsTo σ s).2.1 hx')
    rwa [dist_eq_norm, dist_eq_norm] at h
  · exact (continuous_const.mul ((M.continuous_path hx).sub (M.continuous_path hx')).norm).intervalIntegrable _ _

theorem space_exp {K : NNReal} (hK : ∀ t, LipschitzOnWith K (fun x => M.u x t) (closure (M.Ω t))) {s : ℝ} {x x' : Space}
    (hx : x ∈ closure (M.Ω s)) (hx' : x' ∈ closure (M.Ω s)) (t : ℝ) :
    ‖M.X t s x - M.X t s x'‖ ≤ ‖x - x'‖ * Real.exp (K * |t - s|) := by
  have hcont := ((M.continuous_path hx).sub (M.continuous_path hx')).norm
  have key : ∀ t, ‖M.X t s x - M.X t s x'‖ ≤ ‖x - x'‖ + |∫ σ in s..t, K * ‖M.X σ s x - M.X σ s x'‖| := by
    intro t
    have h1 := M.diff_path_le hK hx hx' t
    have h2 : M.X t s x - M.X t s x' = (x - x') + ((M.X t s x - x) - (M.X t s x' - x')) := by abel
    rw [h2]
    exact (norm_add_le _ _).trans (by linarith)
  rcases le_total s t with hst | hst
  · have h := gronwall_int (f := fun r => ‖M.X (s + r) s x - M.X (s + r) s x'‖) (a := ‖x - x'‖) (K := K)
      (hcont.comp (continuous_const.add continuous_id)) K.coe_nonneg ?_ (t - s) (by linarith)
    · simpa [abs_of_nonneg (sub_nonneg.2 hst)] using h
    · intro r hr
      refine (key (s + r)).trans ?_
      rw [intervalIntegral.integral_const_mul]
      have e : ∫ σ in s..(s + r), ‖M.X σ s x - M.X σ s x'‖ = ∫ σ in (0 : ℝ)..r, ‖M.X (s + σ) s x - M.X (s + σ) s x'‖ := by
        rw [intervalIntegral.integral_comp_add_left (fun σ => ‖M.X σ s x - M.X σ s x'‖) s, add_zero]
      rw [e, abs_of_nonneg]
      exact mul_nonneg K.coe_nonneg (intervalIntegral.integral_nonneg hr fun _ _ => norm_nonneg _)
  · have h := gronwall_int (f := fun r => ‖M.X (s - r) s x - M.X (s - r) s x'‖) (a := ‖x - x'‖) (K := K)
      (hcont.comp (continuous_const.sub continuous_id)) K.coe_nonneg ?_ (s - t) (by linarith)
    · have e : |t - s| = s - t := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
      rw [e]
      simpa using h
    · intro r hr
      refine (key (s - r)).trans ?_
      rw [intervalIntegral.integral_const_mul]
      have e : ∫ σ in s..(s - r), ‖M.X σ s x - M.X σ s x'‖ = -∫ σ in (0 : ℝ)..r, ‖M.X (s - σ) s x - M.X (s - σ) s x'‖ := by
        rw [intervalIntegral.integral_comp_sub_left (fun σ => ‖M.X σ s x - M.X σ s x'‖) s, sub_zero, intervalIntegral.integral_symm]
      rw [e, mul_neg, abs_neg, abs_of_nonneg]
      exact mul_nonneg K.coe_nonneg (intervalIntegral.integral_nonneg hr fun _ _ => norm_nonneg _)

/-- For times that are at most `R` apart the paths are Lipschitz in the starting point with one constant, and the displacements with a constant times the distance in time. -/
theorem space_lip (R : ℝ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t s, |t - s| ≤ R → ∀ x ∈ closure (M.Ω s), ∀ x' ∈ closure (M.Ω s),
    ‖M.X t s x - M.X t s x'‖ ≤ A * ‖x - x'‖ ∧ ‖(M.X t s x - x) - (M.X t s x' - x')‖ ≤ A * |t - s| * ‖x - x'‖ := by
  obtain ⟨K, hK⟩ := M.lipschitz_u
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have he : 0 < Real.exp (K * R) := Real.exp_pos _
  refine ⟨(K + 1) * Real.exp (K * R), by positivity, fun t s hts x hx x' hx' => ?_⟩
  have hn : 0 ≤ ‖x - x'‖ := norm_nonneg _
  have h1 : ∀ σ, |σ - s| ≤ R → ‖M.X σ s x - M.X σ s x'‖ ≤ Real.exp (K * R) * ‖x - x'‖ := by
    intro σ hσ
    refine (M.space_exp hK hx hx' σ).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hσ hK0)) hn
  constructor
  · refine (h1 t hts).trans (mul_le_mul_of_nonneg_right ?_ hn)
    nlinarith
  · refine (M.diff_path_le hK hx hx' t).trans ?_
    have h2 : ‖∫ σ in s..t, (K : ℝ) * ‖M.X σ s x - M.X σ s x'‖‖ ≤ (K * (Real.exp (K * R) * ‖x - x'‖)) * |t - s| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => ?_
      have hσ' : |σ - s| ≤ R := by
        refine le_trans ?_ hts
        exact abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hσ)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK0 (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (h1 σ hσ') hK0
    rw [← Real.norm_eq_abs]
    refine h2.trans ?_
    have h3 : 0 ≤ |t - s| * ‖x - x'‖ * Real.exp (K * R) := by positivity
    nlinarith

end Motion

end MaterialSecondLaw
