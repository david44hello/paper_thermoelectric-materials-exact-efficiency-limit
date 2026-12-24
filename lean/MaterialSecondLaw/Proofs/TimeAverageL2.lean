/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Defs.Main

/-! # Tools for averages in time: Jensen's inequality in `L²`, and periodic functions on the circle -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

open scoped ENNReal

namespace MaterialSecondLaw

namespace TimeAvg

variable {F : Type*} [NormedAddCommGroup F]

/-! ### Squares of `L²` norms -/

theorem eLpNorm_two_sq {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {f : α → F} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
  have e : ((2 : NNReal) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [e] at h
  simp only [ENNReal.rpow_natCast] at h
  exact_mod_cast h

/-- Jensen's inequality for the square of the norm. -/
theorem enorm_integral_sq_le [NormedSpace ℝ F] {β : Type*} {mβ : MeasurableSpace β} (P : Measure β) [IsProbabilityMeasure P] (f : β → F) :
    ‖∫ s, f s ∂P‖ₑ ^ 2 ≤ ∫⁻ s, ‖f s‖ₑ ^ 2 ∂P := by
  by_cases hf : AEStronglyMeasurable f P
  · calc ‖∫ s, f s ∂P‖ₑ ^ 2 ≤ eLpNorm f 1 P ^ 2 := by
          gcongr
          exact (enorm_integral_le_lintegral_enorm _).trans lintegral_enorm_le_eLpNorm_one
      _ ≤ eLpNorm f 2 P ^ 2 := by
          gcongr
          exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two
      _ = ∫⁻ s, ‖f s‖ₑ ^ 2 ∂P := eLpNorm_two_sq hf
  · rw [integral_non_aestronglyMeasurable hf]
    simp

/-- The `L²` norm of an average is at most the largest `L²` norm. -/
theorem eLpNorm_integral_le [NormedSpace ℝ F] {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} (ν : Measure α) [SFinite ν] (P : Measure β)
    [IsProbabilityMeasure P] {f : α → β → F} (hf : StronglyMeasurable (Function.uncurry f)) {c : ℝ≥0∞}
    (hc : ∀ᵐ s ∂P, eLpNorm (fun z => f z s) 2 ν ≤ c) : eLpNorm (fun z => ∫ s, f z s ∂P) 2 ν ≤ c := by
  have hm : StronglyMeasurable fun z => ∫ s, f z s ∂P := hf.integral_prod_right
  have hs : ∀ s, AEStronglyMeasurable (fun z => f z s) ν := fun s =>
    (hf.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have key : eLpNorm (fun z => ∫ s, f z s ∂P) 2 ν ^ 2 ≤ c ^ 2 := by
    calc eLpNorm (fun z => ∫ s, f z s ∂P) 2 ν ^ 2 = ∫⁻ z, ‖∫ s, f z s ∂P‖ₑ ^ 2 ∂ν := eLpNorm_two_sq hm.aestronglyMeasurable
      _ ≤ ∫⁻ z, ∫⁻ s, ‖f z s‖ₑ ^ 2 ∂P ∂ν := lintegral_mono fun z => enorm_integral_sq_le P _
      _ = ∫⁻ s, ∫⁻ z, ‖f z s‖ₑ ^ 2 ∂ν ∂P := lintegral_lintegral_swap (hf.enorm.pow_const 2).aemeasurable
      _ = ∫⁻ s, eLpNorm (fun z => f z s) 2 ν ^ 2 ∂P := lintegral_congr fun s => (eLpNorm_two_sq (hs s)).symm
      _ ≤ ∫⁻ _, c ^ 2 ∂P := lintegral_mono_ae (hc.mono fun s h => by gcongr)
      _ = c ^ 2 := by simp
  have h2 := ENNReal.rpow_le_rpow key (z := ((2 : ℕ) : ℝ)⁻¹) (by positivity)
  rwa [ENNReal.pow_rpow_inv_natCast two_ne_zero, ENNReal.pow_rpow_inv_natCast two_ne_zero] at h2

/-! ### Averages over an interval -/

/-- The uniform probability measure on the times between `0` and `δ`. -/
def unif (δ : ℝ) : Measure ℝ := ((volume.restrict (uIoc 0 δ)) univ)⁻¹ • volume.restrict (uIoc 0 δ)

theorem unif_prob {δ : ℝ} (hδ : δ ≠ 0) : IsProbabilityMeasure (unif δ) := by
  have : IsFiniteMeasure (volume.restrict (uIoc 0 δ)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_uIoc]
    exact ENNReal.ofReal_lt_top
  have : NeZero (volume.restrict (uIoc 0 δ)) := by
    refine ⟨fun h => ?_⟩
    have h1 : (volume.restrict (uIoc 0 δ)) univ = 0 := by rw [h]; rfl
    rw [Measure.restrict_apply_univ, Real.volume_uIoc, ENNReal.ofReal_eq_zero, sub_zero] at h1
    exact hδ (abs_nonpos_iff.1 h1)
  unfold unif
  infer_instance

theorem ae_unif {δ : ℝ} {p : ℝ → Prop} (h : ∀ᵐ s ∂volume.restrict (uIoc 0 δ), p s) : ∀ᵐ s ∂unif δ, p s :=
  Measure.ae_smul_measure h _

theorem avg_eq [NormedSpace ℝ F] (δ : ℝ) (f : ℝ → F) : δ⁻¹ • ∫ s in (0 : ℝ)..δ, f s = ∫ s, f s ∂unif δ := by
  have h := interval_average_eq f 0 δ
  rw [sub_zero] at h
  exact h.symm

/-! ### Periodic functions on the circle -/

section Circle

variable {X : Type*} {mX : MeasurableSpace X} {τ : ℝ} {u : X → ℝ → F}

omit [NormedAddCommGroup F] in
/-- A function that is periodic in time as a function on the circle. -/
def onCircle (hper : ∀ x t, u x (t + τ) = u x t) (q : X × AddCircle τ) : F :=
  Function.Periodic.lift (f := u q.1) (hper q.1) q.2

omit [NormedAddCommGroup F] in
theorem onCircle_coe (hper : ∀ x t, u x (t + τ) = u x t) (x : X) (t : ℝ) : onCircle hper (x, (t : AddCircle τ)) = u x t :=
  Function.Periodic.lift_coe (hper x) t

omit [NormedAddCommGroup F] in
theorem measurable_onCircle [Fact (0 < τ)] [MeasurableSpace F] (hper : ∀ x t, u x (t + τ) = u x t) (hum : Measurable fun p : X × ℝ => u p.1 p.2) :
    Measurable (onCircle hper) := by
  have e : onCircle hper = fun q => u q.1 ((AddCircle.measurableEquivIoc τ 0 q.2 : Ioc (0 : ℝ) (0 + τ)) : ℝ) := by
    funext q
    obtain ⟨x, θ⟩ := q
    have h1 : (((AddCircle.measurableEquivIoc τ 0 θ : Ioc (0 : ℝ) (0 + τ)) : ℝ) : AddCircle τ) = θ :=
      (AddCircle.measurableEquivIoc τ 0).symm_apply_apply θ
    have h2 := onCircle_coe hper x ((AddCircle.measurableEquivIoc τ 0 θ : Ioc (0 : ℝ) (0 + τ)) : ℝ)
    rw [h1] at h2
    exact h2
  rw [e]
  exact hum.comp (measurable_fst.prodMk (measurable_subtype_coe.comp ((AddCircle.measurableEquivIoc τ 0).measurable.comp measurable_snd)))

/-- The projection of a period to the circle preserves the measure. -/
theorem mp_circle [Fact (0 < τ)] (μ : Measure X) [SFinite μ] :
    MeasurePreserving (fun p : X × ℝ => (p.1, (p.2 : AddCircle τ))) (μ.prod (volume.restrict (Ioc 0 τ))) (μ.prod volume) := by
  have h := AddCircle.measurePreserving_mk τ 0
  rw [zero_add] at h
  exact (MeasurePreserving.id μ).prod h

theorem mp_rot [Fact (0 < τ)] (μ : Measure X) [SFinite μ] (s : ℝ) :
    MeasurePreserving (fun q : X × AddCircle τ => (q.1, q.2 - (s : AddCircle τ))) (μ.prod volume) (μ.prod volume) :=
  (MeasurePreserving.id μ).prod (measurePreserving_sub_right volume (s : AddCircle τ))

variable [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]

/-- A shift in time does not change the `L^p` norm over a period. -/
theorem eLpNorm_shift (hτ : 0 < τ) (μ : Measure X) [SFinite μ] (hper : ∀ x t, u x (t + τ) = u x t) (hum : Measurable fun p : X × ℝ => u p.1 p.2) (p : ℝ≥0∞) (s : ℝ) :
    eLpNorm (fun z : X × ℝ => u z.1 (z.2 - s)) p (μ.prod (volume.restrict (Ioc 0 τ))) = eLpNorm (fun z : X × ℝ => u z.1 z.2) p (μ.prod (volume.restrict (Ioc 0 τ))) := by
  have : Fact (0 < τ) := ⟨hτ⟩
  have hU : AEStronglyMeasurable (onCircle hper) (μ.prod volume) := (measurable_onCircle hper hum).stronglyMeasurable.aestronglyMeasurable
  have h1 := eLpNorm_comp_measurePreserving (p := p) hU ((mp_rot μ s).comp (mp_circle μ))
  have h2 := eLpNorm_comp_measurePreserving (p := p) hU (mp_circle (τ := τ) μ)
  have e1 : (onCircle hper ∘ ((fun q : X × AddCircle τ => (q.1, q.2 - (s : AddCircle τ))) ∘ fun p : X × ℝ => (p.1, (p.2 : AddCircle τ)))) =
      fun z : X × ℝ => u z.1 (z.2 - s) := by
    funext z
    exact onCircle_coe hper z.1 (z.2 - s)
  have e2 : (onCircle hper ∘ fun p : X × ℝ => (p.1, (p.2 : AddCircle τ))) = fun z : X × ℝ => u z.1 z.2 := by
    funext z
    exact onCircle_coe hper z.1 z.2
  rw [e1] at h1
  rw [e2] at h2
  rw [h1, h2]

/-- Translation in time is continuous in `L²` over a period. -/
theorem tendsto_translate [Fact (0 < τ)] [TopologicalSpace X] [BorelSpace X] [R1Space X] [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ]
    [(μ.prod (volume : Measure (AddCircle τ))).InnerRegularCompactLTTop]
    (hper : ∀ x t, u x (t + τ) = u x t) (hum : Measurable fun p : X × ℝ => u p.1 p.2)
    (hu : MemLp (fun p : X × ℝ => u p.1 p.2) 2 (μ.prod (volume.restrict (Ioc 0 τ)))) :
    Tendsto (fun s : ℝ => eLpNorm (fun p : X × ℝ => u p.1 (p.2 - s) - u p.1 p.2) 2 (μ.prod (volume.restrict (Ioc 0 τ)))) (𝓝 0) (𝓝 0) := by
  have hUm := measurable_onCircle hper hum
  have hUs : AEStronglyMeasurable (onCircle hper) (μ.prod volume) := hUm.stronglyMeasurable.aestronglyMeasurable
  have e2 : (onCircle hper ∘ fun p : X × ℝ => (p.1, (p.2 : AddCircle τ))) = fun z : X × ℝ => u z.1 z.2 := by
    funext z
    exact onCircle_coe hper z.1 z.2
  have hU : MemLp (onCircle hper) 2 (μ.prod volume) := by
    have h2 := eLpNorm_comp_measurePreserving (p := 2) hUs (mp_circle (τ := τ) μ)
    rw [e2] at h2
    show eLpNorm _ _ _ < ⊤
    rw [← h2]
    exact hu
  let g : ℝ → C(X × AddCircle τ, X × AddCircle τ) := fun s => ⟨fun q => (q.1, q.2 - (s : AddCircle τ)), by fun_prop⟩
  have hg : Continuous g := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    show Continuous fun z : ℝ × (X × AddCircle τ) => (z.2.1, z.2.2 - ((z.1 : ℝ) : AddCircle τ))
    have : Continuous fun z : ℝ × (X × AddCircle τ) => ((z.1 : ℝ) : AddCircle τ) := (AddCircle.continuous_mk' τ).comp continuous_fst
    fun_prop
  have hgm : ∀ s, MeasurePreserving (g s) (μ.prod volume) (μ.prod volume) := fun s => mp_rot μ s
  have hc := (continuous_const (y := hU.toLp (onCircle hper))).compMeasurePreservingLp hg hgm (by norm_num)
  have h0 := hc.tendsto 0
  simp only [Lp.toLp_compMeasurePreserving hU] at h0
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun s => onCircle hper ∘ g s) (fun s => hU.comp_measurePreserving (hgm s)) (onCircle hper ∘ g 0)
    (hU.comp_measurePreserving (hgm 0))] at h0
  refine h0.congr fun s => ?_
  have hm : AEStronglyMeasurable (onCircle hper ∘ g s - onCircle hper ∘ g 0) (μ.prod volume) :=
    (hU.comp_measurePreserving (hgm s)).aestronglyMeasurable.sub (hU.comp_measurePreserving (hgm 0)).aestronglyMeasurable
  rw [← eLpNorm_comp_measurePreserving hm (mp_circle (τ := τ) μ)]
  congr 1
  funext z
  have h1 : onCircle hper (z.1, ((z.2 - s : ℝ) : AddCircle τ)) = u z.1 (z.2 - s) := onCircle_coe hper z.1 (z.2 - s)
  have h2 : onCircle hper (z.1, ((z.2 - 0 : ℝ) : AddCircle τ)) = u z.1 (z.2 - 0) := onCircle_coe hper z.1 (z.2 - 0)
  rw [sub_zero] at h2
  rw [← h1, ← h2]
  show onCircle hper (z.1, (z.2 : AddCircle τ) - (s : AddCircle τ)) - onCircle hper (z.1, (z.2 : AddCircle τ) - ((0 : ℝ) : AddCircle τ)) = _
  rw [← AddCircle.coe_sub, ← AddCircle.coe_sub, sub_zero]

end Circle

/-! ### Integrals over long intervals -/

/-- The integral of a nonnegative periodic function over any interval is bounded by a multiple of the integral over a period. -/
theorem lintegral_window {τ : ℝ} (hτ : 0 < τ) (δ : ℝ) : ∃ N : ℕ, ∀ f : ℝ → ℝ≥0∞, Measurable f → (∀ t, f (t + τ) = f t) → ∀ t,
    ∫⁻ s in uIoc 0 δ, f (t - s) ≤ N * ∫⁻ s in Ioc 0 τ, f s := by
  have : Fact (0 < τ) := ⟨hτ⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (|δ| / τ)
  have hn' : |δ| < n * τ := by rwa [div_lt_iff₀ hτ] at hn
  refine ⟨2 * n, fun f hf hper t => ?_⟩
  -- one period, at any place
  have hone : ∀ a : ℝ, ∫⁻ s in Ioc a (a + τ), f (t - s) = ∫⁻ s in Ioc 0 τ, f s := by
    intro a
    have hp : Function.Periodic f τ := hper
    have e1 := AddCircle.lintegral_preimage τ a (fun θ => hp.lift ((t : AddCircle τ) - θ))
    have e2 := AddCircle.lintegral_preimage τ 0 (fun θ => hp.lift θ)
    rw [zero_add] at e2
    rw [lintegral_sub_left_eq_self (μ := (volume : Measure (AddCircle τ))) (fun θ => hp.lift θ) (t : AddCircle τ), ← e2] at e1
    calc ∫⁻ s in Ioc a (a + τ), f (t - s) = ∫⁻ s in Ioc a (a + τ), hp.lift ((t : AddCircle τ) - (s : AddCircle τ)) :=
          lintegral_congr fun s => by rw [← AddCircle.coe_sub]; exact (hp.lift_coe _).symm
      _ = _ := e1
      _ = _ := lintegral_congr fun s => hp.lift_coe _
  have hmany : ∀ k : ℕ, ∀ a : ℝ, ∫⁻ s in Ioc a (a + k * τ), f (t - s) ≤ k * ∫⁻ s in Ioc 0 τ, f s := by
    intro k
    induction k with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      have hsub : Ioc a (a + ((k + 1 : ℕ) : ℝ) * τ) ⊆ Ioc a (a + k * τ) ∪ Ioc (a + k * τ) (a + k * τ + τ) := by
        intro s hs
        rcases le_or_gt s (a + k * τ) with h | h
        · exact Or.inl ⟨hs.1, h⟩
        · refine Or.inr ⟨h, hs.2.trans (le_of_eq ?_)⟩
          push_cast
          ring
      calc ∫⁻ s in Ioc a (a + ((k + 1 : ℕ) : ℝ) * τ), f (t - s) ≤ ∫⁻ s in Ioc a (a + k * τ) ∪ Ioc (a + k * τ) (a + k * τ + τ), f (t - s) :=
            lintegral_mono_set hsub
        _ ≤ (∫⁻ s in Ioc a (a + k * τ), f (t - s)) + ∫⁻ s in Ioc (a + k * τ) (a + k * τ + τ), f (t - s) := lintegral_union_le _ _ _
        _ ≤ (k * ∫⁻ s in Ioc 0 τ, f s) + ∫⁻ s in Ioc 0 τ, f s := add_le_add (ih a) (hone _).le
        _ = ((k + 1 : ℕ) : ℝ≥0∞) * ∫⁻ s in Ioc 0 τ, f s := by push_cast; ring
  refine le_trans (lintegral_mono_set ?_) (hmany (2 * n) (-(n * τ)))
  intro s hs
  have h1 : -|δ| ≤ min 0 δ := le_min (neg_nonpos.2 (abs_nonneg _)) (neg_abs_le δ)
  have h2 : max 0 δ ≤ |δ| := max_le (abs_nonneg _) (le_abs_self δ)
  have hs' : min 0 δ < s ∧ s ≤ max 0 δ := hs
  refine ⟨by linarith [hs'.1], ?_⟩
  push_cast
  linarith [hs'.2]

section Windows

variable {X : Type*} {mX : MeasurableSpace X} {τ : ℝ} {u : X → ℝ → F} [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]

/-- At almost every place a periodic function that is integrable over a period is integrable over every interval. -/
theorem ae_intervalIntegrable (hτ : 0 < τ) (μ : Measure X) [SFinite μ] (hper : ∀ x t, u x (t + τ) = u x t) (hum : Measurable fun p : X × ℝ => u p.1 p.2)
    (hu : Integrable (fun p : X × ℝ => u p.1 p.2) (μ.prod (volume.restrict (Ioc 0 τ)))) (δ : ℝ) :
    ∀ᵐ x ∂μ, ∀ t, IntervalIntegrable (fun s => u x (t - s)) volume 0 δ := by
  obtain ⟨N, hN⟩ := lintegral_window hτ δ
  filter_upwards [hu.prod_right_ae] with x hx t
  have hux : Measurable (u x) := hum.comp measurable_prodMk_left
  rw [intervalIntegrable_iff]
  refine ⟨(hux.comp (measurable_const.sub measurable_id)).stronglyMeasurable.aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (hN (fun s => ‖u x s‖ₑ) hux.enorm (fun s => by rw [hper]) t) ?_
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) hx.2

/-- A periodic function that is integrable over a period is integrable over every interval of times. -/
theorem integrable_window (hτ : 0 < τ) (μ : Measure X) [SFinite μ] (hper : ∀ x t, u x (t + τ) = u x t) (hum : Measurable fun p : X × ℝ => u p.1 p.2)
    (hu : Integrable (fun p : X × ℝ => u p.1 p.2) (μ.prod (volume.restrict (Ioc 0 τ)))) (δ t : ℝ) :
    Integrable (fun p : X × ℝ => u p.1 (t - p.2)) (μ.prod (volume.restrict (uIoc 0 δ))) := by
  obtain ⟨N, hN⟩ := lintegral_window hτ δ
  have hm : Measurable fun p : X × ℝ => u p.1 (t - p.2) := hum.comp (measurable_fst.prodMk (measurable_const.sub measurable_snd))
  refine ⟨hm.stronglyMeasurable.aestronglyMeasurable, ?_⟩
  show ∫⁻ p : X × ℝ, ‖u p.1 (t - p.2)‖ₑ ∂(μ.prod (volume.restrict (uIoc 0 δ))) < ⊤
  rw [lintegral_prod _ hm.enorm.aemeasurable]
  have hle : ∫⁻ x, (∫⁻ s in uIoc 0 δ, ‖u x (t - s)‖ₑ) ∂μ ≤ ∫⁻ x, (N * ∫⁻ s in Ioc 0 τ, ‖u x s‖ₑ) ∂μ := by
    refine lintegral_mono fun x => ?_
    have hux : Measurable (u x) := hum.comp measurable_prodMk_left
    exact hN (fun s => ‖u x s‖ₑ) hux.enorm (fun s => by rw [hper]) t
  refine lt_of_le_of_lt hle ?_
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N)]
  refine ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) ?_
  have h2 := hu.2
  have h3 : ∫⁻ p : X × ℝ, ‖u p.1 p.2‖ₑ ∂(μ.prod (volume.restrict (Ioc 0 τ))) < ⊤ := h2
  rwa [lintegral_prod _ hum.enorm.aemeasurable] at h3

/-- A periodic function that is integrable over a period is integrable for the average over the times between `t` and `t - δ`. -/
theorem integrable_unif (hτ : 0 < τ) (μ : Measure X) [SFinite μ] (hper : ∀ x t, u x (t + τ) = u x t) (hum : Measurable fun p : X × ℝ => u p.1 p.2)
    (hu : Integrable (fun p : X × ℝ => u p.1 p.2) (μ.prod (volume.restrict (Ioc 0 τ)))) {δ : ℝ} (hδ : δ ≠ 0) (t : ℝ) :
    Integrable (fun p : X × ℝ => u p.1 (t - p.2)) (μ.prod (unif δ)) := by
  have h := integrable_window hτ μ hper hum hu δ t
  have hc : ((volume.restrict (uIoc 0 δ)) univ)⁻¹ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ, Real.volume_uIoc, sub_zero]
    exact ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (abs_pos.2 hδ)).ne'
  have e : μ.prod (unif δ) = ((volume.restrict (uIoc 0 δ)) univ)⁻¹ • μ.prod (volume.restrict (uIoc 0 δ)) := Measure.prod_smul_right _
  rw [e]
  exact h.smul_measure hc

end Windows

end TimeAvg

end MaterialSecondLaw
