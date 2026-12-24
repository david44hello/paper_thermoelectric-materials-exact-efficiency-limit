/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.MovingWeight
public import MaterialSecondLaw.Proofs.MovingStorage

/-! # The balance of heat for a moving body, with a smooth weight -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

open scoped ENNReal NNReal ContDiff

namespace MaterialSecondLaw

open Moving

variable {ι : Type*} {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ}

/-- A periodic field that is square integrable over the particles and a period is square integrable on the body at almost every time. -/
theorem Motion.slice_memLp (M : Motion τ) (hτ : 0 < τ) {f : Space → ℝ → Vec} (hf : Measurable fun p : Space × ℝ => f p.1 p.2) (hper : ∀ x t, f x (t + τ) = f x t)
    (h : MemLp (fun p : Space × ℝ => M.mpull f p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ)) :
    ∀ᵐ t ∂(volume : Measure ℝ), MemLp (fun x => f x t) 2 (volume.restrict (M.Ω t)) := by
  refine ae_of_periodic hτ (fun t => by simp only [M.periodic_Ω, hper]) ?_
  have := M.good_volume.finite
  have hpm : Measurable fun p : Space × ℝ => M.mpull f p.1 p.2 := M.measurable_mpull hf
  have hm : Measurable fun p : Space × ℝ => ‖M.mpull f p.1 p.2‖ₑ ^ 2 := hpm.enorm.pow_const 2
  have h1 : ∫⁻ p, ‖M.mpull f p.1 p.2‖ₑ ^ 2 ∂bodyMeasure (M.Ω 0) τ ≠ ⊤ := by
    rw [← eLpNorm_two_sq _ hpm.aestronglyMeasurable]
    exact ENNReal.pow_ne_top h.eLpNorm_ne_top
  unfold bodyMeasure at h1
  rw [lintegral_prod_symm' _ hm] at h1
  filter_upwards [ae_lt_top hm.lintegral_prod_left' h1] with t ht
  have hs : Measurable fun y => M.mpull f y t := hpm.comp (measurable_id.prodMk measurable_const)
  have hx : Measurable fun x => f x t := hf.comp (measurable_id.prodMk measurable_const)
  have h2 : MemLp (fun y => M.mpull f y t) 2 (volume.restrict (M.Ω 0)) := by
    rw [memLp_iff, eLpNorm_two_eq _ hs.aestronglyMeasurable]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ht.ne
  rw [memLp_iff] at h2 ⊢
  exact (eLpNorm_comp_measurePreserving hx.aestronglyMeasurable (M.measurePreserving_Z t 0)).symm.trans_lt h2

namespace MovingBody

theorem measurable_g (s : MovingBody mat Tmin Tmax τ) : Measurable fun p : Space × ℝ => s.g p.1 p.2 := s.measurable.2.1

theorem memLp_g (s : MovingBody mat Tmin Tmax τ) : MemLp (fun p : Space × ℝ => s.mpull s.g p.1 p.2) 2 (bodyMeasure (s.Ω 0) τ) :=
  (memLp_congr_ae (s.good_volume.pull_ae s.toMotion _ s.g)).1 s.mem.1

/-- At almost every time the temperature belongs to `H¹` of the body. -/
theorem memH1 (s : MovingBody mat Tmin Tmax τ) : ∀ᵐ t ∂(volume : Measure ℝ), MemH1 (s.Ω t) (fun x => s.T x t) (fun x => -s.g x t) := by
  filter_upwards [s.weak_grad, s.toMotion.slice_memLp s.τ_pos s.measurable_g (fun x t => (s.periodic x t).2.1) s.memLp_g] with t h1 h2
  have hfin : IsFiniteMeasure (volume.restrict (s.Ω t)) := ⟨by rw [Measure.restrict_apply_univ]; exact (s.isBounded t).measure_lt_top⟩
  have hm : Measurable fun x => s.T x t := s.measurable.1.comp (measurable_id.prodMk measurable_const)
  refine ⟨memLp_two_of_bound hm.aestronglyMeasurable (max |Tmin| |Tmax|) fun x => ?_, h2.neg, h1⟩
  exact abs_le_max_abs_abs (s.T_mem x t).1 (s.T_mem x t).2

/-- The gradient vanishes at almost every particle and time at which the temperature lies in a null set. -/
theorem grad_zero (s : MovingBody mat Tmin Tmax τ) {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ p ∂bodyMeasure (s.Ω 0) τ, s.mpull s.T p.1 p.2 ∈ N → s.mpull s.g p.1 p.2 = 0 := by
  have hN' : volume (toMeasurable volume N) = 0 := by rw [measure_toMeasurable, hN]
  have hNm := measurableSet_toMeasurable (volume : Measure ℝ) N
  have hTm : Measurable fun p : Space × ℝ => s.mpull s.T p.1 p.2 := s.measurable_mpull s.measurable.1
  have hgm : Measurable fun p : Space × ℝ => s.mpull s.g p.1 p.2 := s.measurable_mpull s.measurable_g
  have hset : MeasurableSet {p : Space × ℝ | s.mpull s.T p.1 p.2 ∈ toMeasurable volume N → s.mpull s.g p.1 p.2 = 0} := by
    have h1 := (hTm hNm).compl.union (measurableSet_eq_fun hgm (measurable_const (a := (0 : Vec))))
    convert h1 using 1
    ext p
    exact imp_iff_not_or
  have key : ∀ᵐ t ∂volume.restrict (Ioc 0 τ), ∀ᵐ y ∂volume.restrict (s.Ω 0), s.mpull s.T y t ∈ toMeasurable volume N → s.mpull s.g y t = 0 := by
    filter_upwards [ae_restrict_of_ae s.memH1] with t ht
    have h1 := grad_eq_zero_on_null (s.isOpen t) (s.isBounded t) ht (ae_of_all _ fun x => s.T_mem x t) hN'
    have h2 := (s.measurePreserving_Z t 0).quasiMeasurePreserving.ae h1
    filter_upwards [h2] with y hy hmem
    exact neg_eq_zero.1 (hy hmem)
  have h3 := (Measure.ae_prod_iff_ae_ae hset).2 ((Measure.ae_ae_comm hset).2 key)
  have h4 : ∀ᵐ p ∂bodyMeasure (s.Ω 0) τ, s.mpull s.T p.1 p.2 ∈ toMeasurable volume N → s.mpull s.g p.1 p.2 = 0 := h3
  filter_upwards [h4] with p hp hmem using hp (subset_toMeasurable _ _ hmem)

/-- The balance with a smooth nonincreasing weight. -/
theorem balance_smooth (s : MovingBody mat Tmin Tmax τ) {w ψ : ℝ → ℝ} (hw : ∀ x, HasDerivAt w (ψ x) x) (hψ : Continuous ψ) {B C : ℝ} (hψC : ∀ x, |ψ x| ≤ C) (hwB : ∀ x, |w x| ≤ B)
    (hanti : Antitone w) :
    ∫ p, w (s.mpull s.Tb p.1 p.2) * s.j p.1 p.2 ∂surfaceMeasure (s.Ω 0) τ + ∫ p, w (s.mpull s.T p.1 p.2) * s.pull s.f p.1 p.2 ∂bodyMeasure (s.Ω 0) τ +
      ∫ p, s.pull s.q p.1 p.2 ⬝ᵥ (ψ (s.mpull s.T p.1 p.2) • -s.mpull s.g p.1 p.2) ∂bodyMeasure (s.Ω 0) τ +
      ∫ p, w (s.mpull s.T p.1 p.2) * (s.pull s.J p.1 p.2 ⬝ᵥ s.pull s.E p.1 p.2) ∂bodyMeasure (s.Ω 0) τ = 0 := by
  set M := s.toMotion with hM
  have hτ := s.τ_pos
  have hfinb : IsFiniteMeasure (bodyMeasure (M.Ω 0) τ) := M.isFinite_body
  obtain ⟨c, hgood⟩ := M.good_area
  have hfinS : IsFiniteMeasure (area.restrict (frontier (M.Ω 0))) := hgood.finite
  have hfins : IsFiniteMeasure (surfaceMeasure (M.Ω 0) τ) := by unfold surfaceMeasure; infer_instance
  obtain ⟨A, hA0, hA⟩ := M.space_lip τ
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun x => (hw x).continuousAt
  have hTm : Measurable fun p : Space × ℝ => s.T p.1 p.2 := s.measurable.1
  have hTbm : Measurable fun p : Space × ℝ => s.Tb p.1 p.2 := s.measurable.2.2.2
  have hgm : Measurable fun p : Space × ℝ => (fun x t => -s.g x t) p.1 p.2 := s.measurable_g.neg
  have hWm : Measurable fun p : Space × ℝ => (fun x t => w (s.T x t)) p.1 p.2 := hwc.measurable.comp hTm
  have hWbm : Measurable fun p : Space × ℝ => (fun x t => w (s.Tb x t)) p.1 p.2 := hwc.measurable.comp hTbm
  have hΓm : Measurable fun p : Space × ℝ => (fun x t => ψ (s.T x t) • -s.g x t) p.1 p.2 := (hψ.measurable.comp hTm).smul hgm
  have hQW : M.Quasi (M.mpull fun x t => w (s.T x t)) := M.quasi_mpull hWm fun x t => by show w (s.T x (t + τ)) = _; rw [(s.periodic x t).1]
  have hQWb : M.Quasi (M.mpull fun x t => w (s.Tb x t)) := M.quasi_mpull hWbm fun x t => by show w (s.Tb x (t + τ)) = _; rw [(s.periodic x t).2.2.2.2.2.2.1]
  have hQΓ : M.Quasi (M.mpull fun x t => ψ (s.T x t) • -s.g x t) := M.quasi_mpull hΓm fun x t => by
    show ψ (s.T x (t + τ)) • -s.g x (t + τ) = _
    rw [(s.periodic x t).1, (s.periodic x t).2.1]
  have hgL : MemLp (fun p : Space × ℝ => M.mpull (fun x t => -s.g x t) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ) := s.memLp_g.neg
  have hΓL : MemLp (fun p : Space × ℝ => M.mpull (fun x t => ψ (s.T x t) • -s.g x t) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ) := by
    refine MemLp.of_le_mul (c := C) hgL (M.measurable_mpull hΓm).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    show ‖ψ (M.mpull s.T p.1 p.2) • -M.mpull s.g p.1 p.2‖ ≤ C * ‖-M.mpull s.g p.1 p.2‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hψC _) (norm_nonneg _)
  have hWL : MemLp (fun p : Space × ℝ => M.mpull (fun x t => w (s.T x t)) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ) :=
    memLp_two_of_bound (M.measurable_mpull hWm).aestronglyMeasurable B fun p => hwB _
  have hWbL : MemLp (fun p : Space × ℝ => M.mpull (fun x t => w (s.Tb x t)) p.1 p.2) 2 (surfaceMeasure (M.Ω 0) τ) :=
    memLp_two_of_bound (M.measurable_mpull hWbm).aestronglyMeasurable B fun p => hwB _
  have hper : ∀ x t, s.T x (t + τ) = s.T x t ∧ (fun x t => -s.g x t) x (t + τ) = (fun x t => -s.g x t) x t ∧ s.Tb x (t + τ) = s.Tb x t := fun x t =>
    ⟨(s.periodic x t).1, by show -s.g x (t + τ) = -s.g x t; rw [(s.periodic x t).2.1], (s.periodic x t).2.2.2.2.2.2.1⟩
  obtain ⟨-, hJL, hEL, hqL, hhL⟩ := s.mem
  have iJE : Integrable (fun p : Space × ℝ => s.pull s.J p.1 p.2 ⬝ᵥ s.pull s.E p.1 p.2) (bodyMeasure (M.Ω 0) τ) := integrable_dot hJL hEL
  have hbcl := M.good_volume.ae_mem M (volume.restrict (Ioc 0 τ))
  have hscl := hgood.ae_mem M (volume.restrict (Ioc 0 τ))
  -- the sign for times to one side
  have key : ∀ σ : ℝ, |σ| = 1 → 0 ≤ σ * (∫ p, w (s.mpull s.Tb p.1 p.2) * s.j p.1 p.2 ∂surfaceMeasure (s.Ω 0) τ + ∫ p, w (s.mpull s.T p.1 p.2) * s.pull s.f p.1 p.2 ∂bodyMeasure (s.Ω 0) τ +
      ∫ p, s.pull s.q p.1 p.2 ⬝ᵥ (ψ (s.mpull s.T p.1 p.2) • -s.mpull s.g p.1 p.2) ∂bodyMeasure (s.Ω 0) τ +
      ∫ p, w (s.mpull s.T p.1 p.2) * (s.pull s.J p.1 p.2 ⬝ᵥ s.pull s.E p.1 p.2) ∂bodyMeasure (s.Ω 0) τ) := by
    intro σ hσ
    have hσ0 : σ ≠ 0 := fun h => by rw [h, abs_zero] at hσ; exact zero_ne_one hσ
    set δ : ℕ → ℝ := fun k => σ * (τ * (1 / ((k : ℝ) + 1))) with hδdef
    have hpos : ∀ k : ℕ, 0 < τ * (1 / ((k : ℝ) + 1)) := fun k => by positivity
    have hδ0 : ∀ k, δ k ≠ 0 := fun k => mul_ne_zero hσ0 (hpos k).ne'
    have hδabs : ∀ k, |δ k| = τ * (1 / ((k : ℝ) + 1)) := fun k => by rw [hδdef]; simp only []; rw [abs_mul, hσ, one_mul, abs_of_pos (hpos k)]
    have hδτ : ∀ k, |δ k| ≤ τ := fun k => by
      rw [hδabs]
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [k.cast_nonneg (α := ℝ)])
      exact (mul_le_mul_of_nonneg_left h1 hτ.le).trans (by rw [mul_one])
    have hδlim0 : Tendsto δ atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul τ |>.const_mul σ
      rwa [mul_zero, mul_zero] at h1
    have hδlim : Tendsto δ atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨hδlim0, Eventually.of_forall hδ0⟩
    have ht := fun k => M.exists_test hτ hw hψ hψC hwB hTm hgm hTbm hper hgL s.trace (hδ0 k) (hδτ k) hA0 (fun t t' h => hA t t' (h.trans (hδτ k)))
    choose G hG hGb using ht
    have hv : ∀ k, ∀ᵐ p ∂bodyMeasure (M.Ω 0) τ, M.pull (M.push (timeAverage (δ k) (M.mpull fun x t => w (s.T x t)))) p.1 p.2 = timeAverage (δ k) (M.mpull fun x t => w (s.T x t)) p.1 p.2 := by
      intro k
      filter_upwards [hbcl] with p hp
      rw [← M.mpull_eq _ hp, M.mpull_push _ hp]
    have hγ : ∀ k, ∀ᵐ p ∂surfaceMeasure (M.Ω 0) τ, M.pull (M.push (timeAverage (δ k) (M.mpull fun x t => w (s.Tb x t)))) p.1 p.2 = timeAverage (δ k) (M.mpull fun x t => w (s.Tb x t)) p.1 p.2 := by
      intro k
      filter_upwards [hscl] with p hp
      rw [← M.mpull_eq _ hp, M.mpull_push _ hp]
    have hvB : ∀ k, ∀ᵐ p ∂bodyMeasure (M.Ω 0) τ, |M.pull (M.push (timeAverage (δ k) (M.mpull fun x t => w (s.T x t)))) p.1 p.2| ≤ B := by
      intro k
      filter_upwards [hv k] with p hp
      rw [hp]
      exact average_bound (g := M.mpull (fun x t => w (s.T x t)) p.1) (fun t => hwB _) _ _
    have hγB : ∀ k, ∀ᵐ p ∂surfaceMeasure (M.Ω 0) τ, |M.pull (M.push (timeAverage (δ k) (M.mpull fun x t => w (s.Tb x t)))) p.1 p.2| ≤ B := by
      intro k
      filter_upwards [hγ k] with p hp
      rw [hp]
      exact average_bound (g := M.mpull (fun x t => w (s.Tb x t)) p.1) (fun t => hwB _) _ _
    have hvm : ∀ k, AEStronglyMeasurable (fun p : Space × ℝ => M.pull (M.push (timeAverage (δ k) (M.mpull fun x t => w (s.T x t)))) p.1 p.2) (bodyMeasure (M.Ω 0) τ) := fun k =>
      (stronglyMeasurable_timeAverage hQW.meas (δ k)).aestronglyMeasurable.congr ((hv k).mono fun p hp => hp.symm)
    have hγm : ∀ k, AEStronglyMeasurable (fun p : Space × ℝ => M.pull (M.push (timeAverage (δ k) (M.mpull fun x t => w (s.Tb x t)))) p.1 p.2) (surfaceMeasure (M.Ω 0) τ) := fun k =>
      (stronglyMeasurable_timeAverage hQWb.meas (δ k)).aestronglyMeasurable.congr ((hγ k).mono fun p hp => hp.symm)
    have hvL : Tendsto (fun k => eLpNorm (fun p : Space × ℝ => M.pull (M.push (timeAverage (δ k) (M.mpull fun x t => w (s.T x t)))) p.1 p.2 - w (M.mpull s.T p.1 p.2)) 2 (bodyMeasure (M.Ω 0) τ)) atTop (𝓝 0) := by
      refine (hQW.tendsto_average M hτ M.good_volume hWL hδlim hδτ).congr fun k => eLpNorm_congr_ae ?_
      filter_upwards [hv k] with p hp
      rw [hp]
      rfl
    have hγL : Tendsto (fun k => eLpNorm (fun p : Space × ℝ => M.pull (M.push (timeAverage (δ k) (M.mpull fun x t => w (s.Tb x t)))) p.1 p.2 - w (M.mpull s.Tb p.1 p.2)) 2 (surfaceMeasure (M.Ω 0) τ)) atTop (𝓝 0) := by
      refine (hQWb.tendsto_average M hτ hgood hWbL hδlim hδτ).congr fun k => eLpNorm_congr_ae ?_
      filter_upwards [hγ k] with p hp
      rw [hp]
      rfl
    have hGL : Tendsto (fun k => eLpNorm (fun p : Space × ℝ => M.pull (G k) p.1 p.2 - ψ (M.mpull s.T p.1 p.2) • -M.mpull s.g p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ)) atTop (𝓝 0) := by
      have h1 := hQΓ.tendsto_average M hτ M.good_volume hΓL hδlim hδτ
      have h2 : Tendsto (fun k => ENNReal.ofReal (3 * A * |δ k|) * (3 * eLpNorm (fun p : Space × ℝ => M.mpull (fun x t => ψ (s.T x t) • -s.g x t) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ))) atTop (𝓝 0) := by
        have h3 : Tendsto (fun k => ENNReal.ofReal (3 * A * |δ k|)) atTop (𝓝 0) := by
          have h4 : Tendsto (fun k => 3 * A * |δ k|) atTop (𝓝 0) := by simpa using (hδlim0.abs).const_mul (3 * A)
          simpa using ENNReal.tendsto_ofReal h4
        have h5 := ENNReal.Tendsto.mul_const (b := 3 * eLpNorm (fun p : Space × ℝ => M.mpull (fun x t => ψ (s.T x t) • -s.g x t) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ)) h3
          (Or.inr (ENNReal.mul_ne_top (by norm_num) hΓL.eLpNorm_ne_top))
        rwa [zero_mul] at h5
      have h6 := h2.add h1
      rw [add_zero] at h6
      refine tendsto_zero_of_le h6 fun k => ?_
      exact (eLpNorm_tri _ (fun p : Space × ℝ => timeAverage (δ k) (M.mpull fun x t => ψ (s.T x t) • -s.g x t) p.1 p.2) _).trans (add_le_add (hGb k) le_rfl)
    -- the energy law
    have en : ∀ k, 0 ≤ σ * (∫ p, M.pull (M.push (timeAverage (δ k) (M.mpull fun x t => w (s.Tb x t)))) p.1 p.2 * s.j p.1 p.2 ∂surfaceMeasure (M.Ω 0) τ +
        ∫ p, M.pull (M.push (timeAverage (δ k) (M.mpull fun x t => w (s.T x t)))) p.1 p.2 * s.pull s.f p.1 p.2 ∂bodyMeasure (M.Ω 0) τ +
        ∫ p, s.pull s.q p.1 p.2 ⬝ᵥ M.pull (G k) p.1 p.2 ∂bodyMeasure (M.Ω 0) τ +
        ∫ p, M.pull (M.push (timeAverage (δ k) (M.mpull fun x t => w (s.T x t)))) p.1 p.2 * (s.pull s.J p.1 p.2 ⬝ᵥ s.pull s.E p.1 p.2) ∂bodyMeasure (M.Ω 0) τ) := by
      intro k
      have e := s.energy _ _ _ _ (hG k)
      have i1 := hhL.integrable_mul (hG k).mem_dt
      have i2 := integrable_dot hqL (hG k).mem_grad
      have i3 : Integrable (fun p : Space × ℝ => (s.pull s.J p.1 p.2 ⬝ᵥ s.pull s.E p.1 p.2) * M.pull (M.push (timeAverage (δ k) (M.mpull fun x t => w (s.T x t)))) p.1 p.2) (bodyMeasure (M.Ω 0) τ) :=
        iJE.mul_bdd (c := B) (hvm k) (hvB k)
      have e1 := integral_add (i1.add i2) i3
      have e2 := integral_add i1 i2
      have h0 := s.storage_nonneg hwc hanti hwB (hδτ k)
      have e3 : ∫ p, s.pull s.h p.1 p.2 * M.pull (M.push fun y t => (δ k)⁻¹ * (M.mpull (fun x t => w (s.T x t)) y t - M.mpull (fun x t => w (s.T x t)) y (t - δ k))) p.1 p.2 ∂bodyMeasure (M.Ω 0) τ =
          -((δ k)⁻¹ * ∫ p, s.mpull s.h p.1 p.2 * (s.mpull (fun x t => w (s.T x t)) p.1 (p.2 - δ k) - s.mpull (fun x t => w (s.T x t)) p.1 p.2) ∂bodyMeasure (s.Ω 0) τ) := by
        rw [← integral_const_mul, ← integral_neg]
        refine integral_congr_ae ?_
        filter_upwards [hbcl] with p hp
        rw [← M.mpull_eq _ hp, ← M.mpull_eq _ hp, M.mpull_push _ hp]
        ring
      have e4 : ∫ p, (s.pull s.J p.1 p.2 ⬝ᵥ s.pull s.E p.1 p.2) * M.pull (M.push (timeAverage (δ k) (M.mpull fun x t => w (s.T x t)))) p.1 p.2 ∂bodyMeasure (M.Ω 0) τ =
          ∫ p, M.pull (M.push (timeAverage (δ k) (M.mpull fun x t => w (s.T x t)))) p.1 p.2 * (s.pull s.J p.1 p.2 ⬝ᵥ s.pull s.E p.1 p.2) ∂bodyMeasure (M.Ω 0) τ :=
        integral_congr_ae (ae_of_all _ fun p => mul_comm _ _)
      have e5 : ∫ p, M.pull (M.push (timeAverage (δ k) (M.mpull fun x t => w (s.Tb x t)))) p.1 p.2 * s.j p.1 p.2 ∂surfaceMeasure (M.Ω 0) τ +
          ∫ p, M.pull (M.push (timeAverage (δ k) (M.mpull fun x t => w (s.T x t)))) p.1 p.2 * s.pull s.f p.1 p.2 ∂bodyMeasure (M.Ω 0) τ +
          ∫ p, s.pull s.q p.1 p.2 ⬝ᵥ M.pull (G k) p.1 p.2 ∂bodyMeasure (M.Ω 0) τ +
          ∫ p, M.pull (M.push (timeAverage (δ k) (M.mpull fun x t => w (s.T x t)))) p.1 p.2 * (s.pull s.J p.1 p.2 ⬝ᵥ s.pull s.E p.1 p.2) ∂bodyMeasure (M.Ω 0) τ =
          (δ k)⁻¹ * ∫ p, s.mpull s.h p.1 p.2 * (s.mpull (fun x t => w (s.T x t)) p.1 (p.2 - δ k) - s.mpull (fun x t => w (s.T x t)) p.1 p.2) ∂bodyMeasure (s.Ω 0) τ := by
        rw [← e, ← e4]
        have e6 : ∫ p, (s.pull s.h p.1 p.2 * M.pull (M.push fun y t => (δ k)⁻¹ * (M.mpull (fun x t => w (s.T x t)) y t - M.mpull (fun x t => w (s.T x t)) y (t - δ k))) p.1 p.2 +
            s.pull s.q p.1 p.2 ⬝ᵥ M.pull (G k) p.1 p.2 + (s.pull s.J p.1 p.2 ⬝ᵥ s.pull s.E p.1 p.2) * M.pull (M.push (timeAverage (δ k) (M.mpull fun x t => w (s.T x t)))) p.1 p.2) ∂bodyMeasure (M.Ω 0) τ =
            ∫ p, s.pull s.h p.1 p.2 * M.pull (M.push fun y t => (δ k)⁻¹ * (M.mpull (fun x t => w (s.T x t)) y t - M.mpull (fun x t => w (s.T x t)) y (t - δ k))) p.1 p.2 ∂bodyMeasure (M.Ω 0) τ +
            ∫ p, s.pull s.q p.1 p.2 ⬝ᵥ M.pull (G k) p.1 p.2 ∂bodyMeasure (M.Ω 0) τ +
            ∫ p, (s.pull s.J p.1 p.2 ⬝ᵥ s.pull s.E p.1 p.2) * M.pull (M.push (timeAverage (δ k) (M.mpull fun x t => w (s.T x t)))) p.1 p.2 ∂bodyMeasure (M.Ω 0) τ :=
          e1.trans (congrArg (· + _) e2)
        rw [e6, e3]
        ring
      rw [e5, ← mul_assoc]
      refine mul_nonneg ?_ h0
      rw [hδdef]
      simp only [mul_inv]
      rw [← mul_assoc, mul_inv_cancel₀ hσ0, one_mul, ← mul_inv]
      exact (inv_pos.2 (hpos k)).le
    -- the limit
    have L1 := tendsto_integral_mul_L1 hγm hγB s.integrable_j hγL
    have L2 := tendsto_integral_mul_L1 hvm hvB s.integrable_f hvL
    have L3 := tendsto_integral_dot (fun k => (hG k).mem_grad) hΓL hqL hGL
    have L4 := tendsto_integral_mul_L1 hvm hvB iJE hvL
    exact ge_of_tendsto' ((((L1.add L2).add L3).add L4).const_mul σ) en
  have k1 := key 1 abs_one
  have k2 := key (-1) (by rw [abs_neg, abs_one])
  linarith

end MovingBody

end MaterialSecondLaw
