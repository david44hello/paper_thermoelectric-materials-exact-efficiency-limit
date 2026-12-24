/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.MovingAverage

/-! # The term with the stored energy on a moving body -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

open scoped ENNReal NNReal ContDiff

namespace MaterialSecondLaw

namespace Moving

/-- The integral of a nonincreasing function lies below its first value times the length, for both directions. -/
theorem integral_antitone_le {φ : ℝ → ℝ} (hφ : Antitone φ) (hc : Continuous φ) (a b : ℝ) : ∫ x in a..b, φ x ≤ φ a * (b - a) := by
  rcases le_total a b with h | h
  · have h1 := intervalIntegral.integral_mono_on (μ := volume) h (hc.intervalIntegrable a b) (intervalIntegrable_const (c := φ a)) fun x hx => hφ hx.1
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h1
    exact h1
  · have h1 := intervalIntegral.integral_mono_on (μ := volume) h (intervalIntegrable_const (c := φ a)) (hc.intervalIntegrable b a) fun x hx => hφ hx.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    rw [intervalIntegral.integral_symm]
    linarith

end Moving

open Moving

namespace Motion

variable {τ : ℝ} (M : Motion τ)

/-- Shifts in time of square integrable functions are square integrable. -/
theorem Quasi.memLp_shift {E : Type*} [NormedAddCommGroup E] {f : Space → ℝ → E} (hf : M.Quasi f) (hτ : 0 < τ)
    (h : MemLp (fun p : Space × ℝ => f p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ)) {σ : ℝ} (hσ : |σ| ≤ τ) :
    MemLp (fun p : Space × ℝ => f p.1 (p.2 + σ)) 2 (bodyMeasure (M.Ω 0) τ) := by
  have := M.good_volume.finite
  have h1 := hf.memLp_long M hτ M.good_volume h
  have hσ' := abs_le.1 hσ
  have hsub : Ioc (0 + σ) (τ + σ) ⊆ Ioc (-τ) (2 * τ) := Ioc_subset_Ioc (by linarith) (by linarith)
  have h2 := h1.mono_measure (Measure.prod_mono (le_refl (volume.restrict (M.Ω 0))) (Measure.restrict_mono hsub (le_refl volume)))
  have h3 := (measurePreserving_add_right (volume : Measure ℝ) σ).restrict_preimage (s := Ioc (0 + σ) (τ + σ)) measurableSet_Ioc
  have e : (fun t : ℝ => t + σ) ⁻¹' Ioc (0 + σ) (τ + σ) = Ioc 0 τ := by
    ext t
    simp
  rw [e] at h3
  exact h2.comp_measurePreserving ((MeasurePreserving.id (volume.restrict (M.Ω 0))).prod h3)

end Motion

variable {ι : Type*} {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ}

/-- The term with the stored energy has a sign: with the weight `w`, nonincreasing, the integral of `h (w(T)(t - δ) - w(T)(t))` is not negative. -/
theorem MovingBody.storage_nonneg (s : MovingBody mat Tmin Tmax τ) {w : ℝ → ℝ} (hw : Continuous w) (hanti : Antitone w) {B : ℝ} (hwB : ∀ x, |w x| ≤ B) {δ : ℝ} (hδτ : |δ| ≤ τ) :
    0 ≤ ∫ p, s.mpull s.h p.1 p.2 * (s.mpull (fun x t => w (s.T x t)) p.1 (p.2 - δ) - s.mpull (fun x t => w (s.T x t)) p.1 p.2) ∂bodyMeasure (s.Ω 0) τ := by
  set M := s.toMotion with hM
  have hτ := s.τ_pos
  have hfinb : IsFiniteMeasure (bodyMeasure (M.Ω 0) τ) := M.isFinite_body
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hwB 0)
  have hhm : Measurable fun p : Space × ℝ => s.h p.1 p.2 := s.measurable.2.2.1
  have hTm : Measurable fun p : Space × ℝ => s.T p.1 p.2 := s.measurable.1
  have hWm : Measurable fun p : Space × ℝ => (fun x t => w (s.T x t)) p.1 p.2 := hw.measurable.comp hTm
  have hQh : M.Quasi (M.mpull s.h) := M.quasi_mpull hhm fun x t => (s.periodic x t).2.2.2.2.2.1
  have hQW : M.Quasi (M.mpull fun x t => w (s.T x t)) := M.quasi_mpull hWm fun x t => by show w (s.T x (t + τ)) = _; rw [(s.periodic x t).1]
  have hhL : MemLp (fun p : Space × ℝ => M.mpull s.h p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ) := by
    refine (memLp_congr_ae ?_).1 s.mem.2.2.2.2
    exact M.good_volume.pull_ae M _ s.h
  have hhL' := hQh.memLp_shift M hτ hhL hδτ
  have ih : Integrable (fun p : Space × ℝ => M.mpull s.h p.1 p.2) (bodyMeasure (M.Ω 0) τ) := hhL.integrable (by norm_num)
  have ih' : Integrable (fun p : Space × ℝ => M.mpull s.h p.1 (p.2 + δ)) (bodyMeasure (M.Ω 0) τ) := hhL'.integrable (by norm_num)
  have hWB : ∀ y t, |M.mpull (fun x t => w (s.T x t)) y t| ≤ B := fun y t => hwB _
  have hWm' : Measurable fun p : Space × ℝ => M.mpull (fun x t => w (s.T x t)) p.1 p.2 := hQW.meas.measurable
  have hsh : ∀ σ : ℝ, Measurable fun p : Space × ℝ => (p.1, p.2 + σ) := fun σ => measurable_fst.prodMk (measurable_snd.add_const σ)
  -- the function of the stored energy
  set H : Space → ℝ → ℝ := fun y η => ∫ ζ in (0 : ℝ)..η, w (s.θ y 0 ζ) with hH
  have hθc : ∀ y, Continuous fun ζ => w (s.θ y 0 ζ) := fun y => hw.comp (s.θ_continuous y 0)
  have hθa : ∀ y, Antitone fun ζ => w (s.θ y 0 ζ) := fun y => hanti.comp_monotone (s.θ_monotone y 0)
  have hHm : Measurable fun p : Space × ℝ => H p.1 p.2 := by
    have h1 : Measurable (Function.uncurry fun (ζ : ℝ) (y : Space) => s.θ y 0 ζ) :=
      measurable_uncurry_of_continuous_of_measurable (fun y => s.θ_continuous y 0) fun ζ => (s.θ_measurable ζ).comp (measurable_id.prodMk measurable_const)
    have h2 : StronglyMeasurable fun q : (Space × ℝ) × ℝ => w (s.θ q.1.1 0 (q.1.2 * q.2)) :=
      (hw.measurable.comp (h1.comp (((measurable_snd.comp measurable_fst).mul measurable_snd).prodMk (measurable_fst.comp measurable_fst)))).stronglyMeasurable
    have h3 : (fun p : Space × ℝ => H p.1 p.2) = fun p : Space × ℝ => p.2 * ∫ σ in (0 : ℝ)..1, w (s.θ p.1 0 (p.2 * σ)) := by
      funext p
      rw [intervalIntegral.mul_integral_comp_mul_left (f := fun ζ => w (s.θ p.1 0 ζ)), mul_zero, mul_one]
    rw [h3]
    refine measurable_snd.mul ?_
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact (h2.integral_prod_right' (ν := volume.restrict (Ioc 0 1))).measurable
  have hHb : ∀ y η, |H y η| ≤ B * |η| := fun y η => by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := η) (f := fun ζ => w (s.θ y 0 ζ)) (C := B) fun ζ _ => hwB _
    rwa [sub_zero] at h
  have hHineq : ∀ y a b, H y b - H y a ≤ w (s.θ y 0 a) * (b - a) := fun y a b => by
    have h1 : H y b - H y a = ∫ ζ in a..b, w (s.θ y 0 ζ) :=
      intervalIntegral.integral_interval_sub_left ((hθc y).intervalIntegrable _ _) ((hθc y).intervalIntegrable _ _)
    rw [h1]
    exact integral_antitone_le (hθa y) (hθc y) a b
  have hTθ : ∀ y ∈ M.Ω 0, ∀ t, M.mpull (fun x t => w (s.T x t)) y t = w (s.θ y 0 (M.mpull s.h y t)) := by
    intro y hy t
    have hyc := subset_closure hy
    have e : M.Z t 0 y = M.X t 0 y := M.Z_eq hyc
    show w (s.T (M.Z t 0 y) t) = w (s.θ y 0 (s.h (M.Z t 0 y) t))
    rw [e, s.storage t _ ((M.mapsTo t 0).1 hy), s.θ_moves t 0 y hy]
  have hK : StronglyMeasurable fun p : Space × ℝ => (fun y t => H y (M.mpull s.h y t)) p.1 p.2 :=
    (hHm.comp (measurable_fst.prodMk hQh.meas.measurable)).stronglyMeasurable
  have hKadd : ∀ y ∈ M.Ω 0, ∀ t, (fun y t => H y (M.mpull s.h y t)) y (t + τ) = (fun y t => H y (M.mpull s.h y t)) (M.Z τ 0 y) t := by
    intro y hy t
    have hyc := subset_closure hy
    have e1 : s.θ (M.Z τ 0 y) 0 = s.θ y 0 := by
      rw [M.Z_eq hyc]
      have h1 := s.θ_moves τ 0 y hy
      have h2 := s.θ_periodic (s.X τ 0 y) 0
      rw [zero_add] at h2
      rw [← h1, h2]
    show ∫ ζ in (0 : ℝ)..M.mpull s.h y (t + τ), w (s.θ y 0 ζ) = ∫ ζ in (0 : ℝ)..M.mpull s.h (M.Z τ 0 y) t, w (s.θ (M.Z τ 0 y) 0 ζ)
    rw [e1, hQh.add y hyc]
  have iK : Integrable (fun p : Space × ℝ => H p.1 (M.mpull s.h p.1 p.2)) (bodyMeasure (M.Ω 0) τ) :=
    (ih.abs.const_mul B).mono' hK.aestronglyMeasurable (ae_of_all _ fun p => hHb _ _)
  have iK' : Integrable (fun p : Space × ℝ => H p.1 (M.mpull s.h p.1 (p.2 + δ))) (bodyMeasure (M.Ω 0) τ) :=
    (ih'.abs.const_mul B).mono' (hK.comp_measurable (hsh δ)).aestronglyMeasurable (ae_of_all _ fun p => hHb _ _)
  have eK := M.integral_shift (f := fun y t => H y (M.mpull s.h y t)) (σ := δ) hK hKadd iK iK' hτ
  -- the product
  have hPm : StronglyMeasurable fun p : Space × ℝ => (fun y t => M.mpull s.h y t * M.mpull (fun x t => w (s.T x t)) y (t - δ)) p.1 p.2 :=
    (hQh.meas.measurable.mul (hWm'.comp (measurable_fst.prodMk (measurable_snd.sub_const δ)))).stronglyMeasurable
  have hPadd : ∀ y ∈ M.Ω 0, ∀ t, (fun y t => M.mpull s.h y t * M.mpull (fun x t => w (s.T x t)) y (t - δ)) y (t + τ) =
      (fun y t => M.mpull s.h y t * M.mpull (fun x t => w (s.T x t)) y (t - δ)) (M.Z τ 0 y) t := by
    intro y hy t
    have hyc := subset_closure hy
    show M.mpull s.h y (t + τ) * M.mpull (fun x t => w (s.T x t)) y (t + τ - δ) = _
    rw [show t + τ - δ = t - δ + τ by ring, hQh.add y hyc, hQW.add y hyc]
  have iP : Integrable (fun p : Space × ℝ => M.mpull s.h p.1 p.2 * M.mpull (fun x t => w (s.T x t)) p.1 (p.2 - δ)) (bodyMeasure (M.Ω 0) τ) :=
    ih.mul_bdd (c := B) (hWm'.comp (measurable_fst.prodMk (measurable_snd.sub_const δ))).aestronglyMeasurable (ae_of_all _ fun p => hWB _ _)
  have iP' : Integrable (fun p : Space × ℝ => M.mpull s.h p.1 (p.2 + δ) * M.mpull (fun x t => w (s.T x t)) p.1 (p.2 + δ - δ)) (bodyMeasure (M.Ω 0) τ) :=
    ih'.mul_bdd (c := B) (hWm'.comp (measurable_fst.prodMk ((measurable_snd.add_const δ).sub_const δ))).aestronglyMeasurable (ae_of_all _ fun p => hWB _ _)
  have eP := M.integral_shift (f := fun y t => M.mpull s.h y t * M.mpull (fun x t => w (s.T x t)) y (t - δ)) (σ := δ) hPm hPadd iP iP' hτ
  have iR : Integrable (fun p : Space × ℝ => M.mpull s.h p.1 p.2 * M.mpull (fun x t => w (s.T x t)) p.1 p.2) (bodyMeasure (M.Ω 0) τ) :=
    ih.mul_bdd (c := B) hWm'.aestronglyMeasurable (ae_of_all _ fun p => hWB _ _)
  have e1 : ∫ p, M.mpull s.h p.1 p.2 * (M.mpull (fun x t => w (s.T x t)) p.1 (p.2 - δ) - M.mpull (fun x t => w (s.T x t)) p.1 p.2) ∂bodyMeasure (M.Ω 0) τ =
      ∫ p, (M.mpull s.h p.1 (p.2 + δ) * M.mpull (fun x t => w (s.T x t)) p.1 (p.2 + δ - δ) - M.mpull s.h p.1 p.2 * M.mpull (fun x t => w (s.T x t)) p.1 p.2) ∂bodyMeasure (M.Ω 0) τ := by
    rw [integral_sub iP' iR]
    simp only [mul_sub]
    rw [integral_sub iP iR]
    congr 1
    exact eP.symm
  have e2 : (0 : ℝ) = ∫ p, (H p.1 (M.mpull s.h p.1 (p.2 + δ)) - H p.1 (M.mpull s.h p.1 p.2)) ∂bodyMeasure (M.Ω 0) τ := by
    rw [integral_sub iK' iK]
    exact (sub_eq_zero.2 eK).symm
  show 0 ≤ ∫ p, M.mpull s.h p.1 p.2 * (M.mpull (fun x t => w (s.T x t)) p.1 (p.2 - δ) - M.mpull (fun x t => w (s.T x t)) p.1 p.2) ∂bodyMeasure (M.Ω 0) τ
  rw [e1]
  refine (le_of_eq e2).trans (integral_mono_ae (iK'.sub iK) (iP'.sub iR) ?_)
  have hmem : ∀ᵐ p ∂bodyMeasure (M.Ω 0) τ, p.1 ∈ M.Ω 0 := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (M.isOpen 0).measurableSet)
  filter_upwards [hmem] with p hp
  have h1 := hHineq p.1 (M.mpull s.h p.1 p.2) (M.mpull s.h p.1 (p.2 + δ))
  rw [← hTθ p.1 hp p.2] at h1
  show H p.1 (M.mpull s.h p.1 (p.2 + δ)) - H p.1 (M.mpull s.h p.1 p.2) ≤
    M.mpull s.h p.1 (p.2 + δ) * M.mpull (fun x t => w (s.T x t)) p.1 (p.2 + δ - δ) - M.mpull s.h p.1 p.2 * M.mpull (fun x t => w (s.T x t)) p.1 p.2
  rw [add_sub_cancel_right]
  linarith

end MaterialSecondLaw
