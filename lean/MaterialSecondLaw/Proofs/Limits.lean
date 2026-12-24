/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.Weight
public import MaterialSecondLaw.Proofs.Interval
public import MaterialSecondLaw.Defs.Main

/-! # Corollaries 1 to 4: exact limits, for every heat exchange that obeys the law -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

namespace MaterialSecondLaw

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι] {mat : ι → ℝ → Coeffs 3} {Tmin Tmax : ℝ}

private lemma measurable_piecewise_of_subtype {β : Type*} [MeasurableSpace β] {s : Set ℝ} [DecidablePred (· ∈ s)]
    (hs : MeasurableSet s) {f g : ℝ → β} (hf : Measurable (fun T : s => f T)) (hg : Measurable g) :
    Measurable (fun T : ℝ => if T ∈ s then f T else g T) := by
  intro t ht
  obtain ⟨v, hv, hv_eq⟩ : ∃ v : Set ℝ, MeasurableSet v ∧ ((↑) : s → ℝ) ⁻¹' v = (fun T : s => f T) ⁻¹' t := hf ht
  have heq : (fun T : ℝ => if T ∈ s then f T else g T) ⁻¹' t = (v ∩ s) ∪ (g ⁻¹' t ∩ sᶜ) := by
    ext x
    by_cases hx : x ∈ s
    · have hmem : x ∈ v ↔ f x ∈ t := by
        have := Set.ext_iff.mp hv_eq ⟨x, hx⟩
        simpa using this
      simp [hx, hmem]
    · simp [hx]
  rw [heq]
  exact (hv.inter hs).union ((hg ht).inter hs.compl)

private lemma measurable_if_mem {β : Type*} [MeasurableSpace β] {s : Set ℝ} [DecidablePred (· ∈ s)]
    (hs : MeasurableSet s) {f g : ℝ → β} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun T : ℝ => if T ∈ s then f T else g T) := by
  intro t ht
  have heq : (fun T : ℝ => if T ∈ s then f T else g T) ⁻¹' t = (f ⁻¹' t ∩ s) ∪ (g ⁻¹' t ∩ sᶜ) := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [heq]
  exact ((hf ht).inter hs).union ((hg ht).inter hs.compl)

private lemma RatioFunction.goodRatio (h : CompactList mat Tmin Tmax) {r : ℝ → ℝ}
    (hr : RatioFunction mat Tmin Tmax r) : GoodRatio Tmin Tmax r where
  measurable := hr.measurable
  bounded := hr.bounded
  nonneg T hT := (prove_interval h hT).2.1.trans (hr.low T hT)

private lemma wr_le_at_min (hpos : 0 < Tmin) (hle : Tmin ≤ Tmax) {r : ℝ → ℝ} (hgr : GoodRatio Tmin Tmax r)
    {T0 T : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) (hT : T ∈ Icc Tmin Tmax) :
    wr r T0 T ≤ wr r T0 Tmin :=
  hgr.wr_antitone hpos hT0 (left_mem_Icc.mpr hle) hT hT.1

private lemma measurable_wr_ite (hpos : 0 < Tmin) {r : ℝ → ℝ} (hgr : GoodRatio Tmin Tmax r)
    {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) :
    Measurable (fun T : ℝ => if T ∈ Icc Tmin Tmax then wr r T0 T else 0) := by
  obtain ⟨K, hK⟩ := hgr.wr_lipschitz hpos hT0
  have hcont : Continuous (fun T : Icc Tmin Tmax => wr r T0 T) :=
    continuousOn_iff_continuous_restrict.mp hK.continuousOn
  exact measurable_piecewise_of_subtype measurableSet_Icc hcont.measurable measurable_const

private lemma integrable_wr (hpos : 0 < Tmin) (hle : Tmin ≤ Tmax) {r : ℝ → ℝ} (hgr : GoodRatio Tmin Tmax r)
    {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Icc Tmin Tmax)ᶜ = 0) :
    Integrable (wr r T0) μ := by
  have hae : ∀ᵐ T ∂μ, T ∈ Icc Tmin Tmax := ae_iff.mpr hμ
  have h_eq : (fun T => if T ∈ Icc Tmin Tmax then wr r T0 T else 0) =ᵐ[μ] wr r T0 :=
    hae.mono fun T hT => if_pos hT
  have haesm : AEStronglyMeasurable (wr r T0) μ :=
    (measurable_wr_ite hpos hgr hT0).aestronglyMeasurable.congr h_eq
  refine (integrable_const (wr r T0 Tmin)).mono' haesm ?_
  filter_upwards [hae] with T hT
  rw [Real.norm_of_nonneg (wr_pos r T0 T).le]
  exact wr_le_at_min hpos hle hgr hT0 hT

/-- `a`, continued by `1`, is one of the functions `r` of the law. -/
lemma ratioFunction_aLow (h : CompactList mat Tmin Tmax) :
    RatioFunction mat Tmin Tmax (fun T => if T ∈ Icc Tmin Tmax then aLow mat T else 1) where
  measurable := measurable_piecewise_of_subtype measurableSet_Icc (prove_measurable_ab h).1 measurable_const
  bounded := ⟨1, fun T hT => by
    simp only [if_pos hT]
    rw [abs_of_nonneg (prove_interval h hT).2.1]
    exact (prove_interval h hT).2.2.1⟩
  low T hT := by
    simp only [if_pos hT]
    exact le_rfl
  high T hT := by
    simp only [if_pos hT]
    exact (ENNReal.ofReal_le_ofReal (prove_interval h hT).2.2.1).trans
      (by rw [ENNReal.ofReal_one]; exact (prove_interval h hT).2.2.2)

/-- The weight for `r = a`. -/
lemma wr_aLow_eq {T1 T2 : ℝ} (hT1 : T1 ∈ Icc Tmin Tmax) (hT2 : T2 ∈ Icc Tmin Tmax) :
    wr (fun T => if T ∈ Icc Tmin Tmax then aLow mat T else 1) T1 T2 = Real.exp (-intLow mat T1 T2) := by
  unfold wr intLow
  apply congrArg Real.exp
  apply congrArg Neg.neg
  refine intervalIntegral.integral_congr fun s hs => ?_
  have hs' : s ∈ Icc Tmin Tmax := Icc_subset_Icc (le_min hT1.1 hT2.1) (max_le hT1.2 hT2.2) hs
  simp only [if_pos hs']

/-- Generators. -/
theorem prove_generator (h : CompactList mat Tmin Tmax) {Q : HeatExchange} (hQ : Q.ObeysLaw mat Tmin Tmax) {Tc Th : ℝ} (hTc : Tc ∈ Icc Tmin Tmax)
    (hTh : Th ∈ Icc Tmin Tmax) (hle : Tc ≤ Th) (hin : Q.heatIn (Ioi Th) = 0) (hout : Q.heatOut (Iio Tc) = 0) :
    Q.work ≤ (1 - Real.exp (-intLow mat Tc Th)) * Q.totalIn := by
  haveI := Q.finite_in
  haveI := Q.finite_out
  let r : ℝ → ℝ := fun T => if T ∈ Icc Tmin Tmax then aLow mat T else 1
  have hr : RatioFunction mat Tmin Tmax r := ratioFunction_aLow h
  have hgr : GoodRatio Tmin Tmax r := hr.goodRatio h
  have hlaw : ∫ T, wr r Tc T ∂Q.heatIn - ∫ T, wr r Tc T ∂Q.heatOut ≤ 0 := hQ.law r hr Tc hTc
  have hwr_Th : wr r Tc Th = Real.exp (-intLow mat Tc Th) := wr_aLow_eq hTc hTh
  have h_in_ae : ∀ᵐ T ∂Q.heatIn, wr r Tc Th ≤ wr r Tc T := by
    have h1 : ∀ᵐ T ∂Q.heatIn, T ∈ Icc Tmin Tmax := ae_iff.mpr hQ.in_range
    have h2 : ∀ᵐ T ∂Q.heatIn, T ≤ Th := ae_iff.mpr (by
      rw [show {T : ℝ | ¬ T ≤ Th} = Ioi Th from by ext T; exact not_le]
      exact hin)
    filter_upwards [h1, h2] with T hT hTle
    exact hgr.wr_antitone h.pos hTc hT hTh hTle
  have h_in : Real.exp (-intLow mat Tc Th) * Q.totalIn ≤ ∫ T, wr r Tc T ∂Q.heatIn := by
    have hmono := integral_mono_ae (integrable_const (wr r Tc Th)) (integrable_wr h.pos h.le hgr hTc hQ.in_range) h_in_ae
    rw [hwr_Th] at hmono
    simpa only [integral_const, smul_eq_mul, HeatExchange.totalIn, Measure.real_def, mul_comm] using hmono
  have h_out_ae : ∀ᵐ T ∂Q.heatOut, wr r Tc T ≤ 1 := by
    have h1 : ∀ᵐ T ∂Q.heatOut, T ∈ Icc Tmin Tmax := ae_iff.mpr hQ.out_range
    have h2 : ∀ᵐ T ∂Q.heatOut, Tc ≤ T := ae_iff.mpr (by
      rw [show {T : ℝ | ¬ Tc ≤ T} = Iio Tc from by ext T; exact not_le]
      exact hout)
    filter_upwards [h1, h2] with T hT hTge
    rw [← wr_self r Tc]
    exact hgr.wr_antitone h.pos hTc hTc hT hTge
  have h_out : ∫ T, wr r Tc T ∂Q.heatOut ≤ Q.totalOut := by
    have hmono := integral_mono_ae (integrable_wr h.pos h.le hgr hTc hQ.out_range) (integrable_const (1 : ℝ)) h_out_ae
    simpa only [integral_const, smul_eq_mul, mul_one, HeatExchange.totalOut, Measure.real_def] using hmono
  unfold HeatExchange.work
  linarith

/-- Refrigerators and heat pumps. -/
theorem prove_refrigerator (h : CompactList mat Tmin Tmax) {Q : HeatExchange} (hQ : Q.ObeysLaw mat Tmin Tmax) {Tc Th : ℝ} (hTc : Tc ∈ Icc Tmin Tmax)
    (hTh : Th ∈ Icc Tmin Tmax) (hle : Tc ≤ Th) (hb : HighBounded mat (Icc Tc Th)) (hin : Q.heatIn (Ioi Tc) = 0) (hout : Q.heatOut (Iio Th) = 0) :
    Q.totalIn * (Real.exp (intHigh mat Tc Th) - 1) ≤ -Q.work ∧ Q.totalOut * (1 - Real.exp (-intHigh mat Tc Th)) ≤ -Q.work := by
  haveI := Q.finite_in
  haveI := Q.finite_out
  rcases hb with ⟨B, hB⟩
  let bExt : ℝ → ENNReal := fun T => if T ∈ Icc Tmin Tmax then bHigh mat T else 1
  have hbExt : Measurable bExt :=
    measurable_piecewise_of_subtype measurableSet_Icc (prove_measurable_ab h).2 measurable_const
  let r : ℝ → ℝ := fun T => if T ∈ Icc Tc Th then (bHigh mat T).toReal else 1
  have hr : RatioFunction mat Tmin Tmax r := {
    measurable := by
      have heq : r = fun T => if T ∈ Icc Tc Th then (bExt T).toReal else 1 := by
        ext T
        by_cases hT : T ∈ Icc Tc Th
        · have hT' : T ∈ Icc Tmin Tmax := ⟨hTc.1.trans hT.1, hT.2.trans hTh.2⟩
          simp only [r, bExt, if_pos hT, if_pos hT']
        · simp only [r, if_neg hT]
      rw [heq]
      exact measurable_if_mem measurableSet_Icc hbExt.ennreal_toReal measurable_const
    bounded := by
      refine ⟨max 1 (ENNReal.ofReal B).toReal, fun T _ => ?_⟩
      by_cases hT' : T ∈ Icc Tc Th
      · simp only [r, if_pos hT']
        rw [abs_of_nonneg ENNReal.toReal_nonneg]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB T hT')).trans (le_max_right _ _)
      · simp only [r, if_neg hT', abs_one]
        exact le_max_left _ _
    low := by
      intro T hT
      by_cases hT' : T ∈ Icc Tc Th
      · simp only [r, if_pos hT']
        have hb_ne_top : bHigh mat T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hB T hT')
        have h1_le : (1 : ℝ) ≤ (bHigh mat T).toReal := by
          simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hb_ne_top (prove_interval h hT).2.2.2
        exact (prove_interval h hT).2.2.1.trans h1_le
      · simp only [r, if_neg hT']
        exact (prove_interval h hT).2.2.1
    high := by
      intro T hT
      by_cases hT' : T ∈ Icc Tc Th
      · simp only [r, if_pos hT']
        have hb_ne_top : bHigh mat T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hB T hT')
        exact (ENNReal.ofReal_toReal hb_ne_top).le
      · simp only [r, if_neg hT', ENNReal.ofReal_one]
        exact (prove_interval h hT).2.2.2
  }
  have hgr : GoodRatio Tmin Tmax r := hr.goodRatio h
  have hlaw : ∫ T, wr r Tc T ∂Q.heatIn - ∫ T, wr r Tc T ∂Q.heatOut ≤ 0 := hQ.law r hr Tc hTc
  have hwr_Th : wr r Tc Th = Real.exp (-intHigh mat Tc Th) := by
    unfold wr intHigh
    apply congrArg Real.exp
    apply congrArg Neg.neg
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hle] at hs
    simp only [r, if_pos hs]
  have h_in_ae : ∀ᵐ T ∂Q.heatIn, (1 : ℝ) ≤ wr r Tc T := by
    have h1 : ∀ᵐ T ∂Q.heatIn, T ∈ Icc Tmin Tmax := ae_iff.mpr hQ.in_range
    have h2 : ∀ᵐ T ∂Q.heatIn, T ≤ Tc := ae_iff.mpr (by
      rw [show {T : ℝ | ¬ T ≤ Tc} = Ioi Tc from by ext T; exact not_le]
      exact hin)
    filter_upwards [h1, h2] with T hT hTle
    rw [← wr_self r Tc]
    exact hgr.wr_antitone h.pos hTc hT hTc hTle
  have h_in : Q.totalIn ≤ ∫ T, wr r Tc T ∂Q.heatIn := by
    have hmono := integral_mono_ae (integrable_const (1 : ℝ)) (integrable_wr h.pos h.le hgr hTc hQ.in_range) h_in_ae
    simpa only [integral_const, smul_eq_mul, mul_one, HeatExchange.totalIn, Measure.real_def] using hmono
  have h_out_ae : ∀ᵐ T ∂Q.heatOut, wr r Tc T ≤ wr r Tc Th := by
    have h1 : ∀ᵐ T ∂Q.heatOut, T ∈ Icc Tmin Tmax := ae_iff.mpr hQ.out_range
    have h2 : ∀ᵐ T ∂Q.heatOut, Th ≤ T := ae_iff.mpr (by
      rw [show {T : ℝ | ¬ Th ≤ T} = Iio Th from by ext T; exact not_le]
      exact hout)
    filter_upwards [h1, h2] with T hT hTge
    exact hgr.wr_antitone h.pos hTc hTh hT hTge
  have h_out : ∫ T, wr r Tc T ∂Q.heatOut ≤ Q.totalOut * Real.exp (-intHigh mat Tc Th) := by
    have hmono := integral_mono_ae (integrable_wr h.pos h.le hgr hTc hQ.out_range) (integrable_const (wr r Tc Th)) h_out_ae
    rw [hwr_Th] at hmono
    simpa only [integral_const, smul_eq_mul, HeatExchange.totalOut, Measure.real_def] using hmono
  have hkey : Q.totalIn ≤ Q.totalOut * Real.exp (-intHigh mat Tc Th) := by linarith
  have hkey2 : Q.totalIn * Real.exp (intHigh mat Tc Th) ≤ Q.totalOut := by
    have hmul := mul_le_mul_of_nonneg_right hkey (Real.exp_pos (intHigh mat Tc Th)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    exact hmul
  unfold HeatExchange.work
  exact ⟨by linarith, by linarith⟩

private lemma ae_eq_const_dirac (a : ℝ) (f : ℝ → ℝ) : (fun _ => f a) =ᵐ[Measure.dirac a] f := by
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {x : ℝ | ¬ f a = f x} ⊆ {a}ᶜ := fun x hx hxa =>
    hx (by simp [Set.mem_singleton_iff.mp hxa])
  refine measure_mono_null hsub ?_
  rw [Measure.dirac_apply' a (measurableSet_singleton a).compl]
  simp

private lemma integrable_dirac_real (a : ℝ) (f : ℝ → ℝ) : Integrable f (Measure.dirac a) :=
  (integrable_const (f a)).congr (ae_eq_const_dirac a f)

private lemma integral_dirac_real (a : ℝ) (f : ℝ → ℝ) : ∫ x, f x ∂Measure.dirac a = f a := by
  rw [← integral_congr_ae (ae_eq_const_dirac a f), integral_const, smul_eq_mul]
  simp only [Measure.real_def, Measure.dirac_apply' a MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    ENNReal.toReal_one, one_mul]

/-- The weighted sum of the heats of finitely many reservoirs. -/
lemma weighted_ofReservoirs {n : ℕ} (T Q : Fin n → ℝ) (w : ℝ → ℝ) :
    (HeatExchange.ofReservoirs T Q).weighted w = ∑ i : Fin n, Q i * w (T i) := by
  unfold HeatExchange.weighted HeatExchange.ofReservoirs
  dsimp only
  rw [integral_finset_sum_measure (fun i _ => (integrable_dirac_real (T i) w).smul_measure ENNReal.ofReal_ne_top),
      integral_finset_sum_measure (fun i _ => (integrable_dirac_real (T i) w).smul_measure ENNReal.ofReal_ne_top),
      ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [integral_smul_measure, integral_dirac_real, smul_eq_mul]
  rw [← sub_mul]
  refine congrArg (· * w (T i)) ?_
  by_cases hQi : 0 ≤ Q i
  · rw [ENNReal.toReal_ofReal hQi, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hQi), ENNReal.toReal_zero, sub_zero]
  · push_neg at hQi
    rw [ENNReal.ofReal_of_nonpos hQi.le, ENNReal.toReal_zero, ENNReal.toReal_ofReal (neg_nonneg.mpr hQi.le),
      zero_sub, neg_neg]

private lemma ennreal_eq_iSup_min (x : ENNReal) :
    x = ⨆ k : ℕ, min x (ENNReal.ofReal ((k : ℝ) + 1)) := by
  apply le_antisymm
  · by_cases hx : x = ⊤
    · subst hx
      simp only [min_eq_right le_top, top_le_iff]
      by_contra hne
      obtain ⟨k, hk⟩ := exists_nat_gt (⨆ k : ℕ, ENNReal.ofReal ((k : ℝ) + 1)).toReal
      have h1 : ENNReal.ofReal ((k : ℝ) + 1) ≤ ⨆ k : ℕ, ENNReal.ofReal ((k : ℝ) + 1) :=
        le_iSup (fun k : ℕ => ENNReal.ofReal ((k : ℝ) + 1)) k
      have h2 : (k : ℝ) + 1 ≤ (⨆ k : ℕ, ENNReal.ofReal ((k : ℝ) + 1)).toReal := by
        have := ENNReal.toReal_mono hne h1
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      linarith
    · obtain ⟨k, hk⟩ := exists_nat_gt x.toReal
      refine le_iSup_of_le k ?_
      have hle : x ≤ ENNReal.ofReal ((k : ℝ) + 1) := by
        rw [← ENNReal.ofReal_toReal hx]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      rw [min_eq_left hle]
  · exact iSup_le fun k => min_le_left _ _

private lemma ennreal_div_le_iff {a b c : ENNReal} (hb0 : b ≠ 0) (hbt : b ≠ ⊤) :
    a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    calc a = a * (b⁻¹ * b) := by rw [ENNReal.inv_mul_cancel hb0 hbt, mul_one]
      _ = (a / b) * b := by rw [div_eq_mul_inv, mul_assoc]
      _ ≤ c * b := mul_le_mul' h le_rfl
  · intro h
    calc a / b = a * b⁻¹ := div_eq_mul_inv a b
      _ ≤ (c * b) * b⁻¹ := mul_le_mul' h le_rfl
      _ = c * (b * b⁻¹) := mul_assoc c b b⁻¹
      _ = c := by rw [ENNReal.mul_inv_cancel hb0 hbt, mul_one]

private lemma ennreal_div_le_div_right {a b c : ENNReal} (h : a ≤ b) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' h le_rfl

private lemma ennreal_ofReal_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    ENNReal.ofReal (a / b) = ENNReal.ofReal a / ENNReal.ofReal b := by
  have hb0 : ENNReal.ofReal b ≠ 0 := (ENNReal.ofReal_pos.mpr hb).ne'
  have hbt : ENNReal.ofReal b ≠ ⊤ := ENNReal.ofReal_ne_top
  calc ENNReal.ofReal (a / b)
      = ENNReal.ofReal (a / b) * (ENNReal.ofReal b * (ENNReal.ofReal b)⁻¹) := by
        rw [ENNReal.mul_inv_cancel hb0 hbt, mul_one]
    _ = (ENNReal.ofReal (a / b) * ENNReal.ofReal b) * (ENNReal.ofReal b)⁻¹ := (mul_assoc _ _ _).symm
    _ = ENNReal.ofReal (a / b * b) * (ENNReal.ofReal b)⁻¹ := by
        rw [← ENNReal.ofReal_mul (div_nonneg ha hb.le)]
    _ = ENNReal.ofReal a / ENNReal.ofReal b := by
        rw [div_mul_cancel₀ a hb.ne', div_eq_mul_inv]

/-- Cooling with heat alone. If the integral of `b / T` is infinite, no cooling is possible. -/
theorem prove_heat_driven (h : CompactList mat Tmin Tmax) {Tc T0 Th Qc Qh : ℝ} (hTc : Tc ∈ Icc Tmin Tmax) (hTh : Th ∈ Icc Tmin Tmax) (h1 : Tc < T0) (h2 : T0 < Th)
    (hQh : 0 < Qh) (hQ : (HeatExchange.ofReservoirs ![Th, Tc, T0] ![Qh, Qc, -(Qh + Qc)]).ObeysLaw mat Tmin Tmax) :
    (∫⁻ s in Icc Tc T0, bHigh mat s / ENNReal.ofReal s ≠ ⊤ →
      Qc / Qh ≤ (1 - Real.exp (-intLow mat T0 Th)) / (Real.exp (∫⁻ s in Icc Tc T0, bHigh mat s / ENNReal.ofReal s).toReal - 1)) ∧
    (∫⁻ s in Icc Tc T0, bHigh mat s / ENNReal.ofReal s = ⊤ → Qc ≤ 0) := by
  have hT0 : T0 ∈ Icc Tmin Tmax := ⟨hTc.1.trans h1.le, h2.le.trans hTh.2⟩
  let aExt : ℝ → ℝ := fun T => if T ∈ Icc Tmin Tmax then aLow mat T else 1
  have haExt : Measurable aExt :=
    measurable_piecewise_of_subtype measurableSet_Icc (prove_measurable_ab h).1 measurable_const
  let bExt : ℝ → ENNReal := fun T => if T ∈ Icc Tmin Tmax then bHigh mat T else 1
  have hbExt : Measurable bExt :=
    measurable_piecewise_of_subtype measurableSet_Icc (prove_measurable_ab h).2 measurable_const
  let r : ℕ → ℝ → ℝ := fun k T =>
    if T ∈ Icc Tc T0 then (min (bExt T) (ENNReal.ofReal ((k : ℝ) + 1))).toReal else aExt T
  have hr : ∀ k : ℕ, RatioFunction mat Tmin Tmax (r k) := fun k => {
    measurable := measurable_if_mem measurableSet_Icc (hbExt.min measurable_const).ennreal_toReal haExt
    bounded := by
      refine ⟨(k : ℝ) + 1, fun T hT => ?_⟩
      by_cases hT' : T ∈ Icc Tc T0
      · simp only [r, if_pos hT']
        rw [abs_of_nonneg ENNReal.toReal_nonneg]
        have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right (bExt T) (ENNReal.ofReal ((k : ℝ) + 1)))
        rwa [ENNReal.toReal_ofReal (by positivity)] at hle'
      · simp only [r, aExt, if_neg hT', if_pos hT]
        rw [abs_of_nonneg (prove_interval h hT).2.1]
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith [(prove_interval h hT).2.2.1]
    low := by
      intro T hT
      by_cases hT' : T ∈ Icc Tc T0
      · simp only [r, bExt, if_pos hT', if_pos hT]
        have hm_ne_top : min (bHigh mat T) (ENNReal.ofReal ((k : ℝ) + 1)) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
        have h1_le_k : (1 : ENNReal) ≤ ENNReal.ofReal ((k : ℝ) + 1) := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (Nat.cast_nonneg k))
        have h1_le_m : (1 : ENNReal) ≤ min (bHigh mat T) (ENNReal.ofReal ((k : ℝ) + 1)) :=
          le_min (prove_interval h hT).2.2.2 h1_le_k
        have h1_real : (1 : ℝ) ≤ (min (bHigh mat T) (ENNReal.ofReal ((k : ℝ) + 1))).toReal := by
          simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hm_ne_top h1_le_m
        exact (prove_interval h hT).2.2.1.trans h1_real
      · simp only [r, aExt, if_neg hT', if_pos hT]
        exact le_rfl
    high := by
      intro T hT
      by_cases hT' : T ∈ Icc Tc T0
      · simp only [r, bExt, if_pos hT', if_pos hT]
        have hm_ne_top : min (bHigh mat T) (ENNReal.ofReal ((k : ℝ) + 1)) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
        rw [ENNReal.ofReal_toReal hm_ne_top]
        exact min_le_left _ _
      · simp only [r, aExt, if_neg hT', if_pos hT]
        exact (ENNReal.ofReal_le_ofReal (prove_interval h hT).2.2.1).trans
          (by rw [ENNReal.ofReal_one]; exact (prove_interval h hT).2.2.2)
  }
  let I : ℕ → ℝ := fun k => ∫ s in Tc..T0, r k s / s
  let R : ℝ := Qh * (1 - Real.exp (-intLow mat T0 Th))
  have h_ineq : ∀ k : ℕ, Qc * (Real.exp (I k) - 1) ≤ R := by
    intro k
    have hlaw' : Qh * wr (r k) T0 Th + Qc * wr (r k) T0 Tc + -(Qh + Qc) * 1 ≤ 0 := by
      have hlaw := hQ.law (r k) (hr k) T0 hT0
      rw [weighted_ofReservoirs, Fin.sum_univ_three] at hlaw
      simpa [wr_self] using hlaw
    have hwr_Th : wr (r k) T0 Th = Real.exp (-intLow mat T0 Th) := by
      unfold wr intLow
      rw [intervalIntegral.integral_of_le h2.le, intervalIntegral.integral_of_le h2.le]
      apply congrArg Real.exp
      apply congrArg Neg.neg
      refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_)
      have hnot : s ∉ Icc Tc T0 := fun hmem => not_lt_of_ge hmem.2 hs.1
      have hmem : s ∈ Icc Tmin Tmax := ⟨hT0.1.trans hs.1.le, hs.2.trans hTh.2⟩
      simp only [r, aExt, if_neg hnot, if_pos hmem]
    have hwr_Tc : wr (r k) T0 Tc = Real.exp (I k) := by
      unfold wr
      rw [intervalIntegral.integral_symm Tc T0, neg_neg]
    rw [hwr_Th, hwr_Tc] at hlaw'
    dsimp only [R]
    linarith
  let gExt : ℕ → ℝ → ENNReal := fun k s => min (bExt s) (ENNReal.ofReal ((k : ℝ) + 1)) / ENNReal.ofReal s
  have h_ofReal_I : ∀ k : ℕ, ENNReal.ofReal (I k) = ∫⁻ s in Icc Tc T0, gExt k s := by
    intro k
    have hgrk : GoodRatio Tmin Tmax (r k) := (hr k).goodRatio h
    have h_int : IntegrableOn (fun s => r k s / s) (Ioc Tc T0) volume :=
      (hgrk.intervalIntegrable h.pos hTc hT0).1
    have h_nonneg : 0 ≤ᵐ[volume.restrict (Ioc Tc T0)] fun s => r k s / s := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
      have hs' : s ∈ Icc Tmin Tmax := ⟨hTc.1.trans hs.1.le, hs.2.trans hT0.2⟩
      exact div_nonneg (hgrk.nonneg s hs') (h.pos.trans_le hs'.1).le
    have hI_eq : I k = ∫ s in Ioc Tc T0, r k s / s := intervalIntegral.integral_of_le h1.le
    rw [hI_eq, ofReal_integral_eq_lintegral_ofReal h_int h_nonneg]
    have hcongr : ∫⁻ s in Ioc Tc T0, ENNReal.ofReal (r k s / s) = ∫⁻ s in Ioc Tc T0, gExt k s := by
      refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_)
      have hs_Icc : s ∈ Icc Tc T0 := ⟨hs.1.le, hs.2⟩
      have hs_pos : 0 < s := h.pos.trans_le (hTc.1.trans hs_Icc.1)
      have hm_ne_top : min (bExt s) (ENNReal.ofReal ((k : ℝ) + 1)) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
      simp only [r, gExt, if_pos hs_Icc]
      rw [ennreal_ofReal_div ENNReal.toReal_nonneg hs_pos, ENNReal.ofReal_toReal hm_ne_top]
    rw [hcongr, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  let L : ENNReal := ∫⁻ s in Icc Tc T0, bHigh mat s / ENNReal.ofReal s
  have hg_meas : ∀ k : ℕ, Measurable (gExt k) := fun k =>
    (hbExt.min measurable_const).div ENNReal.continuous_ofReal.measurable
  have hg_mono : Monotone gExt := fun k m hkm s =>
    ennreal_div_le_div_right (min_le_min_left _ (ENNReal.ofReal_le_ofReal (by
      have : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hkm
      linarith)))
  have h_iSup : (⨆ k : ℕ, ENNReal.ofReal (I k)) = L := by
    simp_rw [h_ofReal_I]
    rw [← lintegral_iSup hg_meas hg_mono]
    refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Icc fun s hs => ?_)
    have hs' : s ∈ Icc Tmin Tmax := ⟨hTc.1.trans hs.1, hs.2.trans hT0.2⟩
    have hs_pos : 0 < s := h.pos.trans_le hs'.1
    have hc0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs_pos).ne'
    have hc_top : ENNReal.ofReal s ≠ ⊤ := ENNReal.ofReal_ne_top
    have hb_eq : bExt s = bHigh mat s := if_pos hs'
    apply le_antisymm
    · exact iSup_le fun k => by
        simp only [gExt, hb_eq]
        exact ennreal_div_le_div_right (min_le_left _ _)
    · rw [ennreal_div_le_iff hc0 hc_top, ennreal_eq_iSup_min (bHigh mat s)]
      refine iSup_le fun k => ?_
      rw [← ennreal_div_le_iff hc0 hc_top]
      exact le_iSup_of_le k (by simp only [gExt, hb_eq]; exact le_rfl)
  have hA_nonneg : 0 ≤ intLow mat T0 Th := by
    unfold intLow
    refine intervalIntegral.integral_nonneg h2.le fun s hs => ?_
    have hs' : s ∈ Icc Tmin Tmax := ⟨hT0.1.trans hs.1, hs.2.trans hTh.2⟩
    exact div_nonneg (prove_interval h hs').2.1 (h.pos.trans_le hs'.1).le
  have h1e_nonneg : 0 ≤ 1 - Real.exp (-intLow mat T0 Th) := by
    have : Real.exp (-intLow mat T0 Th) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_zero] at this
    linarith
  have hR_nonneg : 0 ≤ R := mul_nonneg hQh.le h1e_nonneg
  constructor
  · intro hL_fin
    change L ≠ ⊤ at hL_fin
    have hL_pos : 0 < L := by
      have h_le : (ENNReal.ofReal T0)⁻¹ * volume (Icc Tc T0) ≤ L := by
        rw [← setLIntegral_const]
        refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc fun s hs => ?_)
        have hs' : s ∈ Icc Tmin Tmax := ⟨hTc.1.trans hs.1, hs.2.trans hT0.2⟩
        have h1_le : (1 : ENNReal) ≤ bHigh mat s := (prove_interval h hs').2.2.2
        have hinv : (ENNReal.ofReal T0)⁻¹ ≤ (ENNReal.ofReal s)⁻¹ :=
          ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hs.2)
        rw [div_eq_mul_inv]
        simpa only [one_mul] using mul_le_mul' h1_le hinv
      rw [Real.volume_Icc] at h_le
      have hpos1 : (ENNReal.ofReal T0)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
      have hpos2 : ENNReal.ofReal (T0 - Tc) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr h1)).ne'
      exact lt_of_lt_of_le (ENNReal.mul_pos hpos1 hpos2) h_le
    have hL_toReal_pos : 0 < L.toReal := ENNReal.toReal_pos hL_pos.ne' hL_fin
    have hdenom_pos : 0 < Real.exp L.toReal - 1 := by
      linarith [Real.one_lt_exp_iff.mpr hL_toReal_pos]
    rw [div_le_div_iff₀ hQh hdenom_pos]
    by_cases hQc : Qc ≤ 0
    · have h1' : Qc * (Real.exp L.toReal - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hQc hdenom_pos.le
      have h2' : 0 ≤ (1 - Real.exp (-intLow mat T0 Th)) * Qh := by
        rw [mul_comm]; exact hR_nonneg
      linarith
    · push_neg at hQc
      by_contra hcontra
      push_neg at hcontra
      let y : ℝ := R / Qc + 1
      have hy_pos : 0 < y := by
        have : 0 ≤ R / Qc := div_nonneg hR_nonneg hQc.le
        linarith
      have hy_lt : y < Real.exp L.toReal := by
        have h1' : R < Qc * (Real.exp L.toReal - 1) := by
          dsimp only [R]
          linarith [mul_comm Qh (1 - Real.exp (-intLow mat T0 Th))]
        have h2' : R / Qc < Real.exp L.toReal - 1 := (div_lt_iff₀ hQc).mpr (by linarith)
        linarith
      let M : ℝ := Real.log y
      have hM_lt : M < L.toReal := Real.exp_lt_exp.mp (by rw [Real.exp_log hy_pos]; exact hy_lt)
      have hlt : ENNReal.ofReal M < ⨆ k : ℕ, ENNReal.ofReal (I k) := by
        rw [h_iSup, ← ENNReal.ofReal_toReal hL_fin]
        by_contra hle
        push_neg at hle
        have hM_nonneg : 0 ≤ M := by
          by_contra hneg
          push_neg at hneg
          rw [ENNReal.ofReal_of_nonpos hneg.le] at hle
          exact not_lt_of_ge hle (ENNReal.ofReal_pos.mpr hL_toReal_pos)
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        rw [ENNReal.toReal_ofReal hL_toReal_pos.le, ENNReal.toReal_ofReal hM_nonneg] at this
        linarith
      have ⟨k, hk⟩ : ∃ k : ℕ, ENNReal.ofReal M < ENNReal.ofReal (I k) := by
        by_contra hno
        push_neg at hno
        exact not_lt_of_ge (iSup_le hno) hlt
      have hMk : M < I k := not_le.mp fun hle => not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hk
      have hyk : y < Real.exp (I k) := by
        rw [← Real.exp_log hy_pos]
        exact Real.exp_lt_exp.mpr hMk
      have hRk : R / Qc < Real.exp (I k) - 1 := by linarith
      have hRk' : R < (Real.exp (I k) - 1) * Qc := (div_lt_iff₀ hQc).mp hRk
      linarith [h_ineq k, mul_comm Qc (Real.exp (I k) - 1)]
  · intro hL_top
    change L = ⊤ at hL_top
    by_contra hQc
    push_neg at hQc
    let y : ℝ := R / Qc + 2
    have hy_pos : 0 < y := by
      have : 0 ≤ R / Qc := div_nonneg hR_nonneg hQc.le
      linarith
    let M : ℝ := Real.log y
    have hlt : ENNReal.ofReal M < ⨆ k : ℕ, ENNReal.ofReal (I k) := by
      rw [h_iSup, hL_top]
      exact ENNReal.ofReal_lt_top
    have ⟨k, hk⟩ : ∃ k : ℕ, ENNReal.ofReal M < ENNReal.ofReal (I k) := by
      by_contra hno
      push_neg at hno
      exact not_lt_of_ge (iSup_le hno) hlt
    have hMk : M < I k := not_le.mp fun hle => not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hk
    have hyk : y < Real.exp (I k) := by
      rw [← Real.exp_log hy_pos]
      exact Real.exp_lt_exp.mpr hMk
    have hRk : R / Qc < Real.exp (I k) - 1 := by linarith
    have hRk' : R < (Real.exp (I k) - 1) * Qc := (div_lt_iff₀ hQc).mp hRk
    linarith [h_ineq k, mul_comm Qc (Real.exp (I k) - 1)]

/-- Work from a cooling stream. `π` says how the heat of the stream enters the device: `π (A ×ˢ B)` is the heat that the stream gives off at its own temperatures in `A` through
surfaces with temperatures in `B`. Its first marginal is `C(ϑ) dϑ` on `[T0, Th]`, its second one is the heat that the device takes in, and the surface is nowhere hotter than the stream. -/
theorem prove_stream (h : CompactList mat Tmin Tmax) {Q : HeatExchange} (hQ : Q.ObeysLaw mat Tmin Tmax) {T0 Th : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax)
    (hTh : Th ∈ Icc Tmin Tmax) (hle : T0 ≤ Th) {C : ℝ → ℝ} (hC : IntegrableOn C (Icc T0 Th)) (hC0 : ∀ ϑ ∈ Icc T0 Th, 0 ≤ C ϑ) (π : Measure (ℝ × ℝ))
    (hπ1 : π.map Prod.fst = (volume.restrict (Icc T0 Th)).withDensity fun ϑ => ENNReal.ofReal (C ϑ)) (hπ2 : π.map Prod.snd = Q.heatIn)
    (hcold : ∀ᵐ p ∂π, p.2 ≤ p.1) (hout : Q.heatOut (Iio T0) = 0) :
    Q.work ≤ ∫ ϑ in T0..Th, C ϑ * (1 - Real.exp (-intLow mat T0 ϑ)) := by
  haveI := Q.finite_in
  haveI := Q.finite_out
  let ν : Measure ℝ := (volume.restrict (Icc T0 Th)).withDensity fun ϑ => ENNReal.ofReal (C ϑ)
  change π.map Prod.fst = ν at hπ1
  have hπ_univ : π univ = Q.heatIn univ := by
    rw [← hπ2, Measure.map_apply measurable_snd MeasurableSet.univ]
    rfl
  haveI : IsFiniteMeasure π := ⟨hπ_univ ▸ measure_lt_top Q.heatIn univ⟩
  have hν_univ : ν univ = π univ := by
    rw [← hπ1, Measure.map_apply measurable_fst MeasurableSet.univ]
    rfl
  have hν_range : ν (Icc T0 Th)ᶜ = 0 := by
    simp only [ν]
    rw [withDensity_apply _ measurableSet_Icc.compl, Measure.restrict_restrict measurableSet_Icc.compl,
        compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  have h_totalIn : Q.totalIn = ∫ ϑ in T0..Th, C ϑ := by
    have hC_ae_nonneg : 0 ≤ᵐ[volume.restrict (Icc T0 Th)] C :=
      ae_restrict_of_forall_mem measurableSet_Icc hC0
    have h1 : Q.totalIn = (ν univ).toReal := by
      unfold HeatExchange.totalIn
      rw [Measure.real_def, ← hπ_univ, ← hν_univ]
    rw [h1]
    simp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← integral_eq_lintegral_of_nonneg_ae hC_ae_nonneg hC.aestronglyMeasurable,
        ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hle]
  let r : ℝ → ℝ := fun T => if T ∈ Icc Tmin Tmax then aLow mat T else 1
  have hr : RatioFunction mat Tmin Tmax r := ratioFunction_aLow h
  have hgr : GoodRatio Tmin Tmax r := hr.goodRatio h
  have hlaw : ∫ T, wr r T0 T ∂Q.heatIn - ∫ T, wr r T0 T ∂Q.heatOut ≤ 0 := hQ.law r hr T0 hT0
  let w_meas : ℝ → ℝ := fun T => if T ∈ Icc Tmin Tmax then wr r T0 T else 0
  have hw_meas : Measurable w_meas := measurable_wr_ite h.pos hgr hT0
  have hw_bdd : ∀ T : ℝ, |w_meas T| ≤ wr r T0 Tmin := by
    intro T
    by_cases hT : T ∈ Icc Tmin Tmax
    · simp only [w_meas, if_pos hT]
      rw [abs_of_nonneg (wr_pos r T0 T).le]
      exact wr_le_at_min h.pos h.le hgr hT0 hT
    · simp only [w_meas, if_neg hT, abs_zero]
      exact (wr_pos r T0 Tmin).le
  have h_in_eq : ∫ T, wr r T0 T ∂Q.heatIn = ∫ p, w_meas p.2 ∂π := by
    have h_ae : wr r T0 =ᵐ[Q.heatIn] w_meas :=
      (ae_iff.mpr hQ.in_range).mono fun T hT => (if_pos hT).symm
    rw [integral_congr_ae h_ae, ← hπ2, integral_map measurable_snd.aemeasurable hw_meas.aestronglyMeasurable]
  have h_ν_int : ∫ ϑ, w_meas ϑ ∂ν = ∫ ϑ in Icc T0 Th, w_meas ϑ * C ϑ := by
    have h_dens := HeatExchange.weighted_ofDensity (T := id) measurable_id hC hw_meas hw_bdd
    unfold HeatExchange.weighted HeatExchange.ofDensity at h_dens
    dsimp only at h_dens
    have hneg0 : (fun ϑ => ENNReal.ofReal (-C ϑ)) =ᵐ[volume.restrict (Icc T0 Th)] 0 :=
      ae_restrict_of_forall_mem measurableSet_Icc fun ϑ hϑ =>
        ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (hC0 ϑ hϑ))
    rw [Measure.map_id, Measure.map_id, withDensity_congr_ae hneg0, withDensity_zero,
        integral_zero_measure, sub_zero] at h_dens
    exact h_dens
  have h_p1_eq : ∫ p, w_meas p.1 ∂π = ∫ ϑ in T0..Th, C ϑ * Real.exp (-intLow mat T0 ϑ) := by
    have hmap : ∫ p, w_meas p.1 ∂π = ∫ ϑ, w_meas ϑ ∂ν := by
      rw [← hπ1, integral_map measurable_fst.aemeasurable hw_meas.aestronglyMeasurable]
    rw [hmap, h_ν_int]
    have hcongr : ∫ ϑ in Icc T0 Th, w_meas ϑ * C ϑ = ∫ ϑ in Icc T0 Th, C ϑ * Real.exp (-intLow mat T0 ϑ) := by
      refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Icc fun ϑ hϑ => ?_)
      have hϑ' : ϑ ∈ Icc Tmin Tmax := ⟨hT0.1.trans hϑ.1, hϑ.2.trans hTh.2⟩
      simp only [w_meas, if_pos hϑ']
      rw [wr_aLow_eq hT0 hϑ', mul_comm]
    rw [hcongr, ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hle]
  have h_π_mono : ∫ p, w_meas p.1 ∂π ≤ ∫ p, w_meas p.2 ∂π := by
    have hπ_p1 : ∀ᵐ p ∂π, p.1 ∈ Icc T0 Th := ae_iff.mpr (by
      rw [show {p : ℝ × ℝ | ¬ p.1 ∈ Icc T0 Th} = Prod.fst ⁻¹' (Icc T0 Th)ᶜ from rfl,
          ← Measure.map_apply measurable_fst measurableSet_Icc.compl, hπ1]
      exact hν_range)
    have hπ_p2 : ∀ᵐ p ∂π, p.2 ∈ Icc Tmin Tmax := ae_iff.mpr (by
      rw [show {p : ℝ × ℝ | ¬ p.2 ∈ Icc Tmin Tmax} = Prod.snd ⁻¹' (Icc Tmin Tmax)ᶜ from rfl,
          ← Measure.map_apply measurable_snd measurableSet_Icc.compl, hπ2]
      exact hQ.in_range)
    have h_ae_le : ∀ᵐ p ∂π, w_meas p.1 ≤ w_meas p.2 := by
      filter_upwards [hπ_p1, hπ_p2, hcold] with p hp1 hp2 hle_p
      have hp1' : p.1 ∈ Icc Tmin Tmax := ⟨hT0.1.trans hp1.1, hp1.2.trans hTh.2⟩
      simp only [w_meas, if_pos hp1', if_pos hp2]
      exact hgr.wr_antitone h.pos hT0 hp2 hp1' hle_p
    have hint1 : Integrable (fun p : ℝ × ℝ => w_meas p.1) π :=
      (integrable_const (wr r T0 Tmin)).mono' (hw_meas.comp measurable_fst).aestronglyMeasurable
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hw_bdd p.1)
    have hint2 : Integrable (fun p : ℝ × ℝ => w_meas p.2) π :=
      (integrable_const (wr r T0 Tmin)).mono' (hw_meas.comp measurable_snd).aestronglyMeasurable
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hw_bdd p.2)
    exact integral_mono_ae hint1 hint2 h_ae_le
  have h_out_ae : ∀ᵐ T ∂Q.heatOut, wr r T0 T ≤ 1 := by
    have h1 : ∀ᵐ T ∂Q.heatOut, T ∈ Icc Tmin Tmax := ae_iff.mpr hQ.out_range
    have h2 : ∀ᵐ T ∂Q.heatOut, T0 ≤ T := ae_iff.mpr (by
      rw [show {T : ℝ | ¬ T0 ≤ T} = Iio T0 from by ext T; exact not_le]
      exact hout)
    filter_upwards [h1, h2] with T hT hTge
    rw [← wr_self r T0]
    exact hgr.wr_antitone h.pos hT0 hT0 hT hTge
  have h_out : ∫ T, wr r T0 T ∂Q.heatOut ≤ Q.totalOut := by
    have hmono := integral_mono_ae (integrable_wr h.pos h.le hgr hT0 hQ.out_range) (integrable_const (1 : ℝ)) h_out_ae
    simpa only [integral_const, smul_eq_mul, mul_one, HeatExchange.totalOut, Measure.real_def] using hmono
  have hC_int : IntervalIntegrable C volume T0 Th :=
    ⟨hC.mono_set Ioc_subset_Icc_self, by rw [Ioc_eq_empty (not_lt_of_ge hle)]; exact integrableOn_empty⟩
  have hCw_intOn : IntegrableOn (fun ϑ => C ϑ * Real.exp (-intLow mat T0 ϑ)) (Icc T0 Th) volume := by
    have hint_wm : IntegrableOn (fun ϑ => w_meas ϑ * C ϑ) (Icc T0 Th) volume := by
      refine (hC.const_mul (wr r T0 Tmin)).mono' (hw_meas.aestronglyMeasurable.mul hC.aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem measurableSet_Icc fun ϑ hϑ => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hC0 ϑ hϑ)]
      exact mul_le_mul_of_nonneg_right (hw_bdd ϑ) (hC0 ϑ hϑ)
    refine hint_wm.congr (ae_restrict_of_forall_mem measurableSet_Icc fun ϑ hϑ => ?_)
    have hϑ' : ϑ ∈ Icc Tmin Tmax := ⟨hT0.1.trans hϑ.1, hϑ.2.trans hTh.2⟩
    simp only [w_meas, if_pos hϑ']
    rw [wr_aLow_eq hT0 hϑ', mul_comm]
  have hCw_int : IntervalIntegrable (fun ϑ => C ϑ * Real.exp (-intLow mat T0 ϑ)) volume T0 Th :=
    ⟨hCw_intOn.mono_set Ioc_subset_Icc_self, by rw [Ioc_eq_empty (not_lt_of_ge hle)]; exact integrableOn_empty⟩
  have h_sub : (∫ ϑ in T0..Th, C ϑ) - (∫ ϑ in T0..Th, C ϑ * Real.exp (-intLow mat T0 ϑ)) =
      ∫ ϑ in T0..Th, C ϑ * (1 - Real.exp (-intLow mat T0 ϑ)) := by
    rw [← intervalIntegral.integral_sub hC_int hCw_int]
    exact intervalIntegral.integral_congr fun ϑ _ => by ring
  unfold HeatExchange.work
  linarith

end MaterialSecondLaw
