/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Defs.Main

/-! # The weight `w_r` and the heat exchange given by a density -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

namespace MaterialSecondLaw

/-- What is used of a ratio: measurable, bounded and nonnegative on `[Tmin, Tmax]`. -/
structure GoodRatio (Tmin Tmax : ℝ) (r : ℝ → ℝ) : Prop where
  measurable : Measurable r
  bounded : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |r T| ≤ C
  nonneg : ∀ T ∈ Icc Tmin Tmax, 0 ≤ r T

variable {Tmin Tmax : ℝ} {r : ℝ → ℝ}

theorem wr_pos (r : ℝ → ℝ) (T0 T : ℝ) : 0 < wr r T0 T := Real.exp_pos _

theorem wr_self (r : ℝ → ℝ) (T0 : ℝ) : wr r T0 T0 = 1 := by simp [wr]

private lemma ratio_bound {C : ℝ} (hpos : 0 < Tmin) (hC : ∀ T ∈ Icc Tmin Tmax, |r T| ≤ C) {s : ℝ} (hs : s ∈ Icc Tmin Tmax) :
    ‖r s / s‖ ≤ C / Tmin := by
  have hs0 : 0 < s := lt_of_lt_of_le hpos hs.1
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC s hs)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hs0]
  exact div_le_div₀ hC0 (hC s hs) hpos hs.1

/-- What is used of a ratio in the loss formula of smooth devices: measurable, and bounded on `[Tmin, Tmax]`. -/
structure BoundedRatio (Tmin Tmax : ℝ) (r : ℝ → ℝ) : Prop where
  measurable : Measurable r
  bounded : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |r T| ≤ C

theorem GoodRatio.toBounded (h : GoodRatio Tmin Tmax r) : BoundedRatio Tmin Tmax r := ⟨h.measurable, h.bounded⟩

/-- `s ↦ r s / s` is integrable between any two temperatures of the interval. -/
theorem BoundedRatio.intervalIntegrable (h : BoundedRatio Tmin Tmax r) (hpos : 0 < Tmin) {T T' : ℝ} (hT : T ∈ Icc Tmin Tmax) (hT' : T' ∈ Icc Tmin Tmax) :
    IntervalIntegrable (fun s => r s / s) volume T T' := by
  obtain ⟨C, hC⟩ := h.bounded
  have hr : Measurable r := h.measurable
  have hm : Measurable (fun s : ℝ => r s / s) := by
    first
      | exact hr.div measurable_id
      | fun_prop
  have hb : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Icc Tmin Tmax)), ‖r s / s‖ ≤ C / Tmin :=
    (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun s hs => ratio_bound hpos hC hs)
  have hfin : (volume : Measure ℝ) (Icc Tmin Tmax) ≠ ⊤ := measure_Icc_lt_top.ne
  have hI : IntegrableOn (fun s : ℝ => r s / s) (Icc Tmin Tmax) volume :=
    Measure.integrableOn_of_bounded hfin hm.aestronglyMeasurable hb
  exact (hI.mono_set (uIcc_subset_Icc hT hT')).intervalIntegrable

theorem GoodRatio.intervalIntegrable (h : GoodRatio Tmin Tmax r) (hpos : 0 < Tmin) {T T' : ℝ} (hT : T ∈ Icc Tmin Tmax) (hT' : T' ∈ Icc Tmin Tmax) :
    IntervalIntegrable (fun s => r s / s) volume T T' := h.toBounded.intervalIntegrable hpos hT hT'

private lemma ratio_int_add (h : BoundedRatio Tmin Tmax r) (hpos : 0 < Tmin) {a b c : ℝ} (ha : a ∈ Icc Tmin Tmax) (hb : b ∈ Icc Tmin Tmax)
    (hc : c ∈ Icc Tmin Tmax) :
    (∫ s in a..b, r s / s) + (∫ s in b..c, r s / s) = ∫ s in a..c, r s / s :=
  intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable hpos ha hb) (h.intervalIntegrable hpos hb hc)

/-- The weight does not increase with the temperature. -/
theorem GoodRatio.wr_antitone (h : GoodRatio Tmin Tmax r) (hpos : 0 < Tmin) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) : AntitoneOn (wr r T0) (Icc Tmin Tmax) := by
  intro T hT T' hT' hle
  have e := ratio_int_add h.toBounded hpos hT0 hT hT'
  have n : 0 ≤ ∫ s in T..T', r s / s := by
    refine intervalIntegral.integral_nonneg hle fun s hs => ?_
    exact div_nonneg (h.nonneg s ⟨hT.1.trans hs.1, hs.2.trans hT'.2⟩) (hpos.le.trans (hT.1.trans hs.1))
  unfold wr
  refine Real.exp_le_exp.2 ?_
  linarith

private lemma exp_sub_le {a b M : ℝ} (hab : a ≤ b) (hb : b ≤ M) : Real.exp b - Real.exp a ≤ Real.exp M * (b - a) := by
  have h1 := Real.add_one_le_exp (a - b)
  have h2 : Real.exp a = Real.exp b * Real.exp (a - b) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp b ≤ Real.exp M := Real.exp_le_exp.2 hb
  have h4 : 0 < Real.exp b := Real.exp_pos b
  have h5 : Real.exp b * (1 - Real.exp (a - b)) ≤ Real.exp b * (b - a) :=
    mul_le_mul_of_nonneg_left (by linarith) h4.le
  have h6 : Real.exp b * (b - a) ≤ Real.exp M * (b - a) :=
    mul_le_mul_of_nonneg_right h3 (by linarith)
  have h7 : Real.exp b * (1 - Real.exp (a - b)) = Real.exp b - Real.exp a := by
    rw [h2]
    ring
  linarith

private lemma abs_exp_sub_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) : |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  rcases le_total a b with hab | hab
  · have h1 := exp_sub_le hab hb
    have h2 : Real.exp a ≤ Real.exp b := Real.exp_le_exp.2 hab
    have h3 : (0 : ℝ) ≤ Real.exp b - Real.exp a := by linarith
    have h4 : (0 : ℝ) ≤ b - a := by linarith
    rw [abs_sub_comm (Real.exp a), abs_sub_comm a, abs_of_nonneg h3, abs_of_nonneg h4]
    exact h1
  · have h1 := exp_sub_le hab ha
    have h2 : Real.exp b ≤ Real.exp a := Real.exp_le_exp.2 hab
    have h3 : (0 : ℝ) ≤ Real.exp a - Real.exp b := by linarith
    have h4 : (0 : ℝ) ≤ a - b := by linarith
    rw [abs_of_nonneg h3, abs_of_nonneg h4]
    exact h1

private lemma ratio_int_bound {C : ℝ} (hpos : 0 < Tmin) (hC : ∀ T ∈ Icc Tmin Tmax, |r T| ≤ C) {a b : ℝ} (ha : a ∈ Icc Tmin Tmax)
    (hb : b ∈ Icc Tmin Tmax) : |∫ s in a..b, r s / s| ≤ C / Tmin * |b - a| := by
  have hb' : ∀ s ∈ Set.uIoc a b, ‖r s / s‖ ≤ C / Tmin := fun s hs =>
    ratio_bound hpos hC (uIcc_subset_Icc ha hb (uIoc_subset_uIcc hs))
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hb'
  rw [Real.norm_eq_abs] at h1
  exact h1

/-- The weight is Lipschitz on the interval. -/
theorem BoundedRatio.wr_lipschitz (h : BoundedRatio Tmin Tmax r) (hpos : 0 < Tmin) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) :
    ∃ K : NNReal, LipschitzOnWith K (wr r T0) (Icc Tmin Tmax) := by
  obtain ⟨C, hC⟩ := h.bounded
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC T0 hT0)
  have hD : 0 ≤ C / Tmin := div_nonneg hC0 hpos.le
  have hK : 0 ≤ Real.exp (C / Tmin * (Tmax - Tmin)) * (C / Tmin) := mul_nonneg (Real.exp_pos _).le hD
  have hM : ∀ T ∈ Icc Tmin Tmax, -(∫ s in T0..T, r s / s) ≤ C / Tmin * (Tmax - Tmin) := by
    intro T hT
    have h1 := ratio_int_bound hpos hC hT0 hT
    have h2 : |T - T0| ≤ Tmax - Tmin := by
      rw [abs_le]
      constructor
      · linarith [hT.1, hT0.2]
      · linarith [hT.2, hT0.1]
    have h3 : C / Tmin * |T - T0| ≤ C / Tmin * (Tmax - Tmin) := mul_le_mul_of_nonneg_left h2 hD
    have h4 := neg_abs_le (∫ s in T0..T, r s / s)
    linarith
  refine ⟨Real.toNNReal (Real.exp (C / Tmin * (Tmax - Tmin)) * (C / Tmin)), LipschitzOnWith.of_dist_le_mul ?_⟩
  intro T hT T' hT'
  rw [Real.coe_toNNReal _ hK, Real.dist_eq, Real.dist_eq]
  have h1 := abs_exp_sub_le (hM T hT) (hM T' hT')
  have e := ratio_int_add h hpos hT0 hT hT'
  have h2 : -(∫ s in T0..T, r s / s) - -(∫ s in T0..T', r s / s) = ∫ s in T..T', r s / s := by linarith
  rw [h2] at h1
  have h3 := ratio_int_bound hpos hC hT hT'
  rw [abs_sub_comm T' T] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (C / Tmin * (Tmax - Tmin))).le
  unfold wr
  calc |Real.exp (-∫ s in T0..T, r s / s) - Real.exp (-∫ s in T0..T', r s / s)|
      ≤ Real.exp (C / Tmin * (Tmax - Tmin)) * |∫ s in T..T', r s / s| := h1
    _ ≤ Real.exp (C / Tmin * (Tmax - Tmin)) * (C / Tmin * |T - T'|) := h4
    _ = Real.exp (C / Tmin * (Tmax - Tmin)) * (C / Tmin) * |T - T'| := by ring

theorem GoodRatio.wr_lipschitz (h : GoodRatio Tmin Tmax r) (hpos : 0 < Tmin) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) :
    ∃ K : NNReal, LipschitzOnWith K (wr r T0) (Icc Tmin Tmax) := h.toBounded.wr_lipschitz hpos hT0

/-- `w_r' = - r w_r / T` almost everywhere in the interval. -/
theorem GoodRatio.wr_deriv (h : GoodRatio Tmin Tmax r) (hpos : 0 < Tmin) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) :
    ∀ᵐ T ∂volume.restrict (Icc Tmin Tmax), HasDerivAt (wr r T0) (-(r T * wr r T0 T / T)) T := by
  have hle : Tmin ≤ Tmax := hT0.1.trans hT0.2
  have hi := h.intervalIntegrable hpos (left_mem_Icc.2 hle) (right_mem_Icc.2 hle)
  have hd := hi.ae_hasDerivAt_integral
  rw [uIcc_of_le hle] at hd
  refine (ae_restrict_iff' measurableSet_Icc).2 ?_
  filter_upwards [hd] with T hT hTm
  have h1 : HasDerivAt (fun y => ∫ s in T0..y, r s / s) (r T / T) T := hT hTm T0 hT0
  have h2 : HasDerivAt (fun y => -(∫ s in T0..y, r s / s)) (-(r T / T)) T := h1.neg
  have h3 : HasDerivAt (fun y => Real.exp (-(∫ s in T0..y, r s / s))) (Real.exp (-(∫ s in T0..T, r s / s)) * -(r T / T)) T := h2.exp
  have e : Real.exp (-(∫ s in T0..T, r s / s)) * -(r T / T) = -(r T * wr r T0 T / T) := by
    unfold wr
    ring
  rw [e] at h3
  exact h3

/-- The weights with two base points are proportional. -/
theorem GoodRatio.wr_base (h : GoodRatio Tmin Tmax r) (hpos : 0 < Tmin) {T0 T1 T : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) (hT1 : T1 ∈ Icc Tmin Tmax) (hT : T ∈ Icc Tmin Tmax) :
    wr r T0 T = wr r T0 T1 * wr r T1 T := by
  have e := ratio_int_add h.toBounded hpos hT0 hT1 hT
  unfold wr
  rw [← Real.exp_add]
  congr 1
  linarith

private lemma integral_map_density {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → ℝ} (hT : Measurable T) {w : ℝ → ℝ} (hw : Measurable w)
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫ t, w t ∂(Measure.map T (μ.withDensity fun x => ENNReal.ofReal (f x))) = ∫ x, w (T x) * max (f x) 0 ∂μ := by
  rw [integral_map hT.aemeasurable hw.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable.ennreal_ofReal (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show (ENNReal.ofReal (f x)).toReal • w (T x) = w (T x) * max (f x) 0
  rw [ENNReal.toReal_ofReal', smul_eq_mul, mul_comm]

/-- The integral of a function of the temperature over the heat exchange that a density gives. -/
theorem HeatExchange.weighted_ofDensity {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {T : X → ℝ} (hT : Measurable T) {j : X → ℝ} (hj : Integrable j μ)
    {w : ℝ → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w (T x)| ≤ C) :
    (HeatExchange.ofDensity μ T j hj).weighted w = ∫ x, w (T x) * j x ∂μ := by
  have hn : AEStronglyMeasurable (fun x => -j x) μ := hj.neg.aestronglyMeasurable
  have e1 : ∫ t, w t ∂(Measure.map T (μ.withDensity fun x => ENNReal.ofReal (j x))) = ∫ x, w (T x) * max (j x) 0 ∂μ :=
    integral_map_density hT hw hj.aestronglyMeasurable
  have e2 : ∫ t, w t ∂(Measure.map T (μ.withDensity fun x => ENNReal.ofReal (-j x))) = ∫ x, w (T x) * max (-j x) 0 ∂μ :=
    integral_map_density hT hw hn
  have hwT : AEStronglyMeasurable (fun x => w (T x)) μ := (hw.comp hT).aestronglyMeasurable
  have hb : ∀ᵐ x ∂μ, ‖w (T x)‖ ≤ C := ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    exact hC x
  have i1 : Integrable (fun x => w (T x) * max (j x) 0) μ := hj.pos_part.bdd_mul hwT hb
  have i2 : Integrable (fun x => w (T x) * max (-j x) 0) μ := hj.neg_part.bdd_mul hwT hb
  show ∫ t, w t ∂(Measure.map T (μ.withDensity fun x => ENNReal.ofReal (j x))) -
    ∫ t, w t ∂(Measure.map T (μ.withDensity fun x => ENNReal.ofReal (-j x))) = ∫ x, w (T x) * j x ∂μ
  rw [e1, e2, ← integral_sub i1 i2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show w (T x) * max (j x) 0 - w (T x) * max (-j x) 0 = w (T x) * j x
  rcases le_total 0 (j x) with h0 | h0
  · have h1 : -j x ≤ 0 := by linarith
    rw [max_eq_left h0, max_eq_right h1]
    ring
  · have h1 : 0 ≤ -j x := by linarith
    rw [max_eq_right h0, max_eq_left h1]
    ring

/-! ### The boundary of a Lipschitz domain -/

private lemma dist_proj_le (a b : Space) :
    dist (!₂[a 0, a 1] : EuclideanSpace ℝ (Fin 2)) !₂[b 0, b 1] ≤ dist a b := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  have h3 := EuclideanSpace.dist_sq_eq a b
  have h2 := EuclideanSpace.dist_sq_eq (!₂[a 0, a 1] : EuclideanSpace ℝ (Fin 2)) !₂[b 0, b 1]
  rw [Fin.sum_univ_three] at h3
  rw [Fin.sum_univ_two] at h2
  have h2' : dist (!₂[a 0, a 1] : EuclideanSpace ℝ (Fin 2)) !₂[b 0, b 1] ^ 2 = dist (a 0) (b 0) ^ 2 + dist (a 1) (b 1) ^ 2 := by
    first
      | exact h2
      | simpa using h2
  rw [h2', h3]
  linarith [sq_nonneg (dist (a 2) (b 2))]

private lemma dist_coord_le (a b : Space) : dist (a 2) (b 2) ≤ dist a b := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  have h3 := EuclideanSpace.dist_sq_eq a b
  rw [Fin.sum_univ_three] at h3
  rw [h3]
  linarith [sq_nonneg (dist (a 0) (b 0)), sq_nonneg (dist (a 1) (b 1))]

private lemma continuous_proj : Continuous (fun a : Space => (!₂[a 0, a 1] : EuclideanSpace ℝ (Fin 2))) := by
  have h : LipschitzWith 1 (fun a : Space => (!₂[a 0, a 1] : EuclideanSpace ℝ (Fin 2))) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [NNReal.coe_one, one_mul]
    exact dist_proj_le a b
  exact h.continuous

private lemma continuous_coord : Continuous (fun a : Space => a 2) := by
  have h : LipschitzWith 1 (fun a : Space => a 2) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [NNReal.coe_one, one_mul]
    exact dist_coord_le a b
  exact h.continuous

private lemma lipschitz_graph {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {K : NNReal} (hφ : LipschitzWith K φ) :
    LipschitzWith (1 + K) (fun p : EuclideanSpace ℝ (Fin 2) => (!₂[p 0, p 1, φ p] : Space)) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  show dist (!₂[p 0, p 1, φ p] : Space) !₂[q 0, q 1, φ q] ≤ ((1 + K : NNReal) : ℝ) * dist p q
  have hK : (0 : ℝ) ≤ (K : ℝ) := K.coe_nonneg
  have hd : 0 ≤ dist p q := dist_nonneg
  have he : 0 ≤ dist (φ p) (φ q) := dist_nonneg
  have h1 : dist (φ p) (φ q) ^ 2 ≤ ((K : ℝ) * dist p q) ^ 2 := pow_le_pow_left₀ he (hφ.dist_le_mul p q) 2
  have h2 := EuclideanSpace.dist_sq_eq p q
  rw [Fin.sum_univ_two] at h2
  have h3 := EuclideanSpace.dist_sq_eq (!₂[p 0, p 1, φ p] : Space) !₂[q 0, q 1, φ q]
  rw [Fin.sum_univ_three] at h3
  have h3' : dist (!₂[p 0, p 1, φ p] : Space) !₂[q 0, q 1, φ q] ^ 2 =
      dist (p 0) (q 0) ^ 2 + dist (p 1) (q 1) ^ 2 + dist (φ p) (φ q) ^ 2 := by
    first
      | exact h3
      | simpa using h3
  rw [NNReal.coe_add, NNReal.coe_one]
  refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith) hd)
  have h4 : 0 ≤ (K : ℝ) * dist p q ^ 2 := mul_nonneg hK (sq_nonneg _)
  have h5 : ((1 + (K : ℝ)) * dist p q) ^ 2 = dist p q ^ 2 + 2 * ((K : ℝ) * dist p q ^ 2) + ((K : ℝ) * dist p q) ^ 2 := by ring
  rw [h3', ← h2, h5]
  linarith

private lemma area_image_lt_top {G : EuclideanSpace ℝ (Fin 2) → Space} {L : NNReal} (hG : LipschitzWith L G) {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : Bornology.IsBounded B) : area (G '' B) < ⊤ := by
  haveI hH : (Measure.hausdorffMeasure ((2 : ℕ) : ℝ) : Measure (EuclideanSpace ℝ (Fin 2))).IsAddHaarMeasure := by
    first
      | infer_instance
      | simpa using MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := EuclideanSpace ℝ (Fin 2))
  have hfin : (Measure.hausdorffMeasure ((2 : ℕ) : ℝ) : Measure (EuclideanSpace ℝ (Fin 2))) B < ⊤ := hB.measure_lt_top
  have key := hG.hausdorffMeasure_image_le (d := ((2 : ℕ) : ℝ)) (Nat.cast_nonneg 2) B
  have key' : (Measure.hausdorffMeasure ((2 : ℕ) : ℝ) : Measure Space) (G '' B) < ⊤ :=
    lt_of_le_of_lt key (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg 2) ENNReal.coe_ne_top) hfin)
  show (Measure.euclideanHausdorffMeasure 2 : Measure Space) (G '' B) < ⊤
  rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
  first
    | exact ENNReal.nnreal_smul_lt_top key'
    | exact ENNReal.mul_lt_top ENNReal.coe_lt_top key'

/-- In a chart the boundary lies in the graph. -/
private lemma frontier_chart {Ω U : Set Space} (hΩ : IsOpen Ω) (hU : IsOpen U) (R : Space ≃ᵃⁱ[ℝ] Space) {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : Continuous φ) (hchart : ∀ y ∈ U, (y ∈ Ω ↔ φ !₂[R y 0, R y 1] < R y 2)) {y : Space} (hyU : y ∈ U) (hy : y ∈ frontier Ω) :
    φ !₂[R y 0, R y 1] = R y 2 := by
  have hnot : y ∉ Ω := by
    intro hyΩ
    have hmem : y ∈ Ω ∩ frontier Ω := ⟨hyΩ, hy⟩
    rw [hΩ.inter_frontier_eq] at hmem
    exact hmem
  have h1 : R y 2 ≤ φ !₂[R y 0, R y 1] := by
    by_contra hlt
    exact hnot ((hchart y hyU).2 (not_le.1 hlt))
  have h2 : φ !₂[R y 0, R y 1] ≤ R y 2 := by
    by_contra hlt
    have c1 : Continuous fun z : Space => R z 2 := continuous_coord.comp R.continuous
    have c2 : Continuous fun z : Space => φ !₂[R z 0, R z 1] := hφ.comp (continuous_proj.comp R.continuous)
    have hV : IsOpen (U ∩ {z : Space | R z 2 < φ !₂[R z 0, R z 1]}) := hU.inter (isOpen_lt c1 c2)
    have hyV : y ∈ U ∩ {z : Space | R z 2 < φ !₂[R z 0, R z 1]} := ⟨hyU, not_le.1 hlt⟩
    obtain ⟨z, hzV, hzΩ⟩ := mem_closure_iff.1 (frontier_subset_closure hy) _ hV hyV
    have h3 : φ !₂[R z 0, R z 1] < R z 2 := (hchart z hzV.1).1 hzΩ
    have h4 : R z 2 < φ !₂[R z 0, R z 1] := hzV.2
    exact lt_asymm h3 h4
  exact le_antisymm h2 h1

/-- The boundary of a bounded Lipschitz domain has a finite area. -/
theorem IsBoundedLipschitzDomain.area_frontier_lt_top {Ω : Set Space} (h : IsBoundedLipschitzDomain Ω) : area (frontier Ω) < ⊤ := by
  have hcpt : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (h.isBounded.closure.subset frontier_subset_closure)
  refine hcpt.measure_lt_top_of_nhdsWithin fun x hx => ?_
  obtain ⟨R, φ, K, U, hU, hxU, hφ, hchart⟩ := h.chart x hx
  have hG : LipschitzWith (1 * (1 + K)) (fun p : EuclideanSpace ℝ (Fin 2) => R.symm (!₂[p 0, p 1, φ p] : Space)) :=
    R.symm.isometry.lipschitz.comp (lipschitz_graph hφ)
  have hB : Bornology.IsBounded (Metric.closedBall (!₂[R x 0, R x 1] : EuclideanSpace ℝ (Fin 2)) 1) := Metric.isBounded_closedBall
  have hsub : (U ∩ Metric.closedBall x 1) ∩ frontier Ω ⊆
      (fun p : EuclideanSpace ℝ (Fin 2) => R.symm (!₂[p 0, p 1, φ p] : Space)) ''
        Metric.closedBall (!₂[R x 0, R x 1] : EuclideanSpace ℝ (Fin 2)) 1 := by
    rintro y ⟨⟨hyU, hyB⟩, hyF⟩
    have hge := frontier_chart h.isOpen hU R hφ.continuous hchart hyU hyF
    have hd : dist (R y) (R x) ≤ 1 := by
      rw [R.isometry.dist_eq y x]
      exact Metric.mem_closedBall.1 hyB
    refine ⟨!₂[R y 0, R y 1], Metric.mem_closedBall.2 ((dist_proj_le (R y) (R x)).trans hd), ?_⟩
    have hv : (!₂[R y 0, R y 1, φ !₂[R y 0, R y 1]] : Space) = R y := by
      rw [hge]
      refine PiLp.ext fun i => ?_
      fin_cases i <;> rfl
    have hv' : R.symm (!₂[R y 0, R y 1, φ !₂[R y 0, R y 1]] : Space) = y := by
      rw [hv]
      exact R.symm_apply_apply y
    exact hv'
  refine ⟨(U ∩ Metric.closedBall x 1) ∩ frontier Ω, ?_, lt_of_le_of_lt (measure_mono hsub) (area_image_lt_top hG hB)⟩
  exact Filter.inter_mem
    (mem_nhdsWithin_of_mem_nhds (Filter.inter_mem (hU.mem_nhds hxU) (Metric.closedBall_mem_nhds x one_pos)))
    self_mem_nhdsWithin

end MaterialSecondLaw
