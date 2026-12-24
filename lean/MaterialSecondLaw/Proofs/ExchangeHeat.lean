/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Defs.Main
public import MaterialSecondLaw.Proofs.Weight
public import MaterialSecondLaw.Proofs.Composite

/-! # Integrals over the heat that devices exchange -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

namespace MaterialSecondLaw

variable {ι : Type*} {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ}

theorem HeatExchange.weighted_sum {n : ℕ} (Q : Fin n → HeatExchange) {w : ℝ → ℝ} (hw : ∀ k, Integrable w (Q k).heatIn ∧ Integrable w (Q k).heatOut) :
    (HeatExchange.sum Q).weighted w = ∑ k, (Q k).weighted w := by
  simp only [HeatExchange.weighted, HeatExchange.sum]
  rw [integral_finsetSum_measure fun k _ => (hw k).1, integral_finsetSum_measure fun k _ => (hw k).2, Finset.sum_sub_distrib]

theorem ofDensity_range {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → ℝ} (hT : Measurable T) (hmem : ∀ x, T x ∈ Icc Tmin Tmax) {j : X → ℝ} (hj : Integrable j μ) :
    (HeatExchange.ofDensity μ T j hj).heatIn (Icc Tmin Tmax)ᶜ = 0 ∧ (HeatExchange.ofDensity μ T j hj).heatOut (Icc Tmin Tmax)ᶜ = 0 := by
  have : T ⁻¹' (Icc Tmin Tmax)ᶜ = ∅ := by ext x; simp [hmem x]
  constructor <;> simp only [HeatExchange.ofDensity] <;> rw [Measure.map_apply hT measurableSet_Icc.compl, this, measure_empty]

theorem HeatExchange.sum_range {n : ℕ} {Q : Fin n → HeatExchange} (h : ∀ k, (Q k).heatIn (Icc Tmin Tmax)ᶜ = 0 ∧ (Q k).heatOut (Icc Tmin Tmax)ᶜ = 0) :
    (HeatExchange.sum Q).heatIn (Icc Tmin Tmax)ᶜ = 0 ∧ (HeatExchange.sum Q).heatOut (Icc Tmin Tmax)ᶜ = 0 := by
  constructor <;> simp only [HeatExchange.sum, Measure.coe_finsetSum, Finset.sum_apply]
  · exact Finset.sum_eq_zero fun k _ => (h k).1
  · exact Finset.sum_eq_zero fun k _ => (h k).2

theorem surfaceMeasure_sfinite {Ω : Set Space} (hΩ : IsBoundedLipschitzDomain Ω) (τ : ℝ) : SFinite (surfaceMeasure Ω τ) := by
  have : IsFiniteMeasure (area.restrict (frontier Ω)) := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.area_frontier_lt_top⟩
  unfold surfaceMeasure
  infer_instance

theorem bodyMeasure_sfinite (Ω : Set Space) (τ : ℝ) : SFinite (bodyMeasure Ω τ) := by
  unfold bodyMeasure
  infer_instance

/-- The heat that several surfaces and supplies exchange, weighted with a continuous function of the temperature. -/
theorem weighted_two_families {n : ℕ} {X : Type*} [MeasurableSpace X] {μ1 μ2 : Fin n → Measure X} (h1 : ∀ k, SFinite (μ1 k)) (h2 : ∀ k, SFinite (μ2 k)) {T1 T2 : Fin n → X → ℝ} (m1 : ∀ k, Measurable (T1 k))
    (m2 : ∀ k, Measurable (T2 k)) (r1 : ∀ k x, T1 k x ∈ Icc Tmin Tmax) (r2 : ∀ k x, T2 k x ∈ Icc Tmin Tmax) {j1 j2 : Fin n → X → ℝ} (i1 : ∀ k, Integrable (j1 k) (μ1 k)) (i2 : ∀ k, Integrable (j2 k) (μ2 k))
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc Tmin Tmax)) (hle : Tmin ≤ Tmax) {Q : HeatExchange}
    (hQ : Q = HeatExchange.sum fun i : Fin 2 => HeatExchange.sum fun k : Fin n => if i = 0 then HeatExchange.ofDensity (μ1 k) (T1 k) (j1 k) (i1 k) else HeatExchange.ofDensity (μ2 k) (T2 k) (j2 k) (i2 k)) :
    Q.weighted w = ∑ k, (∫ y, w (T1 k y) * j1 k y ∂μ1 k + ∫ y, w (T2 k y) * j2 k y ∂μ2 k) ∧ Q.heatIn (Icc Tmin Tmax)ᶜ = 0 ∧ Q.heatOut (Icc Tmin Tmax)ᶜ = 0 := by
  have range : ∀ (i : Fin 2) (k : Fin n), (if i = 0 then HeatExchange.ofDensity (μ1 k) (T1 k) (j1 k) (i1 k) else HeatExchange.ofDensity (μ2 k) (T2 k) (j2 k) (i2 k)).heatIn (Icc Tmin Tmax)ᶜ = 0 ∧
      (if i = 0 then HeatExchange.ofDensity (μ1 k) (T1 k) (j1 k) (i1 k) else HeatExchange.ofDensity (μ2 k) (T2 k) (j2 k) (i2 k)).heatOut (Icc Tmin Tmax)ᶜ = 0 := by
    intro i k
    split_ifs
    · exact ofDensity_range (m1 k) (r1 k) _
    · exact ofDensity_range (m2 k) (r2 k) _
  have whole := HeatExchange.sum_range fun i => HeatExchange.sum_range (range i)
  rw [← hQ] at whole
  refine ⟨?_, whole⟩
  -- continue `w` by constants
  set w' : ℝ → ℝ := fun T => w (projIcc Tmin Tmax hle T) with hw'
  have hc : Continuous w' := (continuousOn_iff_continuous_restrict.1 hw).comp continuous_projIcc
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  have hb : ∀ T, |w' T| ≤ C := fun T => hC _ (projIcc Tmin Tmax hle T).2
  have hint : ∀ (μ : Measure ℝ), IsFiniteMeasure μ → Integrable w' μ := fun μ _ => Integrable.of_bound hc.aestronglyMeasurable C (ae_of_all _ hb)
  have same : Q.weighted w = Q.weighted w' := by
    have e : ∀ μ : Measure ℝ, μ (Icc Tmin Tmax)ᶜ = 0 → ∫ T, w T ∂μ = ∫ T, w' T ∂μ := fun μ hμ => integral_congr_ae (by
      have : ∀ᵐ T ∂μ, T ∈ Icc Tmin Tmax := by rw [ae_iff]; exact hμ
      filter_upwards [this] with T hT
      simp only [hw', projIcc_of_mem hle hT])
    rw [HeatExchange.weighted, HeatExchange.weighted, e _ whole.1, e _ whole.2]
  rw [same, hQ, HeatExchange.weighted_sum _ fun i => ⟨hint _ (HeatExchange.finite_in _), hint _ (HeatExchange.finite_out _)⟩, Fin.sum_univ_two,
    HeatExchange.weighted_sum _ fun k => ⟨hint _ (HeatExchange.finite_in _), hint _ (HeatExchange.finite_out _)⟩,
    HeatExchange.weighted_sum _ fun k => ⟨hint _ (HeatExchange.finite_in _), hint _ (HeatExchange.finite_out _)⟩, Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
  · have := h1 k
    rw [if_pos rfl, HeatExchange.weighted_ofDensity (m1 k) _ hc.measurable fun y => hb _]
    simp only [hw', projIcc_of_mem hle (r1 k _)]
  · have := h2 k
    rw [if_neg (by decide), HeatExchange.weighted_ofDensity (m2 k) _ hc.measurable fun y => hb _]
    simp only [hw', projIcc_of_mem hle (r2 k _)]

/-- Temperatures that agree almost everywhere give the same heat exchange. -/
theorem ofDensity_congr {X : Type*} [MeasurableSpace X] {μ : Measure X} {T T' : X → ℝ} (h : ∀ᵐ x ∂μ, T x = T' x) {j : X → ℝ} (hj : Integrable j μ) :
    HeatExchange.ofDensity μ T j hj = HeatExchange.ofDensity μ T' j hj := by
  have e1 : (μ.withDensity fun x => ENNReal.ofReal (j x)).map T = (μ.withDensity fun x => ENNReal.ofReal (j x)).map T' := Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_le h)
  have e2 : (μ.withDensity fun x => ENNReal.ofReal (-j x)).map T = (μ.withDensity fun x => ENNReal.ofReal (-j x)).map T' := Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_le h)
  simp only [HeatExchange.ofDensity, e1, e2]

/-- The heat that a composite device exchanges, weighted with a continuous function. -/
theorem CompositeDevice.weighted_exchangeHeat (D : CompositeDevice mat Tmin Tmax τ) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc Tmin Tmax)) (hle : Tmin ≤ Tmax) :
    D.exchangeHeat.weighted w = D.weightedHeat w ∧ D.exchangeHeat.heatIn (Icc Tmin Tmax)ᶜ = 0 ∧ D.exchangeHeat.heatOut (Icc Tmin Tmax)ᶜ = 0 :=
  weighted_two_families (fun k => surfaceMeasure_sfinite (D.body k).domain τ) (fun k => bodyMeasure_sfinite (D.Ω k) τ) (fun k => (D.body k).measurable_Tb) (fun k => (D.body k).measurable_T)
    (fun k y => (D.body k).Tb_mem y.1 y.2) (fun k y => (D.body k).T_mem y.1 y.2) D.integrable_outer D.integrable_supply hw hle rfl

end MaterialSecondLaw
