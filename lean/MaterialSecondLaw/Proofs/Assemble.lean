/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.Interval
public import MaterialSecondLaw.Proofs.Weight

/-! # Small steps between the proofs and the printed theorems -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

namespace MaterialSecondLaw

section List

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι] {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ}

theorem RatioFunction.good (h : CompactList mat Tmin Tmax) {r : ℝ → ℝ} (hr : RatioFunction mat Tmin Tmax r) : GoodRatio Tmin Tmax r where
  measurable := hr.measurable
  bounded := hr.bounded
  nonneg T hT := (prove_interval h hT).2.1.trans (hr.low T hT)

/-- A bounded measurable `r` that lies between `a` and `b` on a set `S` of temperatures has a bounded measurable `λ` that is admissible with it on `S`. Outside `S`, where `r` is not between `a` and `b`, the pair of the ratio `1` is taken. -/
theorem exists_lambda_on (h : CompactList mat Tmin Tmax) {r : ℝ → ℝ} (hr : Measurable r) (hrb : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |r T| ≤ C) {S : Set ℝ} (hS : S ⊆ Icc Tmin Tmax)
    (hab : ∀ T ∈ S, aLow mat T ≤ r T ∧ ENNReal.ofReal (r T) ≤ bHigh mat T) :
    ∃ lam : ℝ → ℝ, Measurable lam ∧ (∃ C : ℝ, ∀ T, |lam T| ≤ C) ∧ ∀ T ∈ S, Admissible mat T (r T) (lam T) := by
  classical
  obtain ⟨ha, hb⟩ := prove_measurable_ab h
  obtain ⟨C, hC⟩ := hrb
  let P : Set ℝ := Subtype.val '' {x : Icc Tmin Tmax | aLow mat x ≤ r x ∧ ENNReal.ofReal (r x) ≤ bHigh mat x}
  have hP : MeasurableSet P := by
    have hrx : Measurable fun x : Icc Tmin Tmax => r x := hr.comp measurable_subtype_coe
    exact MeasurableSet.subtype_image measurableSet_Icc ((measurableSet_le ha hrx).inter (measurableSet_le hrx.ennreal_ofReal hb))
  have mem : ∀ T, T ∈ P ↔ T ∈ Icc Tmin Tmax ∧ aLow mat T ≤ r T ∧ ENNReal.ofReal (r T) ≤ bHigh mat T := fun T =>
    ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h1, h2⟩ => ⟨⟨T, h1⟩, h2, rfl⟩⟩
  have good : RatioFunction mat Tmin Tmax (P.piecewise r fun _ => 1) := by
    refine ⟨hr.piecewise hP measurable_const, ⟨max C 1, fun T hT => ?_⟩, fun T hT => ?_, fun T hT => ?_⟩ <;> by_cases hp : T ∈ P
    · rw [piecewise_eq_of_mem _ _ _ hp]
      exact (hC T hT).trans (le_max_left _ _)
    · rw [piecewise_eq_of_notMem _ _ _ hp, abs_one]
      exact le_max_right _ _
    · rw [piecewise_eq_of_mem _ _ _ hp]
      exact ((mem T).1 hp).2.1
    · rw [piecewise_eq_of_notMem _ _ _ hp]
      exact (prove_interval h hT).2.2.1
    · rw [piecewise_eq_of_mem _ _ _ hp]
      exact ((mem T).1 hp).2.2
    · rw [piecewise_eq_of_notMem _ _ _ hp, ENNReal.ofReal_one]
      exact (prove_interval h hT).2.2.2
  obtain ⟨lam, hm, hl, hadm⟩ := prove_measurable_lambda h good
  refine ⟨lam, hm, hl, fun T hT => ?_⟩
  have h1 := hadm T (hS hT)
  rwa [piecewise_eq_of_mem _ _ _ ((mem T).2 ⟨hS hT, hab T hT⟩)] at h1

/-- Only the net heat at each temperature counts: if `Q` obeys the law, so does every `Q'` with the same difference of the heat that enters and the heat that leaves. -/
theorem HeatExchange.ObeysLaw.of_net (h : CompactList mat Tmin Tmax) {Q Q' : HeatExchange} (hQ : Q.ObeysLaw mat Tmin Tmax) (hrange : Q'.heatIn (Icc Tmin Tmax)ᶜ = 0 ∧ Q'.heatOut (Icc Tmin Tmax)ᶜ = 0)
    (hnet : ∀ A : Set ℝ, MeasurableSet A → Q'.heatIn.real A - Q'.heatOut.real A = Q.heatIn.real A - Q.heatOut.real A) : Q'.ObeysLaw mat Tmin Tmax := by
  haveI := Q.finite_in; haveI := Q.finite_out; haveI := Q'.finite_in; haveI := Q'.finite_out
  have e : Q'.heatIn + Q.heatOut = Q.heatIn + Q'.heatOut := by
    ext A hA
    have h1 := hnet A hA
    simp only [Measure.real] at h1
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    rw [Measure.add_apply, Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    linarith
  refine ⟨hrange.1, hrange.2, fun r hr T0 hT0 => ?_⟩
  obtain ⟨K, hK⟩ := (hr.good h).wr_lipschitz h.pos hT0
  have int : ∀ ν : Measure ℝ, IsFiniteMeasure ν → ν (Icc Tmin Tmax)ᶜ = 0 → Integrable (wr r T0) ν := fun ν _ hν => by
    have h2 : IntegrableOn (wr r T0) (Icc Tmin Tmax) ν := hK.continuousOn.integrableOn_compact isCompact_Icc
    have h3 : ν.restrict (Icc Tmin Tmax) = ν := Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ x ∂ν, x ∈ Icc Tmin Tmax from mem_ae_iff.2 hν)
    rwa [IntegrableOn, h3] at h2
  have h3 : ∫ T, wr r T0 T ∂(Q'.heatIn + Q.heatOut) = ∫ T, wr r T0 T ∂(Q.heatIn + Q'.heatOut) := by rw [e]
  rw [integral_add_measure (int _ Q'.finite_in hrange.1) (int _ Q.finite_out hQ.out_range), integral_add_measure (int _ Q.finite_in hQ.in_range) (int _ Q'.finite_out hrange.2)] at h3
  have h4 := hQ.law r hr T0 hT0
  unfold HeatExchange.weighted at h4 ⊢
  linarith

end List

section Plate

variable {ι : Type*} [Finite ι] [Nonempty ι] {mat : ι → ℝ → Coeffs 3} {Tmin Tmax c0 : ℝ}

/-- A cascade without stages: one plate of the temperature `T`, whose resistor supplies the heat `s` that its reservoir takes. -/
def plateWithResistor (mat : ι → ℝ → Coeffs 3) (T s : ℝ) (hs : 0 ≤ s) : Cascade mat where
  N := 0
  t := fun _ => T
  mono := Subsingleton.strictMono (α := Fin 1) _
  stage := fun i => i.elim0
  R := fun _ => -s
  resistor := s
  resistor_nonneg := hs
  balance := fun p => by simp [Fin.fin_one_eq_zero p]

theorem plateWithResistor_spec (T s : ℝ) (hs : 0 ≤ s) (n : ℕ) (T' Q : ℕ → ℝ) (hT : ∀ i ≤ n, T' i = T) (hQ : ∑ i ∈ Finset.range (n + 1), Q i = -s) :
    (plateWithResistor mat T s hs).Takes n T' Q ∧ (plateWithResistor mat T s hs).work = -s ∧ (plateWithResistor mat T s hs).IsCouples := by
  refine ⟨⟨(hT 0 (Nat.zero_le _)).symm, (hT n le_rfl).symm, fun i hi => ⟨0, (hT i hi).symm⟩, fun p => ?_⟩, ?_, fun i => i.elim0⟩
  · rw [show (plateWithResistor mat T s hs).R p = -s from rfl, ← hQ]
    exact Finset.sum_congr rfl fun i hi => (if_pos (hT i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))).symm
  · have h0 : ∀ c : Cascade mat, c.N = 0 → c.work = -c.resistor := fun c hc => by
      have : IsEmpty (Fin c.N) := by rw [hc]; infer_instance
      rw [Cascade.work, Finset.univ_eq_empty, Finset.sum_empty, zero_sub]
    exact h0 _ rfl

end Plate

end MaterialSecondLaw
