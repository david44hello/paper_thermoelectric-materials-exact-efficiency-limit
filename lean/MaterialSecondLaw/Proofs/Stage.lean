/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.BestStates
public import MaterialSecondLaw.Proofs.BlockExists
public import MaterialSecondLaw.Proofs.StageLoss
public import MaterialSecondLaw.Proofs.Flow
public import MaterialSecondLaw.Proofs.StageCore

/-! # Lemma 7: one thin stage -/

@[expose] public section

noncomputable section

open Matrix Set

namespace MaterialSecondLaw

open StageAux

variable {ι : Type*} [Finite ι] [Nonempty ι] {mat : ι → ℝ → Coeffs 3} {Tmin Tmax c0 : ℝ}

/-- A thin stage for heat that flows downward, `F > 0`. This needs no bound for `b`. -/
theorem stage_down (h : LipschitzList mat Tmin Tmax c0) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax, 0 < T - T' → T - T' ≤ δ0 → ∀ F : ℝ, 0 < F →
      ∃ s : Stage mat T T', s.heatTop = F ∧ s.heatBottom ≤ Phi mat T T' F + C * (T - T') ^ 2 * |F| ∧
        |s.heatBottom| ≤ (1 + C * (T - T') ^ 2) * |F| ∧ 0 ≤ s.heatBottom ∧ (IsotropicOn mat (Icc Tmin Tmax) → s.IsCouple) := by
  have hc0 := h.c0_pos
  have ht := h.pos
  obtain ⟨-, K, hK⟩ := prove_regular_low h
  obtain ⟨C, hC, δ0, hδ0, hcore⟩ := stage_core h le_rfl
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = Tmin * c0 / 2 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hKt : 0 ≤ |K| / Tmin := by positivity
  refine ⟨|K| / Tmin + C / κ, by positivity, min δ0 (κ / C), by positivity, ?_⟩
  intro T hT T' hT' hδ hδ1 F hF
  obtain ⟨a0, a1, lam, hadm⟩ := low_end h hT
  obtain ⟨s⟩ := best_states_low h hT hadm
  obtain ⟨st, x, hx0, hx1, htop, hD0, hD1, hlegs⟩ := hcore T hT T' hT' hδ (hδ1.trans (min_le_left _ _)) _ lam a0 a1 hadm s
  have hheat := best_states_heat h hT s
  have hT0 : 0 < T := ht.trans_le hT.1
  have hT'0 : 0 < T' := ht.trans_le hT'.1
  have hle : T' ≤ T := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ i, s.A i * ((mat (s.m i) T).q (s.j i) (s.e i) ⬝ᵥ s.e i / T) := ⟨_, rfl⟩
  have eX : ∑ i, s.A i * ((mat (s.m i) T).q (s.j i) (s.e i) ⬝ᵥ s.e i) = T * X := by
    rw [hX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [← hX] at hheat
  rw [eX] at htop
  -- the heat at the top is positive
  have hX1 : c0 ≤ X := by
    have h1 : 0 < X := by
      by_contra hno
      have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 a1) (not_lt.1 hno)
      linarith
    have := mul_nonneg a0 h1.le
    linarith
  have hTX : 2 * κ ≤ T * X := by
    have := mul_le_mul hT.1 hX1 hc0.le hT0.le
    rw [hκ]
    linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = T - T' := ⟨_, rfl⟩
  have hint := int_cmp ht hK hT' hT hle (r := (1 - x) * aLow mat T + x * 1) (by
    have := mul_nonneg hx0 (sub_nonneg.2 a1)
    linarith)
  simp only [← hδdef] at hδ hδ1 htop hD1 hint ⊢
  have hCδ : C * δ ≤ κ := by
    have := hδ1.trans (min_le_right _ _)
    rw [le_div_iff₀ hC] at this
    linarith
  have hF0 : κ * δ ≤ st.heatTop := by
    have h1 := (abs_le.1 htop).1
    have h2 := mul_le_mul_of_nonneg_left hTX hδ.le
    have h3 := mul_le_mul_of_nonneg_right hCδ hδ.le
    linarith
  have hFpos : 0 < st.heatTop := (mul_pos hκ0 hδ).trans_le hF0
  -- the weight
  have hr0 : 0 ≤ (1 - x) * aLow mat T + x * 1 := add_nonneg (mul_nonneg (by linarith) a0) (by linarith)
  have hw0 : 0 < wr (fun _ => (1 - x) * aLow mat T + x * 1) T' T := Real.exp_pos _
  have hw1 := wr_const_le_one hr0 hT'0 hle
  have hw2 : wr (fun _ => (1 - x) * aLow mat T + x * 1) T' T ≤ Real.exp (-intLow mat T' T) + |K| / Tmin * δ ^ 2 :=
    exp_cmp (int_const_nonneg hr0 hT'0 hle) (by positivity) hint
  generalize wr (fun _ => (1 - x) * aLow mat T + x * 1) T' T = w at hw0 hw1 hw2 hD0 hD1
  -- the loss, relative to the heat
  have hloss : C * δ ^ 3 ≤ C / κ * δ ^ 2 * st.heatTop := by
    have h1 := mul_le_mul_of_nonneg_left hF0 (show 0 ≤ C / κ * δ ^ 2 by positivity)
    have h2 : C / κ * δ ^ 2 * (κ * δ) = C * δ ^ 3 := by field_simp
    linarith
  obtain ⟨c, hc⟩ : ∃ c, c = F / st.heatTop := ⟨_, rfl⟩
  have hc1 : 0 < c := by rw [hc]; exact div_pos hF hFpos
  have hcF : c * st.heatTop = F := by rw [hc]; exact div_mul_cancel₀ _ hFpos.ne'
  have hb0 : w * F ≤ c * st.heatBottom := by
    have := mul_nonneg hc1.le hD0
    rw [← hcF]
    linarith
  have hb1 : c * st.heatBottom ≤ w * F + C / κ * δ ^ 2 * F := by
    have := mul_le_mul_of_nonneg_left (hD1.trans hloss) hc1.le
    rw [← hcF]
    linarith
  have hb2 : 0 ≤ c * st.heatBottom := (mul_nonneg hw0.le hF.le).trans hb0
  have h7 := mul_le_mul_of_nonneg_right hw1 hF.le
  have h8 := mul_le_mul_of_nonneg_right hw2 hF.le
  have h9 : 0 ≤ |K| / Tmin * δ ^ 2 * F := by positivity
  refine ⟨scale st c hc1, ?_, ?_, ?_, ?_, fun hI => scale_isCouple (hlegs hI) c hc1⟩
  · rw [scale_heatTop, hcF]
  · rw [scale_heatBottom, abs_of_pos hF, Phi, ite_eq_left hF.le]
    linarith
  · rw [scale_heatBottom, abs_of_nonneg hb2, abs_of_pos hF]
    linarith
  · rw [scale_heatBottom]
    exact hb2

/-- A thin stage that pumps heat upward, `F < 0`, for bounded `b`. -/
theorem stage_up (h : LipschitzList mat Tmin Tmax c0) (hb : HighBounded mat (Icc Tmin Tmax)) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax, 0 < T - T' → T - T' ≤ δ0 → ∀ F : ℝ, F < 0 →
      ∃ s : Stage mat T T', s.heatTop = F ∧ s.heatBottom ≤ Phi mat T T' F + C * (T - T') ^ 2 * |F| ∧
        |s.heatBottom| ≤ (1 + C * (T - T') ^ 2) * |F| ∧ (IsotropicOn mat (Icc Tmin Tmax) → s.IsCouple) := by
  have hc0 := h.c0_pos
  have ht := h.pos
  obtain ⟨K, hK⟩ := (prove_regular_high h).2 hb
  obtain ⟨B0, hB0⟩ := hb
  obtain ⟨B, hB, hBB⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ T ∈ Icc Tmin Tmax, bHigh mat T ≤ ENNReal.ofReal B :=
    ⟨max B0 1, le_max_right _ _, fun T hT => (hB0 T hT).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨C, hC, δ0, hδ0, hcore⟩ := stage_core h hB
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = Tmin * (c0 / B) / 2 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hKt : 0 ≤ |K| / Tmin := by positivity
  refine ⟨|K| / Tmin + C / κ, by positivity, min δ0 (κ / C), by positivity, ?_⟩
  intro T hT T' hT' hδ hδ1 F hF
  have hbT : bHigh mat T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hBB T hT)
  have b2 : (bHigh mat T).toReal ≤ B := ENNReal.toReal_le_of_le_ofReal hBpos.le (hBB T hT)
  obtain ⟨b1, lam, hadm⟩ := high_end h hT hbT
  have b0 : 0 ≤ (bHigh mat T).toReal := zero_le_one.trans b1
  obtain ⟨s⟩ := best_states_high h hT hbT hadm
  obtain ⟨st, x, hx0, hx1, htop, hD0, hD1, hlegs⟩ := hcore T hT T' hT' hδ (hδ1.trans (min_le_left _ _)) _ lam b0 b2 hadm s
  have hheat := best_states_heat h hT s
  have hT0 : 0 < T := ht.trans_le hT.1
  have hT'0 : 0 < T' := ht.trans_le hT'.1
  have hle : T' ≤ T := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ i, s.A i * ((mat (s.m i) T).q (s.j i) (s.e i) ⬝ᵥ s.e i / T) := ⟨_, rfl⟩
  have eX : ∑ i, s.A i * ((mat (s.m i) T).q (s.j i) (s.e i) ⬝ᵥ s.e i) = T * X := by
    rw [hX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [← hX] at hheat
  rw [eX] at htop
  -- the heat at the top is negative
  have hX1 : c0 / B ≤ -X := by
    have h1 : 0 < -X := by
      by_contra hno
      have := mul_nonneg (sub_nonneg.2 b1) (show 0 ≤ X by linarith)
      linarith
    have h2 := mul_le_mul_of_nonneg_right b2 h1.le
    rw [div_le_iff₀ hBpos]
    linarith
  have hTX : 2 * κ ≤ T * -X := by
    have := mul_le_mul hT.1 hX1 (by positivity) hT0.le
    rw [hκ]
    linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = T - T' := ⟨_, rfl⟩
  have hrb : (1 - x) * (bHigh mat T).toReal + x * 1 ≤ (bHigh mat T).toReal := by
    have := mul_nonneg hx0 (sub_nonneg.2 b1)
    linarith
  have hint := int_cmp (f := fun θ => -(bHigh mat θ).toReal) (K := K) ht (fun y hy z hz => by
    have e : -(bHigh mat y).toReal - -(bHigh mat z).toReal = -((bHigh mat y).toReal - (bHigh mat z).toReal) := by ring
    rw [e, abs_neg]
    exact hK y hy z hz) hT' hT hle (r := -((1 - x) * (bHigh mat T).toReal + x * 1)) (neg_le_neg hrb)
  simp only [neg_div, intervalIntegral.integral_neg] at hint
  simp only [← hδdef] at hδ hδ1 htop hD1 hint ⊢
  have hCδ : C * δ ≤ κ := by
    have := hδ1.trans (min_le_right _ _)
    rw [le_div_iff₀ hC] at this
    linarith
  have hF0 : κ * δ ≤ -st.heatTop := by
    have h1 := (abs_le.1 htop).2
    have h2 := mul_le_mul_of_nonneg_left hTX hδ.le
    have h3 := mul_le_mul_of_nonneg_right hCδ hδ.le
    linarith
  have hFneg : st.heatTop < 0 := by
    have := mul_pos hκ0 hδ
    linarith
  -- the weight
  have hr0 : 0 ≤ (1 - x) * (bHigh mat T).toReal + x * 1 := add_nonneg (mul_nonneg (by linarith) b0) (by linarith)
  have hw0 : 0 < wr (fun _ => (1 - x) * (bHigh mat T).toReal + x * 1) T' T := Real.exp_pos _
  have hw1 := wr_const_le_one hr0 hT'0 hle
  have hih : 0 ≤ intHigh mat T' T :=
    intervalIntegral.integral_nonneg hle fun θ hθ => div_nonneg ENNReal.toReal_nonneg (hT'0.le.trans hθ.1)
  have hw2 : Real.exp (-intHigh mat T' T) ≤ wr (fun _ => (1 - x) * (bHigh mat T).toReal + x * 1) T' T + |K| / Tmin * δ ^ 2 := by
    refine exp_cmp hih (by positivity) ?_
    unfold intHigh
    linarith
  generalize wr (fun _ => (1 - x) * (bHigh mat T).toReal + x * 1) T' T = w at hw0 hw1 hw2 hD0 hD1
  -- the loss, relative to the heat
  have hloss : C * δ ^ 3 ≤ C / κ * δ ^ 2 * -st.heatTop := by
    have h1 := mul_le_mul_of_nonneg_left hF0 (show 0 ≤ C / κ * δ ^ 2 by positivity)
    have h2 : C / κ * δ ^ 2 * (κ * δ) = C * δ ^ 3 := by field_simp
    linarith
  obtain ⟨c, hc⟩ : ∃ c, c = F / st.heatTop := ⟨_, rfl⟩
  have hc1 : 0 < c := by rw [hc]; exact div_pos_of_neg_of_neg hF hFneg
  have hcF : c * st.heatTop = F := by rw [hc]; exact div_mul_cancel₀ _ hFneg.ne
  have hF' : 0 < -F := neg_pos.2 hF
  have hb0 : w * F ≤ c * st.heatBottom := by
    have := mul_nonneg hc1.le hD0
    rw [← hcF]
    linarith
  have hb1 : c * st.heatBottom ≤ w * F + C / κ * δ ^ 2 * -F := by
    have := mul_le_mul_of_nonneg_left (hD1.trans hloss) hc1.le
    rw [← hcF]
    linarith
  have h6 := mul_pos hw0 hF'
  have h7 := mul_le_mul_of_nonneg_right hw1 hF'.le
  have h8 := mul_le_mul_of_nonneg_right hw2 hF'.le
  have h9 : 0 ≤ |K| / Tmin * δ ^ 2 * -F := by positivity
  have h10 : 0 ≤ C / κ * δ ^ 2 * -F := by positivity
  refine ⟨scale st c hc1, ?_, ?_, ?_, fun hI => scale_isCouple (hlegs hI) c hc1⟩
  · rw [scale_heatTop, hcF]
  · rw [scale_heatBottom, abs_of_neg hF, Phi, ite_eq_right (not_le.2 hF)]
    linarith
  · rw [scale_heatBottom, abs_of_neg hF, abs_le]
    constructor <;> linarith

end MaterialSecondLaw
