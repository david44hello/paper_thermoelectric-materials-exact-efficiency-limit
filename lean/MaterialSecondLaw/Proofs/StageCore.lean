/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.StageEst
public import MaterialSecondLaw.Proofs.BestStates
public import MaterialSecondLaw.Proofs.BlockExists
public import MaterialSecondLaw.Proofs.StageLoss

/-! # The thin stage of the best local states (Lemma 7, steps 8 to 11), for both ends of the interval of admissible ratios -/

@[expose] public section

noncomputable section

open Matrix Set

namespace MaterialSecondLaw

namespace StageAux

/-! ### Stages with other areas -/

section Scale

variable {ι : Type*} {mat : ι → ℝ → Coeffs 3} {Thot Tcold : ℝ}

/-- The stage with all areas multiplied by `c`. -/
def scale (s : Stage mat Thot Tcold) (c : ℝ) (hc : 0 < c) : Stage mat Thot Tcold where
  n := s.n
  one_or_two := s.one_or_two
  block := fun i => { s.block i with area := c * (s.block i).area, area_pos := mul_pos hc (s.block i).area_pos }
  current := by simp only [mul_assoc, ← Finset.mul_sum, s.current, mul_zero]

lemma scale_heatTop (s : Stage mat Thot Tcold) (c : ℝ) (hc : 0 < c) : (scale s c hc).heatTop = c * s.heatTop := by
  simp only [Stage.heatTop, scale, mul_assoc, ← Finset.mul_sum]
  rfl

lemma scale_heatBottom (s : Stage mat Thot Tcold) (c : ℝ) (hc : 0 < c) : (scale s c hc).heatBottom = c * s.heatBottom := by
  simp only [Stage.heatBottom, scale, mul_assoc, ← Finset.mul_sum]
  rfl

lemma scale_isCouple {s : Stage mat Thot Tcold} (hs : s.IsCouple) (c : ℝ) (hc : 0 < c) : (scale s c hc).IsCouple := ⟨hs.1, fun i => hs.2 i⟩

/-- A stage of one leg can be cut along its axis into two legs of half the area, which take and give the same heat. So a stage of straight legs is as good as a couple. -/
theorem exists_couple (s : Stage mat Thot Tcold) :
    ∃ s' : Stage mat Thot Tcold, s'.heatTop = s.heatTop ∧ s'.heatBottom = s.heatBottom ∧ s'.power = s.power ∧ ((∀ i, (s.block i).IsLeg) → s'.IsCouple) := by
  obtain ⟨n, hn, b, hc⟩ := s
  rcases hn with rfl | rfl
  · let b' : Block mat Thot Tcold := { b 0 with area := (b 0).area / 2, area_pos := half_pos (b 0).area_pos }
    refine ⟨⟨2, Or.inr rfl, fun _ => b', ?_⟩, ?_, ?_, ?_, fun h => ⟨rfl, fun _ => h 0⟩⟩
    · rw [Fin.sum_univ_one] at hc
      show ∑ _i : Fin 2, (b 0).area / 2 * ((b 0).J 0 ⬝ᵥ (b 0).e) = 0
      rw [Fin.sum_univ_two]
      linarith
    · show ∑ _i : Fin 2, (b 0).area / 2 * ((b 0).q 0 ⬝ᵥ (b 0).e) = ∑ i : Fin 1, (b i).area * ((b i).q 0 ⬝ᵥ (b i).e)
      rw [Fin.sum_univ_two, Fin.sum_univ_one]
      ring
    · show ∑ _i : Fin 2, (b 0).area / 2 * ((b 0).q 1 ⬝ᵥ (b 0).e) = ∑ i : Fin 1, (b i).area * ((b i).q 1 ⬝ᵥ (b i).e)
      rw [Fin.sum_univ_two, Fin.sum_univ_one]
      ring
    · show ∑ _i : Fin 2, (b 0).area / 2 * (∫ z in (0 : ℝ)..1, -((b 0).J z ⬝ᵥ (b 0).E z)) = ∑ i : Fin 1, (b i).area * ∫ z in (0 : ℝ)..1, -((b i).J z ⬝ᵥ (b i).E z)
      rw [Fin.sum_univ_two, Fin.sum_univ_one]
      ring
  · exact ⟨_, rfl, rfl, rfl, fun h => ⟨rfl, h⟩⟩

end Scale

/-! ### The stage of the best states -/

variable {ι : Type*} [Finite ι] [Nonempty ι] {mat : ι → ℝ → Coeffs 3} {Tmin Tmax c0 : ℝ}

/-- One block for each of the best states. -/
lemma blocks (h : LipschitzList mat Tmin Tmax c0) (B : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∃ C : ℝ, 0 < C ∧ ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax, 0 < T - T' → T - T' ≤ δ0 →
      ∀ r lam : ℝ, 0 ≤ r → r ≤ B → Admissible mat T r lam → ∀ s : BestStates mat T r lam, (∀ i, s.j i ⬝ᵥ s.j i ≤ R) ∧
        ∀ i, ∃ (b : Block mat T T') (l : ℝ), b.m = s.m i ∧ b.e = s.e i ∧ 1 / 2 ≤ l ∧ |l - 1| ≤ C * (T - T') ∧ b.area = s.A i / l ∧
          b.J 0 ⬝ᵥ s.e i = (T - T') * l * (s.j i ⬝ᵥ s.e i) ∧
          (∀ z ∈ Icc (0 : ℝ) 1, |-b.dT z - (T - T')| ≤ C * (T - T') ^ 2 ∧
            (b.J z - (T - T') • s.j i) ⬝ᵥ (b.J z - (T - T') • s.j i) ≤ (C * (T - T') ^ 2) ^ 2) ∧
          (IsotropicOn mat (Icc Tmin Tmax) → b.IsLeg) := by
  obtain ⟨R, hR, hst⟩ := state_bound h B
  obtain ⟨C, hC, δ1, hδ1, hblock⟩ := exists_block h R
  refine ⟨R, hR, C, hC, min δ1 (1 / (2 * C)), lt_min hδ1 (by positivity), ?_⟩
  intro T hT T' hT' hδ hδ0 r lam hr hrB hadm s
  have hj : ∀ i, s.j i ⬝ᵥ s.j i ≤ R := fun i => hst T hT (r, lam) ⟨hr, hadm⟩ hrB (s.m i) (s.j i) (s.e i) (s.unit i) (s.null i)
  refine ⟨hj, fun i => ?_⟩
  obtain ⟨u, v, hf⟩ := exists_frame (s.e i) (s.unit i)
  obtain ⟨b, l, hm, he, -, -, hl0, hl, harea, hJ, hz, hiso, -⟩ :=
    hblock (s.m i) T T' hT hT' hδ (hδ0.trans (min_le_left _ _)) (s.j i) (s.e i) u v hf (hj i) (s.A i) (s.A_pos i)
  have hC2 : C * (T - T') ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left (hδ0.trans (min_le_right _ _)) hC.le
    have h2 : C * (1 / (2 * C)) = 1 / 2 := by field_simp
    linarith
  refine ⟨b, l, hm, he, ?_, hl, harea, hJ, hz, fun hI => hiso (fun θ hθ => hI (s.m i) θ hθ) ?_⟩
  · have := (abs_le.1 hl).1
    linarith
  · obtain ⟨rho, S, kappa, hc⟩ := hI (s.m i) T hT
    exact state_parallel (rho_pos h hT hc (s.unit i)) hc (h.pos.trans_le hT.1) hadm (s.unit i) (s.null i)

/-- Steps 8 to 11, with one block for each best state: for best states at an admissible pair `(r, λ)` there is a thin stage that takes the heat `δ ∑ A_i q_i · e_i + O(δ²)`, and what it
gives to the cold plate is, up to a loss between `0` and `C δ³`, the heat that it takes times the weight of the ratio `(1 - x) r + x`, `0 ≤ x ≤ 1`. -/
private theorem stage_core_blocks (h : LipschitzList mat Tmin Tmax c0) {B : ℝ} (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax, 0 < T - T' → T - T' ≤ δ0 →
      ∀ r lam : ℝ, 0 ≤ r → r ≤ B → Admissible mat T r lam → ∀ s : BestStates mat T r lam,
        ∃ (st : Stage mat T T') (x : ℝ), 0 ≤ x ∧ x ≤ 1 ∧
          |st.heatTop - (T - T') * ∑ i, s.A i * ((mat (s.m i) T).q (s.j i) (s.e i) ⬝ᵥ s.e i)| ≤ C * (T - T') ^ 2 ∧
          0 ≤ st.heatBottom - wr (fun _ => (1 - x) * r + x * 1) T' T * st.heatTop ∧
          st.heatBottom - wr (fun _ => (1 - x) * r + x * 1) T' T * st.heatTop ≤ C * (T - T') ^ 3 ∧
          (IsotropicOn mat (Icc Tmin Tmax) → ∀ i, (st.block i).IsLeg) := by
  have hc0 := h.c0_pos
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  obtain ⟨R, hR, Cb, hCb, δ1, hδ1, hblock⟩ := blocks h B
  obtain ⟨L, hL, hshift⟩ := prove_regular_shift h B
  obtain ⟨Cl, hCl, hlam⟩ := prove_regular_bound h
  have hk : 0 < L / c0 := div_pos hL hc0
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = Cb + L / c0 * (B + 1) + L / c0 * (Cl * (1 + B)) := ⟨_, rfl⟩
  have p1 : 0 ≤ L / c0 * (B + 1) := by positivity
  have p2 : 0 ≤ L / c0 * (Cl * (1 + B)) := by positivity
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  obtain ⟨Cu, hCu, hup⟩ := form_upper h hB0 hR.le hC10
  obtain ⟨Ch, hCh, hht⟩ := heat_est h hR.le hC10
  refine ⟨2 * Cu + Ch, by positivity, min (min δ1 1) (c0 / L), by positivity, ?_⟩
  intro T hT T' hT' hδ hδ0 r lam hr hrB hadm s
  have hδ1' : T - T' ≤ δ1 := hδ0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδone : T - T' ≤ 1 := hδ0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδL : T - T' ≤ c0 / L := hδ0.trans (min_le_right _ _)
  obtain ⟨hj, hex⟩ := hblock T hT T' hT' hδ hδ1' r lam hr hrB hadm s
  choose b l hbm hbe hl2 hl1 harea hJ0 hz hleg using hex
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = T - T' := ⟨_, rfl⟩
  simp only [← hδdef] at hδ hδone hδL hl1 hJ0 hz ⊢
  have hCbC : Cb ≤ C1 := by rw [hC1]; linarith
  have hl0 : ∀ i, 0 < l i := fun i => by linarith [hl2 i]
  have hcur : ∑ i, (b i).area * ((b i).J 0 ⬝ᵥ (b i).e) = 0 := by
    have h1 : ∀ i, (b i).area * ((b i).J 0 ⬝ᵥ (b i).e) = δ * (s.A i * (s.j i ⬝ᵥ s.e i)) := by
      intro i
      rw [harea, hbe, hJ0]
      have := (hl0 i).ne'
      field_simp
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum, s.current, mul_zero]
  have hle : T' ≤ T := by linarith
  -- the shifted pair
  obtain ⟨x, hx⟩ : ∃ x, x = L * δ / c0 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one hc0]
    rw [le_div_iff₀ hL] at hδL
    linarith
  have hxδ : x = L / c0 * δ := by rw [hx]; ring
  obtain ⟨r', hr'⟩ : ∃ r', r' = (1 - x) * r + x * 1 := ⟨_, rfl⟩
  obtain ⟨lam', hlam'⟩ : ∃ lam', lam' = (1 - x) * lam + x * 0 := ⟨_, rfl⟩
  have hr'0 : 0 ≤ r' := by
    rw [hr']
    exact add_nonneg (mul_nonneg (by linarith) hr) (by linarith)
  have hrd : |r' - r| ≤ C1 * δ := by
    have e : r' - r = x * (1 - r) := by rw [hr']; ring
    have h1 : |1 - r| ≤ B + 1 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [e, abs_mul, abs_of_nonneg hx0]
    refine (mul_le_mul_of_nonneg_left h1 hx0).trans ?_
    have h2 : x * (B + 1) = L / c0 * (B + 1) * δ := by rw [hxδ]; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right (by rw [hC1]; linarith) hδ.le
  have hld : |lam' - lam| ≤ C1 * δ := by
    have e : lam' - lam = x * (-lam) := by rw [hlam']; ring
    have h1 : |-lam| ≤ Cl * (1 + B) := by
      rw [abs_neg]
      exact (hlam T hT (r, lam) ⟨hr, hadm⟩).trans (mul_le_mul_of_nonneg_left (by simpa using hrB) hCl.le)
    rw [e, abs_mul, abs_of_nonneg hx0]
    refine (mul_le_mul_of_nonneg_left h1 hx0).trans ?_
    have h2 : x * (Cl * (1 + B)) = L / c0 * (Cl * (1 + B)) * δ := by rw [hxδ]; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right (by rw [hC1]; linarith) hδ.le
  have hsq : ∀ k : ℕ, 0 ≤ δ ^ k := fun k => pow_nonneg hδ.le k
  have hz' : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1, |-(b i).dT z - δ| ≤ C1 * δ ^ 2 ∧
      ((b i).J z - δ • s.j i) ⬝ᵥ ((b i).J z - δ • s.j i) ≤ (C1 * δ ^ 2) ^ 2 := by
    intro i z hzz
    have h1 : Cb * δ ^ 2 ≤ C1 * δ ^ 2 := mul_le_mul_of_nonneg_right hCbC (hsq 2)
    exact ⟨(hz i z hzz).1.trans h1, (hz i z hzz).2.trans (pow_le_pow_left₀ (mul_nonneg hCb.le (hsq 2)) h1 2)⟩
  -- the integrand of the loss
  have hint : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1,
      0 ≤ wr (fun _ => r') T' ((b i).T z) * ((mat (b i).m ((b i).T z)).M ((b i).T z) r' ((b i).J z) (-(b i).dT z • (b i).e) +
          lam' * ((b i).J z ⬝ᵥ (-(b i).dT z • (b i).e))) ∧
        wr (fun _ => r') T' ((b i).T z) * ((mat (b i).m ((b i).T z)).M ((b i).T z) r' ((b i).J z) (-(b i).dT z • (b i).e) +
          lam' * ((b i).J z ⬝ᵥ (-(b i).dT z • (b i).e))) ≤ Cu * δ ^ 3 := by
    intro i z hzz
    have hθ := (b i).T_mem hzz
    generalize (b i).T z = θ at hθ ⊢
    have hθ' : θ ∈ Icc Tmin Tmax := ⟨hT'.1.trans hθ.1, hθ.2.trans hT.2⟩
    have hθT : |θ - T| ≤ δ := abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hw0 : 0 ≤ wr (fun _ => r') T' θ := (Real.exp_pos _).le
    have hw1 : wr (fun _ => r') T' θ ≤ 1 := wr_const_le_one hr'0 (h.pos.trans_le hT'.1) hθ.1
    have hadm' : Admissible mat θ r' lam' := by
      have h1 := hshift T hT θ hθ' (r, lam) ⟨hr, hadm⟩ hrB x (by
        rw [hx, abs_sub_comm]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθT hL.le) hc0.le) hx1
      have h2 := h1.2
      rw [hr', hlam']
      exact h2
    have n1 := hadm' (b i).m ((b i).J z) (-(b i).dT z • (b i).e)
    have hg : (-(b i).dT z • s.e i - δ • s.e i) ⬝ᵥ (-(b i).dT z • s.e i - δ • s.e i) ≤ (C1 * δ ^ 2) ^ 2 := by
      rw [← sub_smul, smul_dotProduct, dotProduct_smul, s.unit, smul_eq_mul, smul_eq_mul, mul_one, ← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hz' i z hzz).1 2
    have n2 := hup (s.m i) T hT θ hθ' δ hδ hδone hθT r lam r' lam' hr hrB hadm hrd hld (s.j i) (s.e i) ((b i).J z) (-(b i).dT z • s.e i)
      (hj i) (s.unit i) (s.null i) (hz' i z hzz).2 hg
    rw [← hbm, ← hbe] at n2
    exact ⟨mul_nonneg hw0 n1, (mul_le_of_le_one_left n1 hw1).trans n2⟩
  have hloss := Stage.loss_formula h hT hT' (by linarith) (⟨s.n, s.one_or_two, b, hcur⟩ : Stage mat T T') (r := fun _ => r') (lam := fun _ => lam')
    continuousOn_const continuousOn_const (T0 := T') ⟨le_rfl, hle⟩
  have hw : wr (fun _ => r') T' T' = 1 := by simp [wr]
  rw [hw, one_mul] at hloss
  have hA2 : ∀ i, (b i).area ≤ 2 * s.A i := by
    intro i
    rw [harea, div_le_iff₀ (hl0 i)]
    have := mul_le_mul_of_nonneg_left (hl2 i) (s.A_pos i).le
    linarith
  refine ⟨⟨s.n, s.one_or_two, b, hcur⟩, x, hx0, hx1, ?_, ?_, ?_, fun hI i => hleg i hI⟩
  · -- the heat at the top
    have h1 : ∀ i, |(b i).area * ((b i).q 0 ⬝ᵥ (b i).e) - s.A i * (δ * ((mat (s.m i) T).q (s.j i) (s.e i) ⬝ᵥ s.e i))| ≤
        s.A i * (Ch * δ ^ 2) := by
      intro i
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      rw [(b i).transport_q 0 h0, (b i).T_top, harea, hbe, hbm]
      exact hht (s.m i) T hT δ hδ (s.j i) (s.e i) ((b i).J 0) (-(b i).dT 0) (l i) (s.A i) (hj i) (s.unit i) (s.A_pos i) (hl2 i)
        ((hl1 i).trans (mul_le_mul_of_nonneg_right hCbC hδ.le)) (hz' i 0 h0).1 (hz' i 0 h0).2
    have e1 : (⟨s.n, s.one_or_two, b, hcur⟩ : Stage mat T T').heatTop - δ * ∑ i, s.A i * ((mat (s.m i) T).q (s.j i) (s.e i) ⬝ᵥ s.e i) =
        ∑ i, ((b i).area * ((b i).q 0 ⬝ᵥ (b i).e) - s.A i * (δ * ((mat (s.m i) T).q (s.j i) (s.e i) ⬝ᵥ s.e i))) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h1 i).trans ?_)
    rw [← Finset.sum_mul, s.A_sum, one_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (hsq 2)
  · rw [← hr', hloss]
    refine Finset.sum_nonneg fun i _ => mul_nonneg (b i).area_pos.le ?_
    exact intervalIntegral.integral_nonneg zero_le_one fun z hzz => (hint i z hzz).1
  · rw [← hr', hloss]
    have hD : 0 ≤ Cu * δ ^ 3 := mul_nonneg hCu.le (hsq 3)
    have h2 : ∀ i, (b i).area * (∫ z in (0 : ℝ)..1, wr (fun _ => r') T' ((b i).T z) *
        ((mat (b i).m ((b i).T z)).M ((b i).T z) r' ((b i).J z) (-(b i).dT z • (b i).e) + lam' * ((b i).J z ⬝ᵥ (-(b i).dT z • (b i).e)))) ≤
          s.A i * (2 * (Cu * δ ^ 3)) := by
      intro i
      have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := Cu * δ ^ 3)
        (f := fun z => wr (fun _ => r') T' ((b i).T z) *
          ((mat (b i).m ((b i).T z)).M ((b i).T z) r' ((b i).J z) (-(b i).dT z • (b i).e) + lam' * ((b i).J z ⬝ᵥ (-(b i).dT z • (b i).e))))
        (fun z hzz => by
          rw [uIoc_of_le zero_le_one] at hzz
          obtain ⟨g1, g2⟩ := hint i z (Ioc_subset_Icc_self hzz)
          rw [Real.norm_eq_abs, abs_of_nonneg g1]
          exact g2)
      rw [sub_zero, abs_one, mul_one] at h3
      have h4 := (Real.le_norm_self _).trans h3
      have h5 := mul_le_mul_of_nonneg_left h4 (b i).area_pos.le
      have h6 := mul_le_mul_of_nonneg_right (hA2 i) hD
      linarith
    refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
    rw [← Finset.sum_mul, s.A_sum, one_mul]
    have := mul_nonneg hCh.le (hsq 3)
    linarith

/-! ### The two ends of the interval of admissible ratios -/

lemma low_end (h : LipschitzList mat Tmin Tmax c0) {T : ℝ} (hT : T ∈ Icc Tmin Tmax) :
    0 ≤ aLow mat T ∧ aLow mat T ≤ 1 ∧ ∃ lam, Admissible mat T (aLow mat T) lam := by
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := prove_interval h.compactList hT
  refine ⟨h2, h3, ((h1 _).2 ⟨le_rfl, ?_⟩).2⟩
  have h5 := ENNReal.ofReal_le_ofReal h3
  rw [ENNReal.ofReal_one] at h5
  exact h5.trans h4

lemma high_end (h : LipschitzList mat Tmin Tmax c0) {T : ℝ} (hT : T ∈ Icc Tmin Tmax) (hb : bHigh mat T ≠ ⊤) :
    1 ≤ (bHigh mat T).toReal ∧ ∃ lam, Admissible mat T (bHigh mat T).toReal lam := by
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := prove_interval h.compactList hT
  have h5 := ENNReal.toReal_mono hb h4
  rw [ENNReal.toReal_one] at h5
  exact ⟨h5, ((h1 _).2 ⟨h3.trans h5, ENNReal.ofReal_toReal_le⟩).2⟩

/-- Steps 8 to 11: the same stage, and for isotropic materials it is a couple. -/
theorem stage_core (h : LipschitzList mat Tmin Tmax c0) {B : ℝ} (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax, 0 < T - T' → T - T' ≤ δ0 →
      ∀ r lam : ℝ, 0 ≤ r → r ≤ B → Admissible mat T r lam → ∀ s : BestStates mat T r lam,
        ∃ (st : Stage mat T T') (x : ℝ), 0 ≤ x ∧ x ≤ 1 ∧
          |st.heatTop - (T - T') * ∑ i, s.A i * ((mat (s.m i) T).q (s.j i) (s.e i) ⬝ᵥ s.e i)| ≤ C * (T - T') ^ 2 ∧
          0 ≤ st.heatBottom - wr (fun _ => (1 - x) * r + x * 1) T' T * st.heatTop ∧
          st.heatBottom - wr (fun _ => (1 - x) * r + x * 1) T' T * st.heatTop ≤ C * (T - T') ^ 3 ∧
          (IsotropicOn mat (Icc Tmin Tmax) → st.IsCouple) := by
  obtain ⟨C, hC, δ0, hδ0, H⟩ := stage_core_blocks h hB
  refine ⟨C, hC, δ0, hδ0, fun T hT T' hT' h1 h2 r lam h3 h4 h5 s => ?_⟩
  obtain ⟨st, x, k1, k2, k3, k4, k5, k6⟩ := H T hT T' hT' h1 h2 r lam h3 h4 h5 s
  obtain ⟨st', e1, e2, -, e4⟩ := exists_couple st
  exact ⟨st', x, k1, k2, by rwa [e1], by rwa [e1, e2], by rwa [e1, e2], fun hI => e4 (k6 hI)⟩

end StageAux

end MaterialSecondLaw
