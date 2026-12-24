/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.Converse

/-! # Corollary 5: the limits are exact -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory

namespace MaterialSecondLaw

variable {ι : Type*} [Finite ι] [Nonempty ι] {mat : ι → ℝ → Coeffs 3} {c0 : ℝ}

private lemma flowZ (T Q : ℕ → ℝ) (i : ℕ) : flowG mat T Q 0 i = Q i := by
  simp only [flowG]

private lemma flowS (T Q : ℕ → ℝ) (k i : ℕ) :
    flowG mat T Q (k + 1) i = Phi mat (T (i + 1)) (T i) (flowG mat T Q k (i + 1)) + Q i := by
  simp only [flowG]

private lemma Phi_of_nonneg {T T' F : ℝ} (hF : 0 ≤ F) : Phi mat T T' F = F * Real.exp (-intLow mat T' T) := by
  unfold Phi
  split_ifs
  rfl

private lemma Phi_of_neg {T T' F : ℝ} (hF : F < 0) : Phi mat T T' F = F * Real.exp (-intHigh mat T' T) := by
  unfold Phi
  split_ifs with h
  · exact absurd hF (not_lt.mpr h)
  · rfl

private lemma two_res {Tc Th : ℝ} (hlt : Tc < Th) (h : LipschitzList mat Tc Th c0) (q0 q1 : ℝ)
    (hb : 0 ≤ q1 ∨ HighBounded mat (Icc Tc Th)) (hG : Phi mat Th Tc q1 + q0 < 0) :
    ∃ c : Cascade mat, c.Takes 1 (fun i => if i = 0 then Tc else Th) (fun i => if i = 0 then q0 else q1) ∧
      c.work = q0 + q1 ∧ (IsotropicOn mat (Icc Tc Th) → c.IsCouples) := by
  obtain ⟨c, hc, hw, hl⟩ := converse_core h 1 (fun i => if i = 0 then Tc else Th) (fun i => if i = 0 then q0 else q1)
    (by
      intro i _
      split_ifs
      · exact ⟨le_rfl, hlt.le⟩
      · exact ⟨hlt.le, le_rfl⟩)
    (by
      intro i hi
      obtain rfl : i = 0 := by omega
      simpa using hlt)
    (by
      intro i hi
      obtain rfl : i = 0 := by omega
      rcases hb with hb | hb
      · left
        intro j hj _
        have hj0 : j ≠ 0 := by omega
        simpa [hj0] using hb
      · right
        simpa using hb)
    (by
      rw [flowS, flowZ]
      simpa using hG)
  refine ⟨c, hc, ?_, hl⟩
  rw [hw, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Generators: with the heat `1` from `Th` the work comes as close to the limit as one likes. No bound for `b` is needed. -/
theorem sharp_generator {Tc Th : ℝ} (hlt : Tc < Th) (h : LipschitzList mat Tc Th c0) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Cascade mat, c.Takes 1 (fun i => if i = 0 then Tc else Th) (fun i => if i = 0 then -(Real.exp (-intLow mat Tc Th) + ε) else 1) ∧
      c.work = 1 - Real.exp (-intLow mat Tc Th) - ε ∧ (IsotropicOn mat (Icc Tc Th) → c.IsCouples) := by
  obtain ⟨c, hc, hw, hl⟩ := two_res hlt h (-(Real.exp (-intLow mat Tc Th) + ε)) 1 (Or.inl zero_le_one) (by
    rw [Phi_of_nonneg zero_le_one]
    linarith)
  exact ⟨c, hc, by rw [hw]; ring, hl⟩

/-- Refrigerators: to take the heat `1` from `Tc` the work supplied comes as close to the limit as one likes. -/
theorem sharp_refrigerator {Tc Th : ℝ} (hlt : Tc < Th) (h : LipschitzList mat Tc Th c0) (hb : HighBounded mat (Icc Tc Th)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Cascade mat, c.Takes 1 (fun i => if i = 0 then Tc else Th) (fun i => if i = 0 then 1 else -(Real.exp (intHigh mat Tc Th) + ε)) ∧
      -c.work = Real.exp (intHigh mat Tc Th) - 1 + ε ∧ (IsotropicOn mat (Icc Tc Th) → c.IsCouples) := by
  have hp : 0 < Real.exp (intHigh mat Tc Th) := Real.exp_pos _
  obtain ⟨c, hc, hw, hl⟩ := two_res hlt h 1 (-(Real.exp (intHigh mat Tc Th) + ε)) (Or.inr hb) (by
    rw [Phi_of_neg (by linarith), neg_mul, add_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1 := mul_pos hε (Real.exp_pos (-intHigh mat Tc Th))
    linarith)
  exact ⟨c, hc, by rw [hw]; ring, hl⟩

/-- Heat pumps: to give the heat `1` to `Th` the work supplied comes as close to the limit as one likes. -/
theorem sharp_heat_pump {Tc Th : ℝ} (hlt : Tc < Th) (h : LipschitzList mat Tc Th c0) (hb : HighBounded mat (Icc Tc Th)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : Cascade mat) (Qc : ℝ), 0 < Qc ∧ c.Takes 1 (fun i => if i = 0 then Tc else Th) (fun i => if i = 0 then Qc else -1) ∧
      -c.work < 1 - Real.exp (-intHigh mat Tc Th) + ε ∧ (IsotropicOn mat (Icc Tc Th) → c.IsCouples) := by
  have hm : 0 < Real.exp (-intHigh mat Tc Th) := Real.exp_pos _
  obtain ⟨e, he0, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e < ε ∧ e < Real.exp (-intHigh mat Tc Th) := by
    have h1 := lt_min hε hm
    have h2 := min_le_left ε (Real.exp (-intHigh mat Tc Th))
    have h3 := min_le_right ε (Real.exp (-intHigh mat Tc Th))
    exact ⟨min ε (Real.exp (-intHigh mat Tc Th)) / 2, by linarith, by linarith, by linarith⟩
  obtain ⟨c, hc, hw, hl⟩ := two_res hlt h (Real.exp (-intHigh mat Tc Th) - e) (-1) (Or.inr hb) (by
    rw [Phi_of_neg (by linarith)]
    linarith)
  exact ⟨c, _, by linarith, hc, by rw [hw]; linarith, hl⟩

/-- Coolers driven by heat: every positive ratio `Qc / Qh` below the limit is reached without net work. `b` has to be bounded only between `Tc` and `T0`. -/
theorem sharp_heat_driven {Tc T0 Th : ℝ} (h1 : Tc < T0) (h2 : T0 < Th) (h : LipschitzList mat Tc Th c0) (hb : HighBounded mat (Icc Tc T0))
    {Qc Qh : ℝ} (hQh : 0 < Qh) (hQc : 0 < Qc) (hQ : Qc / Qh < (1 - Real.exp (-intLow mat T0 Th)) / (Real.exp (intHigh mat Tc T0) - 1)) :
    ∃ c : Cascade mat, c.Takes 2 (fun i => if i = 0 then Tc else if i = 1 then T0 else Th) (fun i => if i = 0 then Qc else if i = 1 then -(Qh + Qc) else Qh) ∧
      c.work = 0 ∧ (IsotropicOn mat (Icc Tc Th) → c.IsCouples) := by
  have hB : 0 ≤ intHigh mat Tc T0 := by
    unfold intHigh
    refine intervalIntegral.integral_nonneg h1.le fun s hs => ?_
    exact div_nonneg ENNReal.toReal_nonneg (h.pos.le.trans hs.1)
  obtain ⟨X, hXd⟩ : ∃ X : ℝ, X = Real.exp (-intLow mat T0 Th) := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y : ℝ, Y = Real.exp (intHigh mat Tc T0) := ⟨_, rfl⟩
  obtain ⟨Z, hZd⟩ : ∃ Z : ℝ, Z = Real.exp (-intHigh mat Tc T0) := ⟨_, rfl⟩
  rw [← hXd, ← hYd] at hQ
  have hq : 0 < Qc / Qh := div_pos hQc hQh
  have hm : 0 < Z := by rw [hZd]; exact Real.exp_pos _
  have he : Y * Z = 1 := by rw [hYd, hZd, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hD : 0 < Y - 1 := by
    have h3 : 0 ≤ Y - 1 := by
      have := Real.add_one_le_exp (intHigh mat Tc T0)
      rw [← hYd] at this
      linarith
    rcases h3.lt_or_eq with h4 | h4
    · exact h4
    · rw [← h4, div_zero] at hQ
      exact absurd hQ (not_lt.mpr hq.le)
  have hK : Qc * (Y - 1) < (1 - X) * Qh := (div_lt_div_iff₀ hQh hD).mp hQ
  have hF : Qh * X + -(Qh + Qc) < 0 := by
    have h3 : 0 < Qc * (Y - 1) := mul_pos hQc hD
    have h4 : (1 - X) * Qh = Qh - Qh * X := by ring
    linarith
  have hG : (Qh * X + -(Qh + Qc)) * Z + Qc < 0 := by
    have h3 : 0 < ((1 - X) * Qh - Qc * (Y - 1)) * Z := mul_pos (sub_pos.mpr hK) hm
    have h4 : (Qh * X + -(Qh + Qc)) * Z + Qc = -(((1 - X) * Qh - Qc * (Y - 1)) * Z) - Qc * (Y * Z) + Qc := by ring
    rw [h4, he]
    linarith
  obtain ⟨c, hc, hw, hl⟩ := converse_core h 2 (fun i => if i = 0 then Tc else if i = 1 then T0 else Th)
    (fun i => if i = 0 then Qc else if i = 1 then -(Qh + Qc) else Qh)
    (by
      intro i _
      split_ifs
      · exact ⟨le_rfl, (h1.trans h2).le⟩
      · exact ⟨h1.le, h2.le⟩
      · exact ⟨(h1.trans h2).le, le_rfl⟩)
    (by
      intro i hi
      have hi' : i = 0 ∨ i = 1 := by omega
      rcases hi' with rfl | rfl
      · simpa using h1
      · simpa using h2)
    (by
      intro i hi
      have hi' : i = 0 ∨ i = 1 := by omega
      rcases hi' with rfl | rfl
      · right
        simpa using hb
      · left
        intro j hj _
        have hj0 : j ≠ 0 := by omega
        have hj1 : j ≠ 1 := by omega
        simpa [hj0, hj1] using hQh.le)
    (by
      rw [flowS, flowS, flowZ]
      show Phi mat T0 Tc (Phi mat Th T0 Qh + -(Qh + Qc)) + Qc < 0
      rw [Phi_of_nonneg hQh.le, ← hXd, Phi_of_neg hF, ← hZd]
      exact hG)
  refine ⟨c, hc, ?_, hl⟩
  rw [hw, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  show Qc + -(Qh + Qc) + Qh = 0
  ring

/-- what is needed about `a` -/
private lemma low_facts {Tmin Tmax : ℝ} (h : LipschitzList mat Tmin Tmax c0) :
    ContinuousOn (fun s => aLow mat s / s) (Icc Tmin Tmax) ∧
      ∀ s ∈ Icc Tmin Tmax, 0 ≤ aLow mat s ∧ aLow mat s ≤ 1 ∧ (aLow mat s ≤ 0 → ∃ lam : ℝ, Admissible mat s 0 lam) := by
  letI : TopologicalSpace ι := ⊥
  haveI : DiscreteTopology ι := ⟨rfl⟩
  constructor
  · obtain ⟨-, K, hK⟩ := prove_regular_low h
    have h1 : ContinuousOn (fun s => aLow mat s) (Icc Tmin Tmax) := by
      have h2 : LipschitzOnWith (Real.toNNReal K) (fun s => aLow mat s) (Icc Tmin Tmax) := by
        refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
        rw [Real.dist_eq, Real.dist_eq]
        exact (hK x hx y hy).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (abs_nonneg _))
      exact h2.continuousOn
    exact h1.div continuousOn_id fun s hs => (h.pos.trans_le hs.1).ne'
  · intro s hs
    obtain ⟨h1, h2, h3, -⟩ := prove_interval h.compactList hs
    refine ⟨h2, h3, fun h4 => ?_⟩
    have h5 : AdmissibleRatio mat s 0 := (h1 0).mpr ⟨h4, by simp⟩
    exact h5.2

private lemma kappa_pos' {Tmin Tmax : ℝ} (h : LipschitzList mat Tmin Tmax c0) (m : ι) {T : ℝ} (hT : T ∈ Icc Tmin Tmax)
    {g : Fin 3 → ℝ} (hg : g ≠ 0) : 0 < g ⬝ᵥ (mat m T).kappa *ᵥ g := by
  letI : TopologicalSpace ι := ⊥
  haveI : DiscreteTopology ι := ⟨rfl⟩
  exact (h.compactList.physical m T hT).kappa_pos g hg

private lemma lin_zero {p x : ℝ} (h : ∀ t : ℝ, 0 ≤ p + t * x) : x = 0 := by
  by_contra hx
  have h1 := h (-(p + 1) / x)
  rw [div_mul_cancel₀ _ hx] at h1
  linarith

private lemma seebeck_scalar {T lam : ℝ} (h : Admissible mat T 0 lam) (m : ι) :
    (mat m T).S = lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hx : ∀ J g : Fin 3 → ℝ, lam * (J ⬝ᵥ g) - J ⬝ᵥ ((mat m T).S *ᵥ g) = 0 := by
    intro J g
    refine lin_zero (p := J ⬝ᵥ ((mat m T).rho *ᵥ J)) fun t => ?_
    have h1 := h m J (t • g)
    simp only [Coeffs.M, Coeffs.E, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, zero_mul, zero_add] at h1
    have h2 : J ⬝ᵥ ((mat m T).rho *ᵥ J) + t * (lam * (J ⬝ᵥ g) - J ⬝ᵥ ((mat m T).S *ᵥ g)) =
        J ⬝ᵥ ((mat m T).rho *ᵥ J) - t * (J ⬝ᵥ ((mat m T).S *ᵥ g)) + lam * (t * (J ⬝ᵥ g)) := by ring
    rw [h2]
    exact h1
  ext i k
  have h1 := hx (Pi.single i 1) (Pi.single k 1)
  rw [single_one_dotProduct, single_one_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply] at h1
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  linarith

private lemma conduct_stage {Tmin Tmax : ℝ} (h : LipschitzList mat Tmin Tmax c0) (m : ι)
    (hS : ∀ ϑ ∈ Icc Tmin Tmax, ∃ s : ℝ, (mat m ϑ).S = s • 1) :
    ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax, 0 < T - T' → T - T' ≤ δ0 → ∀ F : ℝ, 0 < F →
      ∃ s : Stage mat T T', s.heatTop = F ∧ s.heatBottom = F ∧ s.power = 0 ∧
        (IsotropicOn mat (Icc Tmin Tmax) → s.IsCouple) := by
  obtain ⟨C, -, δ0, hδ0, H⟩ := exists_block h 1
  refine ⟨δ0, hδ0, fun T hT T' hT' h1 h2 F hF => ?_⟩
  obtain ⟨b, l, -, -, -, -, -, -, -, -, -, hleg, hzero⟩ := H m T T' hT hT' h1 h2 0 (Pi.single 0 1) (Pi.single 1 1)
    (Pi.single 2 1) (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [single_one_dotProduct, Pi.single_apply] <;> simp) (by rw [zero_dotProduct]; exact zero_le_one) 1 one_pos
  have hJ : ∀ z ∈ Icc (0 : ℝ) 1, b.J z = 0 := hzero hS rfl
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hne : b.e ≠ 0 := by
    intro h3
    have h4 := b.frame.1
    rw [h3, zero_dotProduct] at h4
    exact zero_ne_one h4
  have hq : 0 < b.q 0 ⬝ᵥ b.e := by
    have h3 : b.q 0 ⬝ᵥ b.e = -b.dT 0 * (b.e ⬝ᵥ (mat b.m T).kappa *ᵥ b.e) := by
      rw [b.transport_q 0 h0, hJ 0 h0, b.T_top, Coeffs.q, Matrix.mulVec_zero, zero_add, Matrix.mulVec_smul,
        smul_dotProduct, smul_eq_mul, dotProduct_comm]
    rw [h3]
    exact mul_pos (neg_pos.mpr (b.dT_neg 0 h0)) (kappa_pos' h b.m hT hne)
  let b' : Block mat T T' := { b with area := F / (b.q 0 ⬝ᵥ b.e), area_pos := div_pos hF hq }
  let s : Stage mat T T' :=
    { n := 1
      one_or_two := Or.inl rfl
      block := fun _ => b'
      current := by
        rw [Fin.sum_univ_one]
        show F / (b.q 0 ⬝ᵥ b.e) * (b.J 0 ⬝ᵥ b.e) = 0
        rw [hJ 0 h0, zero_dotProduct, mul_zero] }
  have htop : s.heatTop = F := by
    show ∑ _i : Fin 1, F / (b.q 0 ⬝ᵥ b.e) * (b.q 0 ⬝ᵥ b.e) = F
    rw [Fin.sum_univ_one]
    exact div_mul_cancel₀ _ hq.ne'
  have hpow : s.power = 0 := by
    have h3 : ∫ z in (0 : ℝ)..1, -(b.J z ⬝ᵥ b.E z) = ∫ _z in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hz
      show -(b.J z ⬝ᵥ b.E z) = 0
      rw [hJ z hz, zero_dotProduct, neg_zero]
    show ∑ _i : Fin 1, F / (b.q 0 ⬝ᵥ b.e) * ∫ z in (0 : ℝ)..1, -(b.J z ⬝ᵥ b.E z) = 0
    rw [Fin.sum_univ_one, h3, intervalIntegral.integral_zero, mul_zero]
  have hbot : s.heatBottom = F := by
    have h3 := Stage.power_eq h hT hT' s
    linarith
  obtain ⟨s', e1, e2, e3, e4⟩ := StageAux.exists_couple s
  refine ⟨s', e1.trans htop, e2.trans hbot, e3.trans hpow, fun hi => e4 fun _ => ?_⟩
  have h3 : b.IsLeg := hleg (fun ϑ hϑ => hi m ϑ hϑ) (by rw [zero_dotProduct, zero_smul])
  exact h3

private lemma sum_castSucc_ite {N : ℕ} (p : Fin (N + 1)) (x : ℝ) :
    (∑ i : Fin N, if i.castSucc = p then x else 0) + (if Fin.last N = p then x else 0) = x := by
  have h1 := Fin.sum_univ_castSucc (fun q : Fin (N + 1) => if q = p then x else 0)
  have h2 : (∑ q : Fin (N + 1), if q = p then x else 0) = x := by simp
  exact h1.symm.trans h2

private lemma sum_succ_ite {N : ℕ} (p : Fin (N + 1)) (x : ℝ) :
    (if (0 : Fin (N + 1)) = p then x else 0) + (∑ i : Fin N, if i.succ = p then x else 0) = x := by
  have h1 := Fin.sum_univ_succ (fun q : Fin (N + 1) => if q = p then x else 0)
  have h2 : (∑ q : Fin (N + 1), if q = p then x else 0) = x := by simp
  exact h1.symm.trans h2

/-- Coolers driven by heat, if the limit is zero: a cascade that only conducts heat from `Th` to `T0` attains it, with `Qc = 0` and without net work. -/
theorem sharp_heat_driven_zero {T0 Th : ℝ} (hlt : T0 < Th) (h : LipschitzList mat T0 Th c0) (hA : intLow mat T0 Th = 0) {Qh : ℝ} (hQh : 0 < Qh) :
    ∃ c : Cascade mat, c.Takes 1 (fun i => if i = 0 then T0 else Th) (fun i => if i = 0 then -Qh else Qh) ∧ c.work = 0 ∧ c.resistor = 0 ∧
      (IsotropicOn mat (Icc T0 Th) → c.IsCouples) := by
  obtain ⟨hcont, hlow⟩ := low_facts h
  have hS : ∀ m : ι, ∀ ϑ ∈ Icc T0 Th, ∃ s : ℝ, (mat m ϑ).S = s • 1 := by
    intro m ϑ hϑ
    have ha : aLow mat ϑ ≤ 0 := by
      by_contra hcon
      have h1 : 0 < ∫ s in T0..Th, aLow mat s / s := by
        refine intervalIntegral.integral_pos hlt hcont (fun x hx => ?_) ⟨ϑ, hϑ, ?_⟩
        · exact div_nonneg (hlow x ⟨hx.1.le, hx.2⟩).1 (h.pos.trans hx.1).le
        · exact div_pos (not_le.mp hcon) (h.pos.trans_le hϑ.1)
      have h2 : ∫ s in T0..Th, aLow mat s / s = 0 := hA
      exact absurd h2 h1.ne'
    obtain ⟨lam, hlam⟩ := (hlow ϑ hϑ).2.2 ha
    exact ⟨lam, seebeck_scalar hlam m⟩
  obtain ⟨m⟩ := (inferInstance : Nonempty ι)
  obtain ⟨δ0, hδ0, H⟩ := conduct_stage h m (hS m)
  obtain ⟨N, hN⟩ := exists_nat_gt ((Th - T0) / δ0)
  have hd : 0 < Th - T0 := sub_pos.mpr hlt
  have hN0 : (0 : ℝ) < N := lt_trans (div_pos hd hδ0) hN
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (Th - T0) / N := ⟨_, rfl⟩
  have hδp : 0 < δ := by rw [hδ]; exact div_pos hd hN0
  have hNδ : (N : ℝ) * δ = Th - T0 := by rw [hδ]; exact mul_div_cancel₀ _ hN0.ne'
  have hδle : δ ≤ δ0 := by
    rw [div_lt_iff₀ hδ0] at hN
    rw [hδ, div_le_iff₀ hN0]
    linarith
  obtain ⟨τ, hτd⟩ : ∃ τ : Fin (N + 1) → ℝ, ∀ p, τ p = T0 + (p.val : ℝ) * δ := ⟨_, fun _ => rfl⟩
  have hτ : StrictMono τ := by
    intro p q hpq
    have h1 : (p.val : ℝ) < (q.val : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hpq)
    have h2 := mul_lt_mul_of_pos_right h1 hδp
    rw [hτd, hτd]
    linarith
  have hτ0 : τ 0 = T0 := by
    rw [hτd, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
  have hτN : τ (Fin.last N) = Th := by
    rw [hτd, Fin.val_last, hNδ]
    ring
  have hmem : ∀ p, τ p ∈ Icc T0 Th := by
    intro p
    have h1 := hτ.monotone (Fin.zero_le p)
    have h2 := hτ.monotone (Fin.le_last p)
    rw [hτ0] at h1
    rw [hτN] at h2
    exact ⟨h1, h2⟩
  have hstep : ∀ i : Fin N, τ i.succ - τ i.castSucc = δ := by
    intro i
    have h1 : τ i.succ = T0 + ((i.val + 1 : ℕ) : ℝ) * δ := hτd i.succ
    have h2 : τ i.castSucc = T0 + (i.val : ℝ) * δ := hτd i.castSucc
    rw [h1, h2, Nat.cast_add, Nat.cast_one]
    ring
  have hs : ∀ i : Fin N, ∃ s : Stage mat (τ i.succ) (τ i.castSucc), s.heatTop = Qh ∧ s.heatBottom = Qh ∧ s.power = 0 ∧
      (IsotropicOn mat (Icc T0 Th) → s.IsCouple) := fun i =>
    H _ (hmem _) _ (hmem _) (by rw [hstep]; exact hδp) (by rw [hstep]; exact hδle) Qh hQh
  choose s hs1 hs2 hs3 hs4 using hs
  have r0 : ∀ p, T0 = τ p ↔ 0 = p := fun p =>
    ⟨fun e => hτ.injective (hτ0.trans e), fun e => by rw [← e]; exact hτ0.symm⟩
  have rN : ∀ p, Th = τ p ↔ Fin.last N = p := fun p =>
    ⟨fun e => hτ.injective (hτN.trans e), fun e => by rw [← e]; exact hτN.symm⟩
  obtain ⟨R, hRd⟩ : ∃ R : Fin (N + 1) → ℝ, ∀ p, R p = ∑ i ∈ Finset.range (1 + 1), if (if i = 0 then T0 else Th) = τ p then (if i = 0 then -Qh else Qh) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hR : ∀ p, R p =
      (if (0 : Fin (N + 1)) = p then -Qh else 0) + (if Fin.last N = p then Qh else 0) := by
    intro p
    rw [hRd, Finset.sum_range_succ, Finset.sum_range_one]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact ite_congr (propext (r0 p)) (fun _ => rfl) (fun _ => rfl)
    · exact ite_congr (propext (rN p)) (fun _ => rfl) (fun _ => rfl)
  have hbal : ∀ p : Fin (N + 1),
      R p + (∑ i : Fin N, if i.castSucc = p then (s i).heatBottom else 0) + (if p = 0 then (0 : ℝ) else 0) =
      ∑ i : Fin N, if i.succ = p then (s i).heatTop else 0 := by
    intro p
    have e1 : (∑ i : Fin N, if i.castSucc = p then (s i).heatBottom else 0) = Qh - (if Fin.last N = p then Qh else 0) := by
      simp only [hs2]
      exact eq_sub_of_add_eq (sum_castSucc_ite p Qh)
    have e2 : (∑ i : Fin N, if i.succ = p then (s i).heatTop else 0) = Qh - (if (0 : Fin (N + 1)) = p then Qh else 0) := by
      simp only [hs1]
      exact eq_sub_of_add_eq' (sum_succ_ite p Qh)
    rw [hR, e1, e2, ite_self]
    split_ifs <;> ring
  refine ⟨{ N := N
            t := τ
            mono := hτ
            stage := fun i => some (s i)
            R := R
            resistor := 0
            resistor_nonneg := le_rfl
            balance := hbal }, ⟨hτ0, hτN, ?_, hRd⟩, ?_, rfl, ?_⟩
  · intro i _
    by_cases hi : i = 0
    · refine ⟨(0 : Fin (N + 1)), ?_⟩
      show τ 0 = if i = 0 then T0 else Th
      simp [hi, hτ0]
    · refine ⟨Fin.last N, ?_⟩
      show τ (Fin.last N) = if i = 0 then T0 else Th
      simp [hi, hτN]
  · show (∑ i : Fin N, (s i).power) - 0 = 0
    simp [hs3]
  · intro hi i s' hs'
    have e : s i = s' := Option.some.inj hs'
    subst e
    exact hs4 i hi

private lemma exp_cell {x y η : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ x + η) : Real.exp (-x) ≤ Real.exp (-y) + η := by
  have h1 : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 := Real.add_one_le_exp (-(y - x))
  have h3 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h4 : 0 < Real.exp (-x) := Real.exp_pos _
  have h5 : Real.exp (-x) * (-(y - x) + 1) ≤ Real.exp (-y) := by
    rw [h1]
    exact mul_le_mul_of_nonneg_left h2 h4.le
  have h6 : Real.exp (-x) * (y - x) ≤ 1 * (y - x) := mul_le_mul_of_nonneg_right h3 (by linarith)
  have h7 : Real.exp (-x) * (-(y - x) + 1) = Real.exp (-x) - Real.exp (-x) * (y - x) := by ring
  linarith

section
variable {T0 Th : ℝ} (h : LipschitzList mat T0 Th c0)
include h

private lemma low_ii {u v : ℝ} (hu : u ∈ Icc T0 Th) (hv : v ∈ Icc T0 Th) :
    IntervalIntegrable (fun s => aLow mat s / s) volume u v :=
  ((low_facts h).1.mono (uIcc_subset_Icc hu hv)).intervalIntegrable

private lemma low_add {u v w : ℝ} (hu : u ∈ Icc T0 Th) (hv : v ∈ Icc T0 Th)
    (hw : w ∈ Icc T0 Th) : intLow mat u v + intLow mat v w = intLow mat u w :=
  intervalIntegral.integral_add_adjacent_intervals (low_ii h hu hv) (low_ii h hv hw)

private lemma low_int_nonneg {u v : ℝ} (hu : u ∈ Icc T0 Th) (hv : v ∈ Icc T0 Th)
    (huv : u ≤ v) : 0 ≤ intLow mat u v := by
  unfold intLow
  refine intervalIntegral.integral_nonneg huv fun s hs => ?_
  have hs' : s ∈ Icc T0 Th := ⟨hu.1.trans hs.1, hs.2.trans hv.2⟩
  exact div_nonneg ((low_facts h).2 s hs').1 (h.pos.le.trans hs'.1)

private lemma low_int_le {u v : ℝ} (hu : u ∈ Icc T0 Th) (hv : v ∈ Icc T0 Th)
    (huv : u ≤ v) : intLow mat u v ≤ (v - u) / T0 := by
  have h1 : ‖∫ s in u..v, aLow mat s / s‖ ≤ 1 / T0 * |v - u| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [uIoc_of_le huv] at hs
    have hs' : s ∈ Icc T0 Th := ⟨hu.1.trans hs.1.le, hs.2.trans hv.2⟩
    obtain ⟨h2, h3, -⟩ := (low_facts h).2 s hs'
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h2 (h.pos.le.trans hs'.1))]
    exact div_le_div₀ zero_le_one h3 h.pos hs'.1
  rw [abs_of_nonneg (sub_nonneg.mpr huv)] at h1
  have h2 : intLow mat u v ≤ ‖∫ s in u..v, aLow mat s / s‖ := Real.le_norm_self _
  have h3 : 1 / T0 * (v - u) = (v - u) / T0 := by ring
  rw [h3] at h1
  exact h2.trans h1

private lemma low_exp_cont (hlt : T0 < Th) :
    ContinuousOn (fun T => Real.exp (-intLow mat T0 T)) (uIcc T0 Th) := by
  have h1 : ContinuousOn (fun T => ∫ s in T0..T, aLow mat s / s) (uIcc T0 Th) :=
    intervalIntegral.continuousOn_primitive_interval' (low_ii h ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩) left_mem_uIcc
  exact Real.continuous_exp.comp_continuousOn h1.neg

private lemma stream_flow (hlt : T0 < Th) {C : ℝ → ℝ}
    (hC : IntervalIntegrable C volume T0 Th) (hC0 : ∀ T ∈ Icc T0 Th, 0 ≤ C T) {n : ℕ} {ϑ Q : ℕ → ℝ} {η : ℝ}
    (hϑ : ∀ i ≤ n, ϑ i ∈ Icc T0 Th) (hmono : ∀ i < n, ϑ i < ϑ (i + 1)) (hn : ϑ n = Th)
    (hη : ∀ i < n, (ϑ (i + 1) - ϑ i) / T0 ≤ η) (hQn : Q n = 0) (hQ : ∀ j < n, Q j = ∫ T in ϑ j..ϑ (j + 1), C T) (k : ℕ) :
    ∀ i, i + k = n → 0 ≤ flowG mat ϑ Q k i ∧
      flowG mat ϑ Q k i * Real.exp (-intLow mat T0 (ϑ i)) ≤ ∫ T in (ϑ i)..Th, C T * (Real.exp (-intLow mat T0 T) + η) := by
  have m0 : T0 ∈ Icc T0 Th := ⟨le_rfl, hlt.le⟩
  have m1 : Th ∈ Icc T0 Th := ⟨hlt.le, le_rfl⟩
  have hW : IntervalIntegrable (fun T => C T * (Real.exp (-intLow mat T0 T) + η)) volume T0 Th :=
    hC.mul_continuousOn ((low_exp_cont h hlt).add continuousOn_const)
  have hsub : ∀ {u v : ℝ}, u ∈ Icc T0 Th → v ∈ Icc T0 Th → uIcc u v ⊆ uIcc T0 Th := by
    intro u v hu hv
    rw [uIcc_of_le hlt.le]
    exact uIcc_subset_Icc hu hv
  induction k with
  | zero =>
    intro i hi
    obtain rfl : i = n := by omega
    rw [flowZ, hQn, hn, intervalIntegral.integral_same, zero_mul]
    exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    intro i hi
    have hin : i < n := by omega
    obtain ⟨p0, p1⟩ := ih (i + 1) (by omega)
    have hu := hϑ i hin.le
    have hv := hϑ (i + 1) hin
    have huv := (hmono i hin).le
    have q0 : 0 ≤ ∫ T in ϑ i..ϑ (i + 1), C T :=
      intervalIntegral.integral_nonneg huv fun s hs => hC0 s ⟨hu.1.trans hs.1, hs.2.trans hv.2⟩
    have q1 : (∫ T in ϑ i..ϑ (i + 1), C T) * Real.exp (-intLow mat T0 (ϑ i)) ≤
        ∫ T in ϑ i..ϑ (i + 1), C T * (Real.exp (-intLow mat T0 T) + η) := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on huv ((hC.mono_set (hsub hu hv)).mul_const _) (hW.mono_set (hsub hu hv)) ?_
      intro s hs
      have hs' : s ∈ Icc T0 Th := ⟨hu.1.trans hs.1, hs.2.trans hv.2⟩
      refine mul_le_mul_of_nonneg_left ?_ (hC0 s hs')
      have b1 := low_add h m0 hu hs'
      have b2 := low_int_nonneg h hu hs' hs.1
      have b3 := low_int_le h hu hs' hs.1
      have b4 := hη i hin
      have b5 : (s - ϑ i) / T0 ≤ (ϑ (i + 1) - ϑ i) / T0 :=
        div_le_div_of_nonneg_right (by linarith [hs.2]) h.pos.le
      exact exp_cell (low_int_nonneg h m0 hu hu.1) (by linarith) (by linarith)
    have q2 : Real.exp (-intLow mat (ϑ i) (ϑ (i + 1))) * Real.exp (-intLow mat T0 (ϑ i)) =
        Real.exp (-intLow mat T0 (ϑ (i + 1))) := by
      rw [← Real.exp_add]
      congr 1
      linarith [low_add h m0 hu hv]
    have q3 := intervalIntegral.integral_add_adjacent_intervals (hW.mono_set (hsub hu hv)) (hW.mono_set (hsub hv m1))
    rw [flowS, Phi_of_nonneg p0, hQ i hin]
    constructor
    · exact add_nonneg (mul_nonneg p0 (Real.exp_pos _).le) q0
    · rw [add_mul, mul_assoc, q2, ← q3]
      linarith

end

private lemma flow_out (T Q : ℕ → ℝ) (o : ℝ) (k : ℕ) :
    ∀ i, flowG mat T (fun j => Q j - if j = 0 then o else 0) k (i + 1) = flowG mat T Q k (i + 1) := by
  induction k with
  | zero =>
    intro i
    rw [flowZ, flowZ]
    simp
  | succ k ih =>
    intro i
    rw [flowS, flowS, ih (i + 1)]
    simp

private lemma flow_out_zero (T Q : ℕ → ℝ) (o : ℝ) (k : ℕ) :
    flowG mat T (fun j => Q j - if j = 0 then o else 0) k 0 = flowG mat T Q k 0 - o := by
  cases k with
  | zero =>
    rw [flowZ, flowZ]
    simp
  | succ k =>
    rw [flowS, flowS, flow_out T Q o k 0]
    have h1 : (Q 0 - if (0 : ℕ) = 0 then o else 0) = Q 0 - o := by simp
    rw [h1]
    ring

/-- Streams: the stream gives the heat of each step of its cooling, from `ϑ (j+1)` to `ϑ j`, to a plate at `ϑ j`, and the device gives the heat `out` to the
surroundings at `T0`. The work comes as close to the limit as one likes. -/
theorem sharp_stream {T0 Th : ℝ} (hlt : T0 < Th) (h : LipschitzList mat T0 Th c0) {C : ℝ → ℝ} (hC : IntervalIntegrable C volume T0 Th)
    (hC0 : ∀ T ∈ Icc T0 Th, 0 ≤ C T) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (ϑ : ℕ → ℝ) (out : ℝ) (c : Cascade mat), ϑ 0 = T0 ∧ ϑ n = Th ∧ (∀ i < n, ϑ i < ϑ (i + 1)) ∧ 0 ≤ out ∧
      c.Takes n ϑ (fun j => (if j < n then ∫ T in ϑ j..ϑ (j + 1), C T else 0) - if j = 0 then out else 0) ∧
      (∫ T in T0..Th, C T * (1 - Real.exp (-intLow mat T0 T))) - ε < c.work ∧ (IsotropicOn mat (Icc T0 Th) → c.IsCouples) := by
  have hd : 0 < Th - T0 := sub_pos.mpr hlt
  have hK : 0 ≤ ∫ T in T0..Th, C T := intervalIntegral.integral_nonneg hlt.le hC0
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = ∫ T in T0..Th, C T := ⟨_, rfl⟩
  rw [← hKd] at hK
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ((Th - T0) * K) / (T0 * ε))
  have hTε : 0 < T0 * ε := mul_pos h.pos hε
  have hn0 : (0 : ℝ) < n :=
    lt_of_le_of_lt (div_nonneg (mul_nonneg zero_le_two (mul_nonneg hd.le hK)) hTε.le) hn
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (Th - T0) / n := ⟨_, rfl⟩
  have hδp : 0 < δ := by rw [hδ]; exact div_pos hd hn0
  have hnδ : (n : ℝ) * δ = Th - T0 := by rw [hδ]; exact mul_div_cancel₀ _ hn0.ne'
  have hηK : δ / T0 * K < ε / 2 := by
    rw [div_lt_iff₀ hTε] at hn
    have h1 : δ / T0 * K = (Th - T0) * K / (n * T0) := by
      rw [hδ, div_div, div_mul_eq_mul_div]
    rw [h1, div_lt_iff₀ (mul_pos hn0 h.pos)]
    have h2 : (n : ℝ) * (T0 * ε) = 2 * (ε / 2 * (n * T0)) := by ring
    linarith
  obtain ⟨ϑ, hϑd⟩ : ∃ ϑ : ℕ → ℝ, ∀ j, ϑ j = T0 + (j : ℝ) * δ := ⟨_, fun _ => rfl⟩
  have hϑ0 : ϑ 0 = T0 := by rw [hϑd, Nat.cast_zero, zero_mul, add_zero]
  have hϑn : ϑ n = Th := by rw [hϑd, hnδ]; ring
  have hstep : ∀ i, ϑ (i + 1) - ϑ i = δ := by
    intro i
    rw [hϑd, hϑd, Nat.cast_add, Nat.cast_one]
    ring
  have hmono : ∀ i < n, ϑ i < ϑ (i + 1) := by
    intro i _
    linarith [hstep i]
  have hmem : ∀ i ≤ n, ϑ i ∈ Icc T0 Th := by
    intro i hi
    have h1 : (i : ℝ) ≤ n := Nat.cast_le.mpr hi
    have h2 : (i : ℝ) * δ ≤ n * δ := mul_le_mul_of_nonneg_right h1 hδp.le
    have h3 : 0 ≤ (i : ℝ) * δ := mul_nonneg (Nat.cast_nonneg i) hδp.le
    rw [hϑd]
    exact ⟨by linarith, by linarith⟩
  have hsub : ∀ i < n, IntervalIntegrable C volume (ϑ i) (ϑ (i + 1)) := by
    intro i hi
    refine hC.mono_set ?_
    rw [uIcc_of_le hlt.le]
    exact uIcc_subset_Icc (hmem i hi.le) (hmem (i + 1) hi)
  obtain ⟨Q, hQd⟩ : ∃ Q : ℕ → ℝ, Q = fun j => if j < n then ∫ T in ϑ j..ϑ (j + 1), C T else 0 := ⟨_, rfl⟩
  have hQn : Q n = 0 := by rw [hQd]; simp
  have hQ : ∀ j < n, Q j = ∫ T in ϑ j..ϑ (j + 1), C T := by
    intro j hj
    rw [hQd]
    simp [hj]
  have hQ0 : ∀ j ≤ n, 0 ≤ Q j := by
    intro j hj
    rcases hj.lt_or_eq with h1 | h1
    · rw [hQ j h1]
      exact intervalIntegral.integral_nonneg (hmono j h1).le fun s hs =>
        hC0 s ⟨(hmem j hj).1.trans hs.1, hs.2.trans (hmem (j + 1) h1).2⟩
    · rw [h1, hQn]
  obtain ⟨P0, P1⟩ := stream_flow h hlt hC hC0 hmem hmono hϑn (η := δ / T0) (fun i _ => by rw [hstep i]) hQn hQ n 0 (Nat.zero_add n)
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = flowG mat ϑ Q n 0 := ⟨_, rfl⟩
  rw [← hP] at P0 P1
  have hL0 : intLow mat T0 T0 = 0 := intervalIntegral.integral_same
  rw [hϑ0, hL0, neg_zero, Real.exp_zero, mul_one] at P1
  have hCe : IntervalIntegrable (fun T => C T * Real.exp (-intLow mat T0 T)) volume T0 Th :=
    hC.mul_continuousOn (low_exp_cont h hlt)
  have i1 : ∫ T in T0..Th, C T * (Real.exp (-intLow mat T0 T) + δ / T0) =
      (∫ T in T0..Th, C T * Real.exp (-intLow mat T0 T)) + K * (δ / T0) := by
    have h1 : (fun T => C T * (Real.exp (-intLow mat T0 T) + δ / T0)) =
        fun T => C T * Real.exp (-intLow mat T0 T) + C T * (δ / T0) := by
      funext T
      ring
    rw [h1, intervalIntegral.integral_add hCe (hC.mul_const _), intervalIntegral.integral_mul_const, hKd]
  have i2 : ∫ T in T0..Th, C T * (1 - Real.exp (-intLow mat T0 T)) =
      K - ∫ T in T0..Th, C T * Real.exp (-intLow mat T0 T) := by
    have h1 : (fun T => C T * (1 - Real.exp (-intLow mat T0 T))) =
        fun T => C T - C T * Real.exp (-intLow mat T0 T) := by
      funext T
      ring
    rw [h1, intervalIntegral.integral_sub hC hCe, hKd]
  obtain ⟨q, hqd⟩ : ∃ q : ℕ → ℝ, q = fun j => Q j - if j = 0 then P + ε / 2 else 0 := ⟨_, rfl⟩
  have hG : flowG mat ϑ q n 0 < 0 := by
    rw [hqd, flow_out_zero, ← hP]
    linarith
  obtain ⟨c, hc, hw, hl⟩ := converse_core h n ϑ q hmem hmono (fun i _ => Or.inl fun j hj hjn => by
    have hj0 : j ≠ 0 := by omega
    simpa [hqd, hj0] using hQ0 j hjn) hG
  have hsum : (∑ i ∈ Finset.range (n + 1), q i) = K - (P + ε / 2) := by
    have h1 : (∑ i ∈ Finset.range (n + 1), q i) =
        (∑ i ∈ Finset.range (n + 1), Q i) - ∑ i ∈ Finset.range (n + 1), if i = 0 then P + ε / 2 else 0 := by
      rw [hqd]
      exact Finset.sum_sub_distrib _ _
    have h2 : (∑ i ∈ Finset.range (n + 1), if i = 0 then P + ε / 2 else 0) = P + ε / 2 := by simp
    have h3 : (∑ i ∈ Finset.range n, Q i) = ∑ i ∈ Finset.range n, ∫ T in ϑ i..ϑ (i + 1), C T :=
      Finset.sum_congr rfl fun i hi => hQ i (Finset.mem_range.mp hi)
    rw [h1, h2, Finset.sum_range_succ, hQn, add_zero, h3, intervalIntegral.sum_integral_adjacent_intervals hsub, hϑ0, hϑn, hKd]
  refine ⟨n, ϑ, P + ε / 2, c, hϑ0, hϑn, hmono, by linarith, ?_, ?_, hl⟩
  · rw [hqd, hQd] at hc
    exact hc
  · rw [hw, hsum, i2]
    rw [i1] at P1
    have h4 : K * (δ / T0) = δ / T0 * K := mul_comm _ _
    linarith

end MaterialSecondLaw
