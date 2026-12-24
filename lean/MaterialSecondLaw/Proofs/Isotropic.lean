/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.Regular
public import MaterialSecondLaw.Proofs.Merit

/-! # Finite lists of isotropic materials satisfy the assumptions of the converse -/

@[expose] public section

noncomputable section

open Matrix Set

namespace MaterialSecondLaw

variable {ι : Type*} [Finite ι] [Nonempty ι] {mat : ι → ℝ → Coeffs 3} {Tmin Tmax : ℝ}

private lemma continuousOn_of_lip {f : ℝ → ℝ} {K : ℝ} (h : ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax, |f T - f T'| ≤ K * |T - T'|) : ContinuousOn f (Icc Tmin Tmax) := by
  refine LipschitzOnWith.continuousOn (K := ⟨|K|, abs_nonneg K⟩) (LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_)
  rw [Real.dist_eq, Real.dist_eq]
  exact (h x hx y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _))

/-- Finitely many positive continuous functions on a compact interval have a common positive lower bound. -/
private lemma exists_lower (hle : Tmin ≤ Tmax) {f : ι → ℝ → ℝ} (hf : ∀ m, ContinuousOn (f m) (Icc Tmin Tmax)) (hp : ∀ m, ∀ T ∈ Icc Tmin Tmax, 0 < f m T) :
    ∃ c : ℝ, 0 < c ∧ ∀ m, ∀ T ∈ Icc Tmin Tmax, c ≤ f m T := by
  have h1 : ∀ m, ∃ x ∈ Icc Tmin Tmax, ∀ T ∈ Icc Tmin Tmax, f m x ≤ f m T := fun m => isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hle) (hf m)
  choose x hx hmin using h1
  obtain ⟨m0, h0⟩ := Finite.exists_min fun m => f m (x m)
  exact ⟨_, hp m0 _ (hx m0), fun m T hT => (h0 m).trans (hmin m T hT)⟩

/-- A finite list of isotropic materials without a magnetic field, whose numbers `ρ > 0`, `S` and `κ > 0` are Lipschitz functions of the temperature and whose Seebeck coefficients are at no temperature all equal, satisfies all assumptions
of the converse: the second law holds in the strict form, and `b` is bounded. -/
theorem isotropic_list (hpos : 0 < Tmin) (hle : Tmin ≤ Tmax) {rho S kappa : ι → ℝ → ℝ} (hiso : ∀ m, ∀ T ∈ Icc Tmin Tmax, mat m T = Coeffs.isotropic 3 T (rho m T) (S m T) (kappa m T))
    (hp : ∀ m, ∀ T ∈ Icc Tmin Tmax, 0 < rho m T ∧ 0 < kappa m T) {K : ℝ} (hK : ∀ m, ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax,
      |rho m T - rho m T'| ≤ K * |T - T'| ∧ |S m T - S m T'| ≤ K * |T - T'| ∧ |kappa m T - kappa m T'| ≤ K * |T - T'|) (hS : ∀ T ∈ Icc Tmin Tmax, ∃ m n, S m T ≠ S n T) :
    ∃ c0 : ℝ, LipschitzList mat Tmin Tmax c0 ∧ HighBounded mat (Icc Tmin Tmax) := by
  obtain ⟨cr, hcr, hr⟩ := exists_lower hle (fun m => continuousOn_of_lip fun T hT T' hT' => (hK m T hT T' hT').1) fun m T hT => (hp m T hT).1
  obtain ⟨ck, hck, hk⟩ := exists_lower hle (fun m => continuousOn_of_lip fun T hT T' hT' => (hK m T hT T' hT').2.2) fun m T hT => (hp m T hT).2
  have hTmax : 0 < Tmax := hpos.trans_le hle
  have hmin : Tmin ∈ Icc Tmin Tmax := left_mem_Icc.2 hle
  obtain ⟨mB, hB⟩ := Finite.exists_max fun m => |S m Tmin|
  obtain ⟨B, hBe⟩ : ∃ B : ℝ, B = |S mB Tmin| + |K| * (Tmax - Tmin) := ⟨_, rfl⟩
  have hKa : ∀ x y : ℝ, K * |x - y| ≤ |K| * |x - y| := fun x y => mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _)
  have hSB : ∀ m, ∀ T ∈ Icc Tmin Tmax, |S m T| ≤ B := by
    intro m T hT
    have h1 := ((hK m T hT Tmin hmin).2.1).trans (hKa T Tmin)
    have h2 : |T - Tmin| ≤ Tmax - Tmin := by rw [abs_of_nonneg (sub_nonneg.2 hT.1)]; linarith [hT.2]
    have h3 := abs_sub_abs_le_abs_sub (S m T) (S m Tmin)
    have h4 := mul_le_mul_of_nonneg_left h2 (abs_nonneg K)
    have h5 : |S m Tmin| ≤ |S mB Tmin| := hB m
    linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hSB (Classical.arbitrary ι) Tmin hmin)
  have list : LipschitzList mat Tmin Tmax (min cr (ck / Tmax)) := by
    refine ⟨hpos, hle, lt_min hcr (div_pos hck hTmax), ⟨|K| + (Tmax * |K| + B), fun m T hT T' hT' i j => ?_⟩, fun m T hT J g => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hK m T hT T' hT'
      have d0 : 0 ≤ |T - T'| := abs_nonneg _
      have hone : ∀ x : ℝ, |x * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ |x| := fun x => by
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.one_apply_ne hij]
      have hbig : |K| * |T - T'| ≤ (|K| + (Tmax * |K| + B)) * |T - T'| := mul_le_mul_of_nonneg_right (by have := mul_nonneg hTmax.le (abs_nonneg K); linarith) d0
      have hPi : |T * S m T - T' * S m T'| ≤ (|K| + (Tmax * |K| + B)) * |T - T'| := by
        have e : T * S m T - T' * S m T' = T * (S m T - S m T') + S m T' * (T - T') := by ring
        have h4 := abs_add_le (T * (S m T - S m T')) (S m T' * (T - T'))
        rw [abs_mul, abs_mul, abs_of_pos (hpos.trans_le hT.1)] at h4
        have h5 := mul_le_mul hT.2 (h2.trans (hKa T T')) (abs_nonneg _) hTmax.le
        have h6 := mul_le_mul_of_nonneg_right (hSB m T' hT') d0
        have h7 := mul_nonneg (abs_nonneg K) d0
        rw [e]
        linarith
      rw [hiso m T hT, hiso m T' hT']
      simp only [Coeffs.isotropic, Matrix.smul_apply, smul_eq_mul, ← sub_mul]
      exact ⟨(hone _).trans ((h1.trans (hKa _ _)).trans hbig), (hone _).trans ((h2.trans (hKa _ _)).trans hbig), (hone _).trans hPi, (hone _).trans ((h3.trans (hKa _ _)).trans hbig)⟩
    · have hT0 : 0 < T := hpos.trans_le hT.1
      have hJ : 0 ≤ J ⬝ᵥ J := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have hg : 0 ≤ g ⬝ᵥ g := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have e : (mat m T).M T 1 J g = rho m T * (J ⬝ᵥ J) + kappa m T / T * (g ⬝ᵥ g) := by
        rw [hiso m T hT]
        simp only [Coeffs.M, Coeffs.q, Coeffs.E, Coeffs.isotropic, Matrix.smul_mulVec, Matrix.one_mulVec, add_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        field_simp
        ring
      have h1 : min cr (ck / Tmax) ≤ rho m T := (min_le_left _ _).trans (hr m T hT)
      have h2 : min cr (ck / Tmax) ≤ kappa m T / T := (min_le_right _ _).trans (div_le_div₀ (hp m T hT).2.le (hk m T hT) hT0 hT.2)
      rw [e, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right h1 hJ) (mul_le_mul_of_nonneg_right h2 hg)
  refine ⟨_, list, ?_⟩
  letI : TopologicalSpace ι := ⊥
  haveI : DiscreteTopology ι := ⟨rfl⟩
  have hnf : ∀ T ∈ Icc Tmin Tmax, ∀ m, (mat m T).NoField T := fun T hT m => by
    rw [hiso m T hT]
    constructor <;> simp [Coeffs.isotropic, Matrix.IsSymm, smul_smul]
  have hz : ∀ T ∈ Icc Tmin Tmax, 0 < zT mat T := by
    intro T hT
    obtain ⟨m, n, hmn⟩ := hS T hT
    have h1 := (prove_zT_couple list.compactList hT (fun m => rho m T) (fun m => S m T) (fun m => kappa m T) fun m => hiso m T hT).2 ⟨(m, n), rfl⟩
    refine lt_of_lt_of_le ?_ h1
    have hs : ∀ m, 0 < √(rho m T * kappa m T) := fun m => Real.sqrt_pos.2 (mul_pos (hp m T hT).1 (hp m T hT).2)
    exact mul_pos (hpos.trans_le hT.1) (div_pos (sq_pos_of_ne_zero (sub_ne_zero.2 hmn)) (pow_pos (add_pos (hs m) (hs n)) 2))
  have ha : ∀ T ∈ Icc Tmin Tmax, 0 < aLow mat T := by
    intro T hT
    rw [(prove_zT list.compactList hT (hnf T hT)).2.2.1]
    have h1 : 1 < √(1 + zT mat T) := by
      rw [Real.lt_sqrt zero_le_one]
      linarith [hz T hT]
    exact div_pos (by linarith) (by linarith)
  obtain ⟨-, Ka, hKa'⟩ := prove_regular_low list
  obtain ⟨x, hx, hxmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hle) (continuousOn_of_lip hKa')
  refine ⟨(aLow mat x)⁻¹, fun T hT => ?_⟩
  rw [(prove_zT list.compactList hT (hnf T hT)).2.2.2, ← ENNReal.ofReal_inv_of_pos (ha T hT)]
  exact ENNReal.ofReal_le_ofReal (inv_anti₀ (ha x hx) (hxmin hT))

end MaterialSecondLaw
