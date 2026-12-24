/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.StageBasic

/-! # Estimates for one block of a thin stage (Lemma 7): the heat at the top and the loss -/

@[expose] public section

noncomputable section

open Matrix Set

namespace MaterialSecondLaw

namespace StageAux

variable {ι : Type*} [Finite ι] [Nonempty ι] {mat : ι → ℝ → Coeffs 3} {Tmin Tmax c0 : ℝ}

/-- The loss in a state `(J, g)` that is `O(δ²)`-close to `δ (j, e)`, where the form of a neighbouring temperature vanishes, is `O(δ³)`. -/
lemma form_upper (h : LipschitzList mat Tmin Tmax c0) {B R C1 : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hC1 : 0 ≤ C1) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ι, ∀ T ∈ Icc Tmin Tmax, ∀ θ ∈ Icc Tmin Tmax, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → |θ - T| ≤ δ →
      ∀ r lam r' lam' : ℝ, 0 ≤ r → r ≤ B → Admissible mat T r lam → |r' - r| ≤ C1 * δ → |lam' - lam| ≤ C1 * δ →
        ∀ j e J g : Fin 3 → ℝ, j ⬝ᵥ j ≤ R → e ⬝ᵥ e = 1 → (mat m T).M T r j e + lam * (j ⬝ᵥ e) = 0 →
          (J - δ • j) ⬝ᵥ (J - δ • j) ≤ (C1 * δ ^ 2) ^ 2 → (g - δ • e) ⬝ᵥ (g - δ • e) ≤ (C1 * δ ^ 2) ^ 2 →
            (mat m θ).M θ r' J g + lam' * (J ⬝ᵥ g) ≤ C * δ ^ 3 := by
  obtain ⟨C, L, hC, hL, hb, hl⟩ := key h
  obtain ⟨Cl, hCl, hlam⟩ := prove_regular_bound h
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * (R + 1) + 4 * C1 ^ 2 := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  refine ⟨2 * (B * C + C + Cl * (1 + B)) * C1 ^ 2 + W * (C1 * C + B * L + L + C1) + 1, by positivity, ?_⟩
  intro m T hT θ hθ δ hδ hδ1 hθT r lam r' lam' hr hrB hadm hr' hlam' j e J g hj he h0 hU hV
  have hlb : |lam| ≤ Cl * (1 + B) :=
    (hlam T hT (r, lam) ⟨hr, hadm⟩).trans (mul_le_mul_of_nonneg_left (by simpa using hrB) hCl.le)
  -- the form at the temperature `T`
  have eJ : J = δ • j + (J - δ • j) := (add_sub_cancel _ _).symm
  have eg : g = δ • e + (g - δ • e) := (add_sub_cancel _ _).symm
  generalize J - δ • j = U at hU eJ
  generalize g - δ • e = V at hV eg
  have s1 := form_shift (hadm m) h0 δ U V
  rw [← eJ, ← eg] at s1
  have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
  have hδ43 : δ ^ 4 ≤ δ ^ 3 := pow_le_pow_of_le_one hδ.le hδ1 (by norm_num)
  have hδ42 : δ ^ 4 ≤ δ ^ 2 := pow_le_pow_of_le_one hδ.le hδ1 (by norm_num)
  have e4 : (C1 * δ ^ 2) ^ 2 = C1 ^ 2 * δ ^ 4 := by ring
  rw [e4] at hU hV
  have nU := nn U
  have nV := nn V
  have hUV : U ⬝ᵥ U + V ⬝ᵥ V ≤ 2 * C1 ^ 2 * δ ^ 4 := by linarith
  have s2 : (mat m T).M T r U V + lam * (U ⬝ᵥ V) ≤ (B * C + C + Cl * (1 + B)) * (2 * C1 ^ 2 * δ ^ 4) := by
    obtain ⟨b1, b2⟩ := hb m T hT U V
    have b3 := abs_dot_le U V
    have c1 : r * ((mat m T).q U V ⬝ᵥ V / T) ≤ B * (C * (U ⬝ᵥ U + V ⬝ᵥ V)) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_nonneg hr]
      exact mul_le_mul hrB b1 (abs_nonneg _) hB
    have c2 := (le_abs_self _).trans b2
    have c3 : lam * (U ⬝ᵥ V) ≤ Cl * (1 + B) * (U ⬝ᵥ U + V ⬝ᵥ V) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul hlb b3 (abs_nonneg _) (by positivity)
    have c4 : (B * C + C + Cl * (1 + B)) * (U ⬝ᵥ U + V ⬝ᵥ V) ≤ (B * C + C + Cl * (1 + B)) * (2 * C1 ^ 2 * δ ^ 4) :=
      mul_le_mul_of_nonneg_left hUV (by positivity)
    unfold Coeffs.M
    linarith
  have s3 : (B * C + C + Cl * (1 + B)) * (2 * C1 ^ 2 * δ ^ 4) ≤ (B * C + C + Cl * (1 + B)) * (2 * C1 ^ 2 * δ ^ 3) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ43 (by positivity)) (by positivity)
  -- the size of the state
  have hn : J ⬝ᵥ J + g ⬝ᵥ g ≤ W * δ ^ 2 := by
    have a1 := sum_sq_le (δ • j) U
    have a2 := sum_sq_le (δ • e) V
    rw [← eJ] at a1
    rw [← eg] at a2
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, he] at a1 a2
    have a3 : δ * (δ * (j ⬝ᵥ j)) ≤ δ ^ 2 * R := by
      have := mul_le_mul_of_nonneg_left hj (sq_nonneg δ)
      linarith
    have a4 : C1 ^ 2 * δ ^ 4 ≤ C1 ^ 2 * δ ^ 2 := mul_le_mul_of_nonneg_left hδ42 (sq_nonneg _)
    rw [hW]
    linarith
  have hn0 : 0 ≤ J ⬝ᵥ J + g ⬝ᵥ g := add_nonneg (nn J) (nn g)
  -- the change from `T` to `θ`
  obtain ⟨b1, b2⟩ := hb m θ hθ J g
  obtain ⟨l1, l2⟩ := hl m θ hθ T hT J g
  have b3 := abs_dot_le J g
  have hWδ : 0 ≤ W * δ ^ 2 := by positivity
  have hLδ : L * |θ - T| ≤ L * δ := mul_le_mul_of_nonneg_left hθT hL.le
  have lW : L * |θ - T| * (J ⬝ᵥ J + g ⬝ᵥ g) ≤ L * δ * (W * δ ^ 2) := mul_le_mul hLδ hn hn0 (by positivity)
  have d1 : (r' - r) * ((mat m θ).q J g ⬝ᵥ g / θ) ≤ C1 * δ * (C * (W * δ ^ 2)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hr' (b1.trans (mul_le_mul_of_nonneg_left hn hC.le)) (abs_nonneg _) (by positivity)
  have d2 : r * ((mat m θ).q J g ⬝ᵥ g / θ - (mat m T).q J g ⬝ᵥ g / T) ≤ B * (L * δ * (W * δ ^ 2)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg hr]
    exact mul_le_mul hrB (l1.trans lW) (abs_nonneg _) hB
  have d3 : J ⬝ᵥ (mat m θ).E J g - J ⬝ᵥ (mat m T).E J g ≤ L * δ * (W * δ ^ 2) := (le_abs_self _).trans (l2.trans lW)
  have d4 : (lam' - lam) * (J ⬝ᵥ g) ≤ C1 * δ * (W * δ ^ 2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hlam' (b3.trans hn) (abs_nonneg _) (by positivity)
  have ed : (mat m θ).M θ r' J g + lam' * (J ⬝ᵥ g) = ((mat m T).M T r J g + lam * (J ⬝ᵥ g)) +
      (r' - r) * ((mat m θ).q J g ⬝ᵥ g / θ) + r * ((mat m θ).q J g ⬝ᵥ g / θ - (mat m T).q J g ⬝ᵥ g / T) +
      (J ⬝ᵥ (mat m θ).E J g - J ⬝ᵥ (mat m T).E J g) + (lam' - lam) * (J ⬝ᵥ g) := by
    unfold Coeffs.M
    ring
  have hδ3 : 0 < δ ^ 3 := pow_pos hδ 3
  rw [ed, s1]
  have ef : (2 * (B * C + C + Cl * (1 + B)) * C1 ^ 2 + W * (C1 * C + B * L + L + C1) + 1) * δ ^ 3 =
      (B * C + C + Cl * (1 + B)) * (2 * C1 ^ 2 * δ ^ 3) + C1 * δ * (C * (W * δ ^ 2)) + B * (L * δ * (W * δ ^ 2)) + L * δ * (W * δ ^ 2) +
        C1 * δ * (W * δ ^ 2) + δ ^ 3 := by ring
  rw [ef]
  linarith

/-- The heat that a block takes at the top is `δ A (q(j, e) · e) + O(δ²)`. -/
lemma heat_est (h : LipschitzList mat Tmin Tmax c0) {R C1 : ℝ} (hR : 0 ≤ R) (hC1 : 0 ≤ C1) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ι, ∀ T ∈ Icc Tmin Tmax, ∀ δ : ℝ, 0 < δ → ∀ j e J : Fin 3 → ℝ, ∀ t l A : ℝ, j ⬝ᵥ j ≤ R → e ⬝ᵥ e = 1 →
      0 < A → 1 / 2 ≤ l → |l - 1| ≤ C1 * δ → |t - δ| ≤ C1 * δ ^ 2 → (J - δ • j) ⬝ᵥ (J - δ • j) ≤ (C1 * δ ^ 2) ^ 2 →
        |A / l * ((mat m T).q J (t • e) ⬝ᵥ e) - A * (δ * ((mat m T).q j e ⬝ᵥ e))| ≤ A * (C * δ ^ 2) := by
  obtain ⟨C, L, hC, hL, hb, -⟩ := key h
  obtain ⟨K, -, hK, -, hent, -⟩ := entries h
  have hTmax : 0 ≤ Tmax := h.pos.le.trans h.le
  refine ⟨2 * C1 * (C * (R + 1) * Tmax) + 36 * K * C1 + 1, by positivity, ?_⟩
  intro m T hT δ hδ j e J t l A hj he hA hl2 hl1 ht hU
  have hT0 : 0 < T := h.pos.trans_le hT.1
  have hl0 : 0 < l := by linarith
  have eJ : J = δ • j + (J - δ • j) := (add_sub_cancel _ _).symm
  generalize J - δ • j = U at hU eJ
  have et : t • e = δ • e + (t - δ) • e := by rw [← add_smul]; congr 1; ring
  obtain ⟨X, hX⟩ : ∃ X, X = (mat m T).q j e ⬝ᵥ e := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (mat m T).q U ((t - δ) • e) ⬝ᵥ e := ⟨_, rfl⟩
  have hX1 : |X| ≤ C * (R + 1) * Tmax := by
    have h1 := (hb m T hT j e).1
    rw [← hX, he, abs_div, abs_of_pos hT0, div_le_iff₀ hT0] at h1
    refine h1.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC.le) hT.2 hT0.le (by positivity)
  have hY1 : |Y| ≤ 18 * K * C1 * δ ^ 2 := by
    have hB : 0 ≤ C1 * δ ^ 2 := by positivity
    have e1 : e ⬝ᵥ e ≤ (1 : ℝ) ^ 2 := by rw [he]; norm_num
    have b1 := bil_coord hK zero_le_one hB (fun i j => (hent m T hT i j).2.2.1) e1 hU
    have hV : ((t - δ) • e) ⬝ᵥ ((t - δ) • e) ≤ (C1 * δ ^ 2) ^ 2 := by
      rw [smul_dotProduct, dotProduct_smul, he, smul_eq_mul, smul_eq_mul, mul_one, ← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    have b2 := bil_coord hK zero_le_one hB (fun i j => (hent m T hT i j).2.2.2) e1 hV
    have e2 : Y = e ⬝ᵥ ((mat m T).Pi *ᵥ U) + e ⬝ᵥ ((mat m T).kappa *ᵥ ((t - δ) • e)) := by
      rw [hY, dotProduct_comm, Coeffs.q, dotProduct_add]
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    linarith
  have eq1 : (mat m T).q J (t • e) ⬝ᵥ e = δ * X + Y := by
    rw [eJ, et, q_add_smul, add_dotProduct, smul_dotProduct, smul_eq_mul, hX, hY]
  have e3 : A / l * (δ * X + Y) - A * (δ * X) = A * (((1 - l) * (δ * X) + Y) / l) := by
    field_simp
    ring
  rw [eq1, ← hX, e3, abs_mul, abs_of_pos hA]
  refine mul_le_mul_of_nonneg_left ?_ hA.le
  rw [abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
  have h4 : |(1 - l) * (δ * X)| ≤ C1 * δ * (δ * (C * (R + 1) * Tmax)) := by
    rw [abs_mul, abs_mul, abs_of_pos hδ, abs_sub_comm]
    exact mul_le_mul hl1 (mul_le_mul_of_nonneg_left hX1 hδ.le) (by positivity) (by positivity)
  have h5 : 0 ≤ (2 * C1 * (C * (R + 1) * Tmax) + 36 * K * C1 + 1) * δ ^ 2 := by positivity
  have h6 := mul_le_mul_of_nonneg_left hl2 h5
  have h7 := sq_nonneg δ
  refine (abs_add_le _ _).trans ?_
  linarith

omit [Finite ι] [Nonempty ι] in
/-- The strict second law makes the resistivity of an isotropic entry positive. -/
lemma rho_pos (h : LipschitzList mat Tmin Tmax c0) {m : ι} {T : ℝ} (hT : T ∈ Icc Tmin Tmax) {rho S kappa : ℝ}
    (hm : mat m T = Coeffs.isotropic 3 T rho S kappa) {e : Fin 3 → ℝ} (he : e ⬝ᵥ e = 1) : 0 < rho := by
  have h1 := h.strict m T hT e 0
  have e1 : (mat m T).M T 1 e 0 = rho := by
    rw [hm]
    simp [Coeffs.M, Coeffs.E, Coeffs.isotropic, smul_mulVec, he]
  rw [e1, he, dotProduct_zero, add_zero, mul_one] at h1
  exact h.c0_pos.trans_le h1

end StageAux

end MaterialSecondLaw
