/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.Regular

/-! # Estimates for one thin stage (Lemma 7): the forms, the weight, and frames

The first lemmas, up to `key`, are the private ones of `Proofs/Regular.lean`. -/

@[expose] public section

noncomputable section

open Matrix Set

namespace MaterialSecondLaw

namespace StageAux

section Forms

variable {ι : Type*} [Finite ι] [Nonempty ι] {d : ℕ} {mat : ι → ℝ → Coeffs d} {Tmin Tmax c0 : ℝ}

lemma nn (J : Fin d → ℝ) : 0 ≤ J ⬝ᵥ J := Finset.sum_nonneg fun i _ => mul_self_nonneg (J i)

lemma bil_bound {A : Matrix (Fin d) (Fin d) ℝ} {K : ℝ} (hA : ∀ i j, |A i j| ≤ K) (x y : Fin d → ℝ) :
    |x ⬝ᵥ (A *ᵥ y)| ≤ K * d * (x ⬝ᵥ x + y ⬝ᵥ y) := by
  have e : x ⬝ᵥ (A *ᵥ y) = ∑ i, ∑ j, x i * (A i j * y j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
  have e2 : ∑ i : Fin d, ∑ j : Fin d, K * (x i * x i + y j * y j) = K * d * (x ⬝ᵥ x + y ⬝ᵥ y) := by
    have e0 : ∀ i : Fin d, ∑ j : Fin d, K * (x i * x i + y j * y j) = K * d * (x i * x i) + K * ∑ j : Fin d, y j * y j := by
      intro i
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    simp only [e0]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [dotProduct]
    ring
  rw [e, ← e2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hK : 0 ≤ K := (abs_nonneg _).trans (hA i j)
  have e3 : |x i * (A i j * y j)| = |A i j| * (|x i| * |y j|) := by
    rw [abs_mul, abs_mul]; ring
  have h1 : |x i| * |y j| ≤ x i * x i + y j * y j := by
    nlinarith [sq_nonneg (|x i| - |y j|), abs_mul_abs_self (x i), abs_mul_abs_self (y j), mul_self_nonneg (x i),
      mul_self_nonneg (y j)]
  rw [e3]
  exact mul_le_mul (hA i j) h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hK

lemma form_bound (c : Coeffs d) {K : ℝ} (hK : 0 ≤ K) (h1 : ∀ i j, |c.rho i j| ≤ K) (h2 : ∀ i j, |c.S i j| ≤ K)
    (h3 : ∀ i j, |c.Pi i j| ≤ K) (h4 : ∀ i j, |c.kappa i j| ≤ K) (J g : Fin d → ℝ) :
    |c.q J g ⬝ᵥ g| ≤ 3 * K * d * (J ⬝ᵥ J + g ⬝ᵥ g) ∧ |J ⬝ᵥ c.E J g| ≤ 3 * K * d * (J ⬝ᵥ J + g ⬝ᵥ g) := by
  have e1 : c.q J g ⬝ᵥ g = g ⬝ᵥ (c.Pi *ᵥ J) + g ⬝ᵥ (c.kappa *ᵥ g) := by
    unfold Coeffs.q
    rw [add_dotProduct, dotProduct_comm (c.Pi *ᵥ J) g, dotProduct_comm (c.kappa *ᵥ g) g]
  have e2 : J ⬝ᵥ c.E J g = J ⬝ᵥ (c.rho *ᵥ J) - J ⬝ᵥ (c.S *ᵥ g) := by
    unfold Coeffs.E
    rw [dotProduct_sub]
  have b1 := abs_le.1 (bil_bound h3 g J)
  have b2 := abs_le.1 (bil_bound h4 g g)
  have b3 := abs_le.1 (bil_bound h1 J J)
  have b4 := abs_le.1 (bil_bound h2 J g)
  have hd : 0 ≤ K * (d : ℝ) := mul_nonneg hK (Nat.cast_nonneg d)
  have p1 := mul_nonneg hd (nn J)
  have p2 := mul_nonneg hd (nn g)
  rw [e1, e2, abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

lemma form_diff (c c' : Coeffs d) {K : ℝ} (hK : 0 ≤ K) (h1 : ∀ i j, |c.rho i j - c'.rho i j| ≤ K)
    (h2 : ∀ i j, |c.S i j - c'.S i j| ≤ K) (h3 : ∀ i j, |c.Pi i j - c'.Pi i j| ≤ K)
    (h4 : ∀ i j, |c.kappa i j - c'.kappa i j| ≤ K) (J g : Fin d → ℝ) :
    |c.q J g ⬝ᵥ g - c'.q J g ⬝ᵥ g| ≤ 3 * K * d * (J ⬝ᵥ J + g ⬝ᵥ g) ∧
      |J ⬝ᵥ c.E J g - J ⬝ᵥ c'.E J g| ≤ 3 * K * d * (J ⬝ᵥ J + g ⬝ᵥ g) := by
  have e1 : c.q J g ⬝ᵥ g - c'.q J g ⬝ᵥ g =
      (Coeffs.mk (c.rho - c'.rho) (c.S - c'.S) (c.Pi - c'.Pi) (c.kappa - c'.kappa)).q J g ⬝ᵥ g := by
    simp only [Coeffs.q, sub_mulVec, add_dotProduct, sub_dotProduct]
    ring
  have e2 : J ⬝ᵥ c.E J g - J ⬝ᵥ c'.E J g =
      J ⬝ᵥ (Coeffs.mk (c.rho - c'.rho) (c.S - c'.S) (c.Pi - c'.Pi) (c.kappa - c'.kappa)).E J g := by
    simp only [Coeffs.E, sub_mulVec, dotProduct_sub]
    ring
  rw [e1, e2]
  exact form_bound _ hK h1 h2 h3 h4 J g

lemma div_bd {x T t X : ℝ} (ht : 0 < t) (hT : t ≤ T) (hx : |x| ≤ X) : |x / T| ≤ X / t := by
  have hX : 0 ≤ X := (abs_nonneg _).trans hx
  rw [abs_div, abs_of_pos (ht.trans_le hT), div_le_div_iff₀ (ht.trans_le hT) ht]
  exact mul_le_mul hx hT ht.le hX

lemma div_lip {x y T T' t X Y n : ℝ} (ht : 0 < t) (hT : t ≤ T) (hT' : t ≤ T') (hxy : |x - y| ≤ Y * |T - T'| * n)
    (hy : |y| ≤ X * n) : |x / T - y / T'| ≤ (Y / t + X / t ^ 2) * |T - T'| * n := by
  have p : 0 < T := ht.trans_le hT
  have p' : 0 < T' := ht.trans_le hT'
  have e : x / T - y / T' = (x - y) / T + y * (T' - T) / (T * T') := by
    have h1 := p.ne'
    have h2 := p'.ne'
    field_simp
    ring
  have b1 := div_bd ht hT hxy
  have htt : t ^ 2 ≤ T * T' := by nlinarith [mul_le_mul hT hT' ht.le p.le]
  have b2 : |y * (T' - T)| ≤ X * n * |T - T'| := by
    rw [abs_mul, abs_sub_comm T' T]
    exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  have b3 := div_bd (pow_pos ht 2) htt b2
  have e2 : (Y / t + X / t ^ 2) * |T - T'| * n = Y * |T - T'| * n / t + X * n * |T - T'| / t ^ 2 := by ring
  rw [e, e2]
  exact (abs_add_le _ _).trans (add_le_add b1 b3)

lemma entries (h : LipschitzList mat Tmin Tmax c0) : ∃ A K : ℝ, 0 ≤ A ∧ 0 ≤ K ∧
    (∀ m : ι, ∀ T ∈ Icc Tmin Tmax, ∀ i j : Fin d, |(mat m T).rho i j| ≤ A ∧ |(mat m T).S i j| ≤ A ∧
      |(mat m T).Pi i j| ≤ A ∧ |(mat m T).kappa i j| ≤ A) ∧
    (∀ m : ι, ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax, ∀ i j : Fin d,
      |(mat m T).rho i j - (mat m T').rho i j| ≤ K * |T - T'| ∧ |(mat m T).S i j - (mat m T').S i j| ≤ K * |T - T'| ∧
      |(mat m T).Pi i j - (mat m T').Pi i j| ≤ K * |T - T'| ∧
      |(mat m T).kappa i j - (mat m T').kappa i j| ≤ K * |T - T'|) := by
  obtain ⟨K0, hK0⟩ := h.lip
  obtain ⟨M, hM⟩ := Finite.exists_le (fun x : ι × Fin d × Fin d => |(mat x.1 Tmin).rho x.2.1 x.2.2| +
    |(mat x.1 Tmin).S x.2.1 x.2.2| + |(mat x.1 Tmin).Pi x.2.1 x.2.2| + |(mat x.1 Tmin).kappa x.2.1 x.2.2|)
  have hT0 : Tmin ∈ Icc Tmin Tmax := ⟨le_rfl, h.le⟩
  have hK : 0 ≤ max K0 0 := le_max_right _ _
  refine ⟨max M 0 + max K0 0 * (Tmax - Tmin), max K0 0,
    add_nonneg (le_max_right _ _) (mul_nonneg hK (sub_nonneg.2 h.le)), hK, ?_, ?_⟩
  · intro m T hT i j
    obtain ⟨a1, a2, a3, a4⟩ := hK0 m T hT Tmin hT0 i j
    have b : |(mat m Tmin).rho i j| + |(mat m Tmin).S i j| + |(mat m Tmin).Pi i j| + |(mat m Tmin).kappa i j| ≤ M :=
      hM (m, i, j)
    have t : K0 * |T - Tmin| ≤ max K0 0 * (Tmax - Tmin) := by
      refine mul_le_mul (le_max_left _ _) ?_ (abs_nonneg _) hK
      rw [abs_of_nonneg (sub_nonneg.2 hT.1)]
      linarith [hT.2]
    have bd : ∀ x y : ℝ, |x - y| ≤ K0 * |T - Tmin| → |y| ≤ M → |x| ≤ max M 0 + max K0 0 * (Tmax - Tmin) := by
      intro x y h1 h2
      have h3 := abs_sub_abs_le_abs_sub x y
      have h4 := le_max_left M 0
      linarith
    have n1 := abs_nonneg ((mat m Tmin).rho i j)
    have n2 := abs_nonneg ((mat m Tmin).S i j)
    have n3 := abs_nonneg ((mat m Tmin).Pi i j)
    have n4 := abs_nonneg ((mat m Tmin).kappa i j)
    exact ⟨bd _ _ a1 (by linarith), bd _ _ a2 (by linarith), bd _ _ a3 (by linarith), bd _ _ a4 (by linarith)⟩
  · intro m T hT T' hT' i j
    obtain ⟨a1, a2, a3, a4⟩ := hK0 m T hT T' hT' i j
    have t : K0 * |T - T'| ≤ max K0 0 * |T - T'| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    exact ⟨a1.trans t, a2.trans t, a3.trans t, a4.trans t⟩

/-- The two parts of `M` are bounded and Lipschitz, with constants for the whole list. -/
lemma key (h : LipschitzList mat Tmin Tmax c0) : ∃ C L : ℝ, 0 < C ∧ 0 < L ∧
    (∀ m : ι, ∀ T ∈ Icc Tmin Tmax, ∀ J g : Fin d → ℝ,
      |(mat m T).q J g ⬝ᵥ g / T| ≤ C * (J ⬝ᵥ J + g ⬝ᵥ g) ∧ |J ⬝ᵥ (mat m T).E J g| ≤ C * (J ⬝ᵥ J + g ⬝ᵥ g)) ∧
    (∀ m : ι, ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax, ∀ J g : Fin d → ℝ,
      |(mat m T).q J g ⬝ᵥ g / T - (mat m T').q J g ⬝ᵥ g / T'| ≤ L * |T - T'| * (J ⬝ᵥ J + g ⬝ᵥ g) ∧
      |J ⬝ᵥ (mat m T).E J g - J ⬝ᵥ (mat m T').E J g| ≤ L * |T - T'| * (J ⬝ᵥ J + g ⬝ᵥ g)) := by
  obtain ⟨A, K, hA, hK, hb, hl⟩ := entries h
  have ht := h.pos
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hX : 0 ≤ 3 * A * d := by positivity
  have hY : 0 ≤ 3 * K * d := by positivity
  have q1 : 0 ≤ 3 * A * d / Tmin := div_nonneg hX ht.le
  have q2 : 0 ≤ 3 * K * d / Tmin + 3 * A * d / Tmin ^ 2 :=
    add_nonneg (div_nonneg hY ht.le) (div_nonneg hX (pow_pos ht 2).le)
  have fb : ∀ m : ι, ∀ T ∈ Icc Tmin Tmax, ∀ J g : Fin d → ℝ, _ := fun m T hT J g =>
    form_bound (mat m T) hA (fun i j => (hb m T hT i j).1) (fun i j => (hb m T hT i j).2.1)
      (fun i j => (hb m T hT i j).2.2.1) (fun i j => (hb m T hT i j).2.2.2) J g
  refine ⟨3 * A * d / Tmin + 3 * A * d + 1, 3 * K * d / Tmin + 3 * A * d / Tmin ^ 2 + 3 * K * d + 1, by linarith,
    by linarith, ?_, ?_⟩
  · intro m T hT J g
    have hn : 0 ≤ J ⬝ᵥ J + g ⬝ᵥ g := add_nonneg (nn J) (nn g)
    obtain ⟨f1, f2⟩ := fb m T hT J g
    constructor
    · refine (div_bd ht hT.1 f1).trans ?_
      have e : 3 * A * d * (J ⬝ᵥ J + g ⬝ᵥ g) / Tmin = 3 * A * d / Tmin * (J ⬝ᵥ J + g ⬝ᵥ g) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith) hn
    · exact f2.trans (mul_le_mul_of_nonneg_right (by linarith) hn)
  · intro m T hT T' hT' J g
    have hn : 0 ≤ J ⬝ᵥ J + g ⬝ᵥ g := add_nonneg (nn J) (nn g)
    obtain ⟨f1, -⟩ := fb m T' hT' J g
    obtain ⟨g1, g2⟩ := form_diff (mat m T) (mat m T') (mul_nonneg hK (abs_nonneg (T - T')))
      (fun i j => (hl m T hT T' hT' i j).1) (fun i j => (hl m T hT T' hT' i j).2.1)
      (fun i j => (hl m T hT T' hT' i j).2.2.1) (fun i j => (hl m T hT T' hT' i j).2.2.2) J g
    have e : 3 * (K * |T - T'|) * d * (J ⬝ᵥ J + g ⬝ᵥ g) = 3 * K * d * |T - T'| * (J ⬝ᵥ J + g ⬝ᵥ g) := by ring
    rw [e] at g1 g2
    have ha := abs_nonneg (T - T')
    constructor
    · refine (div_lip ht hT.1 hT'.1 g1 f1).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) ha) hn
    · refine g2.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) ha) hn

lemma lip_cont {f : ℝ → ℝ} {K : ℝ} {s : Set ℝ} (hf : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ K * |x - y|) :
    ContinuousOn f s := by
  have h1 : LipschitzOnWith K.toNNReal f s := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq]
    refine (hf x hx y hy).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact Real.le_coe_toNNReal K
  exact h1.continuousOn

end Forms

/-! ### Vectors in space -/

lemma coord_le {x : Fin 3 → ℝ} {X : ℝ} (hX : 0 ≤ X) (h : x ⬝ᵥ x ≤ X ^ 2) (i : Fin 3) : |x i| ≤ X := by
  have h1 : x i * x i ≤ x ⬝ᵥ x :=
    Finset.single_le_sum (f := fun k : Fin 3 => x k * x k) (fun k _ => mul_self_nonneg (x k)) (Finset.mem_univ i)
  exact abs_le_of_sq_le_sq (by linarith [sq (x i)]) hX

lemma bil_coord {A : Matrix (Fin 3) (Fin 3) ℝ} {K X Y : ℝ} (hK : 0 ≤ K) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hA : ∀ i j, |A i j| ≤ K) {x y : Fin 3 → ℝ}
    (hx : x ⬝ᵥ x ≤ X ^ 2) (hy : y ⬝ᵥ y ≤ Y ^ 2) : |x ⬝ᵥ (A *ᵥ y)| ≤ 9 * (K * X * Y) := by
  have e : x ⬝ᵥ (A *ᵥ y) = ∑ i, ∑ j, x i * (A i j * y j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
  have e2 : ∑ _i : Fin 3, ∑ _j : Fin 3, K * X * Y = 9 * (K * X * Y) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [e, ← e2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h1 := coord_le hX hx i
  have h2 := coord_le hY hy j
  have e3 : |x i * (A i j * y j)| = |A i j| * |x i| * |y j| := by
    rw [abs_mul, abs_mul]; ring
  rw [e3]
  exact mul_le_mul (mul_le_mul (hA i j) h1 (abs_nonneg _) hK) h2 (abs_nonneg _) (mul_nonneg hK hX)

lemma abs_dot_le (x y : Fin 3 → ℝ) : |x ⬝ᵥ y| ≤ x ⬝ᵥ x + y ⬝ᵥ y := by
  have h1 := nn (x + y)
  have h2 := nn (x - y)
  have h3 := nn x
  have h4 := nn y
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, dotProduct_comm y x] at h1 h2
  rw [abs_le]
  constructor <;> linarith

lemma sum_sq_le (x y : Fin 3 → ℝ) : (x + y) ⬝ᵥ (x + y) ≤ 2 * (x ⬝ᵥ x) + 2 * (y ⬝ᵥ y) := by
  have h2 := nn (x - y)
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, dotProduct_comm y x] at h2 ⊢
  linarith

/-- A unit vector is the first vector of an orthonormal frame. -/
lemma exists_frame (e : Fin 3 → ℝ) (he : e ⬝ᵥ e = 1) :
    ∃ u v : Fin 3 → ℝ, e ⬝ᵥ e = 1 ∧ u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ e ⬝ᵥ u = 0 ∧ e ⬝ᵥ v = 0 ∧ u ⬝ᵥ v = 0 := by
  have he' : e 0 * e 0 + e 1 * e 1 + e 2 * e 2 = 1 := by simpa [dotProduct, Fin.sum_univ_three] using he
  by_cases hp : e 0 * e 0 + e 1 * e 1 = 0
  · have h0 : e 0 = 0 := by nlinarith [mul_self_nonneg (e 0), mul_self_nonneg (e 1)]
    have h1 : e 1 = 0 := by nlinarith [mul_self_nonneg (e 0), mul_self_nonneg (e 1)]
    refine ⟨![1, 0, 0], ![0, 1, 0], he, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [dotProduct, Fin.sum_univ_three, h0, h1]
  · have hpos : 0 < e 0 * e 0 + e 1 * e 1 :=
      lt_of_le_of_ne (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Ne.symm hp)
    obtain ⟨k, hk⟩ : ∃ k : ℝ, k * k * (e 0 * e 0 + e 1 * e 1) = 1 := by
      refine ⟨(√(e 0 * e 0 + e 1 * e 1))⁻¹, ?_⟩
      rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hp]
    refine ⟨![-(e 1 * k), e 0 * k, 0], ![-(e 2 * e 0 * k), -(e 1 * e 2 * k), (e 0 * e 0 + e 1 * e 1) * k], he, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · linear_combination hk
    · linear_combination (e 2 * e 2 + e 0 * e 0 + e 1 * e 1) * hk + he'
    · ring
    · ring
    · ring

/-! ### The form near a state in which it vanishes -/

lemma q_add_smul (c : Coeffs 3) (t : ℝ) (j e U V : Fin 3 → ℝ) : c.q (t • j + U) (t • e + V) = t • c.q j e + c.q U V := by
  simp only [Coeffs.q, mulVec_add, mulVec_smul, smul_add]
  abel

lemma E_add_smul (c : Coeffs 3) (t : ℝ) (j e U V : Fin 3 → ℝ) : c.E (t • j + U) (t • e + V) = t • c.E j e + c.E U V := by
  simp only [Coeffs.E, mulVec_add, mulVec_smul, smul_sub]
  abel

/-- A nonnegative quadratic form that vanishes at `(j, e)` does not change if a multiple of `(j, e)` is added. -/
lemma form_shift {c : Coeffs 3} {T r lam : ℝ} (hN : ∀ J g : Fin 3 → ℝ, 0 ≤ c.M T r J g + lam * (J ⬝ᵥ g)) {j e : Fin 3 → ℝ}
    (h0 : c.M T r j e + lam * (j ⬝ᵥ e) = 0) (t : ℝ) (U V : Fin 3 → ℝ) :
    c.M T r (t • j + U) (t • e + V) + lam * ((t • j + U) ⬝ᵥ (t • e + V)) = c.M T r U V + lam * (U ⬝ᵥ V) := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = r * ((c.q j e ⬝ᵥ V + c.q U V ⬝ᵥ e) / T) + (j ⬝ᵥ c.E U V + U ⬝ᵥ c.E j e) + lam * (j ⬝ᵥ V + U ⬝ᵥ e) := ⟨_, rfl⟩
  have ex : ∀ x : ℝ, c.M T r (x • j + U) (x • e + V) + lam * ((x • j + U) ⬝ᵥ (x • e + V)) =
      x ^ 2 * (c.M T r j e + lam * (j ⬝ᵥ e)) + x * p + (c.M T r U V + lam * (U ⬝ᵥ V)) := by
    intro x
    rw [hp]
    simp only [Coeffs.M, q_add_smul, E_add_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hp0 : p = 0 := by
    by_contra hne
    have h1 := hN ((-(c.M T r U V + lam * (U ⬝ᵥ V) + 1) / p) • j + U) ((-(c.M T r U V + lam * (U ⬝ᵥ V) + 1) / p) • e + V)
    rw [ex, h0, div_mul_cancel₀ _ hne] at h1
    linarith
  rw [ex, h0, hp0]
  ring

/-! ### The weight -/

lemma exp_cmp {x y k : ℝ} (hx : 0 ≤ x) (hk : 0 ≤ k) (h : y - k ≤ x) : Real.exp (-x) ≤ Real.exp (-y) + k := by
  rcases le_total y x with hyx | hxy
  · have := Real.exp_le_exp.2 (neg_le_neg hyx)
    linarith
  · have h1 : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by rw [← Real.exp_add]; congr 1; ring
    have h2 := Real.add_one_le_exp (-(y - x))
    have h3 := Real.exp_pos (-x)
    have h4 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hx)
    have h5 := mul_le_mul_of_nonneg_left h2 h3.le
    have h6 : Real.exp (-x) * (y - x) ≤ 1 * (y - x) := mul_le_mul_of_nonneg_right h4 (sub_nonneg.2 hxy)
    rw [h1]
    linarith

lemma int_const_nonneg {r T' T : ℝ} (hr : 0 ≤ r) (hT' : 0 < T') (hle : T' ≤ T) : 0 ≤ ∫ s in T'..T, r / s :=
  intervalIntegral.integral_nonneg hle fun _ hs => div_nonneg hr (hT'.le.trans hs.1)

lemma wr_const_le_one {r T' T : ℝ} (hr : 0 ≤ r) (hT' : 0 < T') (hle : T' ≤ T) : wr (fun _ => r) T' T ≤ 1 := by
  unfold wr
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (int_const_nonneg hr hT' hle))

lemma ii_of_lip {f : ℝ → ℝ} {K Tmin Tmax T' T : ℝ} (h0 : 0 < Tmin)
    (hf : ∀ x ∈ Icc Tmin Tmax, ∀ y ∈ Icc Tmin Tmax, |f x - f y| ≤ K * |x - y|) (hT' : T' ∈ Icc Tmin Tmax) (hT : T ∈ Icc Tmin Tmax) (hle : T' ≤ T) :
    IntervalIntegrable (fun s => f s / s) MeasureTheory.volume T' T := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hle]
  have hs : Icc T' T ⊆ Icc Tmin Tmax := Icc_subset_Icc hT'.1 hT.2
  exact ((lip_cont hf).mono hs).div continuousOn_id fun x hx => (h0.trans_le (hs hx).1).ne'

/-- If `f` is Lipschitz and `f T ≤ r`, the integral of `f s / s` over a thin step is not much larger than that of `r / s`. -/
lemma int_cmp {f : ℝ → ℝ} {K Tmin Tmax T' T r : ℝ} (h0 : 0 < Tmin)
    (hf : ∀ x ∈ Icc Tmin Tmax, ∀ y ∈ Icc Tmin Tmax, |f x - f y| ≤ K * |x - y|) (hT' : T' ∈ Icc Tmin Tmax) (hT : T ∈ Icc Tmin Tmax) (hle : T' ≤ T)
    (hr : f T ≤ r) : (∫ s in T'..T, f s / s) - |K| / Tmin * (T - T') ^ 2 ≤ ∫ s in T'..T, r / s := by
  have i1 := ii_of_lip h0 hf hT' hT hle
  have i2 : IntervalIntegrable (fun s => r / s) MeasureTheory.volume T' T :=
    ii_of_lip (f := fun _ => r) (K := 0) h0 (fun x _ y _ => by simp) hT' hT hle
  have i3 : IntervalIntegrable (fun _ : ℝ => |K| / Tmin * (T - T')) MeasureTheory.volume T' T := intervalIntegrable_const
  have e : (∫ s in T'..T, f s / s) - |K| / Tmin * (T - T') ^ 2 = ∫ s in T'..T, (f s / s - |K| / Tmin * (T - T')) := by
    rw [intervalIntegral.integral_sub i1 i3, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e]
  refine intervalIntegral.integral_mono_on hle (i1.sub i3) i2 fun s hs => ?_
  have hs' : s ∈ Icc Tmin Tmax := ⟨hT'.1.trans hs.1, hs.2.trans hT.2⟩
  have hs0 : 0 < s := h0.trans_le hs'.1
  have h1 : f s - f T ≤ |K| * (T - T') := by
    refine (le_abs_self _).trans ((hf s hs' T hT).trans ?_)
    refine mul_le_mul (le_abs_self K) ?_ (abs_nonneg _) (abs_nonneg _)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs.2)]
    linarith [hs.1]
  have h2 : (f s - r) / s ≤ |K| * (T - T') / Tmin :=
    div_le_div₀ (mul_nonneg (abs_nonneg _) (sub_nonneg.2 hle)) (by linarith) h0 hs'.1
  have e2 : (f s - r) / s = f s / s - r / s := sub_div _ _ _
  have e3 : |K| * (T - T') / Tmin = |K| / Tmin * (T - T') := by ring
  linarith

end StageAux

end MaterialSecondLaw
