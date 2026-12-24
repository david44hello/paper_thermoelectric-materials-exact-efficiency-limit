/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Defs.Main
public import MaterialSecondLaw.Proofs.Interval

/-! # Lemma 5: regularity of the admissible set -/

@[expose] public section

noncomputable section

open Matrix Set

namespace MaterialSecondLaw

variable {ι : Type*} [Finite ι] [Nonempty ι] {d : ℕ} {mat : ι → ℝ → Coeffs d} {Tmin Tmax c0 : ℝ}

private lemma nn (J : Fin d → ℝ) : 0 ≤ J ⬝ᵥ J := Finset.sum_nonneg fun i _ => mul_self_nonneg (J i)

private lemma bil_bound {A : Matrix (Fin d) (Fin d) ℝ} {K : ℝ} (hA : ∀ i j, |A i j| ≤ K) (x y : Fin d → ℝ) :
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

private lemma form_bound (c : Coeffs d) {K : ℝ} (hK : 0 ≤ K) (h1 : ∀ i j, |c.rho i j| ≤ K) (h2 : ∀ i j, |c.S i j| ≤ K)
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

private lemma form_diff (c c' : Coeffs d) {K : ℝ} (hK : 0 ≤ K) (h1 : ∀ i j, |c.rho i j - c'.rho i j| ≤ K)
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

private lemma div_bd {x T t X : ℝ} (ht : 0 < t) (hT : t ≤ T) (hx : |x| ≤ X) : |x / T| ≤ X / t := by
  have hX : 0 ≤ X := (abs_nonneg _).trans hx
  rw [abs_div, abs_of_pos (ht.trans_le hT), div_le_div_iff₀ (ht.trans_le hT) ht]
  exact mul_le_mul hx hT ht.le hX

private lemma div_lip {x y T T' t X Y n : ℝ} (ht : 0 < t) (hT : t ≤ T) (hT' : t ≤ T') (hxy : |x - y| ≤ Y * |T - T'| * n)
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

private lemma entries (h : LipschitzList mat Tmin Tmax c0) : ∃ A K : ℝ, 0 ≤ A ∧ 0 ≤ K ∧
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
private lemma key (h : LipschitzList mat Tmin Tmax c0) : ∃ C L : ℝ, 0 < C ∧ 0 < L ∧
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

private lemma lip_cont {f : ℝ → ℝ} {K : ℝ} {s : Set ℝ} (hf : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ K * |x - y|) :
    ContinuousOn f s := by
  have h1 : LipschitzOnWith K.toNNReal f s := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq]
    refine (hf x hx y hy).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact Real.le_coe_toNNReal K
  exact h1.continuousOn

private lemma list_cont [TopologicalSpace ι] [DiscreteTopology ι] {A : ι → ℝ → Matrix (Fin d) (Fin d) ℝ} {K : ℝ} {s : Set ℝ}
    (hA : ∀ m : ι, ∀ T ∈ s, ∀ T' ∈ s, ∀ i j : Fin d, |A m T i j - A m T' i j| ≤ K * |T - T'|) :
    ContinuousOn (fun p : ι × ℝ => A p.1 p.2) (univ ×ˢ s) := by
  rw [continuousOn_prod_of_discrete_left]
  intro m
  have hs : {b : ℝ | (m, b) ∈ (univ : Set ι) ×ˢ s} = s := by
    ext b
    simp
  rw [hs]
  change ContinuousOn (fun T : ℝ => A m T) s
  have h1 : ∀ i j : Fin d, ContinuousOn (fun T : ℝ => A m T i j) s := fun i j =>
    lip_cont fun x hx y hy => hA m x hx y hy i j
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_matrix fun i j => continuousOn_iff_continuous_domRestrict.1 (h1 i j)

private lemma phys (h : LipschitzList mat Tmin Tmax c0) (m : ι) {T : ℝ} (hT : T ∈ Icc Tmin Tmax) : (mat m T).IsPhysical T := by
  have hT0 : 0 < T := h.pos.trans_le hT.1
  refine ⟨?_, ?_, ?_⟩
  · intro J hJ
    have h1 := h.strict m T hT J 0
    have e : (mat m T).M T 1 J 0 = J ⬝ᵥ (mat m T).rho *ᵥ J := by
      simp [Coeffs.M, Coeffs.E]
    have h2 : 0 < J ⬝ᵥ J := lt_of_le_of_ne (nn J) fun h0 => hJ (dotProduct_self_eq_zero.1 h0.symm)
    rw [e, dotProduct_zero, add_zero] at h1
    exact (mul_pos h.c0_pos h2).trans_le h1
  · intro g hg
    have h1 := h.strict m T hT 0 g
    have e : (mat m T).M T 1 0 g = (g ⬝ᵥ (mat m T).kappa *ᵥ g) / T := by
      simp [Coeffs.M, Coeffs.q, dotProduct_comm]
    have h2 : 0 < g ⬝ᵥ g := lt_of_le_of_ne (nn g) fun h0 => hg (dotProduct_self_eq_zero.1 h0.symm)
    rw [e, dotProduct_zero, zero_add] at h1
    have h3 := (mul_pos h.c0_pos h2).trans_le h1
    have h4 := mul_pos h3 hT0
    rwa [div_mul_cancel₀ _ hT0.ne'] at h4
  · intro J g
    have h1 := h.strict m T hT J g
    have h2 : 0 ≤ c0 * (J ⬝ᵥ J + g ⬝ᵥ g) := mul_nonneg h.c0_pos.le (add_nonneg (nn J) (nn g))
    unfold Coeffs.M at h1
    linarith

/-- A finite list with Lipschitz matrices and the strict second law satisfies the assumptions of Lemma 1. -/
theorem LipschitzList.compactList [TopologicalSpace ι] [DiscreteTopology ι] (h : LipschitzList mat Tmin Tmax c0) : CompactList mat Tmin Tmax := by
  obtain ⟨A, K, -, -, -, hl⟩ := entries h
  exact
    { pos := h.pos
      le := h.le
      cont_rho := list_cont (A := fun m T => (mat m T).rho) fun m T hT T' hT' i j => (hl m T hT T' hT' i j).1
      cont_S := list_cont (A := fun m T => (mat m T).S) fun m T hT T' hT' i j => (hl m T hT T' hT' i j).2.1
      cont_Pi := list_cont (A := fun m T => (mat m T).Pi) fun m T hT T' hT' i j => (hl m T hT T' hT' i j).2.2.1
      cont_kappa := list_cont (A := fun m T => (mat m T).kappa) fun m T hT T' hT' i j => (hl m T hT T' hT' i j).2.2.2
      physical := fun m T hT => phys h m hT }

private lemma ival (h : LipschitzList mat Tmin Tmax c0) {T : ℝ} (hT : T ∈ Icc Tmin Tmax) :
    (∀ r : ℝ, AdmissibleRatio mat T r ↔ aLow mat T ≤ r ∧ ENNReal.ofReal r ≤ bHigh mat T) ∧
      0 ≤ aLow mat T ∧ aLow mat T ≤ 1 ∧ 1 ≤ bHigh mat T := by
  letI : TopologicalSpace ι := ⊥
  haveI : DiscreteTopology ι := ⟨rfl⟩
  exact prove_interval h.compactList hT

/-- The numbers `λ` are bounded by a constant times `1 + r`. -/
theorem prove_regular_bound [NeZero d] (h : LipschitzList mat Tmin Tmax c0) :
    ∃ C : ℝ, 0 < C ∧ ∀ T ∈ Icc Tmin Tmax, ∀ p ∈ admissiblePairs mat T, |p.2| ≤ C * (1 + p.1) := by
  obtain ⟨C, L, hC, -, hb, -⟩ := key h
  refine ⟨2 * C, by linarith, ?_⟩
  rintro T hT ⟨r, lam⟩ ⟨hr, hadm⟩
  change 0 ≤ r at hr
  change Admissible mat T r lam at hadm
  change |lam| ≤ 2 * C * (1 + r)
  obtain ⟨m⟩ := (inferInstance : Nonempty ι)
  let i : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin d → ℝ, g ⬝ᵥ g = 1 := ⟨Pi.single i 1, by rw [single_dotProduct, Pi.single_eq_same, one_mul]⟩
  have a1 := hadm m g g
  have a2 := hadm m (-g) g
  obtain ⟨b1, b2⟩ := hb m T hT g g
  obtain ⟨b3, b4⟩ := hb m T hT (-g) g
  unfold Coeffs.M at a1 a2
  rw [neg_dotProduct_neg, hg] at b3 b4
  rw [hg] at a1 b1 b2
  have hng : -g ⬝ᵥ g = -1 := by rw [neg_dotProduct, hg]
  rw [hng] at a2
  have c1 := mul_le_mul_of_nonneg_left (abs_le.1 b1).2 hr
  have c3 := mul_le_mul_of_nonneg_left (abs_le.1 b3).2 hr
  have c2 := (abs_le.1 b2).2
  have c4 := (abs_le.1 b4).2
  rw [abs_le]
  constructor <;> nlinarith

private lemma shift_real {r s lam Q N Q' N' D n c L W δ : ℝ} (hr : 0 ≤ r) (hrW : r ≤ W) (hW : 1 ≤ W) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hn : 0 ≤ n) (hadm : 0 ≤ r * Q + N + lam * D) (hst : c * n ≤ 1 * Q + N) (hQ : |Q - Q'| ≤ L * δ * n)
    (hN : |N - N'| ≤ L * δ * n) (hs : (W + 1) * L * δ ≤ s * c) :
    0 ≤ ((1 - s) * r + s * 1) * Q' + N' + ((1 - s) * lam + s * 0) * D := by
  have r0 : 0 ≤ (1 - s) * r + s * 1 := add_nonneg (mul_nonneg (by linarith) hr) (by linarith)
  have r1 : (1 - s) * r + s * 1 ≤ W := by
    nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hrW), mul_nonneg hs0 (sub_nonneg.2 hW)]
  have hz : 0 ≤ L * δ * n := (abs_nonneg _).trans hQ
  have e1 := mul_nonneg (sub_nonneg.2 hs1) hadm
  have e2 := mul_le_mul_of_nonneg_left hst hs0
  have e3 := mul_le_mul_of_nonneg_left (abs_le.1 hQ).2 r0
  have e4 := mul_le_mul_of_nonneg_right r1 hz
  have e5 := (abs_le.1 hN).2
  have e6 := mul_le_mul_of_nonneg_right hs hn
  linarith

/-- Part (ii) for the pairs with `r ≤ B`: moving a pair a little towards `(1, 0)` makes it admissible at the neighbouring temperatures. -/
theorem prove_regular_shift [NeZero d] (h : LipschitzList mat Tmin Tmax c0) (B : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax, ∀ p ∈ admissiblePairs mat T, p.1 ≤ B →
      ∀ s : ℝ, L * |T - T'| / c0 ≤ s → s ≤ 1 → ((1 - s) * p.1 + s * 1, (1 - s) * p.2 + s * 0) ∈ admissiblePairs mat T' := by
  obtain ⟨C, L, -, hL, -, hl⟩ := key h
  have hW : 1 ≤ max B 1 := le_max_right _ _
  have hL2 : 0 < (max B 1 + 1) * L := mul_pos (by linarith) hL
  refine ⟨(max B 1 + 1) * L, hL2, ?_⟩
  rintro T hT T' hT' ⟨r, lam⟩ ⟨hr, hadm⟩ hrB s hs hs1
  change 0 ≤ r at hr
  change Admissible mat T r lam at hadm
  change r ≤ B at hrB
  have hs0 : 0 ≤ s := (div_nonneg (mul_nonneg hL2.le (abs_nonneg _)) h.c0_pos.le).trans hs
  rw [div_le_iff₀ h.c0_pos] at hs
  change 0 ≤ (1 - s) * r + s * 1 ∧ Admissible mat T' ((1 - s) * r + s * 1) ((1 - s) * lam + s * 0)
  refine ⟨add_nonneg (mul_nonneg (by linarith) hr) (by linarith), ?_⟩
  intro m J g
  have h1 := hadm m J g
  have h2 := h.strict m T hT J g
  obtain ⟨h3, h4⟩ := hl m T hT T' hT' J g
  unfold Coeffs.M at h1 h2 ⊢
  exact shift_real hr (hrB.trans (le_max_left _ _)) hW hs0 hs1 (add_nonneg (nn J) (nn g)) h1 h2 h3 h4 hs

/-- Ratios near `1` are admissible with `λ = 0`. -/
private lemma near_one (h : LipschitzList mat Tmin Tmax c0) : ∃ η : ℝ, 0 < η ∧ ∀ T ∈ Icc Tmin Tmax,
    AdmissibleRatio mat T (1 - η) ∧ AdmissibleRatio mat T (1 + η) := by
  obtain ⟨C, L, hC, -, hb, -⟩ := key h
  have hη : 0 < min 1 (c0 / C) := lt_min one_pos (div_pos h.c0_pos hC)
  have h1 : min 1 (c0 / C) ≤ 1 := min_le_left _ _
  have h2 : min 1 (c0 / C) * C ≤ c0 := (le_div_iff₀ hC).1 (min_le_right _ _)
  generalize min 1 (c0 / C) = η at hη h1 h2
  refine ⟨η, hη, fun T hT => ⟨⟨by linarith, 0, ?_⟩, ⟨by linarith, 0, ?_⟩⟩⟩
  all_goals
    intro m J g
    have a1 := h.strict m T hT J g
    have a2 := abs_le.1 (hb m T hT J g).1
    have hn : 0 ≤ J ⬝ᵥ J + g ⬝ᵥ g := add_nonneg (nn J) (nn g)
    unfold Coeffs.M at a1 ⊢
    have a3 := mul_le_mul_of_nonneg_left a2.1 hη.le
    have a4 := mul_le_mul_of_nonneg_left a2.2 hη.le
    have a5 := mul_le_mul_of_nonneg_right h2 hn
    linarith

private lemma aLow_le {T r : ℝ} (hr : AdmissibleRatio mat T r) : aLow mat T ≤ r :=
  csInf_le ⟨0, fun _ hx => hx.1⟩ hr

private lemma le_bHigh {T r : ℝ} (hr : AdmissibleRatio mat T r) : ENNReal.ofReal r ≤ bHigh mat T :=
  le_iSup₂ (f := fun (r : ℝ) (_ : AdmissibleRatio mat T r) => ENNReal.ofReal r) r hr

private lemma two_sided {f : ℝ → ℝ} {K : ℝ} {s : Set ℝ} (hf : ∀ x ∈ s, ∀ y ∈ s, f y ≤ f x + K * |x - y|) :
    ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ K * |x - y| := by
  intro x hx y hy
  have h1 := hf x hx y hy
  have h2 := hf y hy x hx
  rw [abs_sub_comm y x] at h2
  rw [abs_le]
  constructor <;> linarith

/-- `a < 1`, and `a` is Lipschitz. This needs no bound for `b`. -/
theorem prove_regular_low [NeZero d] (h : LipschitzList mat Tmin Tmax c0) :
    (∀ T ∈ Icc Tmin Tmax, aLow mat T < 1) ∧
      ∃ K : ℝ, ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax, |aLow mat T - aLow mat T'| ≤ K * |T - T'| := by
  constructor
  · intro T hT
    obtain ⟨η, hη, hn⟩ := near_one h
    exact (aLow_le (hn T hT).1).trans_lt (by linarith)
  · obtain ⟨L, hL, hs⟩ := prove_regular_shift h 1
    refine ⟨L / c0, two_sided (f := aLow mat) ?_⟩
    intro T hT T' hT'
    obtain ⟨i1, i2, i3, i4⟩ := ival h hT
    obtain ⟨-, -, j3, -⟩ := ival h hT'
    have e : L * |T - T'| / c0 = L / c0 * |T - T'| := by ring
    have hs0 : 0 ≤ L * |T - T'| / c0 := div_nonneg (mul_nonneg hL.le (abs_nonneg _)) h.c0_pos.le
    rw [← e]
    rcases le_total (L * |T - T'| / c0) 1 with h1 | h1
    · have ha : AdmissibleRatio mat T (aLow mat T) := by
        refine (i1 _).2 ⟨le_rfl, le_trans ?_ i4⟩
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal i3
      obtain ⟨h0, lam, hlam⟩ := ha
      have h2 := hs T hT T' hT' (aLow mat T, lam) ⟨h0, hlam⟩ i3 _ le_rfl h1
      have h3 : AdmissibleRatio mat T' ((1 - L * |T - T'| / c0) * aLow mat T + L * |T - T'| / c0 * 1) := ⟨h2.1, _, h2.2⟩
      have h4 := aLow_le h3
      have h5 := mul_nonneg hs0 i2
      linarith
    · linarith

/-- `1 < b`, and `b` is Lipschitz if it is bounded. -/
theorem prove_regular_high [NeZero d] (h : LipschitzList mat Tmin Tmax c0) :
    (∀ T ∈ Icc Tmin Tmax, 1 < bHigh mat T) ∧ (HighBounded mat (Icc Tmin Tmax) →
      ∃ K : ℝ, ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax, |(bHigh mat T).toReal - (bHigh mat T').toReal| ≤ K * |T - T'|) := by
  constructor
  · intro T hT
    obtain ⟨η, hη, hn⟩ := near_one h
    exact (ENNReal.one_lt_ofReal.2 (by linarith)).trans_le (le_bHigh (hn T hT).2)
  · rintro ⟨B0, hB0⟩
    obtain ⟨B, hB, hBB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ T ∈ Icc Tmin Tmax, bHigh mat T ≤ ENNReal.ofReal B :=
      ⟨max B0 0, le_max_right _ _, fun T hT => (hB0 T hT).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
    have fin : ∀ T ∈ Icc Tmin Tmax, bHigh mat T ≠ ⊤ := fun T hT => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hBB T hT)
    have ub : ∀ T ∈ Icc Tmin Tmax, (bHigh mat T).toReal ≤ B := fun T hT => ENNReal.toReal_le_of_le_ofReal hB (hBB T hT)
    obtain ⟨L, hL, hs⟩ := prove_regular_shift h B
    refine ⟨B * (L / c0), ?_⟩
    have main : ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax,
        (bHigh mat T).toReal ≤ (bHigh mat T').toReal + B * (L / c0) * |T - T'| := by
      intro T hT T' hT'
      obtain ⟨i1, i2, i3, i4⟩ := ival h hT
      have u := ub T hT
      have e : B * (L / c0) * |T - T'| = B * (L * |T - T'| / c0) := by ring
      have hs0 : 0 ≤ L * |T - T'| / c0 := div_nonneg (mul_nonneg hL.le (abs_nonneg _)) h.c0_pos.le
      rw [e]
      rcases le_total (L * |T - T'| / c0) 1 with h1 | h1
      · have one_le : 1 ≤ (bHigh mat T).toReal := by
          rw [← ENNReal.ofReal_le_iff_le_toReal (fin T hT), ENNReal.ofReal_one]
          exact i4
        have ha : AdmissibleRatio mat T (bHigh mat T).toReal :=
          (i1 _).2 ⟨i3.trans one_le, (ENNReal.ofReal_toReal (fin T hT)).le⟩
        obtain ⟨h0, lam, hlam⟩ := ha
        have h2 := hs T hT T' hT' ((bHigh mat T).toReal, lam) ⟨h0, hlam⟩ u _ le_rfl h1
        have h3 : AdmissibleRatio mat T' ((1 - L * |T - T'| / c0) * (bHigh mat T).toReal + L * |T - T'| / c0 * 1) :=
          ⟨h2.1, _, h2.2⟩
        have h4 := (ENNReal.ofReal_le_iff_le_toReal (fin T' hT')).1 (le_bHigh h3)
        have h5 := mul_le_mul_of_nonneg_left u hs0
        linarith
      · have h6 := mul_le_mul_of_nonneg_left h1 hB
        have h7 : 0 ≤ (bHigh mat T').toReal := ENNReal.toReal_nonneg
        linarith
    refine two_sided (f := fun T => (bHigh mat T).toReal) ?_
    intro T hT T' hT'
    have h8 := main T' hT' T hT
    rw [abs_sub_comm T' T] at h8
    exact h8

end MaterialSecondLaw
