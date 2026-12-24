/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Defs.Main

/-! # Lemma 4: Seebeck and Nernst effect together in planar devices -/

@[expose] public section

noncomputable section

open Matrix Set

namespace MaterialSecondLaw

variable {ι : Type*}

/-- The matrix `p 1 + s rot`. -/
private def pm (p s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := p • (1 : Matrix (Fin 2) (Fin 2) ℝ) + s • rot

private theorem dot_two (a b : Fin 2 → ℝ) : a ⬝ᵥ b = a 0 * b 0 + a 1 * b 1 := by
  simp only [dotProduct, Fin.sum_univ_two]

private theorem pm00 (p s : ℝ) : pm p s 0 0 = p := by simp [pm, rot]

private theorem pm01 (p s : ℝ) : pm p s 0 1 = -s := by simp [pm, rot]

private theorem pm10 (p s : ℝ) : pm p s 1 0 = s := by simp [pm, rot]

private theorem pm11 (p s : ℝ) : pm p s 1 1 = p := by simp [pm, rot]

private theorem pm_vec0 (p s : ℝ) (v : Fin 2 → ℝ) : (pm p s *ᵥ v) 0 = p * v 0 - s * v 1 := by
  have h : (pm p s *ᵥ v) 0 = pm p s 0 ⬝ᵥ v := rfl
  rw [h, dot_two, pm00, pm01]
  ring

private theorem pm_vec1 (p s : ℝ) (v : Fin 2 → ℝ) : (pm p s *ᵥ v) 1 = p * v 1 + s * v 0 := by
  have h : (pm p s *ᵥ v) 1 = pm p s 1 ⬝ᵥ v := rfl
  rw [h, dot_two, pm10, pm11]
  ring

private theorem smul_pm (T p s : ℝ) : T • pm p s = pm (T * p) (T * s) := by
  unfold pm
  rw [smul_add, smul_smul, smul_smul]

private theorem planar_E0 (T rho hall S N kappa leduc : ℝ) (J g : Fin 2 → ℝ) :
    (planar T rho hall S N kappa leduc).E J g 0 = rho * J 0 - hall * J 1 - (S * g 0 - N * g 1) := by
  have h : (planar T rho hall S N kappa leduc).E J g 0 = (pm rho hall *ᵥ J) 0 - (pm S N *ᵥ g) 0 := rfl
  rw [h, pm_vec0, pm_vec0]

private theorem planar_E1 (T rho hall S N kappa leduc : ℝ) (J g : Fin 2 → ℝ) :
    (planar T rho hall S N kappa leduc).E J g 1 = rho * J 1 + hall * J 0 - (S * g 1 + N * g 0) := by
  have h : (planar T rho hall S N kappa leduc).E J g 1 = (pm rho hall *ᵥ J) 1 - (pm S N *ᵥ g) 1 := rfl
  rw [h, pm_vec1, pm_vec1]

private theorem planar_q0 (T rho hall S N kappa leduc : ℝ) (J g : Fin 2 → ℝ) :
    (planar T rho hall S N kappa leduc).q J g 0 =
      T * (S * J 0 - N * J 1) + (kappa * g 0 - leduc * g 1) := by
  have h : (planar T rho hall S N kappa leduc).q J g 0 =
      ((T • pm S N) *ᵥ J) 0 + (pm kappa leduc *ᵥ g) 0 := rfl
  rw [h, smul_pm, pm_vec0, pm_vec0]
  ring

private theorem planar_q1 (T rho hall S N kappa leduc : ℝ) (J g : Fin 2 → ℝ) :
    (planar T rho hall S N kappa leduc).q J g 1 =
      T * (S * J 1 + N * J 0) + (kappa * g 1 + leduc * g 0) := by
  have h : (planar T rho hall S N kappa leduc).q J g 1 =
      ((T • pm S N) *ᵥ J) 1 + (pm kappa leduc *ᵥ g) 1 := rfl
  rw [h, smul_pm, pm_vec1, pm_vec1]
  ring

/-- The form `M_r + λ J · g` in coordinates. -/
private theorem planar_M {T : ℝ} (hT : 0 < T) (rho hall S N kappa leduc r lam : ℝ) (J g : Fin 2 → ℝ) :
    (planar T rho hall S N kappa leduc).M T r J g + lam * (J ⬝ᵥ g) =
      rho * (J 0 ^ 2 + J 1 ^ 2) + r * kappa / T * (g 0 ^ 2 + g 1 ^ 2) +
        ((r - 1) * S + lam) * (J 0 * g 0 + J 1 * g 1) + (r + 1) * N * (J 0 * g 1 - J 1 * g 0) := by
  have hT' : T ≠ 0 := hT.ne'
  unfold Coeffs.M
  rw [dot_two, dot_two, dot_two, planar_E0, planar_E1, planar_q0, planar_q1]
  field_simp
  ring

private theorem e0_ne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
  intro h
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (congrFun h 0)

private theorem pm_form (p s : ℝ) : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (pm p s *ᵥ ![1, 0]) = p := by
  have a0 : (![1, 0] : Fin 2 → ℝ) 0 = 1 := rfl
  have a1 : (![1, 0] : Fin 2 → ℝ) 1 = 0 := rfl
  rw [dot_two, pm_vec0, pm_vec1, a0, a1]
  ring

private theorem planar_rho_pos {T rho hall S N kappa leduc : ℝ}
    (h : (planar T rho hall S N kappa leduc).IsPhysical T) : 0 < rho := by
  have h1 : 0 < (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (pm rho hall *ᵥ ![1, 0]) := h.rho_pos ![1, 0] e0_ne
  rwa [pm_form] at h1

private theorem planar_kappa_pos {T rho hall S N kappa leduc : ℝ}
    (h : (planar T rho hall S N kappa leduc).IsPhysical T) : 0 < kappa := by
  have h1 : 0 < (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (pm kappa leduc *ᵥ ![1, 0]) := h.kappa_pos ![1, 0] e0_ne
  rwa [pm_form] at h1

/-- When the form `p |J|² + k |g|² + J · (u + v rot) g` is never negative. -/
private theorem form_iff {p k u v : ℝ} (hp : 0 < p) :
    (∀ a b c d : ℝ, 0 ≤ p * (a ^ 2 + b ^ 2) + k * (c ^ 2 + d ^ 2) + u * (a * c + b * d) + v * (a * d - b * c)) ↔
      u ^ 2 + v ^ 2 ≤ 4 * p * k := by
  constructor
  · intro h
    have h1 := h (-u) v (2 * p) 0
    have h2 : p * ((-u) ^ 2 + v ^ 2) + k * ((2 * p) ^ 2 + 0 ^ 2) + u * (-u * (2 * p) + v * 0) +
        v * (-u * 0 - v * (2 * p)) = p * (4 * p * k - (u ^ 2 + v ^ 2)) := by ring
    rw [h2] at h1
    have h3 : 0 ≤ 4 * p * k - (u ^ 2 + v ^ 2) := nonneg_of_mul_nonneg_right h1 hp
    linarith
  · intro h a b c d
    have h1 : 0 ≤ (4 * p * k - (u ^ 2 + v ^ 2)) * (c ^ 2 + d ^ 2) :=
      mul_nonneg (by linarith) (by positivity)
    have h2 : 0 ≤ (2 * p * a + u * c + v * d) ^ 2 + (2 * p * b + u * d - v * c) ^ 2 := by positivity
    have h3 : 0 ≤ (4 * p) *
        (p * (a ^ 2 + b ^ 2) + k * (c ^ 2 + d ^ 2) + u * (a * c + b * d) + v * (a * d - b * c)) := by
      have h4 : (4 * p) *
          (p * (a ^ 2 + b ^ 2) + k * (c ^ 2 + d ^ 2) + u * (a * c + b * d) + v * (a * d - b * c)) =
          (2 * p * a + u * c + v * d) ^ 2 + (2 * p * b + u * d - v * c) ^ 2 +
            (4 * p * k - (u ^ 2 + v ^ 2)) * (c ^ 2 + d ^ 2) := by ring
      rw [h4]
      exact add_nonneg h2 h1
    exact nonneg_of_mul_nonneg_right h3 (by positivity)

/-- One planar entry: the pair `(r, λ)` is admissible if and only if a quadratic inequality holds. -/
private theorem planar_iff {T : ℝ} (hT : 0 < T) {rho : ℝ} (hrho : 0 < rho) (hall S N kappa leduc r lam : ℝ) :
    (∀ J g : Fin 2 → ℝ, 0 ≤ (planar T rho hall S N kappa leduc).M T r J g + lam * (J ⬝ᵥ g)) ↔
      ((r - 1) * S + lam) ^ 2 + ((r + 1) * N) ^ 2 ≤ 4 * rho * (r * kappa / T) := by
  rw [← form_iff hrho]
  constructor
  · intro h a b c d
    have h1 := h ![a, b] ![c, d]
    rw [planar_M hT] at h1
    exact h1
  · intro h J g
    rw [planar_M hT]
    exact h (J 0) (J 1) (g 0) (g 1)

/-- Multiplication of the inequality with `T / (ρ κ)`. -/
private theorem scale_iff {T rho kappa : ℝ} (hT : 0 < T) (hrho : 0 < rho) (hkappa : 0 < kappa) (S N r sigma : ℝ) :
    (r - 1) ^ 2 * ((S - sigma) ^ 2 * T / (rho * kappa)) + (r + 1) ^ 2 * (N ^ 2 * T / (rho * kappa)) ≤ 4 * r ↔
      ((r - 1) * (S - sigma)) ^ 2 + ((r + 1) * N) ^ 2 ≤ 4 * rho * (r * kappa / T) := by
  have hT' : T ≠ 0 := hT.ne'
  have hrho' : rho ≠ 0 := hrho.ne'
  have hkappa' : kappa ≠ 0 := hkappa.ne'
  have hc : 0 < T / (rho * kappa) := by positivity
  have h1 : (r - 1) ^ 2 * ((S - sigma) ^ 2 * T / (rho * kappa)) + (r + 1) ^ 2 * (N ^ 2 * T / (rho * kappa)) =
      (((r - 1) * (S - sigma)) ^ 2 + ((r + 1) * N) ^ 2) * (T / (rho * kappa)) := by ring
  have h2 : 4 * r = 4 * rho * (r * kappa / T) * (T / (rho * kappa)) := by
    field_simp
  rw [h1, h2]
  constructor
  · intro h
    exact le_of_mul_le_mul_right h hc
  · intro h
    exact mul_le_mul_of_nonneg_right h hc.le

/-- The second law of a planar entry requires `y = N² T / (ρ κ) ≤ 1`. -/
theorem prove_nernst_second_law {T rho hall S N kappa leduc : ℝ} (hT : 0 < T)
    (h : (planar T rho hall S N kappa leduc).IsPhysical T) : N ^ 2 * T / (rho * kappa) ≤ 1 := by
  have hrho := planar_rho_pos h
  have hkappa := planar_kappa_pos h
  have h1 : ∀ J g : Fin 2 → ℝ, 0 ≤ (planar T rho hall S N kappa leduc).M T 1 J g + 0 * (J ⬝ᵥ g) := by
    intro J g
    have h2 := h.second_law J g
    unfold Coeffs.M
    linarith
  have h3 := (planar_iff hT hrho hall S N kappa leduc 1 0).1 h1
  have h4 : (((1 : ℝ) - 1) * (S - 0)) ^ 2 + (((1 : ℝ) + 1) * N) ^ 2 ≤ 4 * rho * (1 * kappa / T) := by
    have e : (((1 : ℝ) - 1) * (S - 0)) ^ 2 + (((1 : ℝ) + 1) * N) ^ 2 =
        (((1 : ℝ) - 1) * S + 0) ^ 2 + (((1 : ℝ) + 1) * N) ^ 2 := by ring
    rw [e]
    exact h3
  have h5 := (scale_iff hT hrho hkappa S N 1 0).2 h4
  have h6 : ((1 : ℝ) - 1) ^ 2 * ((S - 0) ^ 2 * T / (rho * kappa)) +
      ((1 : ℝ) + 1) ^ 2 * (N ^ 2 * T / (rho * kappa)) = 4 * (N ^ 2 * T / (rho * kappa)) := by ring
  rw [h6] at h5
  linarith

/-- The ratio `r` is admissible for a list of planar entries if and only if there is a `σ` with `(r-1)² x + (r+1)² y ≤ 4 r` for all entries,
where `x = (S-σ)² T / (ρ κ)` and `y = N² T / (ρ κ)`. -/
theorem prove_nernst {T : ℝ} (hT : 0 < T) (rho hall S N kappa leduc : ι → ℝ)
    (h : ∀ m, (planar T (rho m) (hall m) (S m) (N m) (kappa m) (leduc m)).IsPhysical T) {r : ℝ} (hr : 0 ≤ r) :
    AdmissibleRatio (fun m _ => planar T (rho m) (hall m) (S m) (N m) (kappa m) (leduc m)) T r ↔
      ∃ sigma : ℝ, ∀ m, (r - 1) ^ 2 * ((S m - sigma) ^ 2 * T / (rho m * kappa m)) +
        (r + 1) ^ 2 * (N m ^ 2 * T / (rho m * kappa m)) ≤ 4 * r := by
  constructor
  · rintro ⟨_, lam, hl⟩
    have hq : ∀ m, ((r - 1) * S m + lam) ^ 2 + ((r + 1) * N m) ^ 2 ≤ 4 * rho m * (r * kappa m / T) := fun m =>
      (planar_iff hT (planar_rho_pos (h m)) (hall m) (S m) (N m) (kappa m) (leduc m) r lam).1 (hl m)
    by_cases h1 : r = 1
    · refine ⟨0, fun m => ?_⟩
      refine (scale_iff hT (planar_rho_pos (h m)) (planar_kappa_pos (h m)) (S m) (N m) r 0).2 ?_
      have h2 := hq m
      have h3 : ((r - 1) * (S m - 0)) ^ 2 = 0 := by rw [h1]; ring
      have h4 : 0 ≤ ((r - 1) * S m + lam) ^ 2 := sq_nonneg _
      rw [h3]
      linarith
    · have h2 : 1 - r ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
      obtain ⟨sigma, h3⟩ : ∃ sigma : ℝ, (1 - r) * sigma = lam := ⟨lam / (1 - r), mul_div_cancel₀ lam h2⟩
      refine ⟨sigma, fun m => ?_⟩
      refine (scale_iff hT (planar_rho_pos (h m)) (planar_kappa_pos (h m)) (S m) (N m) r sigma).2 ?_
      have h4 : (r - 1) * (S m - sigma) = (r - 1) * S m + lam := by
        linear_combination h3
      rw [h4]
      exact hq m
  · rintro ⟨sigma, hs⟩
    refine ⟨hr, (1 - r) * sigma, fun m => ?_⟩
    refine (planar_iff hT (planar_rho_pos (h m)) (hall m) (S m) (N m) (kappa m) (leduc m) r ((1 - r) * sigma)).2 ?_
    have h1 := (scale_iff hT (planar_rho_pos (h m)) (planar_kappa_pos (h m)) (S m) (N m) r sigma).1 (hs m)
    have h2 : (r - 1) * S m + (1 - r) * sigma = (r - 1) * (S m - sigma) := by ring
    rw [h2]
    exact h1

private theorem root_low {a b r : ℝ} (hb : 0 < b) (hab : b ≤ a)
    (h : (a * r - b) * (b * r - a) ≤ 0) : b / a ≤ r := by
  have ha : 0 < a := lt_of_lt_of_le hb hab
  rw [div_le_iff₀ ha]
  by_contra hc
  have h1 : a * r < b := by linarith [not_le.1 hc]
  have h2 : b * r < a := by
    have h3 : a * (b * r) < a * a := by
      have h4 : b * (a * r) < b * b := mul_lt_mul_of_pos_left h1 hb
      have h5 : b * b ≤ a * a := mul_le_mul hab hab hb.le ha.le
      linarith
    exact lt_of_mul_lt_mul_left h3 ha.le
  have h6 : 0 < (b - a * r) * (a - b * r) := mul_pos (by linarith) (by linarith)
  linarith

private theorem root_high {a b r : ℝ} (hb : 0 < b) (hab : b ≤ a)
    (h : (a * r - b) * (b * r - a) ≤ 0) : r ≤ a / b := by
  have ha : 0 < a := lt_of_lt_of_le hb hab
  rw [le_div_iff₀ hb]
  by_contra hc
  have h1 : a < b * r := by linarith [not_le.1 hc]
  have h2 : b < a * r := by
    have h3 : b * b < b * (a * r) := by
      have h4 : a * a < a * (b * r) := mul_lt_mul_of_pos_left h1 ha
      have h5 : b * b ≤ a * a := mul_le_mul hab hab hb.le ha.le
      linarith
    exact lt_of_mul_lt_mul_left h3 hb.le
  have h6 : 0 < (a * r - b) * (b * r - a) := mul_pos (by linarith) (by linarith)
  linarith

private theorem roots_aux {x y s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hs2 : s ^ 2 = 1 + x) (ht2 : t ^ 2 = 1 - y)
    (hxy : 0 < x + y) :
    IsLeast {r : ℝ | (r - 1) ^ 2 * x + (r + 1) ^ 2 * y ≤ 4 * r} ((s - t) / (s + t)) ∧
      IsGreatest {r : ℝ | (r - 1) ^ 2 * x + (r + 1) ^ 2 * y ≤ 4 * r} ((s - t) / (s + t))⁻¹ := by
  have hst : t < s := by
    by_contra hc
    have h1 : s * s ≤ t * t := mul_le_mul (not_lt.1 hc) (not_lt.1 hc) hs ht
    linarith
  have hb : 0 < s - t := by linarith
  have hab : s - t ≤ s + t := by linarith
  have ha : 0 < s + t := by linarith
  have key : ∀ r : ℝ, (r - 1) ^ 2 * x + (r + 1) ^ 2 * y ≤ 4 * r ↔
      ((s + t) * r - (s - t)) * ((s - t) * r - (s + t)) ≤ 0 := by
    intro r
    have h1 : ((s + t) * r - (s - t)) * ((s - t) * r - (s + t)) =
        (r - 1) ^ 2 * x + (r + 1) ^ 2 * y - 4 * r := by
      linear_combination (r - 1) ^ 2 * hs2 - (r + 1) ^ 2 * ht2
    rw [h1]
    exact sub_nonpos.symm
  rw [inv_div]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine (key _).2 ?_
    rw [mul_div_cancel₀ (s - t) ha.ne', sub_self, zero_mul]
  · intro r hr
    exact root_low hb hab ((key r).1 hr)
  · refine (key _).2 ?_
    rw [mul_div_cancel₀ (s + t) hb.ne', sub_self, mul_zero]
  · intro r hr
    exact root_high hb hab ((key r).1 hr)

/-- For one entry with given `x + y > 0` the smallest and the largest ratio with `(r-1)² x + (r+1)² y ≤ 4 r` are
`(√(1+x) - √(1-y)) / (√(1+x) + √(1-y))` and its reciprocal. -/
theorem prove_nernst_roots {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hxy : 0 < x + y) :
    IsLeast {r : ℝ | (r - 1) ^ 2 * x + (r + 1) ^ 2 * y ≤ 4 * r} ((√(1 + x) - √(1 - y)) / (√(1 + x) + √(1 - y))) ∧
      IsGreatest {r : ℝ | (r - 1) ^ 2 * x + (r + 1) ^ 2 * y ≤ 4 * r} ((√(1 + x) - √(1 - y)) / (√(1 + x) + √(1 - y)))⁻¹ := by
  have h1 : 0 ≤ 1 + x := by linarith
  have h2 : 0 ≤ 1 - y := by linarith
  exact roots_aux (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sq_sqrt h1) (Real.sq_sqrt h2) hxy

end MaterialSecondLaw
