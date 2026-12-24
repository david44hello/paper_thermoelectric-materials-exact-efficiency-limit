/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.Stage
public import MaterialSecondLaw.Proofs.StageCore
public import MaterialSecondLaw.Proofs.Merit
public import MaterialSecondLaw.Proofs.Weight

/-! # Proposition 1: cascades of one couple come close to the limit at the rate `1 / k²` -/

@[expose] public section

noncomputable section

open Matrix Set

namespace MaterialSecondLaw

variable {ι : Type*} [Finite ι] [Nonempty ι] {mat : ι → ℝ → Coeffs 3} {c0 : ℝ}

section
variable {a b c K : ℝ} {f g : ℝ → ℝ}
private def LB (a b : ℝ) (f : ℝ → ℝ) : Prop :=
 ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ K * |x - y|
private lemma LB.of (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ K * |x - y|) : LB a b f :=
 ⟨|K|, abs_nonneg K, fun x hx y hy =>
  (h x hx y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _))⟩
private lemma LB.bd (hf : LB a b f) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc a b, |f x| ≤ K := by
 obtain ⟨K, hK, h⟩ := hf
 refine ⟨|f a| + K * |b - a|, by positivity, fun x hx => ?_⟩
 have h1 := h x hx a ⟨le_rfl, hx.1.trans hx.2⟩
 have h2 : |x - a| ≤ |b - a| := abs_le_abs (by linarith [hx.2]) (by linarith [hx.1, hx.2])
 linarith [abs_sub_abs_le_abs_sub (f x) (f a), mul_le_mul_of_nonneg_left h2 hK]
private lemma LB.const : LB a b fun _ => c := ⟨0, le_rfl, fun x _ y _ => by simp⟩
private lemma LB.congr (hf : LB a b f) (e : ∀ x, f x = g x) : LB a b g := by
 obtain rfl : f = g := funext e
 exact hf
private lemma LB.lin (hf : LB a b f) (hg : LB a b g) : LB a b fun x => f x + c * g x := by
 obtain ⟨K, hK, h⟩ := hf
 obtain ⟨L, hL, h'⟩ := hg
 refine ⟨K + |c| * L, by positivity, fun x hx y hy => ?_⟩
 show |f x + c * g x - (f y + c * g y)| ≤ _
 have e : f x + c * g x - (f y + c * g y) = (f x - f y) + c * (g x - g y) := by ring
 have h1 := abs_add_le (f x - f y) (c * (g x - g y))
 rw [abs_mul] at h1
 rw [e]
 linarith [h x hx y hy, mul_le_mul_of_nonneg_left (h' x hx y hy) (abs_nonneg c)]
private lemma LB.mul (hf : LB a b f) (hg : LB a b g) : LB a b fun x => f x * g x := by
 obtain ⟨M, hM, h1⟩ := hf.bd
 obtain ⟨N, hN, h2⟩ := hg.bd
 obtain ⟨K, hK, h⟩ := hf
 obtain ⟨L, hL, h'⟩ := hg
 refine ⟨M * L + N * K, by positivity, fun x hx y hy => ?_⟩
 show |f x * g x - f y * g y| ≤ _
 have e : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
 have h3 := abs_add_le (f x * (g x - g y)) (g y * (f x - f y))
 rw [abs_mul, abs_mul] at h3
 rw [e]
 linarith [mul_le_mul (h1 x hx) (h' x hx y hy) (abs_nonneg _) hM, mul_le_mul (h2 y hy) (h x hx y hy) (abs_nonneg _) hN]
private lemma LB.comp {p : ℝ → ℝ} (hf : LB a b f) (hK : 0 ≤ K)
  (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |p (f x) - p (f y)| ≤ K * |f x - f y|) : LB a b fun x => p (f x) := by
 obtain ⟨L, hL, h'⟩ := hf
 exact ⟨K * L, by positivity, fun x hx y hy => (h x hx y hy).trans
  ((mul_le_mul_of_nonneg_left (h' x hx y hy) hK).trans_eq (mul_assoc _ _ _).symm)⟩
private lemma LB.div (hf : LB a b f) (hg : LB a b g) (hc : 0 < c) (h : ∀ x ∈ Icc a b, c ≤ g x) :
  LB a b fun x => f x / g x := by
 have h1 : LB a b fun x => (g x)⁻¹ := by
  refine hg.comp (p := fun x => x⁻¹) (K := c⁻¹ * c⁻¹) (by positivity) fun x hx y hy => ?_
  have hx0 := hc.trans_le (h x hx)
  have hy0 := hc.trans_le (h y hy)
  show |(g x)⁻¹ - (g y)⁻¹| ≤ _
  have e : (g x)⁻¹ - (g y)⁻¹ = (g x)⁻¹ * (g y)⁻¹ * (g y - g x) := by field_simp
  rw [e, abs_mul, abs_sub_comm (g y), abs_of_pos (mul_pos (inv_pos.2 hx0) (inv_pos.2 hy0))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (inv_anti₀ hc (h x hx)) (inv_anti₀ hc (h y hy))
   (inv_pos.2 hy0).le (inv_pos.2 hc).le) (abs_nonneg _)
 simpa only [div_eq_mul_inv] using hf.mul h1
private lemma LB.cont (hf : LB a b f) : ContinuousOn f (Icc a b) := by
 obtain ⟨K, hK, h⟩ := hf
 have hK1 : 0 < K + 1 := by linarith
 rw [Metric.continuousOn_iff]
 intro y hy ε hε
 refine ⟨ε / (K + 1), div_pos hε hK1, fun x hx hd => ?_⟩
 rw [Real.dist_eq] at hd ⊢
 linarith [(lt_div_iff₀ hK1).1 hd, h x hx y hy, abs_nonneg (x - y)]
end
section
variable {T T' : ℝ}
private lemma iso_M (T ρ S κ r : ℝ) (J g : Fin 3 → ℝ) : (Coeffs.isotropic 3 T ρ S κ).M T r J g =
  r * ((T * S * (J ⬝ᵥ g) + κ * (g ⬝ᵥ g)) / T) + (ρ * (J ⬝ᵥ J) - S * (J ⬝ᵥ g)) := by
 simp only [Coeffs.M, Coeffs.q, Coeffs.E, Coeffs.isotropic, Matrix.smul_mulVec, Matrix.one_mulVec, add_dotProduct,
  smul_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul]
private lemma iso_form {T ρ S κ r lam l : ℝ} (hT : 0 < T) (h1 : 2 * ρ * l = (1 - r) * S - lam)
  (h2 : ρ * l ^ 2 * T = r * κ) (J g : Fin 3 → ℝ) :
  (Coeffs.isotropic 3 T ρ S κ).M T r J g + lam * (J ⬝ᵥ g) = ρ * ((J - l • g) ⬝ᵥ (J - l • g)) := by
 rw [iso_M]
 simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
 rw [dotProduct_comm g J]
 have e : r * ((T * S * (J ⬝ᵥ g) + κ * (g ⬝ᵥ g)) / T) = r * S * (J ⬝ᵥ g) + ρ * l ^ 2 * (g ⬝ᵥ g) := by
  rw [mul_div_assoc', div_eq_iff hT.ne']
  linear_combination (-(g ⬝ᵥ g)) * h2
 rw [e]
 linear_combination (J ⬝ᵥ g) * h1
private lemma frame3 : ∃ e u v : Fin 3 → ℝ,
  e ⬝ᵥ e = 1 ∧ u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ e ⬝ᵥ u = 0 ∧ e ⬝ᵥ v = 0 ∧ u ⬝ᵥ v = 0 := by
 refine ⟨![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [dotProduct, Fin.sum_univ_succ]
private def lossInt (r lam : ℝ → ℝ) (T0 : ℝ) (b : Block mat T T') : ℝ :=
 ∫ z in (0 : ℝ)..1, wr r T0 (b.T z) *
  ((mat b.m (b.T z)).M (b.T z) (r (b.T z)) (b.J z) (-b.dT z • b.e) + lam (b.T z) * (b.J z ⬝ᵥ (-b.dT z • b.e)))
private lemma int_mem {f : ℝ → ℝ} {B : ℝ} (h : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ f z ∧ f z ≤ B) :
  0 ≤ (∫ z in (0 : ℝ)..1, f z) ∧ (∫ z in (0 : ℝ)..1, f z) ≤ B := by
 refine ⟨intervalIntegral.integral_nonneg zero_le_one fun z hz => (h z hz).1, ?_⟩
 have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := B) (f := f) fun z hz => by
  rw [uIoc_of_le zero_le_one] at hz
  have h2 := h z ⟨hz.1.le, hz.2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg h2.1]
  exact h2.2
 rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at h1
 exact (le_abs_self _).trans h1
private lemma leg {Tc Th k0 : ℝ} (h : LipschitzList mat Tc Th c0) {r lam ρ S κ l : ℝ → ℝ} {m : ι} (hk0 : 0 < k0)
  (hi : ∀ x ∈ Icc Tc Th, mat m x = Coeffs.isotropic 3 x (ρ x) (S x) (κ x))
  (hr : LB Tc Th r) (hρ : LB Tc Th ρ) (hκ : LB Tc Th κ) (hl : LB Tc Th l)
  (h0 : ∀ x ∈ Icc Tc Th, 0 ≤ ρ x ∧ k0 ≤ κ x ∧ 0 ≤ r x)
  (h1 : ∀ x ∈ Icc Tc Th, 2 * ρ x * l x = (1 - r x) * S x - lam x) (h2 : ∀ x ∈ Icc Tc Th, ρ x * l x ^ 2 * x = r x * κ x) :
  ∃ C : ℝ, 0 < C ∧ ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ T ∈ Icc Tc Th, ∀ T' ∈ Icc Tc Th, 0 < T - T' → T - T' ≤ δ0 → ∀ A : ℝ, 0 < A →
   ∃ b : Block mat T T', b.m = m ∧ b.IsLeg ∧ b.area * (b.J 0 ⬝ᵥ b.e) = (T - T') * (A * l T) ∧
    0 ≤ b.area * lossInt r lam T' b ∧ b.area * lossInt r lam T' b ≤ C * A * (T - T') ^ 4 ∧
    (T - T') * A * T * (lam T * l T) + k0 * (T - T') * A - C * (T - T') ^ 2 * A ≤
     (1 - r T) * (b.area * (b.q 0 ⬝ᵥ b.e)) := by
 obtain ⟨R, hR, hrb⟩ := hr.bd
 obtain ⟨P, hP, hρb⟩ := hρ.bd
 obtain ⟨Q, hQ, hκb⟩ := hκ.bd
 obtain ⟨N, hN, hlb⟩ := hl.bd
 obtain ⟨L, hL, hll⟩ := hl
 obtain ⟨C, hC, δ, hδ, hB⟩ := exists_block h (N ^ 2)
 obtain ⟨M, hM⟩ : ∃ M : ℝ, M = P * (2 * C ^ 2 + 2 * (L + N * C) ^ 2) := ⟨_, rfl⟩
 have hM0 : 0 ≤ M := by rw [hM]; positivity
 have hG : 0 ≤ (1 + R) * Q * (4 * C) := by positivity
 obtain ⟨e, u, v, hf⟩ := frame3
 have hle : ∀ x : ℝ, (x • e) ⬝ᵥ e = x := fun x => by rw [smul_dotProduct, hf.1, smul_eq_mul, mul_one]
 refine ⟨2 * M + (1 + R) * Q * (4 * C) + 1, by linarith, min δ (1 / (2 * C)), lt_min hδ (by positivity), ?_⟩
 intro T hT T' hT' hd hd' A hA
 have hCd : C * (T - T') ≤ 1 / 2 := by
  linarith [(le_div_iff₀ (show 0 < 2 * C by linarith)).1 (hd'.trans (min_le_right _ _))]
 obtain ⟨b, η, hm, hbe, -, -, hη, hη1, harea, hJ, hz, hleg, -⟩ :=
  hB m T T' hT hT' hd (hd'.trans (min_le_left _ _)) (l T • e) e u v hf (by
   rw [dotProduct_smul, hle, smul_eq_mul, ← sq, ← sq_abs]
   exact pow_le_pow_left₀ (abs_nonneg _) (hlb T hT) 2) A hA
 rw [hle] at hJ hleg
 subst hm
 have hη3 : 1 / 2 ≤ η := by linarith [(abs_le.1 hη1).1]
 have hT0 := h.pos.trans_le hT'.1
 have hz0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
 have hI : 0 ≤ lossInt r lam T' b ∧ lossInt r lam T' b ≤ M * (T - T') ^ 4 := by
  refine int_mem fun z hz1 => ?_
  have hx : b.T z ∈ Icc T' T := b.T_mem hz1
  obtain ⟨hd1, hd2⟩ := hz z hz1
  generalize b.T z = x at hx ⊢
  generalize -b.dT z = y at hd1 ⊢
  have hxI : x ∈ Icc Tc Th := ⟨hT'.1.trans hx.1, hx.2.trans hT.2⟩
  rw [hi x hxI, iso_form (hT0.trans_le hx.1) (h1 x hxI) (h2 x hxI), hbe]
  have hw1 : wr r T' x ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (intervalIntegral.integral_nonneg hx.1 fun s hs =>
   div_nonneg (h0 s ⟨hT'.1.trans hs.1, hs.2.trans hxI.2⟩).2.2 (hT0.le.trans hs.1)))
  have ec : b.J z - l x • (y • e) = (b.J z - (T - T') • (l T • e)) + ((T - T') * l T - l x * y) • e := by
   simp only [sub_smul, mul_smul]
   abel
  have hc : |(T - T') * l T - l x * y| ≤ (L + N * C) * (T - T') ^ 2 := by
   have e2 : (T - T') * l T - l x * y = (T - T') * (l T - l x) + l x * ((T - T') - y) := by ring
   have h3 := abs_add_le ((T - T') * (l T - l x)) (l x * ((T - T') - y))
   rw [abs_mul, abs_mul, abs_of_pos hd, abs_sub_comm (T - T') y] at h3
   have h4 : |T - x| ≤ T - T' := abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
   have h5 := mul_le_mul_of_nonneg_left ((hll T hT x hxI).trans (mul_le_mul_of_nonneg_left h4 hL)) hd.le
   rw [e2]
   linarith [mul_le_mul (hlb x hxI) hd1 (abs_nonneg _) hN]
  have hc2 := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs] at hc2
  have hv0 : 0 ≤ (b.J z - l x • (y • e)) ⬝ᵥ (b.J z - l x • (y • e)) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hv1 : (b.J z - l x • (y • e)) ⬝ᵥ (b.J z - l x • (y • e)) ≤
    (2 * C ^ 2 + 2 * (L + N * C) ^ 2) * (T - T') ^ 4 := by
   rw [ec]
   generalize b.J z - (T - T') • (l T • e) = X at hd2 ⊢
   generalize (T - T') * l T - l x * y = c at hc2 ⊢
   have h6 : 0 ≤ (X - c • e) ⬝ᵥ (X - c • e) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
   simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hf.1] at h6 ⊢
   linarith
  have hu := mul_nonneg (h0 x hxI).1 hv0
  refine ⟨mul_nonneg (Real.exp_pos _).le hu, (mul_le_mul_of_nonneg_right hw1 hu).trans ?_⟩
  rw [one_mul, hM, mul_assoc]
  exact mul_le_mul ((le_abs_self _).trans (hρb x hxI)) hv1 hv0 hP
 have ha : b.area ≤ 2 * A := by
  rw [harea, div_le_iff₀ hη]
  linarith [mul_le_mul_of_nonneg_left hη3 hA.le]
 refine ⟨b, rfl, hleg (fun x hx => ⟨_, _, _, hi x hx⟩) rfl, ?_, mul_nonneg b.area_pos.le hI.1, ?_, ?_⟩
 ·rw [harea, hbe, hJ]
  field_simp
 ·have h3 := mul_le_mul ha hI.2 hI.1 (by linarith)
  have h4 : 0 ≤ ((1 + R) * Q * (4 * C) + 1) * (A * (T - T') ^ 4) := by positivity
  linarith
 ·obtain ⟨-, hk, hr0⟩ := h0 T hT
  have hq : b.q 0 ⬝ᵥ b.e = T * S T * ((T - T') * η * l T) + κ T * (-b.dT 0) := by
   rw [b.transport_q 0 hz0, b.T_top, hi T hT, hbe]
   simp only [Coeffs.q, Coeffs.isotropic, Matrix.smul_mulVec, Matrix.one_mulVec, add_dotProduct, smul_dotProduct,
    smul_eq_mul, hJ, hf.1]
   ring
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = -b.dT 0 / η - (T - T') := ⟨_, rfl⟩
  have hyb : |y| ≤ 4 * C * (T - T') ^ 2 := by
   have h3 : y * η = (-b.dT 0 - (T - T')) + (T - T') * (1 - η) := by
    rw [hy]
    field_simp
    ring
   have h4 := abs_add_le (-b.dT 0 - (T - T')) ((T - T') * (1 - η))
   rw [← h3, abs_mul, abs_mul, abs_of_pos hd, abs_of_pos hη, abs_sub_comm 1 η] at h4
   linarith [(hz 0 hz0).1, mul_le_mul_of_nonneg_left hη1 hd.le, mul_le_mul_of_nonneg_left hη3 (abs_nonneg y)]
  have e : (1 - r T) * (b.area * (b.q 0 ⬝ᵥ b.e)) = (T - T') * A * T * (lam T * l T) +
    A * (κ T * (T - T') * (1 + r T)) + A * ((1 - r T) * κ T * y) := by
   have e1 : b.area * (b.q 0 ⬝ᵥ b.e) = A * (T * S T * (T - T') * l T + κ T * ((T - T') + y)) := by
    rw [harea, hq, hy]
    field_simp
    ring
   rw [e1]
   linear_combination ((T - T') * A) * ((-(l T * T)) * h1 T hT + 2 * h2 T hT)
  have h5 : k0 * (T - T') ≤ κ T * (T - T') * (1 + r T) := by
   have h7 := mul_nonneg (mul_nonneg (hk0.le.trans hk) hd.le) hr0
   linarith [mul_le_mul_of_nonneg_right hk hd.le]
  have h8 : |(1 - r T) * κ T * y| ≤ (1 + R) * Q * (4 * C * (T - T') ^ 2) := by
   rw [abs_mul, abs_mul]
   have h9 := (le_abs_self _).trans (hrb T hT)
   exact mul_le_mul (mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (hκb T hT) (abs_nonneg _) (by linarith)) hyb
    (abs_nonneg _) (by positivity)
  have h10 : 0 ≤ (2 * M + 1) * ((T - T') ^ 2 * A) := by positivity
  rw [e]
  linarith [mul_le_mul_of_nonneg_left h5 hA.le, mul_le_mul_of_nonneg_left (abs_le.1 h8).1 hA.le]
private def Cpl (m n : ι) (s : Stage mat T T') : Prop :=
 s.IsCouple ∧ ∃ h : s.n = 2, (s.block (Fin.cast h.symm 0)).m = m ∧ (s.block (Fin.cast h.symm 1)).m = n
end
section
variable {Tc Th : ℝ} {m0 n0 : ι} {r : ℝ → ℝ}
private def s (hc : BestCouple mat Tc Th m0 n0) (m : ι) (T : ℝ) : ℝ := √(hc.rho m T * hc.kappa m T)
private def zz (hc : BestCouple mat Tc Th m0 n0) (T : ℝ) : ℝ :=
 (hc.S m0 T - hc.S n0 T) ^ 2 / (s hc m0 T + s hc n0 T) ^ 2
private def Rat (hc : BestCouple mat Tc Th m0 n0) (r : ℝ → ℝ) : Prop :=
 LB Tc Th r ∧ ∀ T ∈ Icc Tc Th, 0 ≤ r T ∧ r T ≠ 1 ∧ (1 - r T) ^ 2 * (T * zz hc T) = 4 * r T
private lemma lower (h : LipschitzList mat Tc Th c0) (hc : BestCouple mat Tc Th m0 n0) (m : ι) {T : ℝ} (hT : T ∈ Icc Tc Th) :
  c0 ≤ hc.rho m T ∧ c0 * Tc ≤ hc.kappa m T := by
 obtain ⟨e, -, -, he, -⟩ := frame3
 have h1 := h.strict m T hT e 0
 have h2 := h.strict m T hT 0 e
 rw [hc.isotropic m T hT, iso_M] at h1 h2
 simp only [dotProduct_zero, zero_dotProduct, he, mul_zero, mul_one, add_zero, zero_add, zero_div, sub_zero, one_mul] at h1 h2
 rw [le_div_iff₀ (h.pos.trans_le hT.1)] at h2
 exact ⟨h1, (mul_le_mul_of_nonneg_left hT.1 h.c0_pos.le).trans h2⟩
private lemma lipc (h : LipschitzList mat Tc Th c0) (hc : BestCouple mat Tc Th m0 n0) (m : ι) :
  LB Tc Th (hc.rho m) ∧ LB Tc Th (hc.S m) ∧ LB Tc Th (hc.kappa m) := by
 obtain ⟨K, hK⟩ := h.lip
 have h1 : ∀ x ∈ Icc Tc Th, ∀ y ∈ Icc Tc Th, |hc.rho m x - hc.rho m y| ≤ K * |x - y| ∧ |hc.S m x - hc.S m y| ≤ K * |x - y| ∧
   |hc.kappa m x - hc.kappa m y| ≤ K * |x - y| := by
  intro x hx y hy
  have h2 := hK m x hx y hy 0 0
  rw [hc.isotropic m x hx, hc.isotropic m y hy] at h2
  simp only [Coeffs.isotropic, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
  exact ⟨h2.1, h2.2.1, h2.2.2.2⟩
 exact ⟨.of fun x hx y hy => (h1 x hx y hy).1, .of fun x hx y hy => (h1 x hx y hy).2.1, .of fun x hx y hy => (h1 x hx y hy).2.2⟩
private lemma step (h : LipschitzList mat Tc Th c0) (hc : BestCouple mat Tc Th m0 n0) (hr : Rat hc r) :
  ∃ C : ℝ, 0 < C ∧ ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ T ∈ Icc Tc Th, ∀ T' ∈ Icc Tc Th, 0 < T - T' → T - T' ≤ δ0 → ∃ u : ℝ, 0 < u ∧
   u ≤ Real.exp (-∫ x in T'..T, r x / x) * (1 + C * (T - T') ^ 3) ∧
   Real.exp (-∫ x in T'..T, r x / x) ≤ u * (1 + C * (T - T') ^ 3) ∧
   ∀ c : ℝ, 0 < (1 - r T) * c → ∃ s : Stage mat T T', Cpl m0 n0 s ∧ s.heatTop = c ∧ s.heatBottom = u * c := by
 have hk0 : 0 < c0 * Tc := mul_pos h.c0_pos h.pos
 have hρ0 : ∀ m, ∀ x ∈ Icc Tc Th, 0 < hc.rho m x := fun m x hx => h.c0_pos.trans_le (lower h hc m hx).1
 have hκ0 : ∀ m, ∀ x ∈ Icc Tc Th, 0 < hc.kappa m x := fun m x hx => hk0.trans_le (lower h hc m hx).2
 obtain ⟨b, hb⟩ : ∃ b : ℝ, b = √(c0 * (c0 * Tc)) := ⟨_, rfl⟩
 have hb0 : 0 < b := by rw [hb]; exact Real.sqrt_pos.2 (mul_pos h.c0_pos hk0)
 have hsb : ∀ m, ∀ x ∈ Icc Tc Th, b ≤ s hc m x := fun m x hx => by
  rw [hb]
  exact Real.sqrt_le_sqrt (mul_le_mul (lower h hc m hx).1 (lower h hc m hx).2 hk0.le (hρ0 m x hx).le)
 have es : ∀ m, ∀ x ∈ Icc Tc Th, s hc m x ^ 2 = hc.rho m x * hc.kappa m x := fun m x hx =>
  Real.sq_sqrt (mul_pos (hρ0 m x hx) (hκ0 m x hx)).le
 have hsL : ∀ m, LB Tc Th (s hc m) := fun m => by
  obtain ⟨h1, -, h3⟩ := lipc h hc m
  refine (h1.mul h3).comp (p := fun y => √y) (K := 1 / b) (by positivity) fun x hx y hy => ?_
  have hx0 := hsb m x hx
  have hy0 := hsb m y hy
  have e : s hc m x ^ 2 - s hc m y ^ 2 = hc.rho m x * hc.kappa m x - hc.rho m y * hc.kappa m y := by rw [es m x hx, es m y hy]
  show |s hc m x - s hc m y| ≤ 1 / b * |hc.rho m x * hc.kappa m x - hc.rho m y * hc.kappa m y|
  rw [← e, show s hc m x ^ 2 - s hc m y ^ 2 = (s hc m x + s hc m y) * (s hc m x - s hc m y) by ring, abs_mul,
   abs_of_pos (by linarith : 0 < s hc m x + s hc m y), one_div, ← div_eq_inv_mul, le_div_iff₀ hb0, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
 obtain ⟨σ, hσ⟩ : ∃ σ : ℝ → ℝ, σ = fun x => ((1 - r x) * (hc.S m0 x - hc.S n0 x)) / (2 * (s hc m0 x + s hc n0 x)) := ⟨_, rfl⟩
 have hr1 : LB Tc Th fun x => 1 - r x := ((LB.const (c := 1)).lin (c := -1) hr.1).congr fun x => by ring
 have hσL : LB Tc Th σ := by
  rw [hσ]
  refine (hr1.mul (((lipc h hc m0).2.1.lin (c := -1) (lipc h hc n0).2.1).congr fun x => by ring)).div
   (((LB.const (c := 0)).lin (c := 2) ((hsL m0).lin (c := 1) (hsL n0))).congr fun x => by ring) hb0 fun x hx => ?_
  linarith [hsb m0 x hx, hsb n0 x hx]
 have e1 : ∀ x ∈ Icc Tc Th, 2 * σ x * (s hc m0 x + s hc n0 x) = (1 - r x) * (hc.S m0 x - hc.S n0 x) := fun x hx => by
  have h1 : s hc m0 x + s hc n0 x ≠ 0 := by linarith [hsb m0 x hx, hsb n0 x hx]
  rw [hσ]
  field_simp
 have e2 : ∀ x ∈ Icc Tc Th, σ x ^ 2 * x = r x := fun x hx => by
  have h1 : s hc m0 x + s hc n0 x ≠ 0 := by linarith [hsb m0 x hx, hsb n0 x hx]
  have h2 := (hr.2 x hx).2.2
  unfold zz at h2
  rw [hσ]
  field_simp at h2 ⊢
  linarith
 obtain ⟨lam, hlam⟩ : ∃ lam : ℝ → ℝ, lam = fun x => (1 - r x) * hc.S m0 x - 2 * (σ x * s hc m0 x) := ⟨_, rfl⟩
 have hlamL : LB Tc Th lam := by
  rw [hlam]
  exact ((hr1.mul (lipc h hc m0).2.1).lin (c := -2) (hσL.mul (hsL m0))).congr fun x => by ring
 have hl1 : LB Tc Th fun x => σ x * s hc m0 x / hc.rho m0 x :=
  (hσL.mul (hsL m0)).div (lipc h hc m0).1 h.c0_pos fun x hx => (lower h hc m0 hx).1
 have hl2 : LB Tc Th fun x => -(σ x * s hc n0 x / hc.rho n0 x) :=
  ((LB.const (c := 0)).lin (c := -1) ((hσL.mul (hsL n0)).div (lipc h hc n0).1 h.c0_pos fun x hx => (lower h hc n0 hx).1)).congr fun x => by ring
 obtain ⟨C1, hC1, δ1, hδ1, g1⟩ := leg h (lam := lam) (m := m0) hk0 (hc.isotropic m0) hr.1 (lipc h hc m0).1 (lipc h hc m0).2.2 hl1
  (fun x hx => ⟨(hρ0 m0 x hx).le, (lower h hc m0 hx).2, (hr.2 x hx).1⟩)
  (fun x hx => by
   have h1 := (hρ0 m0 x hx).ne'
   rw [hlam]
   field_simp
   ring)
  (fun x hx => by
   have h1 := (hρ0 m0 x hx).ne'
   have h2 := es m0 x hx
   have h3 := e2 x hx
   field_simp
   rw [← h3, h2]
   ring)
 obtain ⟨C2, hC2, δ2, hδ2, g2⟩ := leg h (lam := lam) (m := n0) hk0 (hc.isotropic n0) hr.1 (lipc h hc n0).1 (lipc h hc n0).2.2 hl2
  (fun x hx => ⟨(hρ0 n0 x hx).le, (lower h hc n0 hx).2, (hr.2 x hx).1⟩)
  (fun x hx => by
   have h1 := (hρ0 n0 x hx).ne'
   have h2 : 2 * hc.rho n0 x * -(σ x * s hc n0 x / hc.rho n0 x) = -(2 * σ x * s hc n0 x) := by field_simp
   rw [h2, hlam]
   linarith [e1 x hx])
  (fun x hx => by
   have h1 := (hρ0 n0 x hx).ne'
   have h2 := es n0 x hx
   have h3 := e2 x hx
   rw [neg_sq]
   field_simp
   rw [← h3, h2]
   ring)
 obtain ⟨R, hR, hrb⟩ := hr.1.bd
 obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Real.exp (-(R / Tc * (Th - Tc))) := ⟨_, rfl⟩
 have hm0 : 0 < m := by rw [hm]; exact Real.exp_pos _
 obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2 * (C1 + C2) * (1 + R) / (c0 * Tc) := ⟨_, rfl⟩
 have hD0 : 0 < D := by rw [hD]; positivity
 obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 * D / m := ⟨_, rfl⟩
 have hC0 : 0 < C := by rw [hC]; positivity
 have hCm : C * m = 2 * D := by rw [hC]; field_simp
 refine ⟨C, hC0, min (min δ1 δ2) (min (min 1 (1 / C)) (c0 * Tc / (2 * (C1 + C2)))), by positivity, ?_⟩
 intro T hT T' hT' hd hd'
 obtain ⟨hd1, hd2⟩ := le_min_iff.1 hd'
 obtain ⟨hd3, hd4⟩ := le_min_iff.1 hd1
 obtain ⟨hd5, hd6⟩ := le_min_iff.1 hd2
 obtain ⟨hd7, hd8⟩ := le_min_iff.1 hd5
 have hTT : T' < T := sub_pos.1 hd
 have hT0 := h.pos.trans_le hT'.1
 have hs1 := hb0.trans_le (hsb m0 T hT)
 have hs2 := hb0.trans_le (hsb n0 T hT)
 have hA1 := div_pos (hρ0 m0 T hT) hs1
 have hA2 := div_pos (hρ0 n0 T hT) hs2
 obtain ⟨b1, hm1, hleg1, hj1, hL1, hL1', hq1⟩ := g1 T hT T' hT' hd hd3 _ hA1
 obtain ⟨b2, hm2, hleg2, hj2, hL2, hL2', hq2⟩ := g2 T hT T' hT' hd hd4 _ hA2
 have i1 : hc.rho m0 T / s hc m0 T * (σ T * s hc m0 T / hc.rho m0 T) = σ T := by
  have h1 := (hρ0 m0 T hT).ne'
  have h2 := hs1.ne'
  field_simp
 have i2 : hc.rho n0 T / s hc n0 T * -(σ T * s hc n0 T / hc.rho n0 T) = -σ T := by
  have h1 := (hρ0 n0 T hT).ne'
  have h2 := hs2.ne'
  field_simp
 have j1 : (T - T') * (hc.rho m0 T / s hc m0 T) * T * (lam T * (σ T * s hc m0 T / hc.rho m0 T)) = (T - T') * T * lam T * σ T := by
  calc _ = (T - T') * T * lam T * (hc.rho m0 T / s hc m0 T * (σ T * s hc m0 T / hc.rho m0 T)) := by ring
   _ = _ := by rw [i1]
 have j2 : (T - T') * (hc.rho n0 T / s hc n0 T) * T * (lam T * -(σ T * s hc n0 T / hc.rho n0 T)) = -((T - T') * T * lam T * σ T) := by
  calc _ = (T - T') * T * lam T * (hc.rho n0 T / s hc n0 T * -(σ T * s hc n0 T / hc.rho n0 T)) := by ring
   _ = _ := by rw [i2]; ring
 rw [i1] at hj1
 rw [i2] at hj2
 beta_reduce at hq1 hq2
 rw [j1] at hq1
 rw [j2] at hq2
 generalize hc.rho m0 T / s hc m0 T = A1 at *
 generalize hc.rho n0 T / s hc n0 T = A2 at *
 obtain ⟨st, hst⟩ : ∃ st : Stage mat T T', st = ⟨2, Or.inr rfl, ![b1, b2], by
   rw [Fin.sum_univ_two]
   show b1.area * (b1.J 0 ⬝ᵥ b1.e) + b2.area * (b2.J 0 ⬝ᵥ b2.e) = 0
   rw [hj1, hj2]
   ring⟩ := ⟨_, rfl⟩
 have hcpl : ∀ (c : ℝ) (hc' : 0 < c), Cpl m0 n0 (StageAux.scale st c hc') := fun c hc' => by
  subst hst
  refine ⟨StageAux.scale_isCouple ⟨rfl, fun i => ?_⟩ c hc', rfl, hm1, hm2⟩
  fin_cases i
  · exact hleg1
  · exact hleg2
 have hH : st.heatTop = b1.area * (b1.q 0 ⬝ᵥ b1.e) + b2.area * (b2.q 0 ⬝ᵥ b2.e) := by
  subst hst
  exact Fin.sum_univ_two _
 have hloss := Stage.loss_formula h hT hT' hTT st (r := r) (lam := lam)
  (hr.1.cont.mono (Icc_subset_Icc hT'.1 hT.2)) (hlamL.cont.mono (Icc_subset_Icc hT'.1 hT.2)) (T0 := T') ⟨le_rfl, hTT.le⟩
 have hW : wr r T' T' * st.heatBottom - wr r T' T * st.heatTop = b1.area * lossInt r lam T' b1 + b2.area * lossInt r lam T' b2 := by
  rw [hloss]
  subst hst
  exact Fin.sum_univ_two _
 rw [wr_self, one_mul] at hW
 obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-∫ x in T'..T, r x / x) := ⟨_, rfl⟩
 rw [show wr r T' T = E from hE.symm] at hW
 have hEm : m ≤ E := by
  rw [hm, hE]
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := T') (b := T) (C := R / Tc) (f := fun x => r x / x) fun x hx => by
   rw [uIoc_of_le hTT.le] at hx
   have hx1 : x ∈ Icc Tc Th := ⟨hT'.1.trans hx.1.le, hx.2.trans hT.2⟩
   rw [Real.norm_eq_abs, abs_div, abs_of_pos (h.pos.trans_le hx1.1)]
   exact div_le_div₀ hR (hrb x hx1) h.pos hx1.1
  rw [Real.norm_eq_abs, abs_of_pos hd] at h1
  have h2 : T - T' ≤ Th - Tc := by linarith [hT.2, hT'.1]
  exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left h2 (by have := h.pos; positivity)))
 rw [← hE]
 obtain ⟨d, hdd⟩ : ∃ d : ℝ, T - T' = d := ⟨_, rfl⟩
 simp only [hdd] at hd hd6 hd7 hd8 hL1' hL2' hq1 hq2 ⊢
 have hTB : ∀ (c : ℝ) (hc' : 0 < c / st.heatTop), (StageAux.scale st (c / st.heatTop) hc').heatTop = c ∧
   (StageAux.scale st (c / st.heatTop) hc').heatBottom = st.heatBottom / st.heatTop * c := fun c hc' => by
  have h1 : st.heatTop ≠ 0 := fun h2 => by rw [h2, div_zero] at hc'; exact lt_irrefl _ hc'
  rw [StageAux.scale_heatTop, StageAux.scale_heatBottom]
  exact ⟨div_mul_cancel₀ _ h1, by ring⟩
 generalize st.heatTop = H at hH hW hTB ⊢
 generalize st.heatBottom = B at hW hTB ⊢
 obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = b1.area * lossInt r lam T' b1 + b2.area * lossInt r lam T' b2 := ⟨_, rfl⟩
 rw [← hΛ] at hW
 have hΛ0 : 0 ≤ Λ := by rw [hΛ]; linarith
 have hA : 0 < A1 + A2 := by linarith
 have hΛ1 : Λ ≤ (C1 + C2) * (A1 + A2) * d ^ 4 := by
  have h1 : 0 ≤ (C1 * A2 + C2 * A1) * d ^ 4 := by positivity
  rw [hΛ]
  linarith
 have hCd : (C1 + C2) * d ≤ c0 * Tc / 2 := by
  have := (le_div_iff₀ (show 0 < 2 * (C1 + C2) by linarith)).1 hd6
  linarith
 have hHl : c0 * Tc / 2 * d * (A1 + A2) ≤ (1 - r T) * H := by
  have h1 := mul_le_mul_of_nonneg_right hCd (mul_pos hd hA).le
  have h2 : 0 ≤ (C1 * A2 + C2 * A1) * d ^ 2 := by positivity
  rw [hH]
  linarith
 have hHp : 0 < (1 - r T) * H := lt_of_lt_of_le (by positivity) hHl
 have hH0 : H ≠ 0 := right_ne_zero_of_mul hHp.ne'
 have hrT : |1 - r T| ≤ 1 + R := by
  have := abs_le.1 (hrb T hT)
  exact abs_le.2 ⟨by linarith, by linarith⟩
 have hεb : |Λ / H| ≤ D * d ^ 3 := by
  rw [abs_div, abs_of_nonneg hΛ0, div_le_iff₀ (abs_pos.2 hH0)]
  have h1 : (1 - r T) * H = |1 - r T| * |H| := by rw [← abs_mul, abs_of_pos hHp]
  have h2 : c0 * Tc / 2 * d * (A1 + A2) ≤ (1 + R) * |H| := by
   rw [h1] at hHl
   exact hHl.trans (mul_le_mul_of_nonneg_right hrT (abs_nonneg _))
  have h3 : D * d ^ 3 * |H| = 2 * (C1 + C2) / (c0 * Tc) * d ^ 3 * ((1 + R) * |H|) := by rw [hD]; ring
  have h4 : 2 * (C1 + C2) / (c0 * Tc) * d ^ 3 * (c0 * Tc / 2 * d * (A1 + A2)) = (C1 + C2) * (A1 + A2) * d ^ 4 := by
   have := h.c0_pos.ne'
   have := h.pos.ne'
   field_simp
  rw [h3]
  refine hΛ1.trans (h4.symm.trans_le (mul_le_mul_of_nonneg_left h2 (by positivity)))
 have hu : B / H = E + Λ / H := by
  rw [show B = E * H + Λ by linarith]
  field_simp
 have hd31 : C * d ^ 3 ≤ 1 := by
  have h1 : d ^ 3 ≤ d := by
   have := mul_le_mul hd7 hd7 hd.le zero_le_one
   have := mul_le_mul_of_nonneg_left this hd.le
   linarith
  have h2 := (le_div_iff₀' hC0).1 hd8
  linarith [mul_le_mul_of_nonneg_left h1 hC0.le]
 have hd30 : 0 < d ^ 3 := by positivity
 have hDd : 2 * (D * d ^ 3) ≤ m := by
  have := mul_le_mul_of_nonneg_right hd31 hm0.le
  linarith [show C * d ^ 3 * m = 2 * D * d ^ 3 by rw [← hCm]; ring]
 have hCE : 2 * (D * d ^ 3) ≤ E * (C * d ^ 3) := by
  have := mul_le_mul_of_nonneg_right hEm (mul_pos hC0 hd30).le
  linarith [show m * (C * d ^ 3) = 2 * (D * d ^ 3) by rw [← mul_assoc, mul_comm m C, hCm]; ring]
 obtain ⟨hε1, hε2⟩ := abs_le.1 hεb
 have hDp : 0 < D * d ^ 3 := by positivity
 refine ⟨B / H, by linarith, by linarith, ?_, fun c hc' => ?_⟩
 · rw [hu]
   generalize Λ / H = ε at *
   have h1 : -(D * d ^ 3) * 1 ≤ ε * (C * d ^ 3) := by
    have h2 := mul_le_mul_of_nonneg_right hε1 (mul_pos hC0 hd30).le
    have h3 := mul_le_mul_of_nonneg_left hd31 hDp.le
    linarith
   linarith
 · have h1 : 0 < c / H := by
    have h2 : c / H = ((1 - r T) * c) / ((1 - r T) * H) := (mul_div_mul_left _ _ (left_ne_zero_of_mul hHp.ne')).symm
    rw [h2]
    exact div_pos hc' hHp
   exact ⟨_, hcpl _ h1, hTB c h1⟩
private lemma exp_small {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ 1 + 2 * x := by
 have h2 := Real.abs_exp_sub_one_le (x := x) (by rwa [abs_of_nonneg h0])
 rw [abs_of_nonneg h0] at h2
 linarith [le_abs_self (Real.exp x - 1)]
private lemma grid (hTc : 0 < Tc) (hlt : Tc < Th) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k → C ≤ k → ∀ t : ℕ → ℝ,
  (t = equalSteps Tc Th k ∨ t = equalLogSteps Tc Th k) → StrictMono t ∧ t 0 = Tc ∧ t k = Th ∧
   ∀ i < k, t (i + 1) - t i ≤ (Th - Tc + Th * (2 * C)) / k := by
 have hTh := hTc.trans hlt
 have hL : 0 < Real.log (Th / Tc) := Real.log_pos ((one_lt_div hTc).2 hlt)
 refine ⟨_, hL, fun k hk hLk t ht => ?_⟩
 have hkr : (0 : ℝ) < k := Nat.cast_pos.2 hk
 have hLe : Real.exp (Real.log (Th / Tc)) = Th / Tc := Real.exp_log (div_pos hTh hTc)
 rcases ht with rfl | rfl
 ·have hstep : ∀ i : ℕ, equalSteps Tc Th k (i + 1) = equalSteps Tc Th k i + (Th - Tc) / k := fun i => by
   unfold equalSteps
   push_cast
   ring
  refine ⟨strictMono_nat_of_lt_succ fun i => ?_, by simp [equalSteps], ?_, fun i _ => ?_⟩
  ·linarith [hstep i, div_pos (sub_pos.2 hlt) hkr]
  ·unfold equalSteps
   field_simp
   ring
  ·rw [hstep, add_sub_cancel_left]
   exact div_le_div_of_nonneg_right (by linarith [mul_pos hTh hL]) hkr.le
 ·generalize hLL : Real.log (Th / Tc) = L at *
  have hs0 : 0 < L / k := div_pos hL hkr
  have hstep : ∀ i : ℕ, equalLogSteps Tc Th k (i + 1) = equalLogSteps Tc Th k i * Real.exp (L / k) := fun i => by
   unfold equalLogSteps
   rw [hLL, mul_assoc, ← Real.exp_add]
   congr 2
   push_cast
   ring
  have hm : StrictMono (equalLogSteps Tc Th k) := strictMono_nat_of_lt_succ fun i => by
   rw [hstep i]
   exact lt_mul_of_one_lt_right (mul_pos hTc (Real.exp_pos _)) (by linarith [Real.add_one_le_exp (L / k)])
  have hend : equalLogSteps Tc Th k k = Th := by
   unfold equalLogSteps
   rw [hLL, mul_div_cancel₀ _ hkr.ne', hLe, mul_div_cancel₀ _ hTc.ne']
  refine ⟨hm, by simp [equalLogSteps], hend, fun i hi => ?_⟩
  have h2 := hm.monotone hi.le
  have h3 := exp_small hs0.le ((div_le_one hkr).2 hLk)
  have e : (Th - Tc + Th * (2 * L)) / k = (Th - Tc) / k + Th * (2 * (L / k)) := by ring
  rw [hend] at h2
  rw [hstep, e]
  linarith [div_pos (sub_pos.2 hlt) hkr, mul_le_mul h2 (by linarith : Real.exp (L / k) - 1 ≤ 2 * (L / k))
   (by linarith [Real.add_one_le_exp (L / k)]) hTh.le]
private lemma sums {k : ℕ} (F : ℕ → ℝ) (p : Fin (k + 1)) :
  (∑ i : Fin k, if i.castSucc = p then F i.val else 0) = (if p.val = k then 0 else F p.val) ∧
  (∑ i : Fin k, if i.succ = p then F (i.val + 1) else 0) = if p.val = 0 then 0 else F p.val := by
 constructor
 ·refine Fin.lastCases ?_ (fun j => ?_) p
  ·rw [if_pos (Fin.val_last k)]
   exact Finset.sum_eq_zero fun i _ => if_neg (Fin.castSucc_lt_last i).ne
  ·rw [if_neg (show j.castSucc.val ≠ k from j.isLt.ne), Finset.sum_eq_single j]
   ·exact if_pos rfl
   ·exact fun i _ hi => if_neg fun hcon => hi (Fin.castSucc_injective k hcon)
   ·exact fun hcon => absurd (Finset.mem_univ _) hcon
 ·refine Fin.cases ?_ (fun j => ?_) p
  ·rw [if_pos (by rfl)]
   exact Finset.sum_eq_zero fun i _ => if_neg (Fin.succ_ne_zero i)
  ·rw [if_neg (show j.succ.val ≠ 0 from Nat.succ_ne_zero _), Finset.sum_eq_single j]
   ·exact if_pos rfl
   ·exact fun i _ hi => if_neg fun hcon => hi (Fin.succ_injective k hcon)
   ·exact fun hcon => absurd (Finset.mem_univ _) hcon
private lemma build (h : LipschitzList mat Tc Th c0) {k : ℕ} (hk : 0 < k) {t : ℕ → ℝ} (ht : StrictMono t)
  (hI : ∀ i ≤ k, t i ∈ Icc Tc Th) (F : ℕ → ℝ)
  (hs : ∀ i < k, ∃ s : Stage mat (t (i + 1)) (t i), Cpl m0 n0 s ∧ s.heatTop = F (i + 1) ∧ s.heatBottom = F i) :
  ∃ c : Cascade mat, c.IsCoupleCascade k t m0 n0 ∧ c.R (Fin.last c.N) = F k ∧ c.R 0 = -F 0 ∧ c.work = F k - F 0 := by
 have hs' : ∀ i : Fin k, ∃ s : Stage mat (t i.succ.val) (t i.castSucc.val),
   Cpl m0 n0 s ∧ s.heatTop = F (i.val + 1) ∧ s.heatBottom = F i.val := fun i => hs i.val i.isLt
 choose s h1 h2 h3 using hs'
 refine ⟨{
  N := k
  t := fun p => t p.val
  mono := fun p q hpq => ht hpq
  stage := fun i => some (s i)
  R := fun p => (if p.val = 0 then 0 else F p.val) - (if p.val = k then 0 else F p.val)
  resistor := 0
  resistor_nonneg := le_rfl
  balance := fun p => by
   simp only [Option.elim, h2, h3, ite_self, add_zero]
   rw [(sums F p).1, (sums F p).2, sub_add_cancel] },
  ⟨rfl, fun p => rfl, fun i => ⟨s i, rfl, h1 i⟩, rfl, fun p hp hq => ?_⟩, ?_, ?_, ?_⟩
 ·show (if p.val = 0 then 0 else F p.val) - (if p.val = k then 0 else F p.val) = 0
  rw [if_neg (show p.val ≠ 0 from fun e => hp (Fin.ext e)), if_neg (show p.val ≠ k from fun e => hq (Fin.ext e)), sub_self]
 ·show (if k = 0 then 0 else F k) - (if k = k then 0 else F k) = F k
  rw [if_neg hk.ne', if_pos rfl, sub_zero]
 ·show (if (0 : ℕ) = 0 then 0 else F 0) - (if 0 = k then 0 else F 0) = -F 0
  rw [if_pos rfl, if_neg hk.ne, zero_sub]
 ·show (∑ i : Fin k, (s i).power) - 0 = F k - F 0
  have h4 : ∀ i : Fin k, (s i).power = F (i.val + 1) - F i.val := fun i => by
   rw [← h2 i, ← h3 i]
   exact Stage.power_eq h (hI _ i.isLt) (hI _ i.isLt.le) (s i)
  rw [sub_zero, Finset.sum_congr rfl fun i _ => h4 i, Fin.sum_univ_eq_sum_range (fun i => F (i + 1) - F i) k,
   Finset.sum_range_sub]
private lemma main (h : LipschitzList mat Tc Th c0) (hc : BestCouple mat Tc Th m0 n0) (hr : Rat hc r) (hlt : Tc < Th) :
  ∃ (C : ℝ) (k0 : ℕ), ∀ k ≥ k0, ∀ t : ℕ → ℝ, (t = equalSteps Tc Th k ∨ t = equalLogSteps Tc Th k) → ∃ U : ℝ, 0 < U ∧
   U ≤ Real.exp (-∫ s in Tc..Th, r s / s) * (1 + C / k ^ 2) ∧ Real.exp (-∫ s in Tc..Th, r s / s) ≤ U * (1 + C / k ^ 2) ∧
   ∀ c : ℝ, (∀ T ∈ Icc Tc Th, 0 < (1 - r T) * c) → ∃ q : Cascade mat, q.IsCoupleCascade k t m0 n0 ∧
    q.R (Fin.last q.N) = c / U ∧ q.R 0 = -c ∧ q.work = c / U - c := by
 obtain ⟨C, hC, δ, hδ, hst⟩ := step h hc hr
 obtain ⟨L, hL, hg⟩ := grid h.pos hlt
 obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Th - Tc + Th * (2 * L) := ⟨_, rfl⟩
 have hD0 : 0 < D := by
  rw [hD]
  linarith [mul_pos (h.pos.trans hlt) hL]
 obtain ⟨n, hn⟩ := exists_nat_ge (L + D / δ + C * D ^ 3)
 refine ⟨2 * (C * D ^ 3), n + 1, fun k hk t ht => ?_⟩
 have hk1 : (n : ℝ) + 1 ≤ k := by exact_mod_cast hk
 have h1 : 0 < D / δ := div_pos hD0 hδ
 have h2 : 0 < C * D ^ 3 := by positivity
 have hkr : (0 : ℝ) < k := by linarith
 have hk0 : 0 < k := Nat.cast_pos.1 hkr
 obtain ⟨hm, ht0, htk, hd⟩ := hg k hk0 (by linarith) t ht
 rw [← hD] at hd
 have hI : ∀ i ≤ k, t i ∈ Icc Tc Th := fun i hi =>
  ⟨ht0.symm.trans_le (hm.monotone (Nat.zero_le i)), (hm.monotone hi).trans_eq htk⟩
 have hDk : D / k ≤ δ := by
  rw [div_le_iff₀ hkr, ← div_le_iff₀' hδ]
  linarith
 obtain ⟨y, hy⟩ : ∃ y : ℝ, y = C * (D / k) ^ 3 := ⟨_, rfl⟩
 have hy0 : 0 ≤ y := by rw [hy]; positivity
 have hky : k * y = C * D ^ 3 / k ^ 2 := by
  rw [hy]
  field_simp
 have hpow : (1 + y) ^ k ≤ 1 + 2 * (C * D ^ 3) / k ^ 2 := by
  have h3 := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp y] : 1 + y ≤ Real.exp y) k
  rw [← Real.exp_nat_mul] at h3
  refine (h3.trans (exp_small (mul_nonneg hkr.le hy0) ?_)).trans_eq (by rw [hky]; ring)
  rw [hky, div_le_one (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ k) hkr.le]
 have hu : ∀ i : ℕ, ∃ u : ℝ, i < k → 0 < u ∧ u ≤ Real.exp (-∫ x in (t i)..(t (i + 1)), r x / x) * (1 + y) ∧
   Real.exp (-∫ x in (t i)..(t (i + 1)), r x / x) ≤ u * (1 + y) ∧ ∀ c : ℝ, 0 < (1 - r (t (i + 1))) * c →
    ∃ s : Stage mat (t (i + 1)) (t i), Cpl m0 n0 s ∧ s.heatTop = c ∧ s.heatBottom = u * c := fun i => by
  by_cases hi : i < k
  ·have h3 : 0 < t (i + 1) - t i := sub_pos.2 (hm (Nat.lt_succ_self i))
   obtain ⟨u, h4, h5, h6, h7⟩ := hst _ (hI _ hi) _ (hI _ hi.le) h3 ((hd i hi).trans hDk)
   have h8 : 1 + C * (t (i + 1) - t i) ^ 3 ≤ 1 + y := by
    rw [hy]
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3.le (hd i hi) 3) hC.le]
   exact ⟨u, fun _ => ⟨h4, h5.trans (mul_le_mul_of_nonneg_left h8 (Real.exp_pos _).le),
    h6.trans (mul_le_mul_of_nonneg_left h8 h4.le), h7⟩⟩
  ·exact ⟨0, fun h => absurd h hi⟩
 choose u hu using hu
 have hcont : ContinuousOn (fun s => r s / s) (Icc Tc Th) := (hr.1.div (g := fun s => s)
  (.of (K := 1) fun x _ y _ => (one_mul _).ge) h.pos fun x hx => hx.1).cont
 have hP : ∀ n ≤ k, 0 < ∏ j ∈ Finset.range n, u j ∧
   ∏ j ∈ Finset.range n, u j ≤ Real.exp (-∫ x in (t 0)..(t n), r x / x) * (1 + y) ^ n ∧
   Real.exp (-∫ x in (t 0)..(t n), r x / x) ≤ (∏ j ∈ Finset.range n, u j) * (1 + y) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
   intro hn
   obtain ⟨h3, h4, h5⟩ := ih (by omega)
   obtain ⟨h6, h7, h8, -⟩ := hu n hn
   have hint : ∀ i j, i ≤ j → j ≤ k → IntervalIntegrable (fun s => r s / s) MeasureTheory.volume (t i) (t j) :=
    fun i j hij hj => ContinuousOn.intervalIntegrable_of_Icc (hm.monotone hij)
     (hcont.mono (Icc_subset_Icc (hI i (hij.trans hj)).1 (hI j hj).2))
   rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 n (Nat.zero_le n) (by omega))
    (hint n (n + 1) (Nat.le_succ n) hn), neg_add, Real.exp_add, Finset.prod_range_succ, pow_succ]
   refine ⟨mul_pos h3 h6, (mul_le_mul h4 h7 h6.le (mul_pos (Real.exp_pos _) (by positivity)).le).trans_eq (by ring),
    (mul_le_mul h5 h8 (Real.exp_pos _).le (mul_pos h3 (by positivity)).le).trans_eq (by ring)⟩
 obtain ⟨h3, h4, h5⟩ := hP k le_rfl
 rw [ht0, htk] at h4 h5
 refine ⟨_, h3, h4.trans (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le),
  h5.trans (mul_le_mul_of_nonneg_left hpow h3.le), fun c hc' => ?_⟩
 have h6 := build h (m0 := m0) (n0 := n0) hk0 hm hI (fun i => c / ∏ j ∈ Finset.range i, u j) fun i hi => by
  obtain ⟨h7, -, -, h8⟩ := hu i hi
  obtain ⟨s, h9, h10, h11⟩ := h8 (c / ∏ j ∈ Finset.range (i + 1), u j) (by
   rw [mul_div_assoc']
   exact div_pos (hc' _ (hI _ hi)) (hP _ hi).1)
  refine ⟨s, h9, h10, h11.trans ?_⟩
  have h12 := (hP i hi.le).1.ne'
  have h13 := h7.ne'
  rw [Finset.prod_range_succ]
  field_simp
 simpa only [Finset.prod_range_zero, div_one] using h6
private lemma ratio (h : LipschitzList mat Tc Th c0) (hc : BestCouple mat Tc Th m0 n0) {T : ℝ} (hT : T ∈ Icc Tc Th) :
  0 < aLow mat T ∧ aLow mat T < 1 ∧ (bHigh mat T).toReal = (aLow mat T)⁻¹ ∧
   (1 - aLow mat T) ^ 2 * (T * zz hc T) = 4 * aLow mat T := by
 letI : TopologicalSpace ι := ⊥
 haveI : DiscreteTopology ι := ⟨rfl⟩
 have hT0 := h.pos.trans_le hT.1
 have hnf : ∀ m, (mat m T).NoField T := fun m => by
  rw [hc.isotropic m T hT]
  constructor <;> simp [Coeffs.isotropic, Matrix.IsSymm, smul_smul]
 obtain ⟨-, -, ha, hb⟩ := prove_zT h.compactList hT hnf
 have hg := prove_zT_couple h.compactList hT (fun m => hc.rho m T) (fun m => hc.S m T) (fun m => hc.kappa m T)
  fun m => hc.isotropic m T hT
 obtain ⟨p, hp⟩ := hg.1
 have hz : T * zz hc T = zT mat T := le_antisymm (hg.2 ⟨(m0, n0), rfl⟩)
  (hp.symm.trans_le (mul_le_mul_of_nonneg_left (hc.best T hT p.1 p.2) hT0.le))
 have hs : ∀ m, 0 < s hc m T := fun m => Real.sqrt_pos.2 (mul_pos (h.c0_pos.trans_le (lower h hc m hT).1)
  ((mul_pos h.c0_pos h.pos).trans_le (lower h hc m hT).2))
 have hzp : 0 < zT mat T := by
  rw [← hz]
  exact mul_pos hT0 (div_pos (sq_pos_of_ne_zero (sub_ne_zero.2 (hc.ne T hT))) (pow_pos (add_pos (hs m0) (hs n0)) 2))
 have hq0 := Real.sqrt_nonneg (1 + zT mat T)
 have hq2 : √(1 + zT mat T) ^ 2 = 1 + zT mat T := Real.sq_sqrt (by linarith)
 generalize √(1 + zT mat T) = q at ha hq0 hq2
 have hq1 : 1 < q := by nlinarith
 have hq3 : 0 < q + 1 := by linarith
 have ha0 : 0 < aLow mat T := by
  rw [ha]
  exact div_pos (by linarith) hq3
 refine ⟨ha0, ?_, by rw [hb, ENNReal.toReal_inv, ENNReal.toReal_ofReal ha0.le], ?_⟩
 ·rw [ha, div_lt_one hq3]
  linarith
 ·rw [hz, show zT mat T = q ^ 2 - 1 by linarith, ha]
  field_simp
  ring
end

/-- Generators: with the heat `1` from `Th`, `k` couples with equal steps of `T` or of `ln T` reach the largest work up to `C / k²`. -/
theorem prove_rate_generator {Tc Th : ℝ} (hlt : Tc < Th) (h : LipschitzList mat Tc Th c0) (hb : HighBounded mat (Icc Tc Th)) {m0 n0 : ι} (hc : BestCouple mat Tc Th m0 n0) :
    ∃ (C : ℝ) (k0 : ℕ), ∀ k ≥ k0, ∀ t : ℕ → ℝ, (t = equalSteps Tc Th k ∨ t = equalLogSteps Tc Th k) →
      ∃ c : Cascade mat, c.IsCoupleCascade k t m0 n0 ∧ c.R (Fin.last c.N) = 1 ∧ 1 - Real.exp (-intLow mat Tc Th) - C / k ^ 2 ≤ c.work := by
 have hf := fun T (hT : T ∈ Icc Tc Th) => ratio h hc hT
 obtain ⟨K, hK⟩ := (prove_regular_low h).2
 obtain ⟨C, k0, hm⟩ := main h hc (r := aLow mat)
  ⟨.of hK, fun T hT => ⟨(hf T hT).1.le, (hf T hT).2.1.ne, (hf T hT).2.2.2⟩⟩ hlt
 refine ⟨Real.exp (-intLow mat Tc Th) * C, k0, fun k hk t ht => ?_⟩
 obtain ⟨U, hU, h1, -, h2⟩ := hm k hk t ht
 obtain ⟨c, h3, h4, -, h5⟩ := h2 U fun T hT => mul_pos (sub_pos.2 (hf T hT).2.1) hU
 rw [div_self hU.ne'] at h4 h5
 refine ⟨c, h3, h4, ?_⟩
 have h6 : U ≤ Real.exp (-intLow mat Tc Th) * (1 + C / k ^ 2) := h1
 rw [h5, mul_div_assoc]
 linarith

/-- Coolers: to take the heat `1` from `Tc`, `k` couples with equal steps of `T` or of `ln T` need the least work up to `C / k²`. -/
theorem prove_rate_cooler {Tc Th : ℝ} (hlt : Tc < Th) (h : LipschitzList mat Tc Th c0) (hb : HighBounded mat (Icc Tc Th)) {m0 n0 : ι} (hc : BestCouple mat Tc Th m0 n0) :
    ∃ (C : ℝ) (k0 : ℕ), ∀ k ≥ k0, ∀ t : ℕ → ℝ, (t = equalSteps Tc Th k ∨ t = equalLogSteps Tc Th k) →
      ∃ c : Cascade mat, c.IsCoupleCascade k t m0 n0 ∧ c.R 0 = 1 ∧ -c.work ≤ Real.exp (intHigh mat Tc Th) - 1 + C / k ^ 2 := by
 have hf := fun T (hT : T ∈ Icc Tc Th) => ratio h hc hT
 have hgt : ∀ T ∈ Icc Tc Th, 1 < (bHigh mat T).toReal := fun T hT => by
  rw [(hf T hT).2.2.1]
  exact (one_lt_inv₀ (hf T hT).1).2 (hf T hT).2.1
 obtain ⟨K, hK⟩ := (prove_regular_high h).2 hb
 obtain ⟨C, k0, hm⟩ := main h hc (r := fun T => (bHigh mat T).toReal)
  ⟨.of hK, fun T hT => ⟨(zero_lt_one.trans (hgt T hT)).le, (hgt T hT).ne', by
   obtain ⟨h1, -, h3, h4⟩ := hf T hT
   have h5 : aLow mat T * (aLow mat T)⁻¹ = 1 := mul_inv_cancel₀ h1.ne'
   simp only [h3]
   generalize T * zz hc T = z at *
   generalize aLow mat T = a at *
   field_simp
   linear_combination h4⟩⟩ hlt
 refine ⟨Real.exp (intHigh mat Tc Th) * C, k0, fun k hk t ht => ?_⟩
 obtain ⟨U, hU, -, h1, h2⟩ := hm k hk t ht
 obtain ⟨c, h3, -, h4, h5⟩ := h2 (-1) fun T hT => by linarith [hgt T hT]
 refine ⟨c, h3, h4.trans (neg_neg 1), ?_⟩
 have h6 : Real.exp (-intHigh mat Tc Th) ≤ U * (1 + C / k ^ 2) := h1
 have h7 := mul_le_mul_of_nonneg_left h6 (Real.exp_pos (intHigh mat Tc Th)).le
 rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h7
 have h8 : 1 / U ≤ Real.exp (intHigh mat Tc Th) * (1 + C / k ^ 2) := by
  rw [div_le_iff₀ hU]
  linarith
 rw [h5, mul_div_assoc, neg_div]
 linarith

end MaterialSecondLaw
