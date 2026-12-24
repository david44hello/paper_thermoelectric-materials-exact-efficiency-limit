/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Defs.Main
public import MaterialSecondLaw.Proofs.BlockExistsBasic

/-! # The local state of a thin block (helper for `exists_block`)

At one temperature: the current density with given component along the axis and given components of the field along the plates. -/

@[expose] public section

noncomputable section

open Matrix Set

namespace MaterialSecondLaw

namespace BlockExists

/-- The bilinear form of a matrix. -/
def fm (A : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ) : ℝ := a ⬝ᵥ A *ᵥ b

lemma fm_add (A : Matrix (Fin 3) (Fin 3) ℝ) (a b b' : Fin 3 → ℝ) : fm A a (b + b') = fm A a b + fm A a b' := by
  simp [fm, mulVec_add]

lemma fm_smul (A : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ) (r : ℝ) : fm A a (r • b) = r * fm A a b := by
  simp [fm, mulVec_smul]

lemma fm_zero (A : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3 → ℝ) : fm A a 0 = 0 := by
  simp [fm]

lemma fm_scalar (r : ℝ) (a b : Fin 3 → ℝ) : fm (r • (1 : Matrix (Fin 3) (Fin 3) ℝ)) a b = r * (a ⬝ᵥ b) := by
  simp [fm, smul_mulVec]

lemma dot_E (C : Coeffs 3) (J g a : Fin 3 → ℝ) : a ⬝ᵥ C.E J g = fm C.rho a J - fm C.S a g := by
  simp [fm, Coeffs.E, dotProduct_sub]

lemma dot_q (C : Coeffs 3) (J g a : Fin 3 → ℝ) : a ⬝ᵥ C.q J g = fm C.Pi a J + fm C.kappa a g := by
  simp [fm, Coeffs.q, dotProduct_add]

lemma E_smul (C : Coeffs 3) (r : ℝ) (J g : Fin 3 → ℝ) : C.E (r • J) (r • g) = r • C.E J g := by
  simp only [Coeffs.E, mulVec_smul, smul_sub]

lemma q_smul (C : Coeffs 3) (r : ℝ) (J g : Fin 3 → ℝ) : C.q (r • J) (r • g) = r • C.q J g := by
  simp only [Coeffs.q, mulVec_smul, smul_add]

/-- An orthonormal frame. -/
def Frame (e u v : Fin 3 → ℝ) : Prop := e ⬝ᵥ e = 1 ∧ u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ e ⬝ᵥ u = 0 ∧ e ⬝ᵥ v = 0 ∧ u ⬝ᵥ v = 0

lemma Frame.swap {e u v : Fin 3 → ℝ} (h : Frame e u v) : Frame e v u :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.2.1, h.2.2.2.1, by rw [dotProduct_comm]; exact h.2.2.2.2.2⟩

/-- The vector with the components `c`, `x`, `y`. -/
def vec (e u v : Fin 3 → ℝ) (c x y : ℝ) : Fin 3 → ℝ := c • e + x • u + y • v

lemma fm_vec (A : Matrix (Fin 3) (Fin 3) ℝ) (a e u v : Fin 3 → ℝ) (c x y : ℝ) :
    fm A a (vec e u v c x y) = c * fm A a e + x * fm A a u + y * fm A a v := by
  simp only [vec, fm_add, fm_smul]

lemma vec_dot (a e u v : Fin 3 → ℝ) (c x y : ℝ) : vec e u v c x y ⬝ᵥ a = c * (e ⬝ᵥ a) + x * (u ⬝ᵥ a) + y * (v ⬝ᵥ a) := by
  simp only [vec, add_dotProduct, smul_dotProduct, smul_eq_mul]

lemma Frame.vec_e {e u v : Fin 3 → ℝ} (h : Frame e u v) (c x y : ℝ) : vec e u v c x y ⬝ᵥ e = c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [vec_dot, dotProduct_comm u e, dotProduct_comm v e, h1, h4, h5]; ring

lemma Frame.vec_u {e u v : Fin 3 → ℝ} (h : Frame e u v) (c x y : ℝ) : vec e u v c x y ⬝ᵥ u = x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [vec_dot, dotProduct_comm v u, h2, h4, h6]; ring

lemma Frame.vec_v {e u v : Fin 3 → ℝ} (h : Frame e u v) (c x y : ℝ) : vec e u v c x y ⬝ᵥ v = y := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [vec_dot, h3, h5, h6]; ring

lemma Frame.vec_sq {e u v : Fin 3 → ℝ} (h : Frame e u v) (c x y : ℝ) :
    vec e u v c x y ⬝ᵥ vec e u v c x y = c ^ 2 + x ^ 2 + y ^ 2 := by
  rw [vec_dot, dotProduct_comm e, dotProduct_comm u, dotProduct_comm v, h.vec_e, h.vec_u, h.vec_v]; ring

lemma Frame.expand {e u v : Fin 3 → ℝ} (h : Frame e u v) (j : Fin 3 → ℝ) : j = vec e u v (j ⬝ᵥ e) (j ⬝ᵥ u) (j ⬝ᵥ v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h4' : u ⬝ᵥ e = 0 := by rw [dotProduct_comm]; exact h4
  have h5' : v ⬝ᵥ e = 0 := by rw [dotProduct_comm]; exact h5
  have h6' : v ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact h6
  let O : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![e, u, v]
  have hO : O * Oᵀ = 1 := by
    ext a b
    change O a ⬝ᵥ O b = _
    fin_cases a <;> fin_cases b
    · exact h1.trans (Matrix.one_apply_eq _).symm
    · exact h4.trans (Matrix.one_apply_ne (by decide)).symm
    · exact h5.trans (Matrix.one_apply_ne (by decide)).symm
    · exact h4'.trans (Matrix.one_apply_ne (by decide)).symm
    · exact h2.trans (Matrix.one_apply_eq _).symm
    · exact h6.trans (Matrix.one_apply_ne (by decide)).symm
    · exact h5'.trans (Matrix.one_apply_ne (by decide)).symm
    · exact h6'.trans (Matrix.one_apply_ne (by decide)).symm
    · exact h3.trans (Matrix.one_apply_eq _).symm
  have hO' : Oᵀ * O = 1 := mul_eq_one_comm.mp hO
  have key : ∀ i k, e i * e k + u i * u k + v i * v k = (1 : Matrix (Fin 3) (Fin 3) ℝ) i k := by
    intro i k
    rw [← hO', Matrix.mul_apply, Fin.sum_univ_three]
    simp [O]
  ext i
  have h0 := key i 0
  have h1 := key i 1
  have h2 := key i 2
  have hj : j i = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 0 * j 0 + (1 : Matrix (Fin 3) (Fin 3) ℝ) i 1 * j 1 +
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 * j 2 := by
    rw [← Fin.sum_univ_three (fun k => (1 : Matrix (Fin 3) (Fin 3) ℝ) i k * j k)]
    simp [Matrix.one_apply]
  rw [hj, ← h0, ← h1, ← h2]
  simp only [vec, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma abs_comp_le {a : Fin 3 → ℝ} {B : ℝ} (h : a ⬝ᵥ a ≤ B) (i : Fin 3) : |a i| ≤ B + 1 := by
  have h1 : a i * a i ≤ a ⬝ᵥ a := by
    unfold dotProduct
    exact Finset.single_le_sum (f := fun i => a i * a i) (fun k _ => mul_self_nonneg (a k)) (Finset.mem_univ i)
  have h2 : a i * a i = |a i| * |a i| := (abs_mul_abs_self _).symm
  nlinarith [sq_nonneg (|a i| - 1), abs_nonneg (a i)]

/-- The determinant of the resistivity in the plane of the plates. -/
def det2 (C : Coeffs 3) (u v : Fin 3 → ℝ) : ℝ := fm C.rho u u * fm C.rho v v - fm C.rho u v * fm C.rho v u

/-- The part of the current along `u` that does not depend on the gradient. -/
def k0 (C : Coeffs 3) (e u v : Fin 3 → ℝ) (c a b : ℝ) : ℝ :=
  (det2 C u v)⁻¹ * (fm C.rho v v * (a - fm C.rho u e * c) - fm C.rho u v * (b - fm C.rho v e * c))

/-- The part of the current along `u` that is proportional to the gradient. -/
def k1 (C : Coeffs 3) (e u v : Fin 3 → ℝ) : ℝ :=
  (det2 C u v)⁻¹ * (fm C.rho v v * fm C.S u e - fm C.rho u v * fm C.S v e)

lemma det2_swap (C : Coeffs 3) (u v : Fin 3 → ℝ) : det2 C v u = det2 C u v := by unfold det2; ring

lemma solve_u {C : Coeffs 3} {e u v : Fin 3 → ℝ} (h : det2 C u v ≠ 0) (c a b w : ℝ) :
    fm C.rho u e * c + fm C.rho u u * (k0 C e u v c a b + w * k1 C e u v) + fm C.rho u v * (k0 C e v u c b a + w * k1 C e v u) -
      w * fm C.S u e = a := by
  unfold k0 k1
  rw [det2_swap C u v]
  have h' : (det2 C u v)⁻¹ * (fm C.rho u u * fm C.rho v v - fm C.rho u v * fm C.rho v u) = 1 := inv_mul_cancel₀ h
  linear_combination (a - fm C.rho u e * c + w * fm C.S u e) * h'

/-- The solution of the linear system is unique. -/
lemma unique_u {C : Coeffs 3} {e u v : Fin 3 → ℝ} (h : det2 C u v ≠ 0) (c x y w a b : ℝ)
    (ha : a = fm C.rho u e * c + fm C.rho u u * x + fm C.rho u v * y - w * fm C.S u e)
    (hb : b = fm C.rho v e * c + fm C.rho v u * x + fm C.rho v v * y - w * fm C.S v e) :
    k0 C e u v c a b + w * k1 C e u v = x := by
  unfold k0 k1
  have h' : (det2 C u v)⁻¹ * (fm C.rho u u * fm C.rho v v - fm C.rho u v * fm C.rho v u) = 1 := inv_mul_cancel₀ h
  rw [ha, hb]
  linear_combination x * h'

lemma det2_ge {C : Coeffs 3} {T c0 : ℝ} (hc : 0 < c0)
    (h : ∀ J g : Fin 3 → ℝ, c0 * (J ⬝ᵥ J + g ⬝ᵥ g) ≤ C.M T 1 J g) {e u v : Fin 3 → ℝ} (hf : Frame e u v) :
    c0 ^ 2 ≤ det2 C u v := by
  have h1 : ∀ x y : ℝ, c0 * (x ^ 2 + y ^ 2) ≤
      x * (x * fm C.rho u u + y * fm C.rho u v) + y * (x * fm C.rho v u + y * fm C.rho v v) := by
    intro x y
    have h2 := h (vec e u v 0 x y) 0
    rw [hf.vec_sq, Coeffs.M, vec_dot, dotProduct_comm e, dotProduct_comm u, dotProduct_comm v] at h2
    simp only [dotProduct_zero, zero_div, mul_zero, zero_mul, zero_add, add_zero] at h2
    rw [dotProduct_comm _ u, dotProduct_comm _ v, dot_E, dot_E, fm_vec, fm_vec, fm_zero, fm_zero] at h2
    linarith
  have ha := h1 1 0
  have hd := h1 0 1
  have hdisc : discrim (fm C.rho u u - c0) (fm C.rho u v + fm C.rho v u) (fm C.rho v v - c0) ≤ 0 := by
    refine discrim_le_zero fun x => ?_
    have := h1 x 1
    nlinarith
  unfold discrim at hdisc
  unfold det2
  nlinarith [mul_nonneg hc.le (show 0 ≤ fm C.rho u u - c0 by linarith), mul_nonneg hc.le (show 0 ≤ fm C.rho v v - c0 by linarith),
    sq_nonneg (fm C.rho u v - fm C.rho v u)]

/-- The coefficient of the gradient in the heat flux along the axis. -/
def bet (C : Coeffs 3) (e u v : Fin 3 → ℝ) : ℝ := fm C.kappa e e + k1 C e u v * fm C.Pi e u + k1 C e v u * fm C.Pi e v

/-- The other part of the heat flux along the axis. -/
def alp (C : Coeffs 3) (e u v : Fin 3 → ℝ) (c a b : ℝ) : ℝ := c * fm C.Pi e e + k0 C e u v c a b * fm C.Pi e u + k0 C e v u c b a * fm C.Pi e v

/-- The heat source: the part that does not depend on the gradient. -/
def ga0 (C : Coeffs 3) (e u v : Fin 3 → ℝ) (c a b : ℝ) : ℝ :=
  c * (c * fm C.rho e e + k0 C e u v c a b * fm C.rho e u + k0 C e v u c b a * fm C.rho e v) + k0 C e u v c a b * a + k0 C e v u c b a * b

/-- The heat source: the part that is proportional to the gradient. -/
def ga1 (C : Coeffs 3) (e u v : Fin 3 → ℝ) (c a b : ℝ) : ℝ :=
  c * (k1 C e u v * fm C.rho e u + k1 C e v u * fm C.rho e v - fm C.S e e) + k1 C e u v * a + k1 C e v u * b

/-- The current density. -/
def cur (C : Coeffs 3) (e u v : Fin 3 → ℝ) (c a b w : ℝ) : Fin 3 → ℝ :=
  vec e u v c (k0 C e u v c a b + w * k1 C e u v) (k0 C e v u c b a + w * k1 C e v u)

lemma cur_E_u {C : Coeffs 3} {e u v : Fin 3 → ℝ} (h : det2 C u v ≠ 0) (c a b w : ℝ) :
    u ⬝ᵥ C.E (cur C e u v c a b w) (w • e) = a := by
  rw [dot_E, cur, fm_vec, fm_smul]
  linear_combination solve_u (e := e) h c a b w

lemma cur_E_v {C : Coeffs 3} {e u v : Fin 3 → ℝ} (h : det2 C u v ≠ 0) (c a b w : ℝ) :
    v ⬝ᵥ C.E (cur C e u v c a b w) (w • e) = b := by
  rw [dot_E, cur, fm_vec, fm_smul]
  linear_combination solve_u (e := e) (by rwa [det2_swap] : det2 C v u ≠ 0) c b a w

lemma cur_q (C : Coeffs 3) (e u v : Fin 3 → ℝ) (c a b w : ℝ) :
    e ⬝ᵥ C.q (cur C e u v c a b w) (w • e) = alp C e u v c a b + bet C e u v * w := by
  rw [dot_q, cur, fm_vec, fm_smul, alp, bet]
  ring

lemma cur_heat {C : Coeffs 3} {e u v : Fin 3 → ℝ} (h : det2 C u v ≠ 0) (c a b w : ℝ) :
    cur C e u v c a b w ⬝ᵥ C.E (cur C e u v c a b w) (w • e) = ga0 C e u v c a b + ga1 C e u v c a b * w := by
  have h1 := cur_E_u (e := e) h c a b w
  have h2 := cur_E_v (e := e) h c a b w
  have h3 : e ⬝ᵥ C.E (cur C e u v c a b w) (w • e) = c * fm C.rho e e + (k0 C e u v c a b + w * k1 C e u v) * fm C.rho e u +
      (k0 C e v u c b a + w * k1 C e v u) * fm C.rho e v - w * fm C.S e e := by
    rw [dot_E, cur, fm_vec, fm_smul]
  conv_lhs => rw [show cur C e u v c a b w ⬝ᵥ C.E (cur C e u v c a b w) (w • e) =
    vec e u v c (k0 C e u v c a b + w * k1 C e u v) (k0 C e v u c b a + w * k1 C e v u) ⬝ᵥ C.E (cur C e u v c a b w) (w • e) from rfl]
  rw [vec_dot, h1, h2, h3, ga0, ga1]
  ring

lemma bet_ge {C : Coeffs 3} {T c0 : ℝ} (hT : 0 < T) (hc : 0 < c0)
    (h : ∀ J g : Fin 3 → ℝ, c0 * (J ⬝ᵥ J + g ⬝ᵥ g) ≤ C.M T 1 J g) {e u v : Fin 3 → ℝ} (hf : Frame e u v) :
    c0 * T ≤ bet C e u v := by
  have hd : det2 C u v ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) (det2_ge hc h hf))
  have h1 := h (cur C e u v 0 0 0 1) ((1 : ℝ) • e)
  have hq : C.q (cur C e u v 0 0 0 1) ((1 : ℝ) • e) ⬝ᵥ ((1 : ℝ) • e) = alp C e u v 0 0 0 + bet C e u v * 1 := by
    rw [dotProduct_comm, smul_dotProduct, cur_q, one_smul]
  rw [Coeffs.M, cur_heat hd, hq] at h1
  have e1 : k0 C e u v 0 0 0 = 0 := by simp [k0]
  have e2 : k0 C e v u 0 0 0 = 0 := by simp [k0]
  have e3 : alp C e u v 0 0 0 = 0 := by simp [alp, e1, e2]
  have e4 : ga0 C e u v 0 0 0 = 0 := by simp [ga0, e1, e2]
  have e5 : ga1 C e u v 0 0 0 = 0 := by simp [ga1]
  have e6 : ((1 : ℝ) • e) ⬝ᵥ ((1 : ℝ) • e) = 1 := by rw [one_smul]; exact hf.1
  have e7 : 0 ≤ cur C e u v 0 0 0 1 ⬝ᵥ cur C e u v 0 0 0 1 := by rw [cur, hf.vec_sq]; positivity
  rw [e3, e4, e5, e6] at h1
  simp only [zero_add, mul_one, one_mul, add_zero] at h1
  rw [← le_div_iff₀ hT]
  nlinarith

/-! ## Families -/

lemma UB.fm {ι P : Type*} [Finite ι] {A : ι → ℝ → Matrix (Fin 3) (Fin 3) ℝ} {t0 t1 K : ℝ} (ht : t0 ≤ t1)
    (hA : ∀ m, ∀ T ∈ Icc t0 t1, ∀ T' ∈ Icc t0 t1, ∀ i j, |A m T i j - A m T' i j| ≤ K * |T - T'|)
    (μ : P → ι) {a b : P → Fin 3 → ℝ} {B : ℝ} (ha : ∀ p i, |a p i| ≤ B) (hb : ∀ p i, |b p i| ≤ B) :
    UB (fun p (x : ℝ) => fm (A (μ p) (cl t0 t1 x)) (a p) (b p)) := by
  have h1 : ∀ i j, UB (fun p (x : ℝ) => A (μ p) (cl t0 t1 x) i j) := by
    intro i j
    obtain ⟨N, hN⟩ := Finite.exists_le (fun m => |A m t0 i j|)
    refine ⟨|K| * (t1 - t0) + |N| + |K|, ?_, fun p => ⟨fun x => ?_, fun x y => ?_⟩⟩
    · have := sub_nonneg.2 ht
      positivity
    · have h2 := hA (μ p) _ (cl_mem ht x) t0 ⟨le_rfl, ht⟩ i j
      have h3 := cl_mem ht x
      have h4 : K * |cl t0 t1 x - t0| ≤ |K| * (t1 - t0) := by
        rw [abs_of_nonneg (sub_nonneg.2 h3.1)]
        exact mul_le_mul (le_abs_self K) (by linarith [h3.2]) (sub_nonneg.2 h3.1) (abs_nonneg K)
      have h5 := abs_sub_abs_le_abs_sub (A (μ p) (cl t0 t1 x) i j) (A (μ p) t0 i j)
      have h6 := (hN (μ p)).trans (le_abs_self N)
      linarith [abs_nonneg K]
    · have h2 := hA (μ p) _ (cl_mem ht x) _ (cl_mem ht y) i j
      have h3 := cl_lip t0 t1 x y
      rw [Real.dist_eq]
      have h4 : K * |cl t0 t1 x - cl t0 t1 y| ≤ |K| * |x - y| := mul_le_mul (le_abs_self K) h3 (abs_nonneg _) (abs_nonneg _)
      have h5 : 0 ≤ (|K| * (t1 - t0) + |N|) * |x - y| := by
        have := sub_nonneg.2 ht
        positivity
      nlinarith
  have h2 : (fun p (x : ℝ) => BlockExists.fm (A (μ p) (cl t0 t1 x)) (a p) (b p)) =
      fun p x => ∑ i, a p i * ∑ j, A (μ p) (cl t0 t1 x) i j * b p j := rfl
  rw [h2]
  exact UB.sum _ fun i => (UB.const fun p => ha p i).mul (UB.sum _ fun j => (h1 i j).mul (UB.const fun p => hb p j))

end BlockExists

end MaterialSecondLaw
