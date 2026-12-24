/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Defs.Main
public import MaterialSecondLaw.Proofs.BlockExistsOde
public import MaterialSecondLaw.Proofs.BlockExistsFam

/-! # A block close to a given local state (Lemma 7, steps 4 to 8) -/

@[expose] public section

noncomputable section

open Matrix Set

namespace MaterialSecondLaw

variable {ι : Type*} [Finite ι] {mat : ι → ℝ → Coeffs 3} {Tmin Tmax c0 : ℝ}

namespace BlockExists

/-- The estimate of one component of the current density. -/
lemma comp_est {K C1 δ l w y a0 a1 b0 b1 ju : ℝ} (hK : 0 ≤ K) (hC1 : 0 ≤ C1) (hδ : 0 < δ) (hl0 : 0 < l) (hl2 : l ≤ 2) (hl : |l - 1| ≤ C1 * δ)
    (hw : |w - 1| ≤ C1 * δ) (hy1 : y ≤ 1) (h0 : |a0 - b0| ≤ K * (δ * y)) (h1 : |a1 - b1| ≤ K * (δ * y)) (hb0 : |b0| ≤ K)
    (hb1 : |b1| ≤ K) (ha1 : |a1| ≤ K) (hju : b0 + 1 * b1 = ju) : |l * (a0 + w * a1) - ju| ≤ (4 * K + 4 * C1 * K) * δ := by
  have e : l * (a0 + w * a1) - ju = l * ((a0 - b0) + (w - 1) * a1 + (a1 - b1)) + (l - 1) * (b0 + b1) := by rw [← hju]; ring
  have hyK : K * (δ * y) ≤ K * δ := by
    have : δ * y ≤ δ * 1 := mul_le_mul_of_nonneg_left hy1 hδ.le
    rw [mul_one] at this
    exact mul_le_mul_of_nonneg_left this hK
  have h2 : |(w - 1) * a1| ≤ C1 * δ * K := by
    rw [abs_mul]; exact mul_le_mul hw ha1 (abs_nonneg _) (by positivity)
  have h3 : |(a0 - b0) + (w - 1) * a1 + (a1 - b1)| ≤ K * δ + C1 * δ * K + K * δ :=
    (abs_add_three _ _ _).trans (by linarith)
  have h4 : |(l - 1) * (b0 + b1)| ≤ C1 * δ * (2 * K) := by
    rw [abs_mul]
    exact mul_le_mul hl ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (by positivity)
  have h5 : |l * ((a0 - b0) + (w - 1) * a1 + (a1 - b1))| ≤ 2 * (K * δ + C1 * δ * K + K * δ) := by
    rw [abs_mul, abs_of_pos hl0]
    exact mul_le_mul hl2 h3 (abs_nonneg _) (by norm_num)
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

lemma sq_est {a b c B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) : a ^ 2 + b ^ 2 + c ^ 2 ≤ (2 * B) ^ 2 := by
  have h1 := sq_le_sq' (abs_le.1 ha).1 (abs_le.1 ha).2
  have h2 := sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2
  have h3 := sq_le_sq' (abs_le.1 hc).1 (abs_le.1 hc).2
  nlinarith [sq_nonneg B]

/-- The estimate of the current density. -/
lemma cur_est {C : Coeffs 3} {e u v j : Fin 3 → ℝ} (hf : Frame e u v) {c a b w δ l B : ℝ} (hc : c = j ⬝ᵥ e) (Ec : |(l - 1) * c| ≤ B)
    (Eu : |l * (k0 C e u v c a b + w * k1 C e u v) - j ⬝ᵥ u| ≤ B) (Ev : |l * (k0 C e v u c b a + w * k1 C e v u) - j ⬝ᵥ v| ≤ B) :
    ((δ * l) • cur C e u v c a b w - δ • j) ⬝ᵥ ((δ * l) • cur C e u v c a b w - δ • j) ≤ (δ * (2 * B)) ^ 2 := by
  have e2 : (δ * l) • cur C e u v c a b w - δ • j = δ • BlockExists.vec e u v ((l - 1) * c)
      (l * (k0 C e u v c a b + w * k1 C e u v) - j ⬝ᵥ u) (l * (k0 C e v u c b a + w * k1 C e v u) - j ⬝ᵥ v) := by
    conv_lhs => rw [hf.expand j, ← hc]
    ext i
    simp only [cur, BlockExists.vec, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [e2, smul_dotProduct, dotProduct_smul, hf.vec_sq, smul_eq_mul, smul_eq_mul]
  have h10 := mul_le_mul_of_nonneg_left (sq_est Ec Eu Ev) (sq_nonneg δ)
  linarith

lemma cont_vec {U V : ℝ → ℝ} {s : Set ℝ} (hU : ContinuousOn U s) (hV : ContinuousOn V s) (r c : ℝ) (e u v : Fin 3 → ℝ) :
    ContinuousOn (fun z => r • BlockExists.vec e u v c (U z) (V z)) s := by
  unfold BlockExists.vec
  fun_prop

/-- In an isotropic material the current density stays along the axis. -/
lemma cur_iso {T r s k : ℝ} {e u v : Fin 3 → ℝ} (hf : Frame e u v) (c w : ℝ) :
    cur (Coeffs.isotropic 3 T r s k) e u v c 0 0 w = c • e := by
  have hue : u ⬝ᵥ e = 0 := by rw [dotProduct_comm]; exact hf.2.2.2.1
  have hve : v ⬝ᵥ e = 0 := by rw [dotProduct_comm]; exact hf.2.2.2.2.1
  simp only [cur, BlockExists.vec, k0, k1, Coeffs.isotropic, fm_scalar, hue, hve, mul_zero, zero_mul, sub_zero, add_zero, zero_smul]

/-- If `S` is a multiple of the identity, there is a state without a current. -/
lemma cur_cond {C : Coeffs 3} {s : ℝ} (hC : C.S = s • 1) {e u v : Fin 3 → ℝ} (hf : Frame e u v) (w : ℝ) : cur C e u v 0 0 0 w = 0 := by
  have hue : u ⬝ᵥ e = 0 := by rw [dotProduct_comm]; exact hf.2.2.2.1
  have hve : v ⬝ᵥ e = 0 := by rw [dotProduct_comm]; exact hf.2.2.2.2.1
  simp only [cur, BlockExists.vec, k0, k1, hC, fm_scalar, hue, hve, mul_zero, sub_zero, add_zero, zero_smul]

/-- In an isotropic material fields along the axis have no parts across it. -/
lemma q_iso {T r s k x y : ℝ} {e u : Fin 3 → ℝ} (h : u ⬝ᵥ e = 0) : (Coeffs.isotropic 3 T r s k).q (x • e) (y • e) ⬝ᵥ u = 0 := by
  rw [dotProduct_comm, dot_q]
  simp only [Coeffs.isotropic, fm_scalar, fm_smul, h, mul_zero, add_zero]

lemma eps_iso {T r s k x : ℝ} {e u : Fin 3 → ℝ} (h : u ⬝ᵥ e = 0) :
    fm (Coeffs.isotropic 3 T r s k).rho u (x • e) - fm (Coeffs.isotropic 3 T r s k).S u e = 0 := by
  simp only [Coeffs.isotropic, fm_scalar, fm_smul, h, mul_zero, sub_zero]

end BlockExists

open BlockExists

set_option maxHeartbeats 400000 in
/-- For a thin step `δ = T - T'` there is a block of the material `m` with the axis `e` whose state is close to `δ` times the state `(j, e)`.
The number `l` is the height that the block would have before it is scaled to the height `1`, and its area is divided by `l`. So the current through the block is
exactly `A δ (j · e)`. If the material is isotropic and `j` is parallel to `e`, the block is a straight leg with insulated sides.
If `S` is a multiple of the identity and `j = 0`, no current flows in the block at all: it only conducts heat. -/
theorem exists_block (h : LipschitzList mat Tmin Tmax c0) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ (m : ι) (T T' : ℝ), T ∈ Icc Tmin Tmax → T' ∈ Icc Tmin Tmax → 0 < T - T' → T - T' ≤ δ0 →
      ∀ j e u v : Fin 3 → ℝ, (e ⬝ᵥ e = 1 ∧ u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ e ⬝ᵥ u = 0 ∧ e ⬝ᵥ v = 0 ∧ u ⬝ᵥ v = 0) → j ⬝ᵥ j ≤ R → ∀ A : ℝ, 0 < A →
        ∃ (b : Block mat T T') (l : ℝ), b.m = m ∧ b.e = e ∧ b.u = u ∧ b.v = v ∧ 0 < l ∧ |l - 1| ≤ C * (T - T') ∧ b.area = A / l ∧
          b.J 0 ⬝ᵥ e = (T - T') * l * (j ⬝ᵥ e) ∧
          (∀ z ∈ Icc (0 : ℝ) 1, |-b.dT z - (T - T')| ≤ C * (T - T') ^ 2 ∧
            (b.J z - (T - T') • j) ⬝ᵥ (b.J z - (T - T') • j) ≤ (C * (T - T') ^ 2) ^ 2) ∧
          ((∀ ϑ ∈ Icc Tmin Tmax, ∃ rho S kappa : ℝ, mat m ϑ = Coeffs.isotropic 3 ϑ rho S kappa) → j = (j ⬝ᵥ e) • e → b.IsLeg) ∧
          ((∀ ϑ ∈ Icc Tmin Tmax, ∃ s : ℝ, (mat m ϑ).S = s • 1) → j = 0 → ∀ z ∈ Icc (0 : ℝ) 1, b.J z = 0) := by
  obtain ⟨Kc, hKc, Hc⟩ := ub_c (ι := ι) (Tmin := Tmin) (Tmax := Tmax) R
  obtain ⟨K0, hK0, H0⟩ := ub_k0 h R
  obtain ⟨K1, hK1, H1⟩ := ub_k1 h R
  obtain ⟨Kα, hKα, Hα⟩ := ub_alp h R
  obtain ⟨Kβ, hKβ, Hβ⟩ := ub_bet h R
  obtain ⟨Kg, hKg, Hg⟩ := ub_ga0 h R
  obtain ⟨Kh, hKh, Hh⟩ := ub_ga1 h R
  obtain ⟨K, hKdef⟩ : ∃ K, K = Kc + K0 + K1 + Kα + Kβ + Kg + Kh := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKdef]; positivity
  have lift : ∀ {L : ℝ}, L ≤ K → ∀ {f : Par ι Tmin Tmax R → ℝ → ℝ},
      (∀ p, (∀ x, |f p x| ≤ L) ∧ ∀ x y, |f p x - f p y| ≤ L * dist x y) → ∀ p, (∀ x, |f p x| ≤ K) ∧ ∀ x y, |f p x - f p y| ≤ K * |x - y| :=
    fun hL _ hf p => ⟨fun x => ((hf p).1 x).trans hL, fun x y => ((hf p).2 x y).trans (mul_le_mul_of_nonneg_right hL dist_nonneg)⟩
  replace Hc := lift (by linarith) Hc
  replace H0 := lift (by linarith) H0
  replace H1 := lift (by linarith) H1
  replace Hα := lift (by linarith) Hα
  replace Hβ := lift (by linarith) Hβ
  replace Hg := lift (by linarith) Hg
  replace Hh := lift (by linarith) Hh
  obtain ⟨C1, hC1, δ0, hδ0, hode⟩ := ode K (c0 * Tmin) hK (mul_pos h.c0_pos h.pos)
  obtain ⟨C2, hC2def⟩ : ∃ C2, C2 = 4 * K + 4 * C1 * K + C1 * K := ⟨_, rfl⟩
  have hC2 : 0 ≤ C2 := by rw [hC2def]; positivity
  refine ⟨3 * C1 + 2 * C2, by positivity, δ0, hδ0, ?_⟩
  intro m T T' hT hT' hδ hδle j e u v hf hj A hA
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = T - T' := ⟨_, rfl⟩
  rw [← hδdef] at hδ hδle ⊢
  have hf' : Frame e u v := hf
  let p : Par ι Tmin Tmax R := ⟨m, T, j, e, u, v, hT, hf', hj⟩
  obtain ⟨c, hc⟩ : ∃ c, c = j ⬝ᵥ e := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = p.eps mat := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = p.swap.eps mat := ⟨_, rfl⟩
  have Dc : |c| ≤ K := by rw [hc]; exact (Hc p).1 0
  have D0 := H0 p
  have D1 := H1 p
  have D0' := H0 p.swap
  have D1' := H1 p.swap
  have Dα := Hα p
  have Dβ := Hβ p
  have Dg := Hg p
  have Dh := Hh p
  have Su := start_u h p
  have Sv := start_u h p.swap
  change (∀ x, |k0 (mat m (cl Tmin Tmax x)) e u v (j ⬝ᵥ e) (p.eps mat) (p.swap.eps mat)| ≤ K) ∧ ∀ x y, |k0 (mat m (cl Tmin Tmax x)) e u v (j ⬝ᵥ e) (p.eps mat) (p.swap.eps mat) - k0 (mat m (cl Tmin Tmax y)) e u v (j ⬝ᵥ e) (p.eps mat) (p.swap.eps mat)| ≤ K * |x - y| at D0
  change (∀ x, |k1 (mat m (cl Tmin Tmax x)) e u v| ≤ K) ∧ ∀ x y, |k1 (mat m (cl Tmin Tmax x)) e u v - k1 (mat m (cl Tmin Tmax y)) e u v| ≤ K * |x - y| at D1
  change (∀ x, |k0 (mat m (cl Tmin Tmax x)) e v u (j ⬝ᵥ e) (p.swap.eps mat) (p.eps mat)| ≤ K) ∧ ∀ x y, |k0 (mat m (cl Tmin Tmax x)) e v u (j ⬝ᵥ e) (p.swap.eps mat) (p.eps mat) - k0 (mat m (cl Tmin Tmax y)) e v u (j ⬝ᵥ e) (p.swap.eps mat) (p.eps mat)| ≤ K * |x - y| at D0'
  change (∀ x, |k1 (mat m (cl Tmin Tmax x)) e v u| ≤ K) ∧ ∀ x y, |k1 (mat m (cl Tmin Tmax x)) e v u - k1 (mat m (cl Tmin Tmax y)) e v u| ≤ K * |x - y| at D1'
  change k0 (mat m (cl Tmin Tmax T)) e u v (j ⬝ᵥ e) (p.eps mat) (p.swap.eps mat) + 1 * k1 (mat m (cl Tmin Tmax T)) e u v = j ⬝ᵥ u at Su
  change k0 (mat m (cl Tmin Tmax T)) e v u (j ⬝ᵥ e) (p.swap.eps mat) (p.eps mat) + 1 * k1 (mat m (cl Tmin Tmax T)) e v u = j ⬝ᵥ v at Sv
  rw [← ha, ← hb, ← hc] at D0 D0' Su Sv
  have hstrict := fun x => h.strict m _ (cl_mem h.le x)
  have hdet : ∀ x, det2 (mat m (cl Tmin Tmax x)) u v ≠ 0 := fun x =>
    ne_of_gt (lt_of_lt_of_le (pow_pos h.c0_pos 2) (det2_ge h.c0_pos (hstrict x) hf'))
  have hbet : ∀ x, c0 * Tmin ≤ bet (mat m (cl Tmin Tmax x)) e u v := fun x =>
    (mul_le_mul_of_nonneg_left (cl_mem h.le x).1 h.c0_pos.le).trans (bet_ge (h.pos.trans_le (cl_mem h.le x).1) h.c0_pos (hstrict x) hf')
  obtain ⟨y, w, l, hl0, hl2, hl1, hy0, hyl, hwc, hz⟩ := hode (fun x => alp (mat m (cl Tmin Tmax x)) e u v c a b)
    (fun x => bet (mat m (cl Tmin Tmax x)) e u v) (fun x => ga0 (mat m (cl Tmin Tmax x)) e u v c a b)
    (fun x => ga1 (mat m (cl Tmin Tmax x)) e u v c a b)
    (by rw [ha, hb, hc]; exact Dα.1) (by rw [ha, hb, hc]; exact Dα.2) Dβ.1 Dβ.2
    (by rw [ha, hb, hc]; exact Dg.1) (by rw [ha, hb, hc]; exact Dg.2) (by rw [ha, hb, hc]; exact Dh.1) (by rw [ha, hb, hc]; exact Dh.2)
    hbet T δ hδ hδle
  have hmaps : MapsTo (fun z : ℝ => l * z) (Icc 0 1) (Icc 0 l) := by
    intro z hz1
    refine ⟨mul_nonneg hl0.le hz1.1, ?_⟩
    have := mul_le_mul_of_nonneg_left hz1.2 hl0.le
    linarith
  have hder : ∀ z : ℝ, HasDerivWithinAt (fun z : ℝ => l * z) l (Icc 0 1) z := by
    intro z
    simpa using (hasDerivWithinAt_id z (Icc (0 : ℝ) 1)).const_mul l
  have hTI : ∀ z ∈ Icc (0 : ℝ) 1, T - δ * y (l * z) ∈ Icc Tmin Tmax := by
    intro z hz1
    obtain ⟨-, h1, h2, -⟩ := hz _ (hmaps hz1)
    have h3 := mul_le_mul_of_nonneg_left h2 hδ.le
    have h4 := mul_nonneg hδ.le h1
    constructor
    · linarith [hT'.1]
    · linarith [hT.2]
  have hycont : ContinuousOn (fun z => y (l * z)) (Icc 0 1) := by
    have h1 : ContinuousOn y (Icc 0 l) := fun z hz1 => (hz z hz1).1.continuousWithinAt
    exact h1.comp (by fun_prop) hmaps
  have hwcont : ContinuousOn (fun z => w (l * z)) (Icc 0 1) := hwc.comp (by fun_prop) hmaps
  have hThc : ContinuousOn (fun z => T - δ * y (l * z)) (Icc 0 1) := continuousOn_const.sub (continuousOn_const.mul hycont)
  have contK : ∀ {f : ℝ → ℝ}, ((∀ x, |f x| ≤ K) ∧ ∀ x y, |f x - f y| ≤ K * |x - y|) → ContinuousOn (fun z => f (T - δ * y (l * z))) (Icc 0 1) := by
    intro f hf1
    have : UB (fun (_ : Unit) x => f x) := ⟨K, hK, fun _ => hf1⟩
    exact (this.continuous ()).comp_continuousOn hThc
  -- the fields
  let Tb : ℝ → ℝ := fun z => T - δ * y (l * z)
  let dTb : ℝ → ℝ := fun z => -(δ * l * w (l * z))
  let kb : ℝ → Fin 3 → ℝ := fun z => cur (mat m (cl Tmin Tmax (Tb z))) e u v c a b (w (l * z))
  let Jb : ℝ → Fin 3 → ℝ := fun z => (δ * l) • kb z
  let gb : ℝ → Fin 3 → ℝ := fun z => -dTb z • e
  have hgb : ∀ z, gb z = (δ * l) • (w (l * z) • e) := by
    intro z
    change -(-(δ * l * w (l * z))) • e = _
    rw [neg_neg, smul_smul]
  have hEb : ∀ z ∈ Icc (0 : ℝ) 1, (mat m (Tb z)).E (Jb z) (gb z) =
      (δ * l) • (mat m (cl Tmin Tmax (Tb z))).E (kb z) (w (l * z) • e) := by
    intro z hz1
    have hcl : cl Tmin Tmax (Tb z) = Tb z := cl_of_mem (hTI z hz1)
    rw [hgb, hcl]
    exact E_smul _ _ _ _
  have hqb : ∀ z ∈ Icc (0 : ℝ) 1, (mat m (Tb z)).q (Jb z) (gb z) =
      (δ * l) • (mat m (cl Tmin Tmax (Tb z))).q (kb z) (w (l * z) • e) := by
    intro z hz1
    have hcl : cl Tmin Tmax (Tb z) = Tb z := cl_of_mem (hTI z hz1)
    rw [hgb, hcl]
    exact q_smul _ _ _ _
  have hEu : ∀ z ∈ Icc (0 : ℝ) 1, (mat m (Tb z)).E (Jb z) (gb z) ⬝ᵥ u = δ * l * a := by
    intro z hz1
    rw [hEb z hz1, smul_dotProduct, dotProduct_comm _ u, cur_E_u (hdet _), smul_eq_mul]
  have hEv : ∀ z ∈ Icc (0 : ℝ) 1, (mat m (Tb z)).E (Jb z) (gb z) ⬝ᵥ v = δ * l * b := by
    intro z hz1
    rw [hEb z hz1, smul_dotProduct, dotProduct_comm _ v, cur_E_v (hdet _), smul_eq_mul]
  have hqe : ∀ z ∈ Icc (0 : ℝ) 1, (mat m (Tb z)).q (Jb z) (gb z) ⬝ᵥ e = δ * l *
      (alp (mat m (cl Tmin Tmax (Tb z))) e u v c a b + bet (mat m (cl Tmin Tmax (Tb z))) e u v * w (l * z)) := by
    intro z hz1
    rw [hqb z hz1, smul_dotProduct, dotProduct_comm _ e, cur_q, smul_eq_mul]
  have hJE : ∀ z ∈ Icc (0 : ℝ) 1, Jb z ⬝ᵥ (mat m (Tb z)).E (Jb z) (gb z) = δ * l * (δ *
      (ga0 (mat m (cl Tmin Tmax (Tb z))) e u v c a b + ga1 (mat m (cl Tmin Tmax (Tb z))) e u v c a b * w (l * z)) * l) := by
    intro z hz1
    rw [hEb z hz1, smul_dotProduct, dotProduct_smul, cur_heat (hdet _), smul_eq_mul, smul_eq_mul]
    ring
  have hJe : ∀ z, Jb z ⬝ᵥ e = δ * l * c := by
    intro z
    rw [smul_dotProduct, smul_eq_mul]
    exact congrArg (δ * l * ·) (hf'.vec_e _ _ _)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  let B : Block mat T T' :=
    { m := m, e := e, u := u, v := v, frame := hf, area := A / l, area_pos := div_pos hA hl0
      T := Tb, dT := dTb, J := Jb
      E := fun z => (mat m (Tb z)).E (Jb z) (gb z)
      q := fun z => (mat m (Tb z)).q (Jb z) (gb z)
      T_top := by simp [Tb, hy0]
      T_bottom := by
        change T - δ * y (l * 1) = T'
        rw [mul_one, hyl, hδdef]; ring
      T_deriv := by
        intro z hz1
        have h1 := (hz _ (hmaps hz1)).1.comp z (hder z) hmaps
        have h2 := (h1.const_mul δ).const_sub T
        have e1 : dTb z = -(δ * (w (l * z) * l)) := by simp only [dTb]; ring
        rw [e1]
        exact h2
      dT_neg := by
        intro z hz1
        have h1 := (hz _ (hmaps hz1)).2.2.2.1
        have : 0 < δ * l * w (l * z) := by positivity
        exact neg_lt_zero.2 this
      dT_cont := (continuousOn_const.mul hwcont).neg
      J_cont := by
        have c0u := (contK D0).add (hwcont.mul (contK D1))
        have c0v := (contK D0').add (hwcont.mul (contK D1'))
        exact cont_vec c0u c0v (δ * l) c e u v
      transport_E := fun _ _ => rfl
      transport_q := fun _ _ => rfl
      charge := fun z _ => by rw [hJe, hJe]
      energy := by
        intro z hz1
        have h1 := (hz _ (hmaps hz1)).2.2.2.2.2.comp z (hder z) hmaps
        have h2 := h1.const_mul (δ * l)
        rw [hJE z hz1]
        exact h2.congr (fun s hs => hqe s hs) (hqe z hz1)
      potential := fun z hz1 => ⟨by rw [hEu z hz1, hEu 0 h01], by rw [hEv z hz1, hEv 0 h01]⟩ }
  have hC1δ : C1 * δ ≤ (3 * C1 + 2 * C2) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
  refine ⟨B, l, rfl, rfl, rfl, rfl, hl0, hl1.trans hC1δ, rfl, by rw [← hc]; exact hJe 0, ?_, ?_, ?_⟩
  · intro z hz1
    obtain ⟨-, h1, h2, h3, h4, -⟩ := hz _ (hmaps hz1)
    constructor
    · have e1 : -B.dT z - δ = δ * (l * (w (l * z) - 1) + (l - 1)) := by
        change -(-(δ * l * w (l * z))) - δ = _
        ring
      rw [e1, abs_mul, abs_of_pos hδ]
      have h5 : |l * (w (l * z) - 1)| ≤ 2 * (C1 * δ) := by
        rw [abs_mul, abs_of_pos hl0]
        exact mul_le_mul hl2 h4 (abs_nonneg _) (by norm_num)
      have h6 := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h5 hl1)) hδ.le
      have h7 : 0 ≤ 2 * C2 * δ ^ 2 := by positivity
      nlinarith
    · have hTT : |T - δ * y (l * z) - T| = δ * y (l * z) := by
        rw [show T - δ * y (l * z) - T = -(δ * y (l * z)) by ring, abs_neg, abs_of_nonneg (by positivity)]
      have h5 := D0.2 (T - δ * y (l * z)) T
      have h6 := D1.2 (T - δ * y (l * z)) T
      have h5' := D0'.2 (T - δ * y (l * z)) T
      have h6' := D1'.2 (T - δ * y (l * z)) T
      rw [hTT] at h5 h6 h5' h6'
      have Eu := comp_est hK hC1.le hδ hl0 hl2 hl1 h4 h2 h5 h6 (D0.1 T) (D1.1 T) (D1.1 _) Su
      have Ev := comp_est hK hC1.le hδ hl0 hl2 hl1 h4 h2 h5' h6' (D0'.1 T) (D1'.1 T) (D1'.1 _) Sv
      have Ec : |(l - 1) * c| ≤ C1 * δ * K := by
        rw [abs_mul]; exact mul_le_mul hl1 Dc (abs_nonneg _) (by positivity)
      have q1 : 0 ≤ C1 * K * δ := by positivity
      have q2 : 0 ≤ K * δ := by positivity
      have hB1 : C1 * δ * K ≤ C2 * δ := by rw [hC2def]; linarith
      have hB2 : (4 * K + 4 * C1 * K) * δ ≤ C2 * δ := by rw [hC2def]; linarith
      refine (cur_est hf' hc (Ec.trans hB1) (Eu.trans hB2) (Ev.trans hB2)).trans ?_
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have : 0 ≤ 3 * C1 * δ ^ 2 := by positivity
      linarith
  · intro hiso hje
    have hue : u ⬝ᵥ e = 0 := by rw [dotProduct_comm]; exact hf.2.2.2.1
    have hve : v ⬝ᵥ e = 0 := by rw [dotProduct_comm]; exact hf.2.2.2.2.1
    obtain ⟨r1, s1, k1, hi⟩ := hiso _ (cl_mem h.le T)
    have ha0 : a = 0 := by
      rw [ha]
      change fm (mat m (cl Tmin Tmax T)).rho u j - fm (mat m (cl Tmin Tmax T)).S u e = 0
      rw [hi, hje]
      exact eps_iso hue
    have hb0 : b = 0 := by
      rw [hb]
      change fm (mat m (cl Tmin Tmax T)).rho v j - fm (mat m (cl Tmin Tmax T)).S v e = 0
      rw [hi, hje]
      exact eps_iso hve
    intro z hz1
    have hJz : Jb z = (δ * l * c) • e := by
      change (δ * l) • cur (mat m (cl Tmin Tmax (Tb z))) e u v c a b (w (l * z)) = _
      obtain ⟨r2, s2, k2, hi2⟩ := hiso _ (cl_mem h.le (Tb z))
      rw [hi2, ha0, hb0, cur_iso hf', smul_smul]
    obtain ⟨r3, s3, k3, hi3⟩ := hiso (Tb z) (hTI z hz1)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · change Jb z ⬝ᵥ u = 0
      rw [hJz, smul_dotProduct, hf.2.2.2.1, smul_zero]
    · change Jb z ⬝ᵥ v = 0
      rw [hJz, smul_dotProduct, hf.2.2.2.2.1, smul_zero]
    · change (mat m (Tb z)).q (Jb z) (-dTb z • e) ⬝ᵥ u = 0
      rw [hJz, hi3]
      exact q_iso hue
    · change (mat m (Tb z)).q (Jb z) (-dTb z • e) ⬝ᵥ v = 0
      rw [hJz, hi3]
      exact q_iso hve
    · exact (hEu z hz1).trans (by rw [ha0, mul_zero])
    · exact (hEv z hz1).trans (by rw [hb0, mul_zero])
  · intro hS hj0 z hz1
    have hue : u ⬝ᵥ e = 0 := by rw [dotProduct_comm]; exact hf.2.2.2.1
    have hve : v ⬝ᵥ e = 0 := by rw [dotProduct_comm]; exact hf.2.2.2.2.1
    have hc0 : c = 0 := by rw [hc, hj0, zero_dotProduct]
    obtain ⟨s1, hi⟩ := hS _ (cl_mem h.le T)
    have ha0 : a = 0 := by
      rw [ha]
      change fm (mat m (cl Tmin Tmax T)).rho u j - fm (mat m (cl Tmin Tmax T)).S u e = 0
      rw [hi, hj0, fm_zero, fm_scalar, hue, mul_zero, sub_zero]
    have hb0 : b = 0 := by
      rw [hb]
      change fm (mat m (cl Tmin Tmax T)).rho v j - fm (mat m (cl Tmin Tmax T)).S v e = 0
      rw [hi, hj0, fm_zero, fm_scalar, hve, mul_zero, sub_zero]
    change (δ * l) • cur (mat m (cl Tmin Tmax (Tb z))) e u v c a b (w (l * z)) = 0
    obtain ⟨s2, hi2⟩ := hS _ (cl_mem h.le (Tb z))
    rw [hc0, ha0, hb0, cur_cond hi2 hf', smul_zero]

end MaterialSecondLaw
