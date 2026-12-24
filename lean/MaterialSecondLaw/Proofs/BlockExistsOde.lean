/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.BlockExistsBasic

/-! # The differential equation of a thin block (helper for `exists_block`) -/

@[expose] public section

noncomputable section

open Set
open scoped NNReal

namespace MaterialSecondLaw

namespace BlockExists

/-- A bounded Lipschitz vector field has a solution on `[0, 2]`. -/
lemma exists_solution {F : ℝ × ℝ → ℝ × ℝ} {K M : ℝ≥0} (hF : LipschitzWith K F) (hM : ∀ x, ‖F x‖ ≤ M) (x0 : ℝ × ℝ) :
    ∃ f : ℝ → ℝ × ℝ, f 0 = x0 ∧ ∀ t ∈ Icc (0 : ℝ) 2, HasDerivWithinAt f (F (f t)) (Icc 0 2) t := by
  have h : IsPicardLindelof (fun _ => F) (⟨0, by norm_num⟩ : Icc (0 : ℝ) 2) x0 (2 * M) 0 M K := by
    refine IsPicardLindelof.of_time_independent (fun x _ => hM x) hF.lipschitzOnWith ?_
    simp [mul_comm]
  exact h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

lemma mean_value {f f' : ℝ → ℝ} {C a b : ℝ} (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hC : ∀ x ∈ Icc a b, |f' x| ≤ C) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : |f y - f x| ≤ C * |y - x| := by
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf (by simpa only [Real.norm_eq_abs] using hC) (convex_Icc a b) hx hy

/-- The scalar problem: `y' = w`, where `χ = α + β w` obeys `χ' = δ (G0 + G1 w)`, all coefficients taken at `T - δ y`. -/
theorem ode (K b0 : ℝ) (hK : 0 ≤ K) (hb0 : 0 < b0) : ∃ C : ℝ, 0 < C ∧ ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ α β G0 G1 : ℝ → ℝ,
    (∀ x, |α x| ≤ K) → (∀ x y, |α x - α y| ≤ K * |x - y|) → (∀ x, |β x| ≤ K) → (∀ x y, |β x - β y| ≤ K * |x - y|) →
    (∀ x, |G0 x| ≤ K) → (∀ x y, |G0 x - G0 y| ≤ K * |x - y|) → (∀ x, |G1 x| ≤ K) → (∀ x y, |G1 x - G1 y| ≤ K * |x - y|) →
    (∀ x, b0 ≤ β x) → ∀ T δ : ℝ, 0 < δ → δ ≤ δ0 → ∃ (y w : ℝ → ℝ) (l : ℝ), 0 < l ∧ l ≤ 2 ∧ |l - 1| ≤ C * δ ∧ y 0 = 0 ∧ y l = 1 ∧
      ContinuousOn w (Icc 0 l) ∧ ∀ z ∈ Icc 0 l, HasDerivWithinAt y (w z) (Icc 0 l) z ∧ 0 ≤ y z ∧ y z ≤ 1 ∧ 0 < w z ∧ |w z - 1| ≤ C * δ ∧
        HasDerivWithinAt (fun s => α (T - δ * y s) + β (T - δ * y s) * w s) (δ * (G0 (T - δ * y z) + G1 (T - δ * y z) * w z)) (Icc 0 l) z := by
  obtain ⟨W, hWdef⟩ : ∃ W, W = (3 * K + 1) * b0⁻¹ := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G, G = K + K * W := ⟨_, rfl⟩
  obtain ⟨C1, hC1def⟩ : ∃ C1, C1 = (2 * G + 4 * K * W) * b0⁻¹ := ⟨_, rfl⟩
  have hW : 0 ≤ W := by rw [hWdef]; positivity
  have hG : 0 ≤ G := by rw [hGdef]; positivity
  have hC1 : 0 ≤ C1 := by rw [hC1def]; positivity
  refine ⟨2 * C1 + 1, by positivity, (2 * G + 4 * C1 + 1)⁻¹, by positivity, ?_⟩
  intro α β G0 G1 hα hα' hβ hβ' hG0 hG0' hG1 hG1' hβb T δ hδ hδ0
  have hδ1 : δ * (2 * G + 4 * C1 + 1) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hδ0 (show 0 ≤ 2 * G + 4 * C1 + 1 by positivity)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  have hδG : δ * (2 * G) ≤ 1 := by nlinarith
  have hδC : δ * C1 ≤ 1 / 4 := by nlinarith
  obtain ⟨χ0, hχ0⟩ : ∃ χ0, χ0 = α T + β T := ⟨_, rfl⟩
  have hχ0K : |χ0| ≤ 2 * K := by
    rw [hχ0]; exact (abs_add_le _ _).trans (by linarith [hα T, hβ T])
  -- the vector field
  have uα : UB (fun (_ : Unit) x => α x) := ⟨K, hK, fun _ => ⟨hα, hα'⟩⟩
  have uβ : UB (fun (_ : Unit) x => β x) := ⟨K, hK, fun _ => ⟨hβ, hβ'⟩⟩
  have uG0 : UB (fun (_ : Unit) x => G0 x) := ⟨K, hK, fun _ => ⟨hG0, hG0'⟩⟩
  have uG1 : UB (fun (_ : Unit) x => G1 x) := ⟨K, hK, fun _ => ⟨hG1, hG1'⟩⟩
  have hs : ∀ (_ : Unit) (x y : ℝ × ℝ), dist (T - δ * x.1) (T - δ * y.1) ≤ δ * dist x y := by
    intro _ x y
    have h1 : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
    rw [Real.dist_eq] at h1 ⊢
    have : T - δ * x.1 - (T - δ * y.1) = -(δ * (x.1 - y.1)) := by ring
    rw [this, abs_neg, abs_mul, abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left h1 hδ.le
  have uc : UB (fun (_ : Unit) (x : ℝ × ℝ) => cl (χ0 - 1) (χ0 + 1) x.2) := by
    refine ⟨|χ0| + 1, by positivity, fun _ => ⟨fun x => ?_, fun x y => ?_⟩⟩
    · have h1 := cl_mem (show χ0 - 1 ≤ χ0 + 1 by linarith) x.2
      rw [abs_le]
      constructor
      · linarith [h1.1, neg_abs_le χ0]
      · linarith [h1.2, le_abs_self χ0]
    · have h1 : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
      rw [Real.dist_eq] at h1
      have h2 := cl_lip (χ0 - 1) (χ0 + 1) x.2 y.2
      have h3 : 0 ≤ |χ0| * dist x y := by positivity
      nlinarith
  obtain ⟨ww, hww⟩ : ∃ ww : ℝ × ℝ → ℝ, ww = fun x => (cl (χ0 - 1) (χ0 + 1) x.2 - α (T - δ * x.1)) * (β (T - δ * x.1))⁻¹ := ⟨_, rfl⟩
  have uw : UB (fun (_ : Unit) x => ww x) := by
    rw [hww]
    exact (uc.sub (uα.comp hδ.le hs)).mul ((uβ.comp hδ.le hs).inv hb0 (fun _ x => hβb _))
  have uz : UB (fun (_ : Unit) (x : ℝ × ℝ) => δ * (G0 (T - δ * x.1) + G1 (T - δ * x.1) * ww x)) :=
    (UB.const (K := |δ|) (fun _ => le_rfl)).mul ((uG0.comp hδ.le hs).add ((uG1.comp hδ.le hs).mul uw))
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → ℝ × ℝ, F = fun x => (ww x, δ * (G0 (T - δ * x.1) + G1 (T - δ * x.1) * ww x)) := ⟨_, rfl⟩
  have hsol : ∃ f : ℝ → ℝ × ℝ, f 0 = (0, χ0) ∧ ∀ t ∈ Icc (0 : ℝ) 2, HasDerivWithinAt f (F (f t)) (Icc 0 2) t := by
    obtain ⟨K1, hK1, h1⟩ := uw
    obtain ⟨K2, hK2, h2⟩ := uz
    refine exists_solution (K := ⟨max K1 K2, le_max_of_le_left hK1⟩) (M := ⟨max K1 K2, le_max_of_le_left hK1⟩) ?_ ?_ _
    · refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [hF, Prod.dist_eq]
      refine max_le ?_ ?_
      · rw [Real.dist_eq]
        exact ((h1 ()).2 x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
      · rw [Real.dist_eq]
        exact ((h2 ()).2 x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
    · intro x
      rw [hF, Prod.norm_def]
      refine max_le ?_ ?_
      · rw [Real.norm_eq_abs]; exact ((h1 ()).1 x).trans (le_max_left _ _)
      · rw [Real.norm_eq_abs]; exact ((h2 ()).1 x).trans (le_max_right _ _)
  obtain ⟨f, hf0, hf⟩ := hsol
  have hy : ∀ t ∈ Icc (0 : ℝ) 2, HasDerivWithinAt (fun s => (f s).1) (ww (f t)) (Icc 0 2) t := by
    intro t ht
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hf t ht)
    rw [hF] at h1
    exact h1
  have hχ : ∀ t ∈ Icc (0 : ℝ) 2, HasDerivWithinAt (fun s => (f s).2)
      (δ * (G0 (T - δ * (f t).1) + G1 (T - δ * (f t).1) * ww (f t))) (Icc 0 2) t := by
    intro t ht
    have h1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hf t ht)
    rw [hF] at h1
    exact h1
  have h02 : (0 : ℝ) ∈ Icc (0 : ℝ) 2 := by norm_num
  -- bounds
  have hwW : ∀ x, |ww x| ≤ W := by
    intro x
    have hb := hb0.trans_le (hβb (T - δ * x.1))
    have h1 := cl_mem (show χ0 - 1 ≤ χ0 + 1 by linarith) x.2
    have h2 := abs_le.1 hχ0K
    have h3 := abs_le.1 (hα (T - δ * x.1))
    simp only [hww]
    rw [hWdef, abs_mul, abs_of_pos (inv_pos.2 hb)]
    refine mul_le_mul ?_ (inv_anti₀ hb0 (hβb _)) (by positivity) (by positivity)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hGG : ∀ x w : ℝ, |w| ≤ W → |δ * (G0 x + G1 x * w)| ≤ δ * G := by
    intro x w hw
    rw [abs_mul, abs_of_pos hδ]
    refine mul_le_mul_of_nonneg_left ?_ hδ.le
    refine (abs_add_le _ _).trans ?_
    rw [hGdef, abs_mul]
    exact add_le_add (hG0 x) (mul_le_mul (hG1 x) hw (abs_nonneg _) hK)
  have hz2 : ∀ z ∈ Icc (0 : ℝ) 2, |z - 0| ≤ 2 := by
    intro z hz; rw [sub_zero, abs_of_nonneg hz.1]; exact hz.2
  have hyb : ∀ z ∈ Icc (0 : ℝ) 2, |(f z).1| ≤ 2 * W := by
    intro z hz
    have h1 := mean_value hy (fun x _ => hwW _) h02 hz
    simp only [hf0, sub_zero] at h1
    have h2 := hz2 z hz
    rw [sub_zero] at h2
    nlinarith
  have hχb : ∀ z ∈ Icc (0 : ℝ) 2, |(f z).2 - χ0| ≤ δ * (2 * G) := by
    intro z hz
    have h1 := mean_value hχ (fun x _ => hGG _ _ (hwW _)) h02 hz
    simp only [hf0] at h1
    have h2 := mul_le_mul_of_nonneg_left (hz2 z hz) (show 0 ≤ δ * G by positivity)
    linarith
  have hχw : ∀ z ∈ Icc (0 : ℝ) 2, (f z).2 = α (T - δ * (f z).1) + β (T - δ * (f z).1) * ww (f z) := by
    intro z hz
    have hb := hb0.trans_le (hβb (T - δ * (f z).1))
    have h1 := abs_le.1 ((hχb z hz).trans hδG)
    simp only [hww]
    rw [cl_of_mem (show (f z).2 ∈ Icc (χ0 - 1) (χ0 + 1) from ⟨by linarith [h1.1], by linarith [h1.2]⟩)]
    field_simp
    ring
  have hw1 : ∀ z ∈ Icc (0 : ℝ) 2, |ww (f z) - 1| ≤ C1 * δ := by
    intro z hz
    have hb := hb0.trans_le (hβb (T - δ * (f z).1))
    have e : ww (f z) - 1 = (((f z).2 - χ0) - (α (T - δ * (f z).1) - α T) - (β (T - δ * (f z).1) - β T)) * (β (T - δ * (f z).1))⁻¹ := by
      rw [hχw z hz, hχ0]
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hb), hC1def]
    have hT : |T - δ * (f z).1 - T| ≤ δ * (2 * W) := by
      have : T - δ * (f z).1 - T = -(δ * (f z).1) := by ring
      rw [this, abs_neg, abs_mul, abs_of_pos hδ]
      exact mul_le_mul_of_nonneg_left (hyb z hz) hδ.le
    have h1 := (hα' (T - δ * (f z).1) T).trans (mul_le_mul_of_nonneg_left hT hK)
    have h2 := (hβ' (T - δ * (f z).1) T).trans (mul_le_mul_of_nonneg_left hT hK)
    have h3 : |((f z).2 - χ0) - (α (T - δ * (f z).1) - α T) - (β (T - δ * (f z).1) - β T)| ≤ (2 * G + 4 * K * W) * δ := by
      refine (abs_sub _ _).trans ?_
      have := abs_sub ((f z).2 - χ0) (α (T - δ * (f z).1) - α T)
      have := hχb z hz
      nlinarith
    have h4 := mul_le_mul h3 (inv_anti₀ hb0 (hβb (T - δ * (f z).1))) (by positivity) (by positivity)
    calc _ ≤ _ := h4
      _ = _ := by ring
  have hyz : ∀ z ∈ Icc (0 : ℝ) 2, ∀ z' ∈ Icc (0 : ℝ) 2, |((f z').1 - z') - ((f z).1 - z)| ≤ C1 * δ * |z' - z| := by
    intro z hz z' hz'
    exact mean_value (f := fun s => (f s).1 - s) (f' := fun s => ww (f s) - 1)
      (fun x hx => (hy x hx).sub (hasDerivWithinAt_id x _)) hw1 hz hz'
  have hycont : ContinuousOn (fun s => (f s).1) (Icc 0 2) := fun z hz => (hy z hz).continuousWithinAt
  have hfcont : ContinuousOn f (Icc 0 2) := fun z hz => (hf z hz).continuousWithinAt
  have h22 : (2 : ℝ) ∈ Icc (0 : ℝ) 2 := by norm_num
  have h1mem : (1 : ℝ) ∈ Icc ((f 0).1) ((f 2).1) := by
    have h1 := hyz 0 h02 2 h22
    simp only [hf0, sub_zero] at h1 ⊢
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    have := (abs_le.1 h1).1
    exact ⟨by norm_num, by nlinarith⟩
  obtain ⟨l, hl, hyl⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2) hycont h1mem
  have hyl : (f l).1 = 1 := hyl
  have hl0 : 0 < l := by
    rcases hl.1.eq_or_lt with h | h
    · rw [← h, hf0] at hyl; norm_num at hyl
    · exact h
  have hsub : Icc 0 l ⊆ Icc (0 : ℝ) 2 := Icc_subset_Icc le_rfl hl.2
  have hC1δ : 0 ≤ C1 * δ := by positivity
  refine ⟨fun s => (f s).1, fun s => ww (f s), l, hl0, hl.2, ?_, by simp [hf0], hyl, ?_, ?_⟩
  · have h1 := hyz 0 h02 l hl
    rw [hyl, hf0, sub_zero, sub_zero, sub_zero, abs_of_pos hl0, abs_sub_comm] at h1
    have := mul_le_mul_of_nonneg_left hl.2 hC1δ
    linarith
  · exact (uw.continuous ()).comp_continuousOn (hfcont.mono hsub)
  · intro z hz
    have hz' := hsub hz
    have hw := hw1 z hz'
    have hw' := (abs_le.1 hw).1
    refine ⟨(hy z hz').mono hsub, ?_, ?_, by linarith, by linarith, ?_⟩
    · have h1 := hyz 0 h02 z hz'
      rw [hf0, sub_zero, sub_zero, sub_zero, abs_of_nonneg hz.1] at h1
      have := (abs_le.1 h1).1
      show 0 ≤ (f z).1
      nlinarith [hz.1]
    · have h1 := hyz z hz' l hl
      rw [hyl, abs_of_nonneg (sub_nonneg.2 hz.2)] at h1
      have := (abs_le.1 h1).1
      show (f z).1 ≤ 1
      nlinarith [sub_nonneg.2 hz.2]
    · exact ((hχ z hz').mono hsub).congr (fun s hs => (hχw s (hsub hs)).symm) (hχw z hz').symm

end BlockExists

end MaterialSecondLaw
