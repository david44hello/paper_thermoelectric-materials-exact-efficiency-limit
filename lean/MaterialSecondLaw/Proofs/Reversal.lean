/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.Interval

/-! # Lemma 3: reversal of the magnetic field -/

@[expose] public section

noncomputable section

open Matrix Set

namespace MaterialSecondLaw

private lemma tr_dot {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℝ) :
    (Aᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ A *ᵥ y := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

private lemma tr_quad {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ Aᵀ *ᵥ x = x ⬝ᵥ A *ᵥ x := by
  rw [dotProduct_comm, tr_dot]

/-- The form `M_r` if the Peltier matrix is `T Nᵀ`. -/
private lemma M_formula {d : ℕ} (c : Coeffs d) (N : Matrix (Fin d) (Fin d) ℝ) (T r : ℝ)
    (hPi : c.Pi = T • Nᵀ) (J g : Fin d → ℝ) :
    c.M T r J g = r * ((T * (J ⬝ᵥ N *ᵥ g) + g ⬝ᵥ c.kappa *ᵥ g) / T) +
      (J ⬝ᵥ c.rho *ᵥ J - J ⬝ᵥ c.S *ᵥ g) := by
  unfold Coeffs.M Coeffs.q Coeffs.E
  rw [hPi, add_dotProduct, Matrix.smul_mulVec, smul_dotProduct, tr_dot,
    dotProduct_comm (c.kappa *ᵥ g) g, dotProduct_sub, smul_eq_mul]

/-- The form at `B` with the ratio `r` is the form at `-B` with the ratio `1/r` and the vector `-r g`. -/
private lemma M_reversal {d : ℕ} (c c' : Coeffs d) {T r : ℝ} (hT : T ≠ 0) (hr : r ≠ 0) (lam : ℝ)
    (hrho : c'.rho = c.rhoᵀ) (hkappa : c'.kappa = c.kappaᵀ)
    (hPi : c.Pi = T • c'.Sᵀ) (hPi' : c'.Pi = T • c.Sᵀ) (J g : Fin d → ℝ) :
    c'.M T r⁻¹ J ((-r) • g) + (-(lam * r⁻¹)) * (J ⬝ᵥ ((-r) • g)) =
      c.M T r J g + lam * (J ⬝ᵥ g) := by
  rw [M_formula c c'.S T r hPi, M_formula c' c.S T r⁻¹ hPi', hrho, hkappa]
  simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, tr_quad]
  field_simp
  ring

/-- If `r > 0` is admissible for the list `mat`, then `1/r` is admissible for the list with the reversed field. -/
private lemma admissibleRatio_inv {κ : Type*} {d : ℕ} (mat mat' : κ → ℝ → Coeffs d) {T r : ℝ}
    (hT : T ≠ 0) (hr : 0 < r)
    (hrho : ∀ m, (mat' m T).rho = (mat m T).rhoᵀ) (hkappa : ∀ m, (mat' m T).kappa = (mat m T).kappaᵀ)
    (hPi : ∀ m, (mat m T).Pi = T • (mat' m T).Sᵀ) (hPi' : ∀ m, (mat' m T).Pi = T • (mat m T).Sᵀ)
    (h : AdmissibleRatio mat T r) : AdmissibleRatio mat' T r⁻¹ := by
  obtain ⟨_, lam, hlam⟩ := h
  refine ⟨(inv_pos.mpr hr).le, -(lam * r⁻¹), ?_⟩
  intro m J g
  have hg : (-r) • ((-r⁻¹) • g) = g := by
    rw [smul_smul, neg_mul_neg, mul_inv_cancel₀ hr.ne', one_smul]
  have key := M_reversal (mat m T) (mat' m T) hT hr.ne' lam (hrho m) (hkappa m) (hPi m) (hPi' m)
    J ((-r⁻¹) • g)
  rw [hg] at key
  rw [key]
  exact hlam m J _

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]

/-- If the Onsager-Casimir relations hold for all entries in the fields `B` and `-B`, then `b(B) = 1 / a(-B)` (with `1/0 = ∞`). -/
theorem prove_reversal {mat : (Fin 3 → ℝ) → ι → ℝ → Coeffs 3} {Tmin Tmax T : ℝ} (B : Fin 3 → ℝ)
    (h : CompactList (mat B) Tmin Tmax) (h' : CompactList (mat (-B)) Tmin Tmax) (hT : T ∈ Icc Tmin Tmax)
    (hrho : ∀ m, (mat (-B) m T).rho = (mat B m T).rhoᵀ) (hkappa : ∀ m, (mat (-B) m T).kappa = (mat B m T).kappaᵀ)
    (hPi : ∀ m, (mat B m T).Pi = T • (mat (-B) m T).Sᵀ) (hPi' : ∀ m, (mat (-B) m T).Pi = T • (mat B m T).Sᵀ) :
    bHigh (mat B) T = (ENNReal.ofReal (aLow (mat (-B)) T))⁻¹ := by
  have hT0 : T ≠ 0 := (lt_of_lt_of_le h.pos hT.1).ne'
  have hrho' : ∀ m, (mat B m T).rho = (mat (-B) m T).rhoᵀ := fun m => by
    rw [hrho m, Matrix.transpose_transpose]
  have hkappa' : ∀ m, (mat B m T).kappa = (mat (-B) m T).kappaᵀ := fun m => by
    rw [hkappa m, Matrix.transpose_transpose]
  have fwd : ∀ r : ℝ, 0 < r → AdmissibleRatio (mat B) T r → AdmissibleRatio (mat (-B)) T r⁻¹ :=
    fun r hr => admissibleRatio_inv (mat B) (mat (-B)) hT0 hr hrho hkappa hPi hPi'
  have bwd : ∀ r : ℝ, 0 < r → AdmissibleRatio (mat (-B)) T r → AdmissibleRatio (mat B) T r⁻¹ :=
    fun r hr => admissibleRatio_inv (mat (-B)) (mat B) hT0 hr hrho' hkappa' hPi' hPi
  obtain ⟨I1, -, -, -⟩ := prove_interval h hT
  obtain ⟨I2, ha0, ha1, hb1⟩ := prove_interval h' hT
  -- every ratio between `a(-B)` and `1` is admissible at `-B`
  have low : ∀ s : ℝ, aLow (mat (-B)) T ≤ s → s ≤ 1 → AdmissibleRatio (mat (-B)) T s :=
    fun s hs hs1 => (I2 s).2 ⟨hs, (ENNReal.ofReal_le_one.2 hs1).trans hb1⟩
  apply le_antisymm
  · unfold bHigh
    refine iSup₂_le fun r hr => ?_
    rcases le_or_gt r 0 with hr0 | hr0
    · rw [ENNReal.ofReal_of_nonpos hr0]
      simp
    · rw [ENNReal.le_inv_iff_le_inv, ← ENNReal.ofReal_inv_of_pos hr0]
      exact ENNReal.ofReal_le_ofReal ((I2 r⁻¹).1 (fwd r hr0 hr)).1
  · rcases ha0.eq_or_lt with ha | ha
    · have htop : bHigh (mat B) T = ⊤ := by
        refine ENNReal.eq_top_of_forall_nnreal_le fun n => ?_
        have hpos : (0 : ℝ) < max (n : ℝ) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
        have h1 : AdmissibleRatio (mat (-B)) T (max (n : ℝ) 1)⁻¹ :=
          low _ (by rw [← ha]; exact (inv_pos.mpr hpos).le) (inv_le_one_of_one_le₀ (le_max_right _ _))
        have h2 := bwd _ (inv_pos.mpr hpos) h1
        rw [inv_inv] at h2
        have h3 : ENNReal.ofReal (n : ℝ) ≤ ENNReal.ofReal (max (n : ℝ) 1) :=
          ENNReal.ofReal_le_ofReal (le_max_left _ _)
        rw [ENNReal.ofReal_coe_nnreal] at h3
        exact h3.trans ((I1 _).1 h2).2
      rw [htop]
      exact le_top
    · rw [← ENNReal.ofReal_inv_of_pos ha]
      exact ((I1 _).1 (bwd _ ha (low _ le_rfl ha1))).2

end MaterialSecondLaw
