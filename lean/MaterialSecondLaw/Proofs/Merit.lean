/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.Interval

/-! # Lemma 2: the figure of merit without a magnetic field -/

@[expose] public section

noncomputable section

open Matrix Set

namespace MaterialSecondLaw

local macro "dots" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul] $[$l]?)
local notation "mll" => mul_le_mul_of_nonneg_left
local notation "ctt" => conjTranspose_eq_transpose_of_trivial
local notation "mnp" => mul_nonneg_iff_of_pos_left
local notation "AR" => AdmissibleRatio
local notation "cfst" => continuous_fst
local notation "Mx" => Matrix (Fin 3) (Fin 3) ℝ
local notation "V" => Fin 3 → ℝ

private lemma le_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hc
  have hc' : y < x := not_le.1 hc
  nlinarith

private lemma dnn (v : V) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma unt : ∃ e : V, e ≠ 0 ∧ e ⬝ᵥ e = 1 := by
  have h : (![1, 0, 0] : V) ⬝ᵥ ![1, 0, 0] = 1 := by
    simp [dotProduct, Fin.sum_univ_succ]
  refine ⟨![1, 0, 0], fun h0 => ?_, h⟩
  rw [h0, zero_dotProduct] at h
  exact zero_ne_one h

private lemma elim_J {P Q : Mx} (hs : Pᵀ = P)
    (hp : ∀ J : V, J ≠ 0 → 0 < J ⬝ᵥ P *ᵥ J) (hu : P * Q = 1) (y : V) (s : ℝ) :
    (∀ J : V, 0 ≤ J ⬝ᵥ P *ᵥ J + J ⬝ᵥ y + s) ↔ y ⬝ᵥ Q *ᵥ y ≤ 4 * s := by
  obtain ⟨z, hz⟩ : ∃ z, Q *ᵥ y = z := ⟨_, rfl⟩
  have hy : P *ᵥ z = y := by rw [← hz, mulVec_mulVec, hu, one_mulVec]
  have sym : ∀ u v : V, u ⬝ᵥ P *ᵥ v = v ⬝ᵥ P *ᵥ u := fun u v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
  rw [hz]
  constructor
  · intro h
    have h1 := h ((-(1 / 2) : ℝ) • z)
    dots at h1
    rw [hy, dotProduct_comm z y] at h1
    linarith
  · intro h J
    have h1 : 0 ≤ (J + (1 / 2 : ℝ) • z) ⬝ᵥ P *ᵥ (J + (1 / 2 : ℝ) • z) := by
      by_cases h0 : J + (1 / 2 : ℝ) • z = 0
      · rw [h0, zero_dotProduct]
      · exact (hp _ h0).le
    dots at h1
    rw [sym z J, hy, dotProduct_comm z y] at h1
    linarith

private lemma tle {P K A R Q : Mx} {T c : ℝ} (hT : 0 < T)
    (hPs : Pᵀ = P) (hPp : ∀ J : V, J ≠ 0 → 0 < J ⬝ᵥ P *ᵥ J) (hQ : P * Q = 1)
    (hRs : Rᵀ = R) (hRK : R * K * R = 1) :
    (∀ v : V, v ⬝ᵥ (R * Aᵀ * Q * A * R) *ᵥ v ≤ c / T * (v ⬝ᵥ v)) ↔
      ∀ J g : V, 0 ≤ J ⬝ᵥ P *ᵥ J + J ⬝ᵥ A *ᵥ g + c / (4 * T) * (g ⬝ᵥ K *ᵥ g) := by
  have mv : ∀ (B : Mx) (u v : V),
      u ⬝ᵥ Bᵀ *ᵥ v = (B *ᵥ u) ⬝ᵥ v := fun B u v => by
    rw [dotProduct_mulVec, vecMul_transpose]
  have mR : ∀ u v : V, u ⬝ᵥ R *ᵥ v = (R *ᵥ u) ⬝ᵥ v := fun u v => by
    have := mv R u v
    rwa [hRs] at this
  have hX : ∀ v : V, v ⬝ᵥ (R * Aᵀ * Q * A * R) *ᵥ v =
      (A *ᵥ (R *ᵥ v)) ⬝ᵥ Q *ᵥ (A *ᵥ (R *ᵥ v)) := fun v => by
    rw [← mv, ← mR]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hN : ∀ v : V, (R *ᵥ v) ⬝ᵥ K *ᵥ (R *ᵥ v) = v ⬝ᵥ v := fun v => by
    rw [← mR, mulVec_mulVec, mulVec_mulVec, hRK, one_mulVec]
  have e4 : ∀ k : ℝ, 4 * (c / (4 * T) * k) = c / T * k := fun k => by
    field_simp
  constructor
  · intro h J g
    have hs : R *ᵥ ((K * R) *ᵥ g) = g := by
      rw [mulVec_mulVec, ← Matrix.mul_assoc, hRK, one_mulVec]
    have h1 := h ((K * R) *ᵥ g)
    rw [hX, ← hN, hs] at h1
    refine (elim_J hPs hPp hQ (A *ᵥ g) (c / (4 * T) * (g ⬝ᵥ K *ᵥ g))).2 ?_ J
    rw [e4]
    exact h1
  · intro h v
    have h1 := (elim_J hPs hPp hQ (A *ᵥ (R *ᵥ v)) (c / (4 * T) * ((R *ᵥ v) ⬝ᵥ K *ᵥ (R *ᵥ v)))).1
      fun J => h J (R *ᵥ v)
    rw [e4, hN] at h1
    rw [hX]
    exact h1

private lemma M_eq {c : Coeffs 3} {T : ℝ} (hT : 0 < T) (hn : c.NoField T) (r : ℝ)
    (J g : V) : c.M T r J g =
      J ⬝ᵥ c.rho *ᵥ J + (r - 1) * (J ⬝ᵥ c.S *ᵥ g) + r / T * (g ⬝ᵥ c.kappa *ᵥ g) := by
  have h1 : (c.Sᵀ *ᵥ J) ⬝ᵥ g = J ⬝ᵥ c.S *ᵥ g := by
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hT' : T ≠ 0 := hT.ne'
  unfold Coeffs.M Coeffs.q Coeffs.E
  rw [hn.kelvin, smul_mulVec, add_dotProduct, smul_dotProduct, dotProduct_sub, smul_eq_mul, h1,
    dotProduct_comm (c.kappa *ᵥ g) g]
  field_simp
  ring

private def QF {ι : Type*} (mat : ι → ℝ → Coeffs 3) (T sigma c : ℝ) : Prop :=
  ∀ (m : ι) (J g : V), 0 ≤ J ⬝ᵥ (mat m T).rho *ᵥ J +
    (J ⬝ᵥ (mat m T).S *ᵥ g - sigma * (J ⬝ᵥ g)) + c / (4 * T) * (g ⬝ᵥ (mat m T).kappa *ᵥ g)

section

variable {ι : Type*} {mat : ι → ℝ → Coeffs 3}

private lemma QF_of_adm {T r lam : ℝ} (hT : 0 < T)
    (hn : ∀ m, (mat m T).NoField T) (hr : r ≠ 1) (h : Admissible mat T r lam) :
    QF mat T (lam / (1 - r)) (4 * r / (r - 1) ^ 2) := by
  intro m J g
  have h1 := h m ((r - 1) • J) g
  rw [M_eq hT (hn m)] at h1
  dots at h1
  have ha : r - 1 ≠ 0 := sub_ne_zero.2 hr
  have hb : 1 - r ≠ 0 := sub_ne_zero.2 hr.symm
  have h2 : 0 < (r - 1) ^ 2 := by positivity
  refine (mnp h2).1 (h1.trans_eq ?_)
  generalize J ⬝ᵥ (mat m T).rho *ᵥ J = p
  generalize J ⬝ᵥ (mat m T).S *ᵥ g = b
  generalize J ⬝ᵥ g = e
  generalize g ⬝ᵥ (mat m T).kappa *ᵥ g = k
  have e1 : (r - 1) ^ 2 * (4 * r / (r - 1) ^ 2 / (4 * T) * k) = r / T * k := by
    field_simp
  have e2 : (r - 1) ^ 2 * (lam / (1 - r) * e) = -(lam * ((r - 1) * e)) := by
    have : lam / (1 - r) * (1 - r) = lam := div_mul_cancel₀ _ hb
    calc _ = lam / (1 - r) * (1 - r) * ((1 - r) * e) := by ring
      _ = _ := by rw [this]; ring
  rw [mul_add, mul_add, mul_sub, e1, e2]
  ring

private lemma adm_of_QF {T r sigma z : ℝ} (hT : 0 < T)
    (hn : ∀ m, (mat m T).NoField T) (hp : ∀ m, (mat m T).IsPhysical T)
    (hr : z * (r - 1) ^ 2 ≤ 4 * r) (h : QF mat T sigma z) :
    Admissible mat T r ((1 - r) * sigma) := by
  intro m J g
  have h1 := h m J ((r - 1) • g)
  rw [M_eq hT (hn m)]
  dots at h1
  have hk : 0 ≤ g ⬝ᵥ (mat m T).kappa *ᵥ g := by
    by_cases h0 : g = 0
    · rw [h0, zero_dotProduct]
    · exact ((hp m).kappa_pos g h0).le
  revert h1 hk
  generalize J ⬝ᵥ (mat m T).rho *ᵥ J = p
  generalize J ⬝ᵥ (mat m T).S *ᵥ g = b
  generalize J ⬝ᵥ g = e
  generalize g ⬝ᵥ (mat m T).kappa *ᵥ g = k
  intro h1 hk
  have h2 := mul_le_mul_of_nonneg_right hr (show 0 ≤ k / (4 * T) by positivity)
  have e1 : z / (4 * T) * ((r - 1) * ((r - 1) * k)) = z * (r - 1) ^ 2 * (k / (4 * T)) := by ring
  have e2 : 4 * r * (k / (4 * T)) = r / T * k := by field_simp
  rw [e1] at h1
  rw [e2] at h2
  linarith

private lemma root_iff {w r : ℝ} (hw : 1 ≤ w) :
    (0 ≤ r ∧ (w ^ 2 - 1) * (r - 1) ^ 2 ≤ 4 * r) ↔ (w - 1) / (w + 1) ≤ r ∧ (w - 1) * r ≤ w + 1 := by
  have hw1 : 0 < w + 1 := by linarith
  have fac : (w ^ 2 - 1) * (r - 1) ^ 2 - 4 * r =
      ((w + 1) * r - (w - 1)) * ((w - 1) * r - (w + 1)) := by ring
  rw [div_le_iff₀ hw1]
  constructor
  · rintro ⟨h0, h1⟩
    constructor
    · by_contra hc
      have h2 : (w + 1) * r - (w - 1) < 0 := by linarith [not_le.1 hc]
      have h3 : (w - 1) * r - (w + 1) < 0 := by linarith
      linarith [mul_pos_of_neg_of_neg h2 h3]
    · by_contra hc
      have h3 : 0 < (w - 1) * r - (w + 1) := by linarith [not_le.1 hc]
      have h2 : 0 < (w + 1) * r - (w - 1) := by linarith
      linarith [mul_pos h2 h3]
  · rintro ⟨h2, h3⟩
    have h0 : 0 ≤ r := by
      by_contra hc
      have := mul_neg_of_neg_of_pos (not_le.1 hc) hw1
      linarith
    refine ⟨h0, ?_⟩
    have h4 := mul_nonneg (show 0 ≤ (w + 1) * r - (w - 1) by linarith)
      (show 0 ≤ (w + 1) - (w - 1) * r by linarith)
    linarith

private lemma low_high {T w : ℝ} (hw : 1 ≤ w)
    (hA : ∀ r, AR mat T r ↔ (w - 1) / (w + 1) ≤ r ∧ (w - 1) * r ≤ w + 1) :
    aLow mat T = (w - 1) / (w + 1) ∧ bHigh mat T = (ENNReal.ofReal ((w - 1) / (w + 1)))⁻¹ := by
  have hw1 : 0 < w + 1 := by linarith
  have ha0 : 0 ≤ (w - 1) / (w + 1) := div_nonneg (by linarith) hw1.le
  have ha1 : (w - 1) / (w + 1) ≤ 1 := (div_le_one hw1).2 (by linarith)
  have hmem : AR mat T ((w - 1) / (w + 1)) :=
    (hA _).2 ⟨le_rfl, by linarith [mll ha1 (show 0 ≤ w - 1 by linarith)]⟩
  constructor
  · have hl : IsLeast {r : ℝ | AR mat T r} ((w - 1) / (w + 1)) :=
      ⟨hmem, fun r hr => ((hA r).1 hr).1⟩
    exact hl.csInf_eq
  · unfold bHigh
    rcases ha0.eq_or_lt with h0 | h0
    · have hw' : w - 1 = 0 := by
        rcases div_eq_zero_iff.1 h0.symm with h | h
        · exact h
        · linarith
      rw [← h0, ENNReal.ofReal_zero, ENNReal.inv_zero]
      refine ENNReal.eq_top_of_forall_nnreal_le fun n => ?_
      have hn : AR mat T (n : ℝ) :=
        (hA _).2 ⟨h0.symm.le.trans n.2, by rw [hw', zero_mul]; exact hw1.le⟩
      exact ENNReal.ofReal_coe_nnreal.symm.le.trans (le_iSup₂ (f := fun r (_ : AR mat T r) => ENNReal.ofReal r) (n : ℝ) hn)
    · have hw' : 0 < w - 1 := by
        by_contra hc
        have := div_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hw1.le
        linarith
      rw [← ENNReal.ofReal_inv_of_pos h0, inv_div]
      apply le_antisymm
      · refine iSup₂_le fun r hr => ENNReal.ofReal_le_ofReal ?_
        rw [le_div_iff₀ hw']
        linarith [((hA r).1 hr).2]
      · have hb : AR mat T ((w + 1) / (w - 1)) := by
          refine (hA _).2 ⟨ha1.trans ((one_le_div hw').2 (by linarith)), ?_⟩
          have hne := hw'.ne'
          exact (show (w - 1) * ((w + 1) / (w - 1)) = w + 1 by field_simp).le
        exact le_iSup₂ (f := fun r (_ : AR mat T r) => ENNReal.ofReal r) _ hb

private lemma iso_dot (x : ℝ) (J g : V) :
    J ⬝ᵥ (x • (1 : Mx)) *ᵥ g = x * (J ⬝ᵥ g) := by
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]

private lemma iso_noField (T a b c : ℝ) : (Coeffs.isotropic 3 T a b c).NoField T := by
  constructor <;> simp [Coeffs.isotropic, Matrix.IsSymm, smul_smul]

private lemma QF_iso {T sigma c : ℝ} {rho S kappa : ι → ℝ}
    (hT : 0 < T) (hiso : ∀ m, mat m T = Coeffs.isotropic 3 T (rho m) (S m) (kappa m))
    (hr : ∀ m, 0 < rho m) :
    QF mat T sigma c ↔ ∀ m, T * (S m - sigma) ^ 2 ≤ c * (rho m * kappa m) := by
  unfold QF
  refine forall_congr' fun m => ?_
  have hrm := hr m
  simp only [hiso m, Coeffs.isotropic, iso_dot]
  constructor
  · intro h
    obtain ⟨e, -, he⟩ := unt
    have h1 := h ((-(S m - sigma)) • e) ((2 * rho m) • e)
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, he, mul_one] at h1
    have e1 : c / (4 * T) * (kappa m * (2 * rho m * (2 * rho m))) =
        rho m * (c * (rho m * kappa m)) / T := by
      field_simp
      ring
    rw [e1] at h1
    have h2 : rho m * (S m - sigma) ^ 2 ≤ rho m * (c * (rho m * kappa m)) / T := by
      linarith
    rw [le_div_iff₀ hT] at h2
    refine le_of_mul_le_mul_left ?_ hrm
    linarith
  · intro h J g
    have h0 := dnn ((2 * rho m) • J + (S m - sigma) • g)
    dots at h0
    rw [dotProduct_comm g J] at h0
    have hg := dnn g
    revert h0 hg
    generalize J ⬝ᵥ J = p
    generalize J ⬝ᵥ g = b
    generalize g ⬝ᵥ g = k
    intro h0 hg
    have h1 : (S m - sigma) ^ 2 ≤ c * (rho m * kappa m) / T := by
      rw [le_div_iff₀ hT]
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hg
    refine (mnp (show 0 < 4 * rho m by positivity)).1 ?_
    have e1 : 4 * rho m * (c / (4 * T) * (kappa m * k)) = c * (rho m * kappa m) / T * k := by
      field_simp
    rw [mul_add, e1]
    linarith

end

private lemma pair_le {T a b z x y s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : T * (x - s) ^ 2 ≤ z * a ^ 2) (hy : T * (y - s) ^ 2 ≤ z * b ^ 2) (hT : 0 < T) :
    T * ((x - y) ^ 2 / (a + b) ^ 2) ≤ z := by
  have hab : 0 < a * b := mul_pos ha hb
  have h2 : 0 < (a + b) ^ 2 := by positivity
  rw [← mul_div_assoc, div_le_iff₀ h2]
  refine le_of_mul_le_mul_left ?_ hab
  have h3 := mll hx (show 0 ≤ b * (a + b) by positivity)
  have h4 := mll hy (show 0 ≤ a * (a + b) by positivity)
  have h5 : 0 ≤ T * (b * (x - s) + a * (y - s)) ^ 2 := by positivity
  linarith

private lemma cpt {ι : Type*} [Nonempty ι] {T c : ℝ} {S s : ι → ℝ} (hT : 0 < T)
    (hc : 0 ≤ c) (hs : ∀ m, 0 < s m)
    (h : ∀ m n, T * ((S m - S n) ^ 2 / (s m + s n) ^ 2) ≤ c) :
    ∃ sigma : ℝ, ∀ m, T * (S m - sigma) ^ 2 ≤ c * s m ^ 2 := by
  have ht0 : 0 ≤ √(c / T) := Real.sqrt_nonneg _
  have ht2 : T * √(c / T) ^ 2 = c := by
    rw [Real.sq_sqrt (div_nonneg hc hT.le)]
    field_simp
  revert ht0 ht2
  generalize √(c / T) = t
  intro ht0 ht2
  have key : ∀ m n, S m - t * s m ≤ S n + t * s n := by
    intro m n
    have hsp : 0 < s m + s n := add_pos (hs m) (hs n)
    have h2 : 0 < (s m + s n) ^ 2 := by positivity
    have h1 := h m n
    rw [← mul_div_assoc, div_le_iff₀ h2] at h1
    have h3 : S m - S n ≤ t * (s m + s n) := by
      refine le_of_sq (mul_nonneg ht0 hsp.le) (le_of_mul_le_mul_left ?_ hT)
      calc T * (S m - S n) ^ 2 ≤ c * (s m + s n) ^ 2 := h1
        _ = T * (t * (s m + s n)) ^ 2 := by rw [← ht2]; ring
    linarith
  obtain ⟨n0⟩ : Nonempty ι := inferInstance
  have hb : BddAbove (range fun m => S m - t * s m) :=
    ⟨S n0 + t * s n0, by rintro _ ⟨m, rfl⟩; exact key m n0⟩
  refine ⟨⨆ m, (S m - t * s m), fun n => ?_⟩
  have h1 : S n - t * s n ≤ ⨆ m, (S m - t * s m) := le_ciSup hb n
  have h2 : ⨆ m, (S m - t * s m) ≤ S n + t * s n := ciSup_le fun m => key m n
  revert h1 h2
  generalize (⨆ m, (S m - t * s m)) = x
  intro h1 h2
  have h3 : 0 ≤ (t * s n - (S n - x)) * (t * s n + (S n - x)) :=
    mul_nonneg (by linarith) (by linarith)
  have h4 := mul_nonneg hT.le h3
  have h5 : c * s n ^ 2 = T * (t * s n) ^ 2 := by rw [← ht2]; ring
  rw [h5]
  linarith

private lemma lam_le {A : Mx} (hA : A.IsHermitian) (c : ℝ) :
    lambdaMax A ≤ c ↔ ∀ v : V, v ⬝ᵥ A *ᵥ v ≤ c * (v ⬝ᵥ v) := by
  have hs : spectrum ℝ A = range hA.eigenvalues := hA.spectrum_real_eq_range_eigenvalues
  have h1 : lambdaMax A ≤ c ↔ ∀ i, hA.eigenvalues i ≤ c := by
    unfold lambdaMax
    rw [hs, csSup_le_iff (Set.finite_range _).bddAbove (range_nonempty _)]
    exact forall_mem_range
  have hB : (c • (1 : Mx) - A).IsHermitian := by
    rw [Matrix.IsHermitian, ctt, transpose_sub, transpose_smul, transpose_one,
      ← ctt A, hA.eq]
  have hsB : spectrum ℝ (c • (1 : Mx) - A) = {x | c - x ∈ spectrum ℝ A} := by
    rw [← Algebra.algebraMap_eq_smul_one, ← spectrum.singleton_sub_eq]
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_sub.1 hx
      have ha' : a = c := ha
      have : c - x = b := by rw [← hab, ha']; ring
      show c - x ∈ spectrum ℝ A
      rw [this]
      exact hb
    · intro hx
      exact Set.mem_sub.2 ⟨c, rfl, c - x, hx, by ring⟩
  have h2 : (c • (1 : Mx) - A).PosSemidef ↔ ∀ i, hA.eigenvalues i ≤ c := by
    refine (posSemidef_iff_isHermitian_and_spectrum_nonneg (𝕜 := ℝ)
      (A := c • (1 : Mx) - A)).trans ?_
    rw [hsB, hs]
    constructor
    · rintro ⟨-, h⟩ i
      have h3 : c - hA.eigenvalues i ∈ {x | c - x ∈ range hA.eigenvalues} := ⟨i, by ring⟩
      have h4 : (0 : ℝ) ≤ c - hA.eigenvalues i := h h3
      linarith
    · intro h
      refine ⟨hB, fun x hx => ?_⟩
      obtain ⟨i, hi⟩ : c - x ∈ range hA.eigenvalues := hx
      have h4 := h i
      show (0 : ℝ) ≤ x
      linarith
  refine (h1.trans h2.symm).trans ?_
  rw [posSemidef_iff_dotProduct_mulVec]
  have key : ∀ v : V, star v ⬝ᵥ (c • (1 : Mx) - A) *ᵥ v =
      c * (v ⬝ᵥ v) - v ⬝ᵥ A *ᵥ v := fun v => by
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
  constructor
  · rintro ⟨-, h⟩ v
    have h3 := h v
    rw [key] at h3
    linarith
  · intro h
    refine ⟨hB, fun v => ?_⟩
    rw [key]
    linarith [h v]

open scoped MatrixOrder Matrix.Norms.L2Operator in
private lemma isq {K : Mx} (hK : K.PosDef) :
    (invSqrt K)ᵀ = invSqrt K ∧ invSqrt K * invSqrt K = K⁻¹ := by
  have h0 : (0 : Mx) ≤ K⁻¹ :=
    Matrix.nonneg_iff_posSemidef.2 hK.posSemidef.inv
  unfold invSqrt
  refine ⟨?_, CFC.sqrt_mul_sqrt_self _ h0⟩
  have h1 := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg K⁻¹)).isHermitian
  have h2 := h1.eq
  rwa [ctt] at h2

private lemma posDef_of {P : Mx} (hs : P.IsSymm)
    (hp : ∀ J : V, J ≠ 0 → 0 < J ⬝ᵥ P *ᵥ J) : P.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [Matrix.IsHermitian, ctt]
    exact hs.eq
  · rw [star_trivial]
    exact hp x hx

private lemma term_iff {c : Coeffs 3} {T : ℝ} (hT : 0 < T) (hc : c.IsPhysical T)
    (hn : c.NoField T) (sigma a : ℝ) :
    T * lambdaMax (invSqrt c.kappa * (c.S - sigma • 1)ᵀ * c.rho⁻¹ * (c.S - sigma • 1) *
      invSqrt c.kappa) ≤ a ↔
      ∀ J g : V, 0 ≤ J ⬝ᵥ c.rho *ᵥ J + (J ⬝ᵥ c.S *ᵥ g - sigma * (J ⬝ᵥ g)) +
        a / (4 * T) * (g ⬝ᵥ c.kappa *ᵥ g) := by
  have hKd := posDef_of hn.kappa_symm hc.kappa_pos
  have hPd := posDef_of hn.rho_symm hc.rho_pos
  obtain ⟨hRs, hRR⟩ := isq hKd
  have hKu : c.kappa⁻¹ * c.kappa = 1 :=
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hKd.isUnit)
  have hPu : c.rho * c.rho⁻¹ = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hPd.isUnit)
  have hQs : (c.rho⁻¹)ᵀ = c.rho⁻¹ := by rw [transpose_nonsing_inv, hn.rho_symm.eq]
  have hE : ∀ J g : V, J ⬝ᵥ (c.S - sigma • (1 : Mx)) *ᵥ g =
      J ⬝ᵥ c.S *ᵥ g - sigma * (J ⬝ᵥ g) := fun J g => by
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  simp only [← hE]
  generalize c.S - sigma • (1 : Mx) = A
  revert hRs hRR
  generalize invSqrt c.kappa = R
  intro hRs hRR
  have hRK : R * c.kappa * R = 1 := by
    have h1 : R * (R * c.kappa) = 1 := by rw [← Matrix.mul_assoc, hRR, hKu]
    exact mul_eq_one_comm.1 h1
  have hX : (R * Aᵀ * c.rho⁻¹ * A * R).IsHermitian := by
    rw [Matrix.IsHermitian, ctt]
    simp only [transpose_mul, transpose_transpose, hRs, hQs, Matrix.mul_assoc]
  rw [← le_div_iff₀' hT, lam_le hX]
  exact tle hT hn.rho_symm.eq hc.rho_pos hPu hRs hRK

private lemma ratio_bound {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    {f q : ι → V → ℝ} (hf : Continuous fun p : ι × V => f p.1 p.2)
    (hq : Continuous fun p : ι × V => q p.1 p.2)
    (hf2 : ∀ m (t : ℝ) v, f m (t • v) = t ^ 2 * f m v)
    (hq2 : ∀ m (t : ℝ) v, q m (t • v) = t ^ 2 * q m v)
    (hpos : ∀ m v, v ≠ 0 → 0 < f m v) : ∃ C, 0 < C ∧ ∀ m v, q m v ≤ C * f m v := by
  have hK : IsCompact ((univ : Set ι) ×ˢ Metric.sphere (0 : V) 1) :=
    isCompact_univ.prod (isCompact_sphere 0 1)
  have hne : ∀ v ∈ Metric.sphere (0 : V) 1, v ≠ 0 := by
    intro v hv h0
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hv
    exact zero_ne_one hv
  have hc : ContinuousOn (fun p : ι × V => q p.1 p.2 / f p.1 p.2)
      ((univ : Set ι) ×ˢ Metric.sphere (0 : V) 1) :=
    ContinuousOn.div₀ hq.continuousOn hf.continuousOn fun p hp =>
      (hpos p.1 p.2 (hne p.2 hp.2)).ne'
  obtain ⟨C, hC⟩ := hK.bddAbove_image hc
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun m v => ?_⟩
  by_cases hv : v = 0
  · have a : f m 0 = 0 := by simpa using hf2 m 0 0
    have b : q m 0 = 0 := by simpa using hq2 m 0 0
    rw [hv, a, b, mul_zero]
  · have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    obtain ⟨t, u, hu, huv⟩ : ∃ t : ℝ, ∃ u ∈ Metric.sphere (0 : V) 1, t • u = v := by
      refine ⟨‖v‖, ‖v‖⁻¹ • v, ?_, smul_inv_smul₀ hn.ne' v⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h1 : q m u / f m u ≤ C := hC ⟨(m, u), ⟨mem_univ m, hu⟩, rfl⟩
    have h2 := hpos m u (hne u hu)
    have h3 : q m u ≤ max C 1 * f m u := (div_le_iff₀ h2).1 (h1.trans (le_max_left _ _))
    rw [← huv, hf2, hq2]
    linarith [mll h3 (sq_nonneg t)]

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι] {mat : ι → ℝ → Coeffs 3} {Tmin Tmax : ℝ}

section

variable {T : ℝ} (h : CompactList mat Tmin Tmax) (hT : T ∈ Icc Tmin Tmax)
include h hT

omit [CompactSpace ι] [Nonempty ι] in
private lemma conts : (Continuous fun m => (mat m T).rho) ∧ (Continuous fun m => (mat m T).S) ∧
    Continuous fun m => (mat m T).kappa :=
  have hi : Continuous fun m : ι => (m, T) := by fun_prop
  have hj : ∀ m : ι, (m, T) ∈ (univ : Set ι) ×ˢ Icc Tmin Tmax := fun m => ⟨mem_univ m, hT⟩
  ⟨h.cont_rho.comp_continuous hi hj, h.cont_S.comp_continuous hi hj,
    h.cont_kappa.comp_continuous hi hj⟩

omit [Nonempty ι] in
private lemma exists_QF (sigma : ℝ) : ∃ c, QF mat T sigma c := by
  have hT0 : 0 < T := h.pos.trans_le hT.1
  obtain ⟨cr, cS, ck⟩ := conts h hT
  have c2 : Continuous fun p : ι × V => p.2 := continuous_snd
  have cSg : Continuous fun p : ι × V => (mat p.1 T).S *ᵥ p.2 - sigma • p.2 := by
    have h9 := ((cS.comp cfst).matrix_mulVec c2).sub (c2.const_smul sigma)
    exact h9
  obtain ⟨C1, hC1, h1⟩ := ratio_bound (f := fun m v => v ⬝ᵥ (mat m T).rho *ᵥ v)
    (q := fun _ v => v ⬝ᵥ v)
    (Continuous.dotProduct c2 ((cr.comp cfst).matrix_mulVec c2))
    (Continuous.dotProduct c2 c2)
    (fun m t v => by dots; ring)
    (fun m t v => by dots; ring)
    (fun m v hv => (h.physical m T hT).rho_pos v hv)
  obtain ⟨C2, hC2, h2⟩ := ratio_bound (f := fun m v => v ⬝ᵥ (mat m T).kappa *ᵥ v)
    (q := fun m v => ((mat m T).S *ᵥ v - sigma • v) ⬝ᵥ ((mat m T).S *ᵥ v - sigma • v))
    (Continuous.dotProduct c2 ((ck.comp cfst).matrix_mulVec c2))
    (Continuous.dotProduct cSg cSg)
    (fun m t v => by dots; ring)
    (fun m t v => by
      have e : (mat m T).S *ᵥ (t • v) - sigma • (t • v) = t • ((mat m T).S *ᵥ v - sigma • v) := by
        rw [mulVec_smul, smul_comm sigma t v, smul_sub]
      simp only [e, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring)
    (fun m v hv => (h.physical m T hT).kappa_pos v hv)
  refine ⟨T * C1 * C2, fun m J g => ?_⟩
  have a1 : J ⬝ᵥ J ≤ C1 * (J ⬝ᵥ (mat m T).rho *ᵥ J) := h1 m J
  have a2 : ((mat m T).S *ᵥ g - sigma • g) ⬝ᵥ ((mat m T).S *ᵥ g - sigma • g) ≤
    C2 * (g ⬝ᵥ (mat m T).kappa *ᵥ g) := h2 m g
  have e1 : J ⬝ᵥ (mat m T).S *ᵥ g - sigma * (J ⬝ᵥ g) = J ⬝ᵥ ((mat m T).S *ᵥ g - sigma • g) := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [e1]
  revert a1 a2
  generalize (mat m T).S *ᵥ g - sigma • g = y
  generalize J ⬝ᵥ (mat m T).rho *ᵥ J = p
  generalize g ⬝ᵥ (mat m T).kappa *ᵥ g = k
  intro a1 a2
  have h0 := dnn (J + (C1 / 2) • y)
  dots at h0
  rw [dotProduct_comm y J] at h0
  have e2 : T * C1 * C2 / (4 * T) * k = C1 * C2 / 4 * k := by field_simp
  rw [e2]
  refine (mnp hC1).1 ?_
  have h3 := mll a2 (show 0 ≤ C1 ^ 2 / 4 by positivity)
  linarith

variable (hn : ∀ m, (mat m T).NoField T)
include hn

private lemma mle (sigma c : ℝ) :
    meritAt mat T sigma ≤ c ↔ QF mat T sigma c := by
  have hT0 : 0 < T := h.pos.trans_le hT.1
  unfold meritAt QF
  rw [ciSup_le_iff]
  · exact forall_congr' fun m => term_iff hT0 (h.physical m T hT) (hn m) sigma c
  · obtain ⟨C, hC⟩ := exists_QF h hT sigma
    refine ⟨C, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact (term_iff hT0 (h.physical m T hT) (hn m) sigma C).2 (hC m)

private lemma mnn (sigma : ℝ) : 0 ≤ meritAt mat T sigma := by
  have hT0 : 0 < T := h.pos.trans_le hT.1
  have h1 := (mle h hT hn sigma _).1 le_rfl
  obtain ⟨m⟩ : Nonempty ι := inferInstance
  obtain ⟨e, he, -⟩ := unt
  have h2 := h1 m 0 e
  have hk := (h.physical m T hT).kappa_pos e he
  simp only [zero_dotProduct, mul_zero, sub_zero, zero_add] at h2
  by_contra hc
  have h3 := mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (not_le.1 hc) (show 0 < 4 * T by positivity)) hk
  linarith

private lemma exists_min :
    ∃ s0, ∀ s, meritAt mat T s0 ≤ meritAt mat T s := by
  have lsc : LowerSemicontinuous (meritAt mat T) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    have e : meritAt mat T ⁻¹' Iic y = ⋂ (m : ι), ⋂ (J : V), ⋂ (g : V),
        {s : ℝ | 0 ≤ J ⬝ᵥ (mat m T).rho *ᵥ J + (J ⬝ᵥ (mat m T).S *ᵥ g - s * (J ⬝ᵥ g)) +
          y / (4 * T) * (g ⬝ᵥ (mat m T).kappa *ᵥ g)} := by
      ext s
      refine (mle h hT hn s y).trans ?_
      constructor
      · intro hs
        exact mem_iInter.2 fun m => mem_iInter.2 fun J => mem_iInter.2 fun g => hs m J g
      · intro hs m J g
        exact mem_iInter.1 (mem_iInter.1 (mem_iInter.1 hs m) J) g
    rw [e]
    refine isClosed_iInter fun m => isClosed_iInter fun J => isClosed_iInter fun g => ?_
    exact isClosed_le continuous_const (by fun_prop)
  obtain ⟨L, U, hLU⟩ : ∃ L U : ℝ, ∀ s, meritAt mat T s ≤ meritAt mat T 0 → L ≤ s ∧ s ≤ U := by
    obtain ⟨m⟩ : Nonempty ι := inferInstance
    obtain ⟨e, -, he⟩ := unt
    refine ⟨e ⬝ᵥ (mat m T).S *ᵥ e - e ⬝ᵥ (mat m T).rho *ᵥ e -
        meritAt mat T 0 / (4 * T) * (e ⬝ᵥ (mat m T).kappa *ᵥ e),
      e ⬝ᵥ (mat m T).S *ᵥ e + e ⬝ᵥ (mat m T).rho *ᵥ e +
        meritAt mat T 0 / (4 * T) * (e ⬝ᵥ (mat m T).kappa *ᵥ e), fun s hs => ?_⟩
    have h1 := (mle h hT hn s _).1 hs
    have h2 := h1 m e e
    have h3 := h1 m (-e) e
    simp only [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, he] at h2 h3
    constructor <;> linarith
  obtain ⟨s0, -, hs0⟩ := LowerSemicontinuousOn.exists_isMinOn (s := Icc (min L 0) (max U 0))
    ⟨0, min_le_right _ _, le_max_right _ _⟩ isCompact_Icc (lsc.lowerSemicontinuousOn _)
  have hs1 := isMinOn_iff.1 hs0
  refine ⟨s0, fun s => ?_⟩
  rcases le_total (meritAt mat T s) (meritAt mat T 0) with h1 | h1
  · obtain ⟨h2, h3⟩ := hLU s h1
    exact hs1 s ⟨(min_le_left _ _).trans h2, h3.trans (le_max_left _ _)⟩
  · exact (hs1 0 ⟨min_le_right _ _, le_max_right _ _⟩).trans h1

private lemma min_facts :
    (∃ s0, meritAt mat T s0 = zT mat T) ∧ (∀ s, zT mat T ≤ meritAt mat T s) ∧ 0 ≤ zT mat T := by
  have hb : BddBelow (range (meritAt mat T)) :=
    ⟨0, by rintro _ ⟨s, rfl⟩; exact mnn h hT hn s⟩
  have hle : ∀ s, zT mat T ≤ meritAt mat T s := fun s => ciInf_le hb s
  obtain ⟨s0, hs0⟩ := exists_min h hT hn
  exact ⟨⟨s0, le_antisymm (le_ciInf hs0) (hle s0)⟩, hle, le_ciInf fun s => mnn h hT hn s⟩

private lemma adm_iff (r : ℝ) :
    AdmissibleRatio mat T r ↔ 0 ≤ r ∧ zT mat T * (r - 1) ^ 2 ≤ 4 * r := by
  have hT0 : 0 < T := h.pos.trans_le hT.1
  obtain ⟨⟨s0, hs0⟩, hle, -⟩ := min_facts h hT hn
  constructor
  · rintro ⟨h0, lam, hl⟩
    refine ⟨h0, ?_⟩
    by_cases hr : r = 1
    · rw [hr]; norm_num
    · have h1 := (mle h hT hn _ _).2 (QF_of_adm hT0 hn hr hl)
      have h2 : 0 < (r - 1) ^ 2 := by
        have := sub_ne_zero.2 hr
        positivity
      exact (le_div_iff₀ h2).1 ((hle _).trans h1)
  · rintro ⟨h0, h1⟩
    exact ⟨h0, (1 - r) * s0, adm_of_QF hT0 hn (fun m => h.physical m T hT) h1
      ((mle h hT hn s0 _).1 hs0.le)⟩

end

/-- Without a magnetic field: the minimum `zT` over `σ` is attained, `a = (√(1+zT) - 1)/(√(1+zT) + 1)`, and `b = 1/a` with `1/0 = ∞`. -/
theorem prove_zT (h : CompactList mat Tmin Tmax) {T : ℝ} (hT : T ∈ Icc Tmin Tmax) (hsymm : ∀ m, (mat m T).NoField T) :
    (∃ sigma : ℝ, IsLeast (range (meritAt mat T)) (meritAt mat T sigma) ∧ meritAt mat T sigma = zT mat T) ∧ 0 ≤ zT mat T ∧
      aLow mat T = (√(1 + zT mat T) - 1) / (√(1 + zT mat T) + 1) ∧
      bHigh mat T = (ENNReal.ofReal (aLow mat T))⁻¹ := by
  obtain ⟨⟨s0, hs0⟩, hle, hz⟩ := min_facts h hT hsymm
  have hw2 : √(1 + zT mat T) ^ 2 = 1 + zT mat T := Real.sq_sqrt (by linarith)
  have hw : 1 ≤ √(1 + zT mat T) := le_of_sq (Real.sqrt_nonneg _) (by rw [hw2]; linarith)
  have hA : ∀ r, AdmissibleRatio mat T r ↔
      (√(1 + zT mat T) - 1) / (√(1 + zT mat T) + 1) ≤ r ∧
        (√(1 + zT mat T) - 1) * r ≤ √(1 + zT mat T) + 1 := by
    intro r
    have e : √(1 + zT mat T) ^ 2 - 1 = zT mat T := by linarith
    rw [adm_iff h hT hsymm r, ← root_iff hw, e]
  obtain ⟨h1, h2⟩ := low_high hw hA
  refine ⟨⟨s0, ⟨mem_range_self s0, ?_⟩, hs0⟩, hz, h1, ?_⟩
  · rintro _ ⟨s, rfl⟩
    rw [hs0]
    exact hle s
  · rw [h1]
    exact h2

/-- For isotropic entries `z` is the figure of merit of the best couple. -/
theorem prove_zT_couple (h : CompactList mat Tmin Tmax) {T : ℝ} (hT : T ∈ Icc Tmin Tmax) (rho S kappa : ι → ℝ)
    (hiso : ∀ m, mat m T = Coeffs.isotropic 3 T (rho m) (S m) (kappa m)) :
    IsGreatest (range fun p : ι × ι => T * ((S p.1 - S p.2) ^ 2 / (√(rho p.1 * kappa p.1) + √(rho p.2 * kappa p.2)) ^ 2)) (zT mat T) := by
  have hT0 : 0 < T := h.pos.trans_le hT.1
  obtain ⟨e, he0, he⟩ := unt
  have hr : ∀ m, 0 < rho m := fun m => by
    have h1 := (h.physical m T hT).rho_pos e he0
    simp only [hiso m, Coeffs.isotropic, iso_dot, he, mul_one] at h1
    exact h1
  have hk : ∀ m, 0 < kappa m := fun m => by
    have h1 := (h.physical m T hT).kappa_pos e he0
    simp only [hiso m, Coeffs.isotropic, iso_dot, he, mul_one] at h1
    exact h1
  have hn : ∀ m, (mat m T).NoField T := fun m => by
    rw [hiso m]
    exact iso_noField _ _ _ _
  obtain ⟨cr, cS, ck⟩ := conts h hT
  have cr' : Continuous rho := by
    have e1 : rho = fun m => (mat m T).rho 0 0 := by
      funext m
      simp [hiso m, Coeffs.isotropic]
    rw [e1]
    exact cr.matrix_elem 0 0
  have cS' : Continuous S := by
    have e1 : S = fun m => (mat m T).S 0 0 := by
      funext m
      simp [hiso m, Coeffs.isotropic]
    rw [e1]
    exact cS.matrix_elem 0 0
  have ck' : Continuous kappa := by
    have e1 : kappa = fun m => (mat m T).kappa 0 0 := by
      funext m
      simp [hiso m, Coeffs.isotropic]
    rw [e1]
    exact ck.matrix_elem 0 0
  have hs : ∀ m, 0 < √(rho m * kappa m) := fun m => Real.sqrt_pos.2 (mul_pos (hr m) (hk m))
  have hs2 : ∀ m, √(rho m * kappa m) ^ 2 = rho m * kappa m := fun m =>
    Real.sq_sqrt (mul_pos (hr m) (hk m)).le
  obtain ⟨⟨s0, hs0⟩, hle, -⟩ := min_facts h hT hn
  have h0 := (QF_iso hT0 hiso hr).1 ((mle h hT hn s0 _).1 hs0.le)
  have hup : ∀ p : ι × ι, T * ((S p.1 - S p.2) ^ 2 /
      (√(rho p.1 * kappa p.1) + √(rho p.2 * kappa p.2)) ^ 2) ≤ zT mat T := fun p =>
    pair_le (s := s0) (hs p.1) (hs p.2) (by rw [hs2]; exact h0 p.1) (by rw [hs2]; exact h0 p.2) hT0
  have hc : Continuous fun p : ι × ι => T * ((S p.1 - S p.2) ^ 2 /
      (√(rho p.1 * kappa p.1) + √(rho p.2 * kappa p.2)) ^ 2) := by
    have h9 : Continuous fun p : ι × ι => (S p.1 - S p.2) ^ 2 /
        (√(rho p.1 * kappa p.1) + √(rho p.2 * kappa p.2)) ^ 2 :=
      Continuous.div₀ (by fun_prop) (by fun_prop)
        fun p => (pow_pos (add_pos (hs p.1) (hs p.2)) 2).ne'
    exact continuous_const.fun_mul h9
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  have hp1 := isMaxOn_iff.1 hp
  have hq0 : 0 ≤ T * ((S p.1 - S p.2) ^ 2 /
      (√(rho p.1 * kappa p.1) + √(rho p.2 * kappa p.2)) ^ 2) := by positivity
  obtain ⟨sigma, hsig⟩ := cpt (S := S) (s := fun m => √(rho m * kappa m)) hT0 hq0 hs
    fun m n => hp1 (m, n) (mem_univ _)
  have h1 : meritAt mat T sigma ≤ T * ((S p.1 - S p.2) ^ 2 /
      (√(rho p.1 * kappa p.1) + √(rho p.2 * kappa p.2)) ^ 2) := (mle h hT hn sigma _).2 ((QF_iso hT0 hiso hr).2 fun m => by
    have h2 := hsig m
    simp only [hs2] at h2
    exact h2)
  refine ⟨⟨p, le_antisymm (hup p) ((hle sigma).trans h1)⟩, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact hup q

end MaterialSecondLaw
