/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.Stage

/-! # Many thin steps through one interval of temperatures

If each thin stage loses at most `C δ² |F|` against `Φ`, then `k` equal steps lose at most a constant times `1 / k`. -/

@[expose] public section

noncomputable section

open Matrix Set

namespace MaterialSecondLaw

variable {ι : Type*} {mat : ι → ℝ → Coeffs 3}

/-- What the proof of the converse uses on the interval `[lo, hi]`: thin stages for all flows of the set `P`, with a loss of the second order against `Φ`,
and the elementary properties of `Φ` on `P`. -/
structure StepSystem (mat : ι → ℝ → Coeffs 3) (L : Prop) (lo hi C δ0 : ℝ) (P : Set ℝ) : Prop where
  C_nonneg : 0 ≤ C
  δ0_pos : 0 < δ0
  step : ∀ T ∈ Icc lo hi, ∀ T' ∈ Icc lo hi, 0 < T - T' → T - T' ≤ δ0 → ∀ F ∈ P, ∃ o : Option (Stage mat T T'),
    o.elim 0 Stage.heatTop = F ∧ o.elim 0 Stage.heatBottom ∈ P ∧ o.elim 0 Stage.heatBottom ≤ Phi mat T T' F + C * (T - T') ^ 2 * |F| ∧
      |o.elim 0 Stage.heatBottom| ≤ (1 + C * (T - T') ^ 2) * |F| ∧ (L → ∀ s ∈ o, Stage.IsCouple s)
  phi_mem : ∀ T ∈ Icc lo hi, ∀ T' ∈ Icc lo hi, T' ≤ T → ∀ F ∈ P, Phi mat T T' F ∈ P
  phi_le : ∀ T ∈ Icc lo hi, ∀ T' ∈ Icc lo hi, T' ≤ T → ∀ x ∈ P, ∀ y ∈ P, ∀ e : ℝ, 0 ≤ e → x ≤ y + e → Phi mat T T' x ≤ Phi mat T T' y + e
  phi_comp : ∀ T ∈ Icc lo hi, ∀ T' ∈ Icc lo hi, ∀ T'' ∈ Icc lo hi, T'' ≤ T' → T' ≤ T → ∀ F ∈ P, Phi mat T' T'' (Phi mat T T' F) = Phi mat T T'' F

private lemma Phi_self (T F : ℝ) : Phi mat T T F = F := by
  simp [Phi, intLow, intHigh]

/-- The descent through one interval. `R t F` says that a plate of the temperature `t` is reached with the flow `F` leaving it, `ρ` is the supply at the plates. -/
lemma StepSystem.descend {L : Prop} {lo hi C δ0 : ℝ} {P : Set ℝ} (S : StepSystem mat L lo hi C δ0 P) (hlt : lo < hi) (R : ℝ → ℝ → Prop) (ρ : ℝ → ℝ)
    (hρ : ∀ x ∈ Ioo lo hi, ρ x = 0)
    (hext : ∀ t ∈ Icc lo hi, ∀ t' ∈ Icc lo hi, t' < t → ∀ F, R t F → ∀ o : Option (Stage mat t t'), o.elim 0 Stage.heatTop = F →
      (L → ∀ s ∈ o, Stage.IsCouple s) → R t' (ρ t' + o.elim 0 Stage.heatBottom))
    {F : ℝ} (hF : F ∈ P) (hR : R hi F) {ε : ℝ} (hε : 0 < ε) : ∃ F' ∈ P, R lo (ρ lo + F') ∧ F' ≤ Phi mat hi lo F + ε := by
  have hC := S.C_nonneg
  have hδ0 := S.δ0_pos
  have hD : 0 < hi - lo := sub_pos.2 hlt
  set M : ℝ := Real.exp (C * (hi - lo) ^ 2) with hM
  have hM0 : 0 < M := Real.exp_pos _
  have hA : 0 ≤ C * (hi - lo) ^ 2 * (M * |F|) := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt ((hi - lo) / δ0 + C * (hi - lo) ^ 2 * (M * |F|) / ε + 1)
  have hk1 : (hi - lo) / δ0 < k := by
    have : 0 ≤ C * (hi - lo) ^ 2 * (M * |F|) / ε := by positivity
    linarith
  have hk2 : C * (hi - lo) ^ 2 * (M * |F|) / ε < k := by
    have : 0 ≤ (hi - lo) / δ0 := by positivity
    linarith
  have hk3 : (1 : ℝ) < k := by
    have : 0 ≤ (hi - lo) / δ0 := by positivity
    have : 0 ≤ C * (hi - lo) ^ 2 * (M * |F|) / ε := by positivity
    linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hkN : k ≠ 0 := by rintro rfl; simp at hk0
  set δ : ℝ := (hi - lo) / k with hδ
  have hδpos : 0 < δ := div_pos hD hk0
  have hkδ : k * δ = hi - lo := by rw [hδ]; field_simp
  have hδle : δ ≤ δ0 := by
    rw [hδ, div_le_iff₀ hk0]
    rw [div_lt_iff₀ hδ0] at hk1
    linarith
  have hkδ2 : k * (C * δ ^ 2) ≤ C * (hi - lo) ^ 2 := by
    have e : k * (C * δ ^ 2) = C * ((hi - lo) * δ) := by rw [← hkδ]; ring
    rw [e]
    have : δ ≤ hi - lo := by rw [← hkδ]; nlinarith
    exact mul_le_mul_of_nonneg_left (by nlinarith) hC
  have hx0 : 0 ≤ C * δ ^ 2 := by positivity
  have hpow : ∀ m ≤ k, (1 + C * δ ^ 2) ^ m ≤ M := by
    intro m hm
    have h1 : (1 + C * δ ^ 2) ^ m ≤ Real.exp (C * δ ^ 2) ^ m := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (C * δ ^ 2)]) m
    refine h1.trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_trans ?_ hkδ2)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hx0
  have hmem : ∀ m : ℕ, m ≤ k → hi - m * δ ∈ Icc lo hi := by
    intro m hm
    have h1 : (m : ℝ) * δ ≤ k * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hδpos.le
    have h2 : 0 ≤ (m : ℝ) * δ := by positivity
    exact ⟨by linarith, by linarith⟩
  have hhi : hi ∈ Icc lo hi := ⟨hlt.le, le_rfl⟩
  have main : ∀ m : ℕ, m ≤ k → ∃ F' ∈ P, R (hi - m * δ) ((if m = k then ρ lo else 0) + F') ∧
      F' ≤ Phi mat hi (hi - m * δ) F + m * (C * δ ^ 2 * (M * |F|)) ∧ |F'| ≤ (1 + C * δ ^ 2) ^ m * |F| := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨F, hF, ?_, ?_, ?_⟩
      · simpa [hkN.symm] using hR
      · simp [Phi_self]
      · simp
    | succ m ih =>
      intro hm
      have hmk : m < k := hm
      obtain ⟨F1, hF1, hR1, hle1, habs1⟩ := ih hmk.le
      rw [ite_eq_right hmk.ne, zero_add] at hR1
      have ht := hmem m hmk.le
      have ht' := hmem (m + 1) hm
      have hdiff : (hi - m * δ) - (hi - (m + 1 : ℕ) * δ) = δ := by push_cast; ring
      have hlt' : hi - (m + 1 : ℕ) * δ < hi - m * δ := by linarith
      obtain ⟨o, ho1, ho2, ho3, ho4, ho5⟩ := S.step _ ht _ ht' (by rw [hdiff]; exact hδpos) (by rw [hdiff]; exact hδle) F1 hF1
      rw [hdiff] at ho3 ho4
      refine ⟨_, ho2, ?_, ?_, ?_⟩
      · have h1 := hext _ ht _ ht' hlt' F1 hR1 o ho1 ho5
        convert h1 using 2
        split_ifs with h2
        · rw [h2, hkδ, sub_sub_cancel]
        · refine (hρ _ ⟨?_, ?_⟩).symm
          · have h3 : ((m + 1 : ℕ) : ℝ) < k := by exact_mod_cast lt_of_le_of_ne hm h2
            have := mul_lt_mul_of_pos_right h3 hδpos
            linarith
          · have := ht.2
            linarith
      · have h1 : Phi mat (hi - m * δ) (hi - (m + 1 : ℕ) * δ) F1 ≤ Phi mat hi (hi - (m + 1 : ℕ) * δ) F + m * (C * δ ^ 2 * (M * |F|)) := by
          rw [← S.phi_comp hi hhi _ ht _ ht' hlt'.le ht.2 F hF]
          exact S.phi_le _ ht _ ht' hlt'.le _ hF1 _ (S.phi_mem _ hhi _ ht ht.2 F hF) _ (by positivity) hle1
        have h2 : C * δ ^ 2 * |F1| ≤ C * δ ^ 2 * (M * |F|) :=
          mul_le_mul_of_nonneg_left (habs1.trans (mul_le_mul_of_nonneg_right (hpow m hmk.le) (abs_nonneg _))) hx0
        push_cast at h1 ho3 ⊢
        linarith
      · refine ho4.trans ?_
        rw [pow_succ' (1 + C * δ ^ 2) m, mul_assoc]
        exact mul_le_mul_of_nonneg_left habs1 (by positivity)
  obtain ⟨F', hF', hR', hle, -⟩ := main k le_rfl
  rw [ite_eq_left rfl, hkδ, sub_sub_cancel] at hR'
  rw [hkδ, sub_sub_cancel] at hle
  refine ⟨F', hF', hR', hle.trans ?_⟩
  have e : k * (C * δ ^ 2 * (M * |F|)) = C * (hi - lo) ^ 2 * (M * |F|) / k := by
    rw [hδ]; field_simp
  rw [div_lt_iff₀ hε] at hk2
  have : C * (hi - lo) ^ 2 * (M * |F|) / k ≤ ε := by
    rw [div_le_iff₀ hk0]; linarith
  linarith

/-! ### `Φ` for a flow downward -/

private lemma aLow_nonneg' (T : ℝ) : 0 ≤ aLow mat T := Real.sInf_nonneg fun _ hr => hr.1

private lemma intLow_nonneg' {T' T : ℝ} (h0 : 0 < T') (h : T' ≤ T) : 0 ≤ intLow mat T' T :=
  intervalIntegral.integral_nonneg h fun s hs => div_nonneg (aLow_nonneg' s) (h0.trans_le hs.1).le

variable [Finite ι] [Nonempty ι] {Tmin Tmax c0 : ℝ}

private lemma intLow_integrable (h : LipschitzList mat Tmin Tmax c0) {T T' : ℝ} (hT : T ∈ Icc Tmin Tmax) (hT' : T' ∈ Icc Tmin Tmax) :
    IntervalIntegrable (fun s => aLow mat s / s) MeasureTheory.volume T' T := by
  obtain ⟨-, K, hK⟩ := prove_regular_low h
  have hc : ContinuousOn (aLow mat) (Icc Tmin Tmax) := by
    refine LipschitzOnWith.continuousOn (K := K.toNNReal) (LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_)
    rw [Real.dist_eq, Real.dist_eq]
    exact (hK x hx y hy).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (abs_nonneg _))
  refine ContinuousOn.intervalIntegrable ((hc.div continuousOn_id fun s hs => (h.pos.trans_le hs.1).ne').mono ?_)
  exact (convex_Icc Tmin Tmax).ordConnected.uIcc_subset hT' hT

omit [Finite ι] [Nonempty ι] in
private lemma Phi_of_nonneg {T T' F : ℝ} (hF : 0 ≤ F) : Phi mat T T' F = F * Real.exp (-intLow mat T' T) := ite_eq_left hF

omit [Finite ι] [Nonempty ι] in
lemma Phi_nonneg_of_nonneg {T T' F : ℝ} (hF : 0 ≤ F) : 0 ≤ Phi mat T T' F := by
  rw [Phi_of_nonneg hF]; exact mul_nonneg hF (Real.exp_pos _).le

/-- For flows downward no bound for `b` is needed. -/
lemma stepSystem_down (h : LipschitzList mat Tmin Tmax c0) {lo hi : ℝ} (hlo : Tmin ≤ lo) (hhi : hi ≤ Tmax) :
    ∃ C δ0 : ℝ, StepSystem mat (IsotropicOn mat (Icc Tmin Tmax)) lo hi C δ0 (Ici 0) := by
  obtain ⟨C, hC, δ0, hδ0, hs⟩ := stage_down h
  have hsub : Icc lo hi ⊆ Icc Tmin Tmax := Icc_subset_Icc hlo hhi
  refine ⟨C, δ0, hC.le, hδ0, ?_, ?_, ?_, ?_⟩
  · intro T hT T' hT' h1 h2 F hF
    rcases (mem_Ici.1 hF).eq_or_lt with rfl | hF
    · exact ⟨none, by simp [Phi]⟩
    · obtain ⟨s, a1, a2, a3, a4, a5⟩ := hs T (hsub hT) T' (hsub hT') h1 h2 F hF
      refine ⟨some s, a1, a4, a2, a3, fun hL s' hs' => ?_⟩
      obtain rfl := Option.some_injective _ hs'
      exact a5 hL
  · intro T _ T' _ _ F hF
    exact Phi_nonneg_of_nonneg hF
  · intro T _ T' hT' hle x hx y hy e he hxy
    rw [Phi_of_nonneg hx, Phi_of_nonneg hy]
    have hα : Real.exp (-intLow mat T' T) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (intLow_nonneg' (h.pos.trans_le (hsub hT').1) hle))
    have h1 := mul_le_mul_of_nonneg_right hxy (Real.exp_pos (-intLow mat T' T)).le
    have h2 := mul_le_mul_of_nonneg_left hα he
    linarith
  · intro T hT T' hT' T'' hT'' _ _ F hF
    have hl : intLow mat T'' T' + intLow mat T' T = intLow mat T'' T :=
      intervalIntegral.integral_add_adjacent_intervals (intLow_integrable h (hsub hT') (hsub hT'')) (intLow_integrable h (hsub hT) (hsub hT'))
    rw [Phi_of_nonneg (Phi_nonneg_of_nonneg hF), Phi_of_nonneg hF, Phi_of_nonneg hF, ← hl, neg_add, Real.exp_add]
    ring

omit [Finite ι] [Nonempty ι] in
private lemma LipschitzList.restrict (h : LipschitzList mat Tmin Tmax c0) {lo hi : ℝ} (hlo : Tmin ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ Tmax) :
    LipschitzList mat lo hi c0 := by
  have hsub : Icc lo hi ⊆ Icc Tmin Tmax := Icc_subset_Icc hlo hhi
  obtain ⟨K, hK⟩ := h.lip
  exact ⟨h.pos.trans_le hlo, hle, h.c0_pos, ⟨K, fun m T hT T' hT' => hK m T (hsub hT) T' (hsub hT')⟩, fun m T hT => h.strict m T (hsub hT)⟩

/-- If `b` is bounded on the interval, all flows are possible. -/
lemma stepSystem_all (h : LipschitzList mat Tmin Tmax c0) {lo hi : ℝ} (hlo : Tmin ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ Tmax)
    (hb : HighBounded mat (Icc lo hi)) : ∃ C δ0 : ℝ, StepSystem mat (IsotropicOn mat (Icc Tmin Tmax)) lo hi C δ0 univ := by
  have hsub : Icc lo hi ⊆ Icc Tmin Tmax := Icc_subset_Icc hlo hhi
  have h' := h.restrict hlo hle hhi
  obtain ⟨C1, hC1, δ1, hδ1, hs1⟩ := stage_down h'
  obtain ⟨C2, hC2, δ2, hδ2, hs2⟩ := stage_up h' hb
  have hiso : IsotropicOn mat (Icc Tmin Tmax) → IsotropicOn mat (Icc lo hi) := fun hL m T hT => hL m T (hsub hT)
  let _ : TopologicalSpace ι := ⊥
  have _ : DiscreteTopology ι := ⟨rfl⟩
  have hcl := h'.compactList
  refine ⟨max C1 C2, min δ1 δ2, hC1.le.trans (le_max_left _ _), lt_min hδ1 hδ2, ?_, fun _ _ _ _ _ _ _ => mem_univ _, ?_, ?_⟩
  · intro T hT T' hT' h1 h2 F _
    have hC : ∀ C ≤ max C1 C2, C * (T - T') ^ 2 * |F| ≤ max C1 C2 * (T - T') ^ 2 * |F| := fun C hC => by gcongr
    rcases lt_trichotomy F 0 with hF | rfl | hF
    · obtain ⟨s, a1, a2, a3, a5⟩ := hs2 T hT T' hT' h1 (h2.trans (min_le_right _ _)) F hF
      have := hC C2 (le_max_right _ _)
      refine ⟨some s, a1, mem_univ _, a2.trans (by linarith), a3.trans (by linarith), fun hL s' hs' => ?_⟩
      obtain rfl := Option.some_injective _ hs'
      exact a5 (hiso hL)
    · exact ⟨none, by simp [Phi]⟩
    · obtain ⟨s, a1, a2, a3, a4, a5⟩ := hs1 T hT T' hT' h1 (h2.trans (min_le_left _ _)) F hF
      have := hC C1 (le_max_left _ _)
      refine ⟨some s, a1, mem_univ _, a2.trans (by linarith), a3.trans (by linarith), fun hL s' hs' => ?_⟩
      obtain rfl := Option.some_injective _ hs'
      exact a5 (hiso hL)
  · intro T hT T' hT' hle' x _ y _ e he hxy
    obtain ⟨p1, p2, -⟩ := prove_Phi hcl hb hT hT' hT' le_rfl hle'
    have h1 := p1 hxy
    have h2 := (abs_le.1 (p2 (y + e) y)).2
    rw [add_sub_cancel_left, abs_of_nonneg he] at h2
    linarith
  · intro T hT T' hT' T'' hT'' h1 h2 F _
    exact (prove_Phi hcl hb hT hT' hT'' h1 h2).2.2 F

end MaterialSecondLaw
