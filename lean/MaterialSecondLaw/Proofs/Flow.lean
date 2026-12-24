/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Defs.Main
public import MaterialSecondLaw.Proofs.Interval

/-! # Lemma 6: the largest work that a downward flow of heat can give -/

@[expose] public section

noncomputable section

open Matrix Set

namespace MaterialSecondLaw

/-! ### Real numbers -/

private lemma aux_mono {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Monotone (fun F : ℝ => if 0 ≤ F then F * α else F * β) := by
  intro x y hxy
  by_cases hx : 0 ≤ x
  · have hy : 0 ≤ y := hx.trans hxy
    simp only [ite_eq_left hx, ite_eq_left hy]
    exact mul_le_mul_of_nonneg_right hxy hα.le
  · by_cases hy : 0 ≤ y
    · simp only [ite_eq_right hx, ite_eq_left hy]
      have h1 : 0 ≤ y * α := mul_nonneg hy hα.le
      have h2 : 0 ≤ -x * β := mul_nonneg (by linarith [not_le.1 hx]) hβ.le
      linarith
    · simp only [ite_eq_right hx, ite_eq_right hy]
      exact mul_le_mul_of_nonneg_right hxy hβ.le

private lemma aux_sub_le {α β : ℝ} (hα1 : α ≤ 1) (hβ1 : β ≤ 1) {x y : ℝ} (hxy : x ≤ y) :
    (if 0 ≤ y then y * α else y * β) - (if 0 ≤ x then x * α else x * β) ≤ y - x := by
  by_cases hx : 0 ≤ x
  · have hy : 0 ≤ y := hx.trans hxy
    simp only [ite_eq_left hx, ite_eq_left hy]
    have h1 : 0 ≤ (y - x) * (1 - α) := mul_nonneg (by linarith) (by linarith)
    linarith
  · have hx' : x < 0 := not_le.1 hx
    by_cases hy : 0 ≤ y
    · simp only [ite_eq_right hx, ite_eq_left hy]
      have h1 : 0 ≤ y * (1 - α) := mul_nonneg hy (by linarith)
      have h2 : 0 ≤ -x * (1 - β) := mul_nonneg (by linarith) (by linarith)
      linarith
    · simp only [ite_eq_right hx, ite_eq_right hy]
      have h1 : 0 ≤ (y - x) * (1 - β) := mul_nonneg (by linarith) (by linarith)
      linarith

private lemma aux_lip {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hα1 : α ≤ 1) (hβ1 : β ≤ 1) (x y : ℝ) :
    |(if 0 ≤ x then x * α else x * β) - (if 0 ≤ y then y * α else y * β)| ≤ |x - y| := by
  rcases le_total x y with hxy | hxy
  · have h1 : (if 0 ≤ x then x * α else x * β) ≤ (if 0 ≤ y then y * α else y * β) := aux_mono hα hβ hxy
    have h2 := aux_sub_le hα1 hβ1 hxy
    rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2 hxy)]
    exact h2
  · have h1 : (if 0 ≤ y then y * α else y * β) ≤ (if 0 ≤ x then x * α else x * β) := aux_mono hα hβ hxy
    have h2 := aux_sub_le hα1 hβ1 hxy
    rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2 hxy)]
    exact h2

/-! ### The flow with fixed factors -/

/-- the flow with the factor `E i (i + 1)` in the place of `Φ` -/
private def linFlow (E : ℕ → ℕ → ℝ) (Q : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => Q i
  | k + 1, i => linFlow E Q k (i + 1) * E i (i + 1) + Q i

private lemma linFlow_zero (E : ℕ → ℕ → ℝ) (Q : ℕ → ℝ) (i : ℕ) : linFlow E Q 0 i = Q i := by
  simp only [linFlow]

private lemma linFlow_succ (E : ℕ → ℕ → ℝ) (Q : ℕ → ℝ) (k i : ℕ) :
    linFlow E Q (k + 1) i = linFlow E Q k (i + 1) * E i (i + 1) + Q i := by
  simp only [linFlow]

private lemma linFlow_sum {E : ℕ → ℕ → ℝ} {n : ℕ} (Q : ℕ → ℝ) (h1 : ∀ i, E i i = 1)
    (hE : ∀ i j k, i ≤ n → j ≤ n → k ≤ n → E i j * E j k = E i k) (k : ℕ) :
    ∀ i, i + k ≤ n → linFlow E Q k i = ∑ j ∈ Finset.range (k + 1), E i (i + j) * Q (i + j) := by
  induction k with
  | zero =>
    intro i _
    rw [linFlow_zero, Finset.sum_range_one, Nat.add_zero, h1, one_mul]
  | succ k ih =>
    intro i hi
    rw [linFlow_succ, ih (i + 1) (by omega), Finset.sum_mul,
      Finset.sum_range_succ' (fun j => E i (i + j) * Q (i + j)) (k + 1)]
    beta_reduce
    rw [show i + 0 = i from rfl, h1, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < k + 1 := Finset.mem_range.1 hj
    have e : i + (j + 1) = i + 1 + j := by omega
    rw [e, ← hE i (i + 1) (i + 1 + j) (by omega) (by omega) (by omega)]
    ring

private lemma T_mono {T : ℕ → ℝ} {n : ℕ} (hmono : ∀ i < n, T i < T (i + 1)) {i j : ℕ} (hij : i ≤ j) :
    j ≤ n → T i ≤ T j := by
  induction hij with
  | refl => intro _; exact le_rfl
  | step hk ih => intro hj; exact (ih (Nat.le_of_succ_le hj)).trans (hmono _ hj).le

/-- the half-open steps do not meet -/
private lemma step_unique {T : ℕ → ℝ} {n : ℕ} (hmono : ∀ i < n, T i < T (i + 1)) {i j : ℕ} (hi : i < n) (hj : j < n) {s : ℝ}
    (h1 : T i < s) (h2 : s < T (i + 1)) (h3 : T j ≤ s) (h4 : s < T (j + 1)) : j = i := by
  rcases lt_trichotomy j i with hl | he | hl
  · have := T_mono hmono (show j + 1 ≤ i from hl) hi.le
    linarith
  · exact he
  · have := T_mono hmono (show i + 1 ≤ j from hl) hj.le
    linarith

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι] {d : ℕ} {mat : ι → ℝ → Coeffs d} {Tmin Tmax : ℝ}

/-! ### Integrals -/

private lemma ii_div (hpos : 0 < Tmin) {f : ℝ → ℝ} (hf : Measurable (fun s : Icc Tmin Tmax => f s)) {C : ℝ}
    (hC : ∀ s ∈ Icc Tmin Tmax, |f s| ≤ C) {x y : ℝ} (hx : x ∈ Icc Tmin Tmax) (hy : y ∈ Icc Tmin Tmax) :
    IntervalIntegrable (fun s => f s / s) MeasureTheory.volume x y := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x hx)
  have hm : Measurable (fun s : Icc Tmin Tmax => f s / (s : ℝ)) := hf.div measurable_subtype_coe
  have hae : AEMeasurable (fun s : ℝ => f s / s) (MeasureTheory.volume.restrict (Icc Tmin Tmax)) :=
    aemeasurable_restrict_of_measurable_subtype (f := fun s : ℝ => f s / s) measurableSet_Icc hm
  have hbd : ∀ s ∈ Icc Tmin Tmax, ‖f s / s‖ ≤ C / Tmin := by
    intro s hs
    have hs0 : 0 < s := hpos.trans_le hs.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hs0]
    exact div_le_div₀ hC0 (hC s hs) hpos hs.1
  have h1 : MeasureTheory.IntegrableOn (fun s : ℝ => f s / s) (Icc Tmin Tmax) MeasureTheory.volume :=
    MeasureTheory.IntegrableOn.of_bound measure_Icc_lt_top hae.aestronglyMeasurable (C / Tmin)
      ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).2 (MeasureTheory.ae_of_all _ hbd))
  exact (h1.mono_set (Set.uIcc_subset_Icc hx hy)).intervalIntegrable

private lemma ab_facts (h : CompactList mat Tmin Tmax) (hb : HighBounded mat (Icc Tmin Tmax)) :
    ∃ C : ℝ, ∀ s ∈ Icc Tmin Tmax, bHigh mat s ≠ ⊤ ∧ 0 ≤ aLow mat s ∧ aLow mat s ≤ 1 ∧ 1 ≤ (bHigh mat s).toReal ∧
      (bHigh mat s).toReal ≤ C := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨(ENNReal.ofReal B).toReal, fun s hs => ?_⟩
  obtain ⟨-, h0, h1, h2⟩ := prove_interval h hs
  have hne : bHigh mat s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hB s hs)
  refine ⟨hne, h0, h1, ?_, ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB s hs)⟩
  have h3 := ENNReal.toReal_mono hne h2
  rwa [ENNReal.toReal_one] at h3

private lemma ii_low (h : CompactList mat Tmin Tmax) (hb : HighBounded mat (Icc Tmin Tmax)) {x y : ℝ}
    (hx : x ∈ Icc Tmin Tmax) (hy : y ∈ Icc Tmin Tmax) :
    IntervalIntegrable (fun s => aLow mat s / s) MeasureTheory.volume x y := by
  obtain ⟨C, hC⟩ := ab_facts h hb
  refine ii_div (f := aLow mat) (C := 1) h.pos (prove_measurable_ab h).1 (fun s hs => ?_) hx hy
  obtain ⟨-, h0, h1, -, -⟩ := hC s hs
  rwa [abs_of_nonneg h0]

private lemma ii_high (h : CompactList mat Tmin Tmax) (hb : HighBounded mat (Icc Tmin Tmax)) {x y : ℝ}
    (hx : x ∈ Icc Tmin Tmax) (hy : y ∈ Icc Tmin Tmax) :
    IntervalIntegrable (fun s => (bHigh mat s).toReal / s) MeasureTheory.volume x y := by
  obtain ⟨C, hC⟩ := ab_facts h hb
  refine ii_div (f := fun s => (bHigh mat s).toReal) (C := C) h.pos (prove_measurable_ab h).2.ennreal_toReal
    (fun s hs => ?_) hx hy
  obtain ⟨-, -, -, h2, h3⟩ := hC s hs
  change |(bHigh mat s).toReal| ≤ C
  rwa [abs_of_nonneg (zero_le_one.trans h2)]

private lemma ii_ratio (h : CompactList mat Tmin Tmax) {r : ℝ → ℝ} (hr : RatioFunction mat Tmin Tmax r) {x y : ℝ}
    (hx : x ∈ Icc Tmin Tmax) (hy : y ∈ Icc Tmin Tmax) :
    IntervalIntegrable (fun s => r s / s) MeasureTheory.volume x y := by
  obtain ⟨C, hC⟩ := hr.bounded
  exact ii_div (f := r) h.pos (hr.measurable.comp measurable_subtype_coe) hC hx hy

private lemma sub_Icc {x y s : ℝ} (hx : x ∈ Icc Tmin Tmax) (hy : y ∈ Icc Tmin Tmax) (hs : s ∈ Icc x y) :
    s ∈ Icc Tmin Tmax := ⟨hx.1.trans hs.1, hs.2.trans hy.2⟩

private lemma low_nonneg (h : CompactList mat Tmin Tmax) (hb : HighBounded mat (Icc Tmin Tmax)) {x y : ℝ}
    (hx : x ∈ Icc Tmin Tmax) (hy : y ∈ Icc Tmin Tmax) (hxy : x ≤ y) : 0 ≤ intLow mat x y := by
  obtain ⟨C, hC⟩ := ab_facts h hb
  refine intervalIntegral.integral_nonneg hxy fun s hs => ?_
  have hs' := sub_Icc hx hy hs
  exact div_nonneg (hC s hs').2.1 (h.pos.le.trans hs'.1)

private lemma high_nonneg (h : CompactList mat Tmin Tmax) {x y : ℝ}
    (hx : x ∈ Icc Tmin Tmax) (hy : y ∈ Icc Tmin Tmax) (hxy : x ≤ y) : 0 ≤ intHigh mat x y := by
  refine intervalIntegral.integral_nonneg hxy fun s hs => ?_
  have hs' := sub_Icc hx hy hs
  exact div_nonneg ENNReal.toReal_nonneg (h.pos.le.trans hs'.1)

private lemma low_le (h : CompactList mat Tmin Tmax) (hb : HighBounded mat (Icc Tmin Tmax)) {r : ℝ → ℝ}
    (hr : RatioFunction mat Tmin Tmax r) {x y : ℝ}
    (hx : x ∈ Icc Tmin Tmax) (hy : y ∈ Icc Tmin Tmax) (hxy : x ≤ y) : intLow mat x y ≤ ∫ s in x..y, r s / s := by
  refine intervalIntegral.integral_mono_on hxy (ii_low h hb hx hy) (ii_ratio h hr hx hy) fun s hs => ?_
  have hs' := sub_Icc hx hy hs
  exact div_le_div_of_nonneg_right (hr.low s hs') (h.pos.le.trans hs'.1)

private lemma le_high (h : CompactList mat Tmin Tmax) (hb : HighBounded mat (Icc Tmin Tmax)) {r : ℝ → ℝ}
    (hr : RatioFunction mat Tmin Tmax r) {x y : ℝ}
    (hx : x ∈ Icc Tmin Tmax) (hy : y ∈ Icc Tmin Tmax) (hxy : x ≤ y) : ∫ s in x..y, r s / s ≤ intHigh mat x y := by
  obtain ⟨C, hC⟩ := ab_facts h hb
  refine intervalIntegral.integral_mono_on hxy (ii_ratio h hr hx hy) (ii_high h hb hx hy) fun s hs => ?_
  have hs' := sub_Icc hx hy hs
  exact div_le_div_of_nonneg_right ((ENNReal.ofReal_le_iff_le_toReal (hC s hs').1).1 (hr.high s hs')) (h.pos.le.trans hs'.1)

/-! ### The sum over the reservoirs is a flow with fixed factors -/

/-- the factor `exp(-∫ r ds / s)` between two reservoirs -/
private def fac (r : ℝ → ℝ) (T : ℕ → ℝ) (i j : ℕ) : ℝ := Real.exp (-∫ s in (T i)..(T j), r s / s)

private lemma fac_self (r : ℝ → ℝ) (T : ℕ → ℝ) (i : ℕ) : fac r T i i = 1 := by
  rw [fac, intervalIntegral.integral_same, neg_zero, Real.exp_zero]

private lemma fac_mul (h : CompactList mat Tmin Tmax) {r : ℝ → ℝ} (hr : RatioFunction mat Tmin Tmax r) {n : ℕ} {T : ℕ → ℝ}
    (hT : ∀ i ≤ n, T i ∈ Icc Tmin Tmax) (i j k : ℕ) (hi : i ≤ n) (hj : j ≤ n) (hk : k ≤ n) :
    fac r T i j * fac r T j k = fac r T i k := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals (ii_ratio h hr (hT i hi) (hT j hj)) (ii_ratio h hr (hT j hj) (hT k hk))
  rw [fac, fac, fac, ← Real.exp_add, ← h1, neg_add]

private lemma wr_div (h : CompactList mat Tmin Tmax) {r : ℝ → ℝ} (hr : RatioFunction mat Tmin Tmax r) {n : ℕ} {T : ℕ → ℝ}
    (hT : ∀ i ≤ n, T i ∈ Icc Tmin Tmax) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) {j : ℕ} (hj : j ≤ n) :
    wr r T0 (T j) / wr r T0 (T 0) = fac r T 0 j := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals (ii_ratio h hr hT0 (hT 0 (Nat.zero_le n)))
    (ii_ratio h hr (hT 0 (Nat.zero_le n)) (hT j hj))
  rw [wr, wr, fac, ← Real.exp_sub, ← h1]
  congr 1
  ring

private lemma sum_eq (h : CompactList mat Tmin Tmax) {r : ℝ → ℝ} (hr : RatioFunction mat Tmin Tmax r) {n : ℕ} {T : ℕ → ℝ}
    (Q : ℕ → ℝ) (hT : ∀ i ≤ n, T i ∈ Icc Tmin Tmax) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) :
    ∑ i ∈ Finset.range (n + 1), wr r T0 (T i) / wr r T0 (T 0) * Q i = linFlow (fac r T) Q n 0 := by
  rw [linFlow_sum (n := n) Q (fac_self r T) (fac_mul h hr hT) n 0 (by omega)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < n + 1 := Finset.mem_range.1 hj
  rw [show 0 + j = j from Nat.zero_add j, wr_div h hr hT hT0 (by omega)]

private lemma flowG_zero (mat : ι → ℝ → Coeffs d) (T Q : ℕ → ℝ) (i : ℕ) : flowG mat T Q 0 i = Q i := by
  simp only [flowG]

private lemma flowG_succ (mat : ι → ℝ → Coeffs d) (T Q : ℕ → ℝ) (k i : ℕ) :
    flowG mat T Q (k + 1) i = Phi mat (T (i + 1)) (T i) (flowG mat T Q k (i + 1)) + Q i := by
  simp only [flowG]

/-! ### Upper bound -/

private lemma mul_fac_le (h : CompactList mat Tmin Tmax) (hb : HighBounded mat (Icc Tmin Tmax)) {r : ℝ → ℝ}
    (hr : RatioFunction mat Tmin Tmax r) {x y : ℝ}
    (hx : x ∈ Icc Tmin Tmax) (hy : y ∈ Icc Tmin Tmax) (hxy : x ≤ y) (F : ℝ) :
    F * Real.exp (-∫ s in x..y, r s / s) ≤ Phi mat y x F := by
  have h1 := low_le h hb hr hx hy hxy
  have h2 := le_high h hb hr hx hy hxy
  unfold Phi
  by_cases hF : 0 ≤ F
  · rw [ite_eq_left hF]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h1)) hF
  · rw [ite_eq_right hF]
    exact mul_le_mul_of_nonpos_left (Real.exp_le_exp.2 (neg_le_neg h2)) (not_le.1 hF).le

private lemma linFlow_le (h : CompactList mat Tmin Tmax) (hb : HighBounded mat (Icc Tmin Tmax)) {r : ℝ → ℝ}
    (hr : RatioFunction mat Tmin Tmax r) {n : ℕ} {T : ℕ → ℝ} (Q : ℕ → ℝ)
    (hT : ∀ i ≤ n, T i ∈ Icc Tmin Tmax) (hmono : ∀ i < n, T i < T (i + 1)) (k : ℕ) :
    ∀ i, i + k ≤ n → linFlow (fac r T) Q k i ≤ flowG mat T Q k i := by
  induction k with
  | zero =>
    intro i _
    rw [linFlow_zero, flowG_zero]
  | succ k ih =>
    intro i hi
    rw [linFlow_succ, flowG_succ]
    have h1 := ih (i + 1) (by omega)
    have h2 : linFlow (fac r T) Q k (i + 1) * fac r T i (i + 1) ≤ flowG mat T Q k (i + 1) * fac r T i (i + 1) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have h3 : flowG mat T Q k (i + 1) * fac r T i (i + 1) ≤ Phi mat (T (i + 1)) (T i) (flowG mat T Q k (i + 1)) :=
      mul_fac_le h hb hr (hT i (by omega)) (hT (i + 1) (by omega)) (hmono i (by omega)).le _
    linarith

/-! ### The best ratio function -/

/-- `b` on the set `S`, `a` on the rest of the interval, `1` outside -/
private def best (mat : ι → ℝ → Coeffs d) (Tmin Tmax : ℝ) (S : Set ℝ) (s : ℝ) : ℝ :=
  open Classical in if s ∈ Icc Tmin Tmax then (if s ∈ S then (bHigh mat s).toReal else aLow mat s) else 1

private lemma best_mem {S : Set ℝ} {s : ℝ} (hs : s ∈ Icc Tmin Tmax) (hS : s ∈ S) :
    best mat Tmin Tmax S s = (bHigh mat s).toReal := by
  unfold best
  rw [ite_eq_left hs, ite_eq_left hS]

private lemma best_notMem {S : Set ℝ} {s : ℝ} (hs : s ∈ Icc Tmin Tmax) (hS : s ∉ S) :
    best mat Tmin Tmax S s = aLow mat s := by
  unfold best
  rw [ite_eq_left hs, ite_eq_right hS]

private lemma best_out {S : Set ℝ} {s : ℝ} (hs : s ∉ Icc Tmin Tmax) : best mat Tmin Tmax S s = 1 := by
  unfold best
  rw [ite_eq_right hs]

private lemma best_measurable (h : CompactList mat Tmin Tmax) {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable (best mat Tmin Tmax S) := by
  classical
  obtain ⟨ha, hb'⟩ := prove_measurable_ab h
  refine measurable_of_restrict_of_restrict_compl (s := Icc Tmin Tmax) measurableSet_Icc ?_ ?_
  · have hp : MeasurableSet {s : Icc Tmin Tmax | (s : ℝ) ∈ S} := measurable_subtype_coe hS
    have h1 : Measurable (fun s : Icc Tmin Tmax => if (s : ℝ) ∈ S then (bHigh mat s).toReal else aLow mat s) :=
      Measurable.ite hp hb'.ennreal_toReal ha
    have h2 : (fun s : Icc Tmin Tmax => best mat Tmin Tmax S s) =
        fun s : Icc Tmin Tmax => if (s : ℝ) ∈ S then (bHigh mat s).toReal else aLow mat s := by
      funext s
      by_cases hs : (s : ℝ) ∈ S
      · rw [best_mem s.2 hs, ite_eq_left hs]
      · rw [best_notMem s.2 hs, ite_eq_right hs]
    change Measurable (fun s : Icc Tmin Tmax => best mat Tmin Tmax S s)
    rw [h2]
    exact h1
  · have h2 : (fun s : ((Icc Tmin Tmax)ᶜ : Set ℝ) => best mat Tmin Tmax S s) = fun _ => (1 : ℝ) := by
      funext s
      exact best_out s.2
    change Measurable (fun s : ((Icc Tmin Tmax)ᶜ : Set ℝ) => best mat Tmin Tmax S s)
    rw [h2]
    exact measurable_const

private lemma best_ratio (h : CompactList mat Tmin Tmax) (hb : HighBounded mat (Icc Tmin Tmax)) {S : Set ℝ} (hS : MeasurableSet S) :
    RatioFunction mat Tmin Tmax (best mat Tmin Tmax S) := by
  obtain ⟨C, hC⟩ := ab_facts h hb
  refine ⟨best_measurable h hS, ⟨C, fun s hs => ?_⟩, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨-, h0, h1, h2, h3⟩ := hC s hs
    by_cases hs' : s ∈ S
    · rw [best_mem hs hs', abs_of_nonneg (by linarith)]
      exact h3
    · rw [best_notMem hs hs', abs_of_nonneg h0]
      linarith
  · obtain ⟨-, h0, h1, h2, h3⟩ := hC s hs
    by_cases hs' : s ∈ S
    · rw [best_mem hs hs']
      linarith
    · exact (best_notMem hs hs').ge
  · obtain ⟨hne, h0, h1, h2, h3⟩ := hC s hs
    refine (ENNReal.ofReal_le_iff_le_toReal hne).2 ?_
    by_cases hs' : s ∈ S
    · exact (best_mem hs hs').le
    · rw [best_notMem hs hs']
      linarith

/-- the temperatures at which the flow goes upward -/
private def upSet (mat : ι → ℝ → Coeffs d) (T Q : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  ⋃ i : ℕ, ⋃ _ : i < n ∧ flowG mat T Q (n - (i + 1)) (i + 1) < 0, Ico (T i) (T (i + 1))

private lemma mem_upSet {T Q : ℕ → ℝ} {n : ℕ} {s : ℝ} :
    s ∈ upSet mat T Q n ↔ ∃ i, (i < n ∧ flowG mat T Q (n - (i + 1)) (i + 1) < 0) ∧ s ∈ Ico (T i) (T (i + 1)) := by
  unfold upSet
  simp only [Set.mem_iUnion, exists_prop]

private lemma upSet_measurable (mat : ι → ℝ → Coeffs d) (T Q : ℕ → ℝ) (n : ℕ) : MeasurableSet (upSet mat T Q n) := by
  unfold upSet
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Ico

private lemma Phi_best {T Q : ℕ → ℝ} {n : ℕ} (hT : ∀ i ≤ n, T i ∈ Icc Tmin Tmax) (hmono : ∀ i < n, T i < T (i + 1))
    {i k : ℕ} (hi : i + (k + 1) = n) :
    Phi mat (T (i + 1)) (T i) (flowG mat T Q k (i + 1)) =
      flowG mat T Q k (i + 1) * fac (best mat Tmin Tmax (upSet mat T Q n)) T i (i + 1) := by
  have hin : i < n := by omega
  have hk : n - (i + 1) = k := by omega
  have hle : T i ≤ T (i + 1) := (hmono i hin).le
  have hIcc : ∀ s ∈ Ioo (T i) (T (i + 1)), s ∈ Icc Tmin Tmax := fun s hs =>
    sub_Icc (hT i hin.le) (hT (i + 1) hin) ⟨hs.1.le, hs.2.le⟩
  unfold Phi fac
  by_cases hF : 0 ≤ flowG mat T Q k (i + 1)
  · have h1 : ∫ s in (T i)..(T (i + 1)), best mat Tmin Tmax (upSet mat T Q n) s / s = intLow mat (T i) (T (i + 1)) := by
      refine intervalIntegral.integral_congr_Ioo_of_le hle fun s hs => ?_
      have hs' : s ∉ upSet mat T Q n := by
        intro hmem
        obtain ⟨j, ⟨hj, hneg⟩, hsj⟩ := mem_upSet.1 hmem
        have hji : j = i := step_unique hmono hin hj hs.1 hs.2 hsj.1 hsj.2
        subst hji
        rw [hk] at hneg
        exact absurd hF (not_le.2 hneg)
      change best mat Tmin Tmax (upSet mat T Q n) s / s = aLow mat s / s
      rw [best_notMem (hIcc s hs) hs']
    rw [ite_eq_left hF, h1]
  · have h1 : ∫ s in (T i)..(T (i + 1)), best mat Tmin Tmax (upSet mat T Q n) s / s = intHigh mat (T i) (T (i + 1)) := by
      refine intervalIntegral.integral_congr_Ioo_of_le hle fun s hs => ?_
      have hs' : s ∈ upSet mat T Q n :=
        mem_upSet.2 ⟨i, ⟨hin, by rw [hk]; exact not_le.1 hF⟩, ⟨hs.1.le, hs.2⟩⟩
      change best mat Tmin Tmax (upSet mat T Q n) s / s = (bHigh mat s).toReal / s
      rw [best_mem (hIcc s hs) hs']
    rw [ite_eq_right hF, h1]

private lemma linFlow_best {T Q : ℕ → ℝ} {n : ℕ} (hT : ∀ i ≤ n, T i ∈ Icc Tmin Tmax) (hmono : ∀ i < n, T i < T (i + 1)) (k : ℕ) :
    ∀ i, i + k = n → flowG mat T Q k i = linFlow (fac (best mat Tmin Tmax (upSet mat T Q n)) T) Q k i := by
  induction k with
  | zero =>
    intro i _
    rw [linFlow_zero, flowG_zero]
  | succ k ih =>
    intro i hi
    rw [linFlow_succ, flowG_succ, Phi_best hT hmono hi, ← ih (i + 1) (by omega)]

/-- The flow `G_1` that arrives at the coldest reservoir is the largest value of `∑ w_r(T_i) / w_r(T_1) Q_i` over all measurable `r` between `a` and `b`. -/
theorem prove_flow (h : CompactList mat Tmin Tmax) (hb : HighBounded mat (Icc Tmin Tmax)) (n : ℕ) (T Q : ℕ → ℝ)
    (hT : ∀ i ≤ n, T i ∈ Icc Tmin Tmax) (hmono : ∀ i < n, T i < T (i + 1)) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) :
    IsGreatest {x : ℝ | ∃ r : ℝ → ℝ, RatioFunction mat Tmin Tmax r ∧
      x = ∑ i ∈ Finset.range (n + 1), wr r T0 (T i) / wr r T0 (T 0) * Q i} (flowG mat T Q n 0) := by
  constructor
  · have hr := best_ratio h hb (upSet_measurable mat T Q n)
    refine ⟨best mat Tmin Tmax (upSet mat T Q n), hr, ?_⟩
    rw [sum_eq h hr Q hT hT0]
    exact linFlow_best hT hmono n 0 (Nat.zero_add n)
  · rintro x ⟨r, hr, rfl⟩
    rw [sum_eq h hr Q hT hT0]
    exact linFlow_le h hb hr Q hT hmono n 0 (Nat.zero_add n).le

/-- Elementary properties of `Φ`: it does not decrease, has the Lipschitz constant `1`, and two steps make one. -/
theorem prove_Phi (h : CompactList mat Tmin Tmax) (hb : HighBounded mat (Icc Tmin Tmax)) {T T' T'' : ℝ} (hT : T ∈ Icc Tmin Tmax) (hT' : T' ∈ Icc Tmin Tmax)
    (hT'' : T'' ∈ Icc Tmin Tmax) (h1 : T'' ≤ T') (h2 : T' ≤ T) :
    Monotone (Phi mat T T') ∧ (∀ F F' : ℝ, |Phi mat T T' F - Phi mat T T' F'| ≤ |F - F'|) ∧
      ∀ F : ℝ, Phi mat T' T'' (Phi mat T T' F) = Phi mat T T'' F := by
  have hα : Real.exp (-intLow mat T' T) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (low_nonneg h hb hT' hT h2))
  have hβ : Real.exp (-intHigh mat T' T) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (high_nonneg h hT' hT h2))
  have hl : intLow mat T'' T' + intLow mat T' T = intLow mat T'' T :=
    intervalIntegral.integral_add_adjacent_intervals (ii_low h hb hT'' hT') (ii_low h hb hT' hT)
  have hh : intHigh mat T'' T' + intHigh mat T' T = intHigh mat T'' T :=
    intervalIntegral.integral_add_adjacent_intervals (ii_high h hb hT'' hT') (ii_high h hb hT' hT)
  refine ⟨aux_mono (Real.exp_pos _) (Real.exp_pos _), aux_lip (Real.exp_pos _) (Real.exp_pos _) hα hβ, fun F => ?_⟩
  by_cases hF : 0 ≤ F
  · have e1 : Phi mat T T' F = F * Real.exp (-intLow mat T' T) := by unfold Phi; rw [ite_eq_left hF]
    have e2 : Phi mat T T'' F = F * Real.exp (-intLow mat T'' T) := by unfold Phi; rw [ite_eq_left hF]
    have hF' : 0 ≤ F * Real.exp (-intLow mat T' T) := mul_nonneg hF (Real.exp_pos _).le
    rw [e1, e2]
    unfold Phi
    rw [ite_eq_left hF', mul_assoc, ← Real.exp_add, ← hl]
    congr 2
    ring
  · have e1 : Phi mat T T' F = F * Real.exp (-intHigh mat T' T) := by unfold Phi; rw [ite_eq_right hF]
    have e2 : Phi mat T T'' F = F * Real.exp (-intHigh mat T'' T) := by unfold Phi; rw [ite_eq_right hF]
    have hF' : ¬ 0 ≤ F * Real.exp (-intHigh mat T' T) := not_le.2 (mul_neg_of_neg_of_pos (not_le.1 hF) (Real.exp_pos _))
    rw [e1, e2]
    unfold Phi
    rw [ite_eq_right hF', mul_assoc, ← Real.exp_add, ← hh]
    congr 2
    ring

end MaterialSecondLaw
