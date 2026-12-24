/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import Mathlib

/-! # Families of bounded Lipschitz functions with uniform constants (helper for `exists_block`) -/

@[expose] public section

noncomputable section

open Set

namespace MaterialSecondLaw

namespace BlockExists

/-- A family of functions that are bounded and Lipschitz with one constant for the whole family. -/
def UB {P X : Type*} [PseudoMetricSpace X] (f : P → X → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ p, (∀ x, |f p x| ≤ K) ∧ ∀ x y, |f p x - f p y| ≤ K * dist x y

variable {P Q X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

lemma UB.const {f : P → ℝ} {K : ℝ} (h : ∀ p, |f p| ≤ K) : UB (fun p (_ : X) => f p) := by
  refine ⟨|K|, abs_nonneg _, fun p => ⟨fun _ => (h p).trans (le_abs_self _), fun x y => ?_⟩⟩
  simp only [sub_self, abs_zero]
  positivity

lemma UB.add {f g : P → X → ℝ} (hf : UB f) (hg : UB g) : UB (fun p x => f p x + g p x) := by
  obtain ⟨K, hK, h⟩ := hf
  obtain ⟨L, hL, h'⟩ := hg
  refine ⟨K + L, by positivity, fun p => ⟨fun x => ?_, fun x y => ?_⟩⟩
  · exact (abs_add_le _ _).trans (add_le_add ((h p).1 x) ((h' p).1 x))
  · have : f p x + g p x - (f p y + g p y) = (f p x - f p y) + (g p x - g p y) := by ring
    rw [this, add_mul]
    exact (abs_add_le _ _).trans (add_le_add ((h p).2 x y) ((h' p).2 x y))

lemma UB.neg {f : P → X → ℝ} (hf : UB f) : UB (fun p x => -f p x) := by
  obtain ⟨K, hK, h⟩ := hf
  refine ⟨K, hK, fun p => ⟨fun x => ?_, fun x y => ?_⟩⟩
  · rw [abs_neg]; exact (h p).1 x
  · rw [← neg_sub', abs_neg]; exact (h p).2 x y

lemma UB.sub {f g : P → X → ℝ} (hf : UB f) (hg : UB g) : UB (fun p x => f p x - g p x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma UB.mul {f g : P → X → ℝ} (hf : UB f) (hg : UB g) : UB (fun p x => f p x * g p x) := by
  obtain ⟨K, hK, h⟩ := hf
  obtain ⟨L, hL, h'⟩ := hg
  refine ⟨2 * K * L, by positivity, fun p => ⟨fun x => ?_, fun x y => ?_⟩⟩
  · rw [abs_mul]
    have := mul_le_mul ((h p).1 x) ((h' p).1 x) (abs_nonneg _) hK
    nlinarith [mul_nonneg hK hL]
  · have e : f p x * g p x - f p y * g p y = f p x * (g p x - g p y) + g p y * (f p x - f p y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul ((h p).1 x) ((h' p).2 x y) (abs_nonneg _) hK
    have h2 := mul_le_mul ((h' p).1 y) ((h p).2 x y) (abs_nonneg _) hL
    nlinarith

lemma UB.inv {f : P → X → ℝ} (hf : UB f) {b : ℝ} (hb : 0 < b) (h : ∀ p x, b ≤ f p x) : UB (fun p x => (f p x)⁻¹) := by
  obtain ⟨K, hK, h'⟩ := hf
  refine ⟨b⁻¹ + K * (b⁻¹ * b⁻¹), by positivity, fun p => ⟨fun x => ?_, fun x y => ?_⟩⟩
  · have hx := hb.trans_le (h p x)
    rw [abs_of_pos (inv_pos.2 hx)]
    have := inv_anti₀ hb (h p x)
    have : 0 ≤ K * (b⁻¹ * b⁻¹) := by positivity
    linarith
  · have hx := hb.trans_le (h p x)
    have hy := hb.trans_le (h p y)
    have e : (f p x)⁻¹ - (f p y)⁻¹ = (f p y - f p x) * ((f p x)⁻¹ * (f p y)⁻¹) := by
      field_simp
    rw [e, abs_mul, abs_of_pos (mul_pos (inv_pos.2 hx) (inv_pos.2 hy)), abs_sub_comm]
    have h1 : (f p x)⁻¹ * (f p y)⁻¹ ≤ b⁻¹ * b⁻¹ :=
      mul_le_mul (inv_anti₀ hb (h p x)) (inv_anti₀ hb (h p y)) (by positivity) (by positivity)
    have h2 := mul_le_mul ((h' p).2 x y) h1 (by positivity) (by positivity)
    have h3 : 0 ≤ b⁻¹ * dist x y := by positivity
    nlinarith

lemma UB.sum {s : Type*} (t : Finset s) {f : s → P → X → ℝ} (h : ∀ i, UB (f i)) : UB (fun p x => ∑ i ∈ t, f i p x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using UB.const (P := P) (X := X) (f := fun _ => 0) (K := 0) (by simp)
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

lemma UB.reindex {f : P → X → ℝ} (hf : UB f) (s : Q → P) : UB (fun q x => f (s q) x) := by
  obtain ⟨K, hK, h⟩ := hf
  exact ⟨K, hK, fun q => h (s q)⟩

lemma UB.eval {f : P → X → ℝ} (hf : UB f) (s : P → X) : UB (fun p (_ : Y) => f p (s p)) := by
  obtain ⟨K, hK, h⟩ := hf
  exact UB.const (K := K) fun p => (h p).1 _

lemma UB.comp {f : P → X → ℝ} (hf : UB f) {s : P → Y → X} {L : ℝ} (hL : 0 ≤ L)
    (hs : ∀ p x y, dist (s p x) (s p y) ≤ L * dist x y) : UB (fun p x => f p (s p x)) := by
  obtain ⟨K, hK, h⟩ := hf
  refine ⟨K + K * L, by positivity, fun p => ⟨fun x => ?_, fun x y => ?_⟩⟩
  · have := (h p).1 (s p x)
    have : 0 ≤ K * L := by positivity
    linarith
  · have h1 := (h p).2 (s p x) (s p y)
    have h2 := mul_le_mul_of_nonneg_left (hs p x y) hK
    have h3 : 0 ≤ K * dist x y := by positivity
    nlinarith

lemma UB.continuous {f : P → X → ℝ} (hf : UB f) (p : P) : Continuous (f p) := by
  obtain ⟨K, hK, h⟩ := hf
  have : LipschitzWith ⟨K, hK⟩ (f p) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq]; exact (h p).2 x y
  exact this.continuous

/-- The projection onto an interval. -/
def cl (a b x : ℝ) : ℝ := max a (min x b)

lemma cl_mem {a b : ℝ} (h : a ≤ b) (x : ℝ) : cl a b x ∈ Icc a b :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

lemma cl_of_mem {a b x : ℝ} (h : x ∈ Icc a b) : cl a b x = x := by
  rw [cl, min_eq_left h.2, max_eq_right h.1]

lemma cl_lip (a b x y : ℝ) : |cl a b x - cl a b y| ≤ |x - y| := by
  unfold cl
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]

end BlockExists

end MaterialSecondLaw
