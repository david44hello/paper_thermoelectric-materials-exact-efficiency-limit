/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.ConversePartial
public import MaterialSecondLaw.Proofs.ConverseSteps

/-! # Theorem 2: everything that the law allows strictly is reached by a cascade -/

@[expose] public section

noncomputable section

open Matrix Set

namespace MaterialSecondLaw

variable {ι : Type*} [Finite ι] [Nonempty ι] {mat : ι → ℝ → Coeffs 3} {Tmin Tmax c0 : ℝ}

omit [Finite ι] [Nonempty ι] in
private lemma flowG_zero' (T Q : ℕ → ℝ) (i : ℕ) : flowG mat T Q 0 i = Q i := by
  simp only [flowG]

omit [Finite ι] [Nonempty ι] in
private lemma flowG_succ' (T Q : ℕ → ℝ) (k i : ℕ) :
    flowG mat T Q (k + 1) i = Phi mat (T (i + 1)) (T i) (flowG mat T Q k (i + 1)) + Q i := by
  simp only [flowG]

private lemma le_of_steps {n : ℕ} {T : ℕ → ℝ} (hmono : ∀ i < n, T i < T (i + 1)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : T i ≤ T j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (hmono j (by omega)).le

private lemma supply_at {n : ℕ} {T : ℕ → ℝ} (Q : ℕ → ℝ) (hmono : ∀ i < n, T i < T (i + 1)) {i : ℕ} (hi : i ≤ n) : reservoirSupply n T Q (T i) = Q i := by
  rw [reservoirSupply, Finset.sum_eq_single i, ite_eq_left rfl]
  · intro j hj hne
    have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    refine ite_eq_right fun h => ?_
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd h ((hmono j (by omega)).trans_le (le_of_steps hmono hlt hi)).ne
    · exact absurd h ((hmono i (by omega)).trans_le (le_of_steps hmono hlt hj')).ne'
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_iff.2 hi)) h

private lemma supply_between {n : ℕ} {T : ℕ → ℝ} (Q : ℕ → ℝ) (hmono : ∀ i < n, T i < T (i + 1)) {i : ℕ} (hi : i < n) :
    ∀ x ∈ Ioo (T i) (T (i + 1)), reservoirSupply n T Q x = 0 := by
  intro x hx
  refine Finset.sum_eq_zero fun j hj => ite_eq_right fun h => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rcases Nat.lt_or_ge i j with hlt | hle
  · linarith [hx.2, le_of_steps hmono hlt hj']
  · linarith [hx.1, le_of_steps hmono hle hi.le]

/-- Partial cascades reach each reservoir `T i` with a flow that is as close to `G_i` from above as we want. -/
private lemma reach (h : LipschitzList mat Tmin Tmax c0) (n : ℕ) (T Q : ℕ → ℝ)
    (hT : ∀ i ≤ n, T i ∈ Icc Tmin Tmax) (hmono : ∀ i < n, T i < T (i + 1))
    (hb : ∀ i < n, (∀ j, i < j → j ≤ n → 0 ≤ Q j) ∨ HighBounded mat (Icc (T i) (T (i + 1)))) (k : ℕ) :
    ∀ i, i + k = n → ∀ ε : ℝ, 0 < ε → ∃ F : ℝ, Nonempty (PartialCascade mat n T Q (IsotropicOn mat (Icc Tmin Tmax)) (T i) F) ∧
      F ≤ flowG mat T Q k i + ε ∧ ((∀ j, i ≤ j → j ≤ n → 0 ≤ Q j) → 0 ≤ F ∧ 0 ≤ flowG mat T Q k i) := by
  induction k with
  | zero =>
    intro i hi ε hε
    obtain rfl : i = n := by omega
    refine ⟨_, ⟨PartialCascade.single fun j hj => le_of_steps hmono hj le_rfl⟩, ?_, fun hQ => ?_⟩
    · rw [supply_at Q hmono le_rfl, flowG_zero']
      linarith
    · rw [supply_at Q hmono le_rfl, flowG_zero']
      exact ⟨hQ i le_rfl le_rfl, hQ i le_rfl le_rfl⟩
  | succ k ih =>
    intro i hi ε hε
    have hin : i < n := by omega
    obtain ⟨F, hF, hle, hnn⟩ := ih (i + 1) (by omega) (ε / 2) (half_pos hε)
    have hlo := (hT i hin.le).1
    have hhi := (hT (i + 1) hin).2
    have hlt := hmono i hin
    have key : ∀ (P : Set ℝ) (C δ0 : ℝ), StepSystem mat (IsotropicOn mat (Icc Tmin Tmax)) (T i) (T (i + 1)) C δ0 P → F ∈ P →
        flowG mat T Q k (i + 1) ∈ P → ∃ F' ∈ P, Nonempty (PartialCascade mat n T Q (IsotropicOn mat (Icc Tmin Tmax)) (T i) (Q i + F')) ∧
          F' ≤ Phi mat (T (i + 1)) (T i) (flowG mat T Q k (i + 1)) + ε := by
      intro P C δ0 S hFP hGP
      obtain ⟨F', hF', hR, hle'⟩ := S.descend hlt
        (fun t F => Nonempty (PartialCascade mat n T Q (IsotropicOn mat (Icc Tmin Tmax)) t F)) (reservoirSupply n T Q) (supply_between Q hmono hin)
        (by
          rintro t ht t' ht' htt F ⟨c⟩ o ho hl
          refine ⟨c.extend htt o ho hl fun j hj hjt => ?_⟩
          rcases Nat.lt_or_ge i j with hij | hij
          · exact Or.inr (ht.2.trans (le_of_steps hmono hij hj))
          · exact Or.inl (le_antisymm ((le_of_steps hmono hij hin.le).trans ht'.1) hjt)) hFP hF (half_pos hε)
      rw [supply_at Q hmono hin.le] at hR
      refine ⟨F', hF', hR, ?_⟩
      have := S.phi_le _ ⟨hlt.le, le_rfl⟩ _ ⟨le_rfl, hlt.le⟩ hlt.le F hFP _ hGP (ε / 2) (half_pos hε).le hle
      linarith
    rw [flowG_succ']
    by_cases hcase : ∀ j, i < j → j ≤ n → 0 ≤ Q j
    · obtain ⟨hF0, hG0⟩ := hnn fun j hj => hcase j hj
      obtain ⟨C, δ0, S⟩ := stepSystem_down h hlo hhi
      obtain ⟨F', hF', hR, hle'⟩ := key _ C δ0 S hF0 hG0
      refine ⟨_, hR, by linarith, fun hQ => ?_⟩
      have h0 := hQ i le_rfl hin.le
      exact ⟨add_nonneg h0 hF', add_nonneg (Phi_nonneg_of_nonneg hG0) h0⟩
    · obtain ⟨C, δ0, S⟩ := stepSystem_all h hlo hlt.le hhi ((hb i hin).resolve_left hcase)
      obtain ⟨F', -, hR, hle'⟩ := key _ C δ0 S (mem_univ _) (mem_univ _)
      exact ⟨_, hR, by linarith, fun hQ => absurd (fun j hj => hQ j hj.le) hcase⟩

/-- The core of the converse: if the flow `G_1` at the coldest reservoir is negative, a cascade takes exactly the heat `Q i` from the reservoirs. Between two neighbouring
reservoirs either no heat is pumped upward, because no reservoir above gives a negative supply, or `b` is bounded there. -/
theorem converse_core (h : LipschitzList mat Tmin Tmax c0) (n : ℕ) (T Q : ℕ → ℝ)
    (hT : ∀ i ≤ n, T i ∈ Icc Tmin Tmax) (hmono : ∀ i < n, T i < T (i + 1))
    (hb : ∀ i < n, (∀ j, i < j → j ≤ n → 0 ≤ Q j) ∨ HighBounded mat (Icc (T i) (T (i + 1)))) (hG : flowG mat T Q n 0 < 0) :
    ∃ c : Cascade mat, c.Takes n T Q ∧ c.work = ∑ i ∈ Finset.range (n + 1), Q i ∧ (IsotropicOn mat (Icc Tmin Tmax) → c.IsCouples) := by
  obtain ⟨F, ⟨c⟩, hle, -⟩ := reach h n T Q hT hmono hb n 0 (Nat.zero_add n) (-flowG mat T Q n 0 / 2) (by linarith)
  have hF : F ≤ 0 := by linarith
  have htakes := c.close_takes hF fun j hj => le_of_steps hmono (Nat.zero_le j) hj
  refine ⟨c.close hF, htakes, ?_, fun hL => c.close_legs hF hL⟩
  rw [← htakes.sum_R]
  refine Cascade.work_eq_sum_R h _ fun p => ⟨?_, ?_⟩
  · refine (hT 0 (Nat.zero_le n)).1.trans ?_
    rw [← htakes.1]
    exact (c.close hF).mono.monotone (Fin.zero_le p)
  · refine le_trans ?_ (hT n le_rfl).2
    rw [← htakes.2.1]
    exact (c.close hF).mono.monotone (Fin.le_last p)

end MaterialSecondLaw
