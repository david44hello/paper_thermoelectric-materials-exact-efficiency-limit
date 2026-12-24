/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.StageLoss

/-! # Cascades that are built from the hottest plate downward

A partial cascade ends at a plate of the temperature `t0`, and the heat `F` leaves this plate downward. One more plate with a stage, or with nothing, can be put
below it. At the plate `T 0` a flow `F ≤ 0` is supplied by the resistor, and the partial cascade becomes a cascade. -/

@[expose] public section

noncomputable section

open Matrix Set

namespace MaterialSecondLaw

variable {ι : Type*}

/-- The heat that the reservoirs supply at the temperature `x`. -/
def reservoirSupply (n : ℕ) (T Q : ℕ → ℝ) (x : ℝ) : ℝ := ∑ i ∈ Finset.range (n + 1), if T i = x then Q i else 0

/-- A cascade from the plate `T n` down to a plate of the temperature `t0`, which gives the heat `F` downward. The stages are legs if `L` holds. -/
structure PartialCascade (mat : ι → ℝ → Coeffs 3) (n : ℕ) (T Q : ℕ → ℝ) (L : Prop) (t0 F : ℝ) where
  /-- number of steps -/
  N : ℕ
  /-- temperatures of the plates -/
  t : Fin (N + 1) → ℝ
  mono : StrictMono t
  bot : t 0 = t0
  top : t (Fin.last N) = T n
  hit : ∀ j ≤ n, t0 ≤ T j → ∃ p, t p = T j
  /-- the stage between two plates, or nothing -/
  stage : (i : Fin N) → Option (Stage mat (t i.succ) (t i.castSucc))
  legs : L → ∀ i, ∀ s ∈ stage i, Stage.IsCouple s
  balance : ∀ p : Fin (N + 1),
    reservoirSupply n T Q (t p) + (∑ i : Fin N, if i.castSucc = p then (stage i).elim 0 Stage.heatBottom else 0) =
      (∑ i : Fin N, if i.succ = p then (stage i).elim 0 Stage.heatTop else 0) + if p = 0 then F else 0

namespace PartialCascade

variable {mat : ι → ℝ → Coeffs 3} {n : ℕ} {T Q : ℕ → ℝ} {L : Prop}

/-- The hottest plate alone. -/
def single (hT : ∀ j ≤ n, T j ≤ T n) : PartialCascade mat n T Q L (T n) (reservoirSupply n T Q (T n)) where
  N := 0
  t := fun _ => T n
  mono := fun a b hab => absurd hab (by omega)
  bot := rfl
  top := rfl
  hit := fun j hj h => ⟨0, le_antisymm h (hT j hj)⟩
  stage := fun i => i.elim0
  legs := fun _ i => i.elim0
  balance := fun p => by
    have hp : p = 0 := by omega
    simp [hp]

/-- One more plate, with a stage or nothing above it. -/
def extend {t0 F t' : ℝ} (c : PartialCascade mat n T Q L t0 F) (ht : t' < t0) (o : Option (Stage mat t0 t'))
    (htop : o.elim 0 Stage.heatTop = F) (hlegs : L → ∀ s ∈ o, Stage.IsCouple s) (hno : ∀ j ≤ n, t' ≤ T j → T j = t' ∨ t0 ≤ T j) :
    PartialCascade mat n T Q L t' (reservoirSupply n T Q t' + o.elim 0 Stage.heatBottom) := by
  obtain ⟨N, t, mono, bot, top, hit, stage, legs, balance⟩ := c
  subst bot
  exact
    { N := N + 1
      t := Fin.cons t' t
      mono := by
        refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
        induction i using Fin.cases with
        | zero => simpa using ht
        | succ i =>
          have h := mono (Fin.castSucc_lt_succ (i := i))
          simpa [← Fin.succ_castSucc] using h
      bot := rfl
      top := by
        rw [← Fin.succ_last, Fin.cons_succ]
        exact top
      hit := fun j hj h => by
        rcases hno j hj h with h | h
        · exact ⟨0, h.symm⟩
        · obtain ⟨p, hp⟩ := hit j hj h
          exact ⟨p.succ, by rw [Fin.cons_succ]; exact hp⟩
      stage := Fin.cases (motive := fun i : Fin (N + 1) =>
        Option (Stage mat ((Fin.cons t' t : Fin (N + 2) → ℝ) i.succ) ((Fin.cons t' t : Fin (N + 2) → ℝ) i.castSucc))) o stage
      legs := fun hL i => by
        induction i using Fin.cases with
        | zero => exact hlegs hL
        | succ i => exact legs hL i
      balance := fun p => by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        induction p using Fin.cases with
        | zero =>
          change reservoirSupply n T Q t' + ((if (0 : Fin (N + 1)).castSucc = 0 then o.elim 0 Stage.heatBottom else 0) +
              ∑ i : Fin N, if i.succ.castSucc = 0 then (stage i).elim 0 Stage.heatBottom else 0) =
            ((if (0 : Fin (N + 1)).succ = 0 then o.elim 0 Stage.heatTop else 0) +
              ∑ i : Fin N, if i.succ.succ = 0 then (stage i).elim 0 Stage.heatTop else 0) +
              if (0 : Fin (N + 2)) = 0 then reservoirSupply n T Q t' + o.elim 0 Stage.heatBottom else 0
          simp
        | succ q =>
          have h := balance q
          change reservoirSupply n T Q (t q) + ((if (0 : Fin (N + 1)).castSucc = q.succ then o.elim 0 Stage.heatBottom else 0) +
              ∑ i : Fin N, if i.succ.castSucc = q.succ then (stage i).elim 0 Stage.heatBottom else 0) =
            ((if (0 : Fin (N + 1)).succ = q.succ then o.elim 0 Stage.heatTop else 0) +
              ∑ i : Fin N, if i.succ.succ = q.succ then (stage i).elim 0 Stage.heatTop else 0) +
              if q.succ = 0 then reservoirSupply n T Q t' + o.elim 0 Stage.heatBottom else 0
          have h0 : ¬ (0 : Fin (N + 1)).castSucc = q.succ := fun h => Fin.succ_ne_zero q h.symm
          have h1 : (if (0 : Fin (N + 1)) = q then F else 0) = if q = 0 then F else 0 := by simp only [eq_comm]
          simp only [← Fin.succ_castSucc, Fin.succ_inj, ite_eq_right h0, ite_eq_right (Fin.succ_ne_zero q), htop, h1, zero_add, add_zero]
          rw [h, add_comm] }

/-- The partial cascade that has reached the plate `T 0` and gives a flow `F ≤ 0` there becomes a cascade: the resistor supplies `-F`. -/
def close {F : ℝ} (c : PartialCascade mat n T Q L (T 0) F) (hF : F ≤ 0) : Cascade mat where
  N := c.N
  t := c.t
  mono := c.mono
  stage := c.stage
  R := fun p => reservoirSupply n T Q (c.t p)
  resistor := -F
  resistor_nonneg := neg_nonneg.2 hF
  balance := fun p => by
    rw [c.balance p, add_assoc]
    by_cases hp : p = 0 <;> simp [hp]

lemma close_takes {F : ℝ} (c : PartialCascade mat n T Q L (T 0) F) (hF : F ≤ 0) (hT : ∀ j ≤ n, T 0 ≤ T j) :
    (c.close hF).Takes n T Q :=
  ⟨c.bot, c.top, fun i hi => c.hit i hi (hT i hi), fun _ => rfl⟩

lemma close_legs {F : ℝ} (c : PartialCascade mat n T Q L (T 0) F) (hF : F ≤ 0) (hL : L) : (c.close hF).IsCouples :=
  c.legs hL

end PartialCascade

/-- The net work of a cascade is the sum of the heats that the reservoirs supply. -/
lemma Cascade.work_eq_sum_R {mat : ι → ℝ → Coeffs 3} {Tmin Tmax c0 : ℝ} (h : LipschitzList mat Tmin Tmax c0) (c : Cascade mat)
    (ht : ∀ p, c.t p ∈ Icc Tmin Tmax) : c.work = ∑ p, c.R p := by
  have hsum := Finset.sum_congr rfl fun p (_ : p ∈ Finset.univ) => c.balance p
  simp only [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_comm, Finset.sum_comm (f := fun p i => if Fin.succ i = p then _ else _)] at hsum
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_eq'] at hsum
  have hp : ∀ i, (c.stage i).elim 0 Stage.power = (c.stage i).elim 0 Stage.heatTop - (c.stage i).elim 0 Stage.heatBottom := by
    intro i
    cases hs : c.stage i with
    | none => simp
    | some s => exact s.power_eq h (ht _) (ht _)
  rw [Cascade.work, Finset.sum_congr rfl fun i _ => hp i, Finset.sum_sub_distrib]
  linarith

/-- A cascade that takes exactly the heat `Q i` from the reservoirs has the net work `∑ Q i`. -/
lemma Cascade.Takes.sum_R {mat : ι → ℝ → Coeffs 3} {n : ℕ} {T Q : ℕ → ℝ} {c : Cascade mat} (hc : c.Takes n T Q) :
    ∑ p, c.R p = ∑ i ∈ Finset.range (n + 1), Q i := by
  obtain ⟨-, -, hit, hR⟩ := hc
  rw [Finset.sum_congr rfl fun p _ => hR p, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨p, hp⟩ := hit i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  rw [Finset.sum_eq_single p (fun q _ hq => ite_eq_right fun h => hq (c.mono.injective (h.symm.trans hp.symm)))
    (fun h => absurd (Finset.mem_univ p) h), ite_eq_left hp.symm]

end MaterialSecondLaw
