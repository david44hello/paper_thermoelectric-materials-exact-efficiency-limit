/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.Composite
public import MaterialSecondLaw.Proofs.StageLoss
public import MaterialSecondLaw.Proofs.Limits
public import MaterialSecondLaw.Proofs.Regular

/-! # Every cascade obeys the law

The devices of the converse belong to the devices for which the law holds. The proof follows the fields of a block from the hot to the cold plate, as for a thin layer. -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory

namespace MaterialSecondLaw

open CompositeAux

variable {ι : Type*} {mat : ι → ℝ → Coeffs 3} {Tmin Tmax c0 Thot Tcold : ℝ}

private lemma ac_of_deriv {f f' : ℝ → ℝ} (hd : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' z) (Icc 0 1) z) (hc : ContinuousOn f' (Icc 0 1)) : AbsolutelyContinuousOnInterval f 0 1 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  have h := (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (C := ⟨C, hC0⟩) hd fun x hx => hC x hx
  rw [← uIcc_of_le (zero_le_one' ℝ)] at h
  exact h.absolutelyContinuousOnInterval

/-- Along a block the weighted heat flux, less the weighted current, does not decrease. -/
theorem Block.weighted_mono (b : Block mat Thot Tcold) (h : LipschitzList mat Tmin Tmax c0) (hhot : Thot ∈ Icc Tmin Tmax) (hcold : Tcold ∈ Icc Tmin Tmax) {r lam : ℝ → ℝ} (hr : GoodRatio Tmin Tmax r)
    (hL : Measurable lam) (hB : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |lam T| ≤ C) (hA : ∀ T ∈ Icc Tmin Tmax, Admissible mat T (r T) (lam T)) {T0 : ℝ} (h0 : T0 ∈ Icc Tmin Tmax) :
    wr r T0 Thot * (b.q 0 ⬝ᵥ b.e) - (b.J 0 ⬝ᵥ b.e) * primitiveLam r lam T0 Thot ≤ wr r T0 Tcold * (b.q 1 ⬝ᵥ b.e) - (b.J 0 ⬝ᵥ b.e) * primitiveLam r lam T0 Tcold := by
  obtain ⟨Kw, hw⟩ := hr.wr_lipschitz h.pos h0
  obtain ⟨ψ, C, KΛ, -, he, -, hK, hd1⟩ := lamF h.pos hr h0 hL hB
  have hmem : ∀ z ∈ Icc (0 : ℝ) 1, b.T z ∈ Icc Tmin Tmax := fun z hz => ⟨hcold.1.trans (b.T_mem hz).1, (b.T_mem hz).2.trans hhot.2⟩
  have hm : MapsTo b.T (uIcc 0 1) (Icc Tmin Tmax) := fun z hz => by rw [uIcc_of_le (zero_le_one' ℝ)] at hz; exact hmem z hz
  have hm' : ∀ z ∈ Ioo (0 : ℝ) 1, b.T z ∈ Icc Tmin Tmax := fun z hz => hmem z (Ioo_subset_Icc_self hz)
  have hJE : ContinuousOn (fun z => b.J z ⬝ᵥ b.E z) (Icc 0 1) := by
    have hE := b.E_cont h hhot hcold
    simp only [dotProduct]
    exact continuousOn_finset_sum _ fun i _ => ((continuousOn_pi.1 b.J_cont) i).mul ((continuousOn_pi.1 hE) i)
  have hTac := ac_of_deriv b.T_deriv b.dT_cont
  have hqac := ac_of_deriv b.energy hJE
  have hTd : ∀ᵐ x : ℝ, x ∈ Ioo (0 : ℝ) 1 → HasDerivAt b.T (b.dT x) x := ae_of_all _ fun x hx => (b.T_deriv x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have key : 0 ≤ (wr r T0 (b.T 1) * (b.q 1 ⬝ᵥ b.e) - (b.J 0 ⬝ᵥ b.e) * primitiveLam r lam T0 (b.T 1)) - (wr r T0 (b.T 0) * (b.q 0 ⬝ᵥ b.e) - (b.J 0 ⬝ᵥ b.e) * primitiveLam r lam T0 (b.T 0)) := by
    refine ac_mono (φ := fun z => wr r T0 (b.T z) * (b.q z ⬝ᵥ b.e) - (b.J 0 ⬝ᵥ b.e) * primitiveLam r lam T0 (b.T z)) zero_le_one
      (((hw.comp_absolutelyContinuousOnInterval hm hTac).mul hqac).sub ((hK.comp_absolutelyContinuousOnInterval hm hTac).const_mul (b.J 0 ⬝ᵥ b.e))) ?_
    filter_upwards [hTd, cder hw (hr.wr_deriv h.pos h0) hTd hm', cder hK hd1 hTd hm'] with x h1 h3 h4 hx
    have hxI : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    have h2 : HasDerivAt (fun s => b.q s ⬝ᵥ b.e) (b.J x ⬝ᵥ b.E x) x := (b.energy x hxI).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    refine ⟨-(r (b.T x) * wr r T0 (b.T x) / b.T x) * b.dT x * (b.q x ⬝ᵥ b.e) + wr r T0 (b.T x) * (b.J x ⬝ᵥ b.E x) - (b.J 0 ⬝ᵥ b.e) * (ψ (b.T x) * b.dT x), ?_,
      ((h3 hx).mul h2).sub ((h4 hx).const_mul (b.J 0 ⬝ᵥ b.e))⟩
    rw [he _ (hmem x hxI)]
    have hM := hA _ (hmem x hxI) b.m (b.J x) (-b.dT x • b.e)
    unfold Coeffs.M at hM
    rw [← b.transport_q x hxI, ← b.transport_E x hxI, dotProduct_smul, dotProduct_smul, b.charge x hxI, smul_eq_mul, smul_eq_mul] at hM
    refine (mul_nonneg (wr_pos r T0 (b.T x)).le hM).trans_eq ?_
    ring
  rw [b.T_top, b.T_bottom] at key
  linarith

/-- A stage gives at least as much weighted heat to the cold plate as it takes from the hot one. -/
theorem Stage.weighted_le (h : LipschitzList mat Tmin Tmax c0) (hhot : Thot ∈ Icc Tmin Tmax) (hcold : Tcold ∈ Icc Tmin Tmax) (s : Stage mat Thot Tcold) {r lam : ℝ → ℝ} (hr : GoodRatio Tmin Tmax r)
    (hL : Measurable lam) (hB : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |lam T| ≤ C) (hA : ∀ T ∈ Icc Tmin Tmax, Admissible mat T (r T) (lam T)) {T0 : ℝ} (h0 : T0 ∈ Icc Tmin Tmax) :
    wr r T0 Thot * s.heatTop ≤ wr r T0 Tcold * s.heatBottom := by
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left ((s.block i).weighted_mono h hhot hcold hr hL hB hA h0) (s.block i).area_pos.le
  have e : ∀ (w Λ : ℝ) (q : Fin s.n → ℝ), ∑ i, (s.block i).area * (w * q i - ((s.block i).J 0 ⬝ᵥ (s.block i).e) * Λ) = w * ∑ i, (s.block i).area * q i := by
    intro w Λ q
    have h2 : ∀ i, (s.block i).area * (w * q i - ((s.block i).J 0 ⬝ᵥ (s.block i).e) * Λ) = w * ((s.block i).area * q i) - Λ * ((s.block i).area * ((s.block i).J 0 ⬝ᵥ (s.block i).e)) := fun i => by ring
    simp only [h2, Finset.sum_sub_distrib, ← Finset.mul_sum, s.current, mul_zero, sub_zero]
  rw [e _ _ fun i => (s.block i).q 0 ⬝ᵥ (s.block i).e, e _ _ fun i => (s.block i).q 1 ⬝ᵥ (s.block i).e] at h1
  exact h1

/-- The heats of the reservoirs of a cascade, weighted with any function of the plates. -/
private lemma cascade_sum (c : Cascade mat) (w : Fin (c.N + 1) → ℝ) :
    ∑ p, c.R p * w p = (∑ i, (w i.succ * (c.stage i).elim 0 Stage.heatTop - w i.castSucc * (c.stage i).elim 0 Stage.heatBottom)) - w 0 * c.resistor := by
  have h1 : ∀ p, c.R p * w p = (∑ i : Fin c.N, if i.succ = p then w i.succ * (c.stage i).elim 0 Stage.heatTop else 0) - (∑ i : Fin c.N, if i.castSucc = p then w i.castSucc * (c.stage i).elim 0 Stage.heatBottom else 0) -
      if p = 0 then w 0 * c.resistor else 0 := by
    intro p
    have h2 : c.R p = (∑ i : Fin c.N, if i.succ = p then (c.stage i).elim 0 Stage.heatTop else 0) - (∑ i : Fin c.N, if i.castSucc = p then (c.stage i).elim 0 Stage.heatBottom else 0) - if p = 0 then c.resistor else 0 := by
      linarith [c.balance p]
    rw [h2, sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> split_ifs with hi
      · rw [← hi, mul_comm]
      · rw [zero_mul]
      · rw [← hi, mul_comm]
      · rw [zero_mul]
    · split_ifs with hp
      · rw [hp, mul_comm]
      · rw [zero_mul]
  simp only [h1, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun p i => if Fin.castSucc i = p then _ else _)]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

variable [Finite ι] [Nonempty ι]

/-- Every cascade with temperatures in the interval obeys the law, and its work is the heat that its reservoirs give. -/
theorem Cascade.obeysLaw (h : LipschitzList mat Tmin Tmax c0) (c : Cascade mat) (hc : ∀ p, c.t p ∈ Icc Tmin Tmax) :
    (HeatExchange.ofReservoirs c.t c.R).ObeysLaw mat Tmin Tmax ∧ (HeatExchange.ofReservoirs c.t c.R).work = c.work := by
  letI : TopologicalSpace ι := ⊥
  haveI : DiscreteTopology ι := ⟨rfl⟩
  have range : ∀ Q : Fin (c.N + 1) → ℝ, (∑ i, ENNReal.ofReal (Q i) • Measure.dirac (c.t i)) (Icc Tmin Tmax)ᶜ = 0 := by
    intro Q
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl, indicator_of_notMem (notMem_compl_iff.2 (hc i)), mul_zero]
  refine ⟨⟨range c.R, range fun i => -c.R i, fun r hr T0 hT0 => ?_⟩, ?_⟩
  · have good : GoodRatio Tmin Tmax r := ⟨hr.measurable, hr.bounded, fun T hT => (prove_interval h.compactList hT).2.1.trans (hr.low T hT)⟩
    obtain ⟨lam, hm, ⟨C, hC⟩, hadm⟩ := prove_measurable_lambda h.compactList hr
    rw [weighted_ofReservoirs, cascade_sum c fun p => wr r T0 (c.t p)]
    have h1 : ∑ i, (wr r T0 (c.t i.succ) * (c.stage i).elim 0 Stage.heatTop - wr r T0 (c.t i.castSucc) * (c.stage i).elim 0 Stage.heatBottom) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => ?_
      cases hs : c.stage i with
      | none => simp
      | some s => exact sub_nonpos.2 (s.weighted_le h (hc _) (hc _) good hm ⟨C, fun T _ => hC T⟩ hadm hT0)
    linarith [mul_nonneg (wr_pos r T0 (c.t 0)).le c.resistor_nonneg]
  · have h1 : (HeatExchange.ofReservoirs c.t c.R).work = (HeatExchange.ofReservoirs c.t c.R).weighted fun _ => 1 := by
      simp [HeatExchange.work, HeatExchange.weighted, HeatExchange.totalIn, HeatExchange.totalOut]
    rw [h1, weighted_ofReservoirs, cascade_sum c fun _ => 1, Cascade.work, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hs : c.stage i with
    | none => simp
    | some s =>
      show 1 * s.heatTop - 1 * s.heatBottom = s.power
      rw [s.power_eq h (hc _) (hc _), one_mul, one_mul]

/-- A cascade between two reservoirs that takes the heat `1` from the hot one gives at most the work of Corollary 1. -/
theorem Cascade.work_le (h : LipschitzList mat Tmin Tmax c0) (c : Cascade mat) (h0 : c.t 0 = Tmin) (hN : c.t (Fin.last c.N) = Tmax) (hR : ∀ p, p ≠ 0 → p ≠ Fin.last c.N → c.R p = 0) (hlt : Tmin < Tmax)
    (h1 : c.R (Fin.last c.N) = 1) : c.work ≤ 1 - Real.exp (-intLow mat Tmin Tmax) := by
  letI : TopologicalSpace ι := ⊥
  haveI : DiscreteTopology ι := ⟨rfl⟩
  have hc : ∀ p, c.t p ∈ Icc Tmin Tmax := fun p => ⟨h0.symm.le.trans (c.mono.monotone (Fin.zero_le p)), (c.mono.monotone (Fin.le_last p)).trans hN.le⟩
  have hne : (0 : Fin (c.N + 1)) ≠ Fin.last c.N := fun e => by rw [← e, h0] at hN; exact hlt.ne hN
  have two : ∀ w : Fin (c.N + 1) → ℝ, ∑ p, c.R p * w p = c.R 0 * w 0 + c.R (Fin.last c.N) * w (Fin.last c.N) := fun w => by
    rw [← Finset.sum_subset (Finset.subset_univ {0, Fin.last c.N}) fun p _ hp => ?_, Finset.sum_pair hne]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    rw [hR p hp.1 hp.2, zero_mul]
  obtain ⟨law, work⟩ := c.obeysLaw h hc
  have hl := law.law _ (ratioFunction_aLow h.compactList) Tmin (left_mem_Icc.2 hlt.le)
  rw [weighted_ofReservoirs, two fun p => wr _ Tmin (c.t p), h0, hN, h1, wr_self, wr_aLow_eq (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le)] at hl
  have hw : c.work = c.R 0 + 1 := by
    rw [← work, show (HeatExchange.ofReservoirs c.t c.R).work = (HeatExchange.ofReservoirs c.t c.R).weighted fun _ => 1 by
      simp [HeatExchange.work, HeatExchange.weighted, HeatExchange.totalIn, HeatExchange.totalOut], weighted_ofReservoirs, two fun _ => 1, h1]
    ring
  rw [hw]
  linarith

/-- A cascade between two reservoirs that takes the heat `1` from the cold one needs at least the work of Corollary 2. -/
theorem Cascade.le_work (h : LipschitzList mat Tmin Tmax c0) (hb : HighBounded mat (Icc Tmin Tmax)) (c : Cascade mat) (h0 : c.t 0 = Tmin) (hN : c.t (Fin.last c.N) = Tmax)
    (hR : ∀ p, p ≠ 0 → p ≠ Fin.last c.N → c.R p = 0) (hlt : Tmin < Tmax) (h1 : c.R 0 = 1) : Real.exp (intHigh mat Tmin Tmax) - 1 ≤ -c.work := by
  letI : TopologicalSpace ι := ⊥
  haveI : DiscreteTopology ι := ⟨rfl⟩
  have hc : ∀ p, c.t p ∈ Icc Tmin Tmax := fun p => ⟨h0.symm.le.trans (c.mono.monotone (Fin.zero_le p)), (c.mono.monotone (Fin.le_last p)).trans hN.le⟩
  have hne : (0 : Fin (c.N + 1)) ≠ Fin.last c.N := fun e => by rw [← e, h0] at hN; exact hlt.ne hN
  obtain ⟨law, work⟩ := c.obeysLaw h hc
  have hl := law.law _ (ratioFunction_aLow h.compactList) Tmin (left_mem_Icc.2 hlt.le)
  rw [weighted_ofReservoirs, ← Finset.sum_subset (Finset.subset_univ {0, Fin.last c.N}) fun p _ hp => ?_, Finset.sum_pair hne, h1, one_mul] at hl
  swap
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    rw [hR p hp.1 hp.2, zero_mul]
  have hx : c.R (Fin.last c.N) ≤ 0 := by
    by_contra hx
    linarith [mul_pos (not_le.1 hx) (wr_pos (fun T => if T ∈ Icc Tmin Tmax then aLow mat T else 1) Tmin (c.t (Fin.last c.N))), wr_pos (fun T => if T ∈ Icc Tmin Tmax then aLow mat T else 1) Tmin (c.t 0)]
  have hneg : ∀ p, p ≠ 0 → c.R p ≤ 0 := fun p hp => by
    by_cases hq : p = Fin.last c.N
    · rw [hq]; exact hx
    · exact (hR p hp hq).le
  have hpos : ∀ p, p ≠ Fin.last c.N → 0 ≤ c.R p := fun p hq => by
    by_cases hp : p = 0
    · rw [hp, h1]; exact zero_le_one
    · exact (hR p hp hq).ge
  have hin : (HeatExchange.ofReservoirs c.t c.R).heatIn (Ioi Tmin) = 0 := by
    simp only [HeatExchange.ofReservoirs, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : p = 0
    · rw [Measure.dirac_apply' _ measurableSet_Ioi, indicator_of_notMem (by rw [hp, h0]; exact lt_irrefl _), mul_zero]
    · rw [ENNReal.ofReal_of_nonpos (hneg p hp), zero_mul]
  have hout : (HeatExchange.ofReservoirs c.t c.R).heatOut (Iio Tmax) = 0 := by
    simp only [HeatExchange.ofReservoirs, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hq : p = Fin.last c.N
    · rw [Measure.dirac_apply' _ measurableSet_Iio, indicator_of_notMem (by rw [hq, hN]; exact lt_irrefl _), mul_zero]
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 (hpos p hq)), zero_mul]
  have htot : (HeatExchange.ofReservoirs c.t c.R).totalIn = 1 := by
    rw [HeatExchange.totalIn, Measure.real_def]
    simp only [HeatExchange.ofReservoirs, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [Finset.sum_eq_single 0 (fun p _ hp => ENNReal.ofReal_of_nonpos (hneg p hp)) (fun hn => absurd (Finset.mem_univ _) hn), h1, ENNReal.ofReal_one, ENNReal.toReal_one]
  have key := (prove_refrigerator h.compactList law (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt.le hb hin hout).1
  rwa [htot, one_mul, work] at key

/-- Equal steps of `T` or of `ln T` begin at `Tc` and end at `Th`. -/
theorem steps_ends {Tc Th : ℝ} (h0 : 0 < Tc) (hlt : Tc < Th) {k : ℕ} (hk : 0 < k) {t : ℕ → ℝ} (ht : t = equalSteps Tc Th k ∨ t = equalLogSteps Tc Th k) : t 0 = Tc ∧ t k = Th := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  rcases ht with rfl | rfl
  · refine ⟨by simp [equalSteps], ?_⟩
    rw [equalSteps, mul_div_cancel₀ _ hk']
    ring
  · refine ⟨by simp [equalLogSteps], ?_⟩
    rw [equalLogSteps, mul_div_cancel₀ _ hk', Real.exp_log (div_pos (h0.trans hlt) h0), mul_div_cancel₀ _ h0.ne']

end MaterialSecondLaw
