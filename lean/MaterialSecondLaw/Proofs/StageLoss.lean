/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Defs.Main

/-! # Energy and the loss formula for one stage -/

@[expose] public section

noncomputable section

open Matrix Set

namespace MaterialSecondLaw

variable {ι : Type*} {mat : ι → ℝ → Coeffs 3} {Tmin Tmax c0 Thot Tcold : ℝ}

private lemma continuousOn_of_abs_sub_le {f : ℝ → ℝ} {s : Set ℝ} {K : ℝ}
    (hf : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ K * |x - y|) : ContinuousOn f s := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  have hKpos : (0 : ℝ) < |K| + 1 := by positivity
  refine ⟨ε / (|K| + 1), div_pos hε hKpos, fun y hy hxy => ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  calc |f y - f x| ≤ K * |y - x| := hf y hy x hx
    _ ≤ |K| * |y - x| := mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _)
    _ ≤ (|K| + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (|K| + 1) * (ε / (|K| + 1)) := mul_lt_mul_of_pos_left hxy hKpos
    _ = ε := by field_simp

private lemma continuousOn_dotProduct {s : Set ℝ} {u v : ℝ → Fin 3 → ℝ}
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun z => u z ⬝ᵥ v z) s := by
  simp only [dotProduct]
  exact continuousOn_finset_sum _ fun i _ =>
    (continuousOn_pi.mp hu i).mul (continuousOn_pi.mp hv i)

private lemma continuousOn_mulVec {s : Set ℝ} {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {v : ℝ → Fin 3 → ℝ}
    (hA : ∀ i j, ContinuousOn (fun z => A z i j) s) (hv : ContinuousOn v s) :
    ContinuousOn (fun z => A z *ᵥ v z) s := by
  rw [continuousOn_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact continuousOn_finset_sum _ fun j _ =>
    (hA i j).mul (continuousOn_pi.mp hv j)

private lemma continuousOn_Icc_intervalIntegrable {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : IntervalIntegrable f MeasureTheory.volume a b :=
  ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab])

private lemma intervalIntegral_continuousOn_and_hasDerivAt {g : ℝ → ℝ} {a b T0 : ℝ}
    (hab : a ≤ b) (hT0 : T0 ∈ Icc a b) (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun u => ∫ s in T0..u, g s) (Icc a b) ∧
      ∀ T ∈ Ioo a b, HasDerivAt (fun u => ∫ s in T0..u, g s) (g T) T := by
  let p : ℝ → ℝ := fun x => max a (min b x)
  have hp_cont : Continuous p := continuous_const.max (continuous_const.min continuous_id)
  have hp_mem : ∀ x, p x ∈ Icc a b := fun x => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hp_eq : ∀ x ∈ Icc a b, p x = x := fun x hx => by
    simp only [p, min_eq_right hx.2, max_eq_right hx.1]
  let g' : ℝ → ℝ := fun x => g (p x)
  have hg' : Continuous g' := hg.comp_continuous hp_cont hp_mem
  have hderiv' : ∀ T : ℝ, HasDerivAt (fun u => ∫ s in T0..u, g' s) (g' T) T := fun T =>
    (intervalIntegral.integral_hasStrictDerivAt_right (hg'.intervalIntegrable _ _)
      (hg'.stronglyMeasurableAtFilter _ _) hg'.continuousAt).hasDerivAt
  have heq : ∀ u ∈ Icc a b, (∫ s in T0..u, g s) = ∫ s in T0..u, g' s := fun u hu =>
    intervalIntegral.integral_congr fun s hs => by
      have hs' : s ∈ Icc a b := uIcc_subset_Icc hT0 hu hs
      simp only [g', hp_eq s hs']
  refine ⟨?_, ?_⟩
  · have hcont' : Continuous (fun u => ∫ s in T0..u, g' s) :=
      continuous_iff_continuousAt.mpr fun T => (hderiv' T).continuousAt
    exact hcont'.continuousOn.congr heq
  · intro T hT
    have hT' : T ∈ Icc a b := Ioo_subset_Icc_self hT
    have hd := (hderiv' T).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds hT.1 hT.2) heq)
    simpa only [g', hp_eq T hT'] using hd

private lemma Block.T_cont (b : Block mat Thot Tcold) : ContinuousOn b.T (Icc (0 : ℝ) 1) :=
  fun z hz => (b.T_deriv z hz).continuousWithinAt

private lemma Block.T_strictAntiOn (b : Block mat Thot Tcold) : StrictAntiOn b.T (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hsub : Icc x y ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hx.1 hy.2
  have hcont : ContinuousOn b.T (Icc x y) := b.T_cont.mono hsub
  have hdiff : DifferentiableOn ℝ b.T (Ioo x y) := fun t ht => by
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩
    exact ((b.T_deriv t (Ioo_subset_Icc_self ht')).hasDerivAt
      (Icc_mem_nhds ht'.1 ht'.2)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope b.T hxy hcont hdiff
  have hc' : c ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
  have hderiv : deriv b.T c = b.dT c :=
    ((b.T_deriv c (Ioo_subset_Icc_self hc')).hasDerivAt (Icc_mem_nhds hc'.1 hc'.2)).deriv
  have hneg : (b.T y - b.T x) / (y - x) < 0 := by
    rw [← hceq, hderiv]
    exact b.dT_neg c (Ioo_subset_Icc_self hc')
  have hpos : 0 < y - x := sub_pos.mpr hxy
  have hmul : b.T y - b.T x = (b.T y - b.T x) / (y - x) * (y - x) :=
    (div_mul_cancel₀ _ (ne_of_gt hpos)).symm
  nlinarith

/-- What the side connections close: the net flux through the sides vanishes at every height, for every flux that depends on the height only. -/
theorem Block.sideFlux_eq_zero (b : Block mat Thot Tcold) (F : ℝ → Fin 3 → ℝ) (z : ℝ) : b.sideFlux F z = 0 := by
  simp only [Block.sideFlux, dotProduct_neg]
  ring

/-- In a block the temperature lies between those of the plates. -/
theorem Block.T_mem (b : Block mat Thot Tcold) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : b.T z ∈ Icc Tcold Thot := by
  have hanti := b.T_strictAntiOn.antitoneOn
  have h1 : b.T 1 ≤ b.T z := hanti hz ⟨zero_le_one, le_rfl⟩ hz.2
  have h2 : b.T z ≤ b.T 0 := hanti ⟨le_rfl, zero_le_one⟩ hz hz.1
  exact ⟨by linarith [b.T_bottom], by linarith [b.T_top]⟩

private lemma Block.T_mem_Ioo (b : Block mat Thot Tcold) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    b.T z ∈ Ioo Tcold Thot := by
  have hanti := b.T_strictAntiOn
  have h1 : b.T 1 < b.T z := hanti (Ioo_subset_Icc_self hz) ⟨zero_le_one, le_rfl⟩ hz.2
  have h2 : b.T z < b.T 0 := hanti ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hz) hz.1
  exact ⟨by linarith [b.T_bottom], by linarith [b.T_top]⟩

private lemma Block.T_mem_range (b : Block mat Thot Tcold) (hhot : Thot ∈ Icc Tmin Tmax)
    (hcold : Tcold ∈ Icc Tmin Tmax) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : b.T z ∈ Icc Tmin Tmax :=
  Icc_subset_Icc hcold.1 hhot.2 (b.T_mem hz)

/-- The electromotive field in a block of a Lipschitz list is continuous. -/
lemma Block.E_cont (b : Block mat Thot Tcold) (h : LipschitzList mat Tmin Tmax c0)
    (hhot : Thot ∈ Icc Tmin Tmax) (hcold : Tcold ∈ Icc Tmin Tmax) :
    ContinuousOn b.E (Icc (0 : ℝ) 1) := by
  obtain ⟨K, hK⟩ := h.lip
  have hrho : ∀ i j, ContinuousOn (fun z => (mat b.m (b.T z)).rho i j) (Icc 0 1) := fun i j =>
    (continuousOn_of_abs_sub_le fun T hT T' hT' => (hK b.m T hT T' hT' i j).1).comp
      b.T_cont (fun z hz => b.T_mem_range hhot hcold hz)
  have hS : ∀ i j, ContinuousOn (fun z => (mat b.m (b.T z)).S i j) (Icc 0 1) := fun i j =>
    (continuousOn_of_abs_sub_le fun T hT T' hT' => (hK b.m T hT T' hT' i j).2.1).comp
      b.T_cont (fun z hz => b.T_mem_range hhot hcold hz)
  have hg : ContinuousOn (fun z => -b.dT z • b.e) (Icc 0 1) :=
    b.dT_cont.neg.smul continuousOn_const
  exact ((continuousOn_mulVec hrho b.J_cont).sub (continuousOn_mulVec hS hg)).congr fun z hz => by
    simp only [Pi.sub_apply, b.transport_E z hz, Coeffs.E]

/-- The heat flux in a block of a Lipschitz list is continuous. -/
lemma Block.q_cont (b : Block mat Thot Tcold) (h : LipschitzList mat Tmin Tmax c0)
    (hhot : Thot ∈ Icc Tmin Tmax) (hcold : Tcold ∈ Icc Tmin Tmax) :
    ContinuousOn b.q (Icc (0 : ℝ) 1) := by
  obtain ⟨K, hK⟩ := h.lip
  have hPi : ∀ i j, ContinuousOn (fun z => (mat b.m (b.T z)).Pi i j) (Icc 0 1) := fun i j =>
    (continuousOn_of_abs_sub_le fun T hT T' hT' => (hK b.m T hT T' hT' i j).2.2.1).comp
      b.T_cont (fun z hz => b.T_mem_range hhot hcold hz)
  have hkappa : ∀ i j, ContinuousOn (fun z => (mat b.m (b.T z)).kappa i j) (Icc 0 1) := fun i j =>
    (continuousOn_of_abs_sub_le fun T hT T' hT' => (hK b.m T hT T' hT' i j).2.2.2).comp
      b.T_cont (fun z hz => b.T_mem_range hhot hcold hz)
  have hg : ContinuousOn (fun z => -b.dT z • b.e) (Icc 0 1) :=
    b.dT_cont.neg.smul continuousOn_const
  exact ((continuousOn_mulVec hPi b.J_cont).add (continuousOn_mulVec hkappa hg)).congr fun z hz => by
    simp only [Pi.add_apply, b.transport_q z hz, Coeffs.q]

private lemma Block.integral_J_dot_E (b : Block mat Thot Tcold) (h : LipschitzList mat Tmin Tmax c0)
    (hhot : Thot ∈ Icc Tmin Tmax) (hcold : Tcold ∈ Icc Tmin Tmax) :
    ∫ z in (0 : ℝ)..1, b.J z ⬝ᵥ b.E z = b.q 1 ⬝ᵥ b.e - b.q 0 ⬝ᵥ b.e := by
  have hcont : ContinuousOn (fun s => b.q s ⬝ᵥ b.e) (Icc (0 : ℝ) 1) :=
    fun z hz => (b.energy z hz).continuousWithinAt
  have hderiv : ∀ z ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => b.q s ⬝ᵥ b.e) (b.J z ⬝ᵥ b.E z) z :=
    fun z hz => (b.energy z (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)
  have hint : IntervalIntegrable (fun z => b.J z ⬝ᵥ b.E z) MeasureTheory.volume 0 1 :=
    continuousOn_Icc_intervalIntegrable zero_le_one
      (continuousOn_dotProduct b.J_cont (b.E_cont h hhot hcold))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (zero_le_one : (0 : ℝ) ≤ 1)
    hcont hderiv hint

/-- The work of a stage is the difference of the heat at its two plates. -/
theorem Stage.power_eq (h : LipschitzList mat Tmin Tmax c0) (hhot : Thot ∈ Icc Tmin Tmax) (hcold : Tcold ∈ Icc Tmin Tmax) (s : Stage mat Thot Tcold) :
    s.power = s.heatTop - s.heatBottom := by
  simp only [Stage.power, Stage.heatTop, Stage.heatBottom, intervalIntegral.integral_neg]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(s.block i).integral_J_dot_E h hhot hcold]
  ring

private lemma wr_continuousOn_and_hasDerivAt (h : LipschitzList mat Tmin Tmax c0)
    (hcold : Tcold ∈ Icc Tmin Tmax) (hlt : Tcold < Thot) {r : ℝ → ℝ}
    (hr : ContinuousOn r (Icc Tcold Thot)) {T0 : ℝ} (hT0 : T0 ∈ Icc Tcold Thot) :
    ContinuousOn (wr r T0) (Icc Tcold Thot) ∧
      ∀ T ∈ Ioo Tcold Thot, HasDerivAt (wr r T0) (wr r T0 T * -(r T / T)) T := by
  have hcold_pos : 0 < Tcold := lt_of_lt_of_le h.pos hcold.1
  have hdiv : ContinuousOn (fun s => r s / s) (Icc Tcold Thot) :=
    hr.div continuousOn_id fun s hs => ne_of_gt (lt_of_lt_of_le hcold_pos hs.1)
  obtain ⟨hI_cont, hI_deriv⟩ := intervalIntegral_continuousOn_and_hasDerivAt hlt.le hT0 hdiv
  refine ⟨Real.continuous_exp.comp_continuousOn hI_cont.neg, fun T hT => ?_⟩
  exact (Real.hasDerivAt_exp _).comp T (hI_deriv T hT).neg

private lemma Block.integral_wr_M (b : Block mat Thot Tcold) (h : LipschitzList mat Tmin Tmax c0)
    (hhot : Thot ∈ Icc Tmin Tmax) (hcold : Tcold ∈ Icc Tmin Tmax) (hlt : Tcold < Thot)
    {r : ℝ → ℝ} (hr : ContinuousOn r (Icc Tcold Thot)) {T0 : ℝ} (hT0 : T0 ∈ Icc Tcold Thot) :
    IntervalIntegrable
        (fun z => wr r T0 (b.T z) *
          (mat b.m (b.T z)).M (b.T z) (r (b.T z)) (b.J z) (-b.dT z • b.e))
        MeasureTheory.volume 0 1 ∧
      (∫ z in (0 : ℝ)..1, wr r T0 (b.T z) *
        (mat b.m (b.T z)).M (b.T z) (r (b.T z)) (b.J z) (-b.dT z • b.e)) =
      wr r T0 Tcold * (b.q 1 ⬝ᵥ b.e) - wr r T0 Thot * (b.q 0 ⬝ᵥ b.e) := by
  have hcold_pos : 0 < Tcold := lt_of_lt_of_le h.pos hcold.1
  obtain ⟨hwr_cont, hwr_deriv⟩ := wr_continuousOn_and_hasDerivAt h hcold hlt hr hT0
  have hwrT : ContinuousOn (fun z => wr r T0 (b.T z)) (Icc 0 1) :=
    hwr_cont.comp b.T_cont (fun z hz => b.T_mem hz)
  have hrT : ContinuousOn (fun z => r (b.T z)) (Icc 0 1) :=
    hr.comp b.T_cont (fun z hz => b.T_mem hz)
  have hqe : ContinuousOn (fun z => b.q z ⬝ᵥ b.e) (Icc 0 1) :=
    fun z hz => (b.energy z hz).continuousWithinAt
  have hJE : ContinuousOn (fun z => b.J z ⬝ᵥ b.E z) (Icc 0 1) :=
    continuousOn_dotProduct b.J_cont (b.E_cont h hhot hcold)
  have hTne : ∀ z ∈ Icc (0 : ℝ) 1, b.T z ≠ 0 :=
    fun z hz => ne_of_gt (lt_of_lt_of_le hcold_pos (b.T_mem hz).1)
  have hM_eq : ∀ z ∈ Icc (0 : ℝ) 1,
      wr r T0 (b.T z) * (mat b.m (b.T z)).M (b.T z) (r (b.T z)) (b.J z) (-b.dT z • b.e) =
      wr r T0 (b.T z) * (r (b.T z) * (-b.dT z * (b.q z ⬝ᵥ b.e) / b.T z) + b.J z ⬝ᵥ b.E z) := by
    intro z hz
    simp only [Coeffs.M, ← b.transport_q z hz, ← b.transport_E z hz, dotProduct_smul, smul_eq_mul]
  have hint : IntervalIntegrable
      (fun z => wr r T0 (b.T z) *
        (mat b.m (b.T z)).M (b.T z) (r (b.T z)) (b.J z) (-b.dT z • b.e))
      MeasureTheory.volume 0 1 :=
    continuousOn_Icc_intervalIntegrable zero_le_one
      ((hwrT.mul ((hrT.mul ((b.dT_cont.neg.mul hqe).div b.T_cont hTne)).add hJE)).congr hM_eq)
  refine ⟨hint, ?_⟩
  have hftc : (∫ z in (0 : ℝ)..1, wr r T0 (b.T z) *
      (mat b.m (b.T z)).M (b.T z) (r (b.T z)) (b.J z) (-b.dT z • b.e)) =
      wr r T0 (b.T 1) * (b.q 1 ⬝ᵥ b.e) - wr r T0 (b.T 0) * (b.q 0 ⬝ᵥ b.e) := by
    have hcont : ContinuousOn (fun u => wr r T0 (b.T u) * (b.q u ⬝ᵥ b.e)) (Icc (0 : ℝ) 1) :=
      hwrT.mul hqe
    have hderiv : ∀ z ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun u => wr r T0 (b.T u) * (b.q u ⬝ᵥ b.e))
          (wr r T0 (b.T z) * (mat b.m (b.T z)).M (b.T z) (r (b.T z)) (b.J z) (-b.dT z • b.e)) z := by
      intro z hz
      have hz' : z ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hz
      have hTd : HasDerivAt b.T (b.dT z) z :=
        (b.T_deriv z hz').hasDerivAt (Icc_mem_nhds hz.1 hz.2)
      have hqd : HasDerivAt (fun u => b.q u ⬝ᵥ b.e) (b.J z ⬝ᵥ b.E z) z :=
        (b.energy z hz').hasDerivAt (Icc_mem_nhds hz.1 hz.2)
      have hprod : HasDerivAt (fun u => wr r T0 (b.T u) * (b.q u ⬝ᵥ b.e))
          ((wr r T0 (b.T z) * -(r (b.T z) / b.T z)) * b.dT z * (b.q z ⬝ᵥ b.e) +
            wr r T0 (b.T z) * (b.J z ⬝ᵥ b.E z)) z :=
        ((hwr_deriv (b.T z) (b.T_mem_Ioo hz)).comp z hTd).mul hqd
      have hder_eq :
          (wr r T0 (b.T z) * -(r (b.T z) / b.T z)) * b.dT z * (b.q z ⬝ᵥ b.e) +
            wr r T0 (b.T z) * (b.J z ⬝ᵥ b.E z) =
          wr r T0 (b.T z) * (mat b.m (b.T z)).M (b.T z) (r (b.T z)) (b.J z) (-b.dT z • b.e) := by
        rw [hM_eq z hz']
        ring
      rwa [hder_eq] at hprod
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (zero_le_one : (0 : ℝ) ≤ 1)
      hcont hderiv hint
  rwa [b.T_bottom, b.T_top] at hftc

private lemma Block.integral_wr_lam (b : Block mat Thot Tcold) (h : LipschitzList mat Tmin Tmax c0)
    (hcold : Tcold ∈ Icc Tmin Tmax) (hlt : Tcold < Thot) {r lam : ℝ → ℝ}
    (hr : ContinuousOn r (Icc Tcold Thot)) (hlam : ContinuousOn lam (Icc Tcold Thot))
    {T0 : ℝ} (hT0 : T0 ∈ Icc Tcold Thot) :
    IntervalIntegrable
        (fun z => wr r T0 (b.T z) * (lam (b.T z) * (b.J z ⬝ᵥ (-b.dT z • b.e))))
        MeasureTheory.volume 0 1 ∧
      (∫ z in (0 : ℝ)..1, wr r T0 (b.T z) * (lam (b.T z) * (b.J z ⬝ᵥ (-b.dT z • b.e)))) =
      (b.J 0 ⬝ᵥ b.e) * ((∫ s in T0..Thot, wr r T0 s * lam s) -
        (∫ s in T0..Tcold, wr r T0 s * lam s)) := by
  obtain ⟨hwr_cont, _⟩ := wr_continuousOn_and_hasDerivAt h hcold hlt hr hT0
  have hwrT : ContinuousOn (fun z => wr r T0 (b.T z)) (Icc 0 1) :=
    hwr_cont.comp b.T_cont (fun z hz => b.T_mem hz)
  have hlamT : ContinuousOn (fun z => lam (b.T z)) (Icc 0 1) :=
    hlam.comp b.T_cont (fun z hz => b.T_mem hz)
  have hint : IntervalIntegrable
      (fun z => wr r T0 (b.T z) * (lam (b.T z) * (b.J z ⬝ᵥ (-b.dT z • b.e))))
      MeasureTheory.volume 0 1 :=
    continuousOn_Icc_intervalIntegrable zero_le_one
      (hwrT.mul (hlamT.mul (continuousOn_dotProduct b.J_cont (b.dT_cont.neg.smul continuousOn_const))))
  refine ⟨hint, ?_⟩
  let Λ : ℝ → ℝ := fun T => ∫ s in T0..T, wr r T0 s * lam s
  have hwr_lam_cont : ContinuousOn (fun s => wr r T0 s * lam s) (Icc Tcold Thot) :=
    hwr_cont.mul hlam
  obtain ⟨hΛ_cont, hΛ_deriv⟩ :=
    intervalIntegral_continuousOn_and_hasDerivAt hlt.le hT0 hwr_lam_cont
  have hsub : (∫ z in (0 : ℝ)..1, wr r T0 (b.T z) * lam (b.T z) * b.dT z) =
      Λ (b.T 1) - Λ (b.T 0) := by
    have hcont : ContinuousOn (fun u => Λ (b.T u)) (Icc (0 : ℝ) 1) :=
      hΛ_cont.comp b.T_cont (fun z hz => b.T_mem hz)
    have hderiv : ∀ z ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun u => Λ (b.T u)) (wr r T0 (b.T z) * lam (b.T z) * b.dT z) z := by
      intro z hz
      have hTd : HasDerivAt b.T (b.dT z) z :=
        (b.T_deriv z (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)
      exact (hΛ_deriv (b.T z) (b.T_mem_Ioo hz)).comp z hTd
    have hint_sub : IntervalIntegrable (fun z => wr r T0 (b.T z) * lam (b.T z) * b.dT z)
        MeasureTheory.volume 0 1 :=
      continuousOn_Icc_intervalIntegrable zero_le_one ((hwrT.mul hlamT).mul b.dT_cont)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (zero_le_one : (0 : ℝ) ≤ 1)
      hcont hderiv hint_sub
  rw [b.T_bottom, b.T_top] at hsub
  have hcongr :
      (∫ z in (0 : ℝ)..1, wr r T0 (b.T z) * (lam (b.T z) * (b.J z ⬝ᵥ (-b.dT z • b.e)))) =
      ∫ z in (0 : ℝ)..1, (-(b.J 0 ⬝ᵥ b.e)) * (wr r T0 (b.T z) * lam (b.T z) * b.dT z) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le zero_le_one] at hz
    rw [dotProduct_smul, smul_eq_mul, b.charge z hz]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul, hsub]
  dsimp only [Λ]
  ring

/-- The loss formula for one stage, for continuous functions `r` and `λ` of the temperature. -/
theorem Stage.loss_formula (h : LipschitzList mat Tmin Tmax c0) (hhot : Thot ∈ Icc Tmin Tmax) (hcold : Tcold ∈ Icc Tmin Tmax) (hlt : Tcold < Thot)
    (s : Stage mat Thot Tcold) {r lam : ℝ → ℝ} (hr : ContinuousOn r (Icc Tcold Thot)) (hlam : ContinuousOn lam (Icc Tcold Thot)) {T0 : ℝ}
    (hT0 : T0 ∈ Icc Tcold Thot) :
    wr r T0 Tcold * s.heatBottom - wr r T0 Thot * s.heatTop =
      ∑ i, (s.block i).area * ∫ z in (0 : ℝ)..1, wr r T0 ((s.block i).T z) *
        ((mat (s.block i).m ((s.block i).T z)).M ((s.block i).T z) (r ((s.block i).T z)) ((s.block i).J z) (-(s.block i).dT z • (s.block i).e) +
          lam ((s.block i).T z) * ((s.block i).J z ⬝ᵥ (-(s.block i).dT z • (s.block i).e))) := by
  let X : ℝ := (∫ u in T0..Thot, wr r T0 u * lam u) - (∫ u in T0..Tcold, wr r T0 u * lam u)
  have hblock : ∀ i : Fin s.n,
      (∫ z in (0 : ℝ)..1, wr r T0 ((s.block i).T z) *
        ((mat (s.block i).m ((s.block i).T z)).M ((s.block i).T z) (r ((s.block i).T z)) ((s.block i).J z) (-(s.block i).dT z • (s.block i).e) +
          lam ((s.block i).T z) * ((s.block i).J z ⬝ᵥ (-(s.block i).dT z • (s.block i).e)))) =
      (wr r T0 Tcold * ((s.block i).q 1 ⬝ᵥ (s.block i).e) - wr r T0 Thot * ((s.block i).q 0 ⬝ᵥ (s.block i).e)) +
        ((s.block i).J 0 ⬝ᵥ (s.block i).e) * X := by
    intro i
    obtain ⟨hint1, hM⟩ := (s.block i).integral_wr_M h hhot hcold hlt hr hT0
    obtain ⟨hint2, hL⟩ := (s.block i).integral_wr_lam h hcold hlt hr hlam hT0
    have hsplit :
        (fun z => wr r T0 ((s.block i).T z) *
          ((mat (s.block i).m ((s.block i).T z)).M ((s.block i).T z) (r ((s.block i).T z)) ((s.block i).J z) (-(s.block i).dT z • (s.block i).e) +
            lam ((s.block i).T z) * ((s.block i).J z ⬝ᵥ (-(s.block i).dT z • (s.block i).e)))) =
        fun z =>
          wr r T0 ((s.block i).T z) *
            (mat (s.block i).m ((s.block i).T z)).M ((s.block i).T z) (r ((s.block i).T z)) ((s.block i).J z) (-(s.block i).dT z • (s.block i).e) +
          wr r T0 ((s.block i).T z) *
            (lam ((s.block i).T z) * ((s.block i).J z ⬝ᵥ (-(s.block i).dT z • (s.block i).e))) :=
      funext fun z => mul_add _ _ _
    rw [hsplit, intervalIntegral.integral_add hint1 hint2, hM, hL]
  calc wr r T0 Tcold * s.heatBottom - wr r T0 Thot * s.heatTop
      = ∑ i, (s.block i).area *
          (wr r T0 Tcold * ((s.block i).q 1 ⬝ᵥ (s.block i).e) -
            wr r T0 Thot * ((s.block i).q 0 ⬝ᵥ (s.block i).e)) := by
        simp only [Stage.heatBottom, Stage.heatTop, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = (∑ i, (s.block i).area *
          (wr r T0 Tcold * ((s.block i).q 1 ⬝ᵥ (s.block i).e) -
            wr r T0 Thot * ((s.block i).q 0 ⬝ᵥ (s.block i).e))) +
        (∑ i, (s.block i).area * ((s.block i).J 0 ⬝ᵥ (s.block i).e)) * X := by
        rw [s.current, zero_mul, add_zero]
    _ = ∑ i, (s.block i).area *
          ((wr r T0 Tcold * ((s.block i).q 1 ⬝ᵥ (s.block i).e) -
            wr r T0 Thot * ((s.block i).q 0 ⬝ᵥ (s.block i).e)) +
            ((s.block i).J 0 ⬝ᵥ (s.block i).e) * X) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = ∑ i, (s.block i).area * ∫ z in (0 : ℝ)..1, wr r T0 ((s.block i).T z) *
          ((mat (s.block i).m ((s.block i).T z)).M ((s.block i).T z) (r ((s.block i).T z)) ((s.block i).J z) (-(s.block i).dT z • (s.block i).e) +
            lam ((s.block i).T z) * ((s.block i).J z ⬝ᵥ (-(s.block i).dT z • (s.block i).e))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hblock i]

end MaterialSecondLaw
