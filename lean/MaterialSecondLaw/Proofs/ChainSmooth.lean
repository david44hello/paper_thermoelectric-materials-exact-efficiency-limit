/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Defs.Main
public import MaterialSecondLaw.External.TauCeti.Analysis.Sobolev.W1p.ChainRule

/-! # The usual chain rule in `H¹`

The proof uses the chain rule for Sobolev functions of the Tau Ceti library. -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

open scoped ContDiff

namespace MaterialSecondLaw

variable {Ω : Set Space}

/-- A vector of partial derivatives as a vector of the Euclidean space. -/
private def toSpace (v : Vec) : Space := WithLp.toLp 2 v

private theorem inner_toSpace_single (v : Vec) (i : Fin 3) : inner ℝ (toSpace v) (EuclideanSpace.single i (1 : ℝ)) = v i := by
  simp [toSpace, EuclideanSpace.inner_single_right]

private theorem memLp_toSpace {μ : Measure Space} {G : Space → Vec} (h : MemLp G 2 μ) : MemLp (fun x => toSpace (G x)) 2 μ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp_memLp' h

private theorem single_decomp (v : Space) : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- The identity of weak partial derivatives gives the one for every direction. -/
private theorem weak_direction {T : Space → ℝ} {G : Space → Vec} (h : MemH1 Ω T G) (v : Space) {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    ∫ x in Ω, fderiv ℝ φ x v * T x = -∫ x in Ω, φ x * inner ℝ (toSpace (G x)) v := by
  have hφ' : ∀ w : Space, MemLp (fun x => fderiv ℝ φ x w) 2 (volume.restrict Ω) := fun w =>
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) w)).restrict Ω
  have hφ2 : MemLp φ 2 (volume.restrict Ω) := (hφ.continuous.memLp_of_hasCompactSupport hc).restrict Ω
  have hGi : ∀ i, MemLp (fun x => G x i) 2 (volume.restrict Ω) := fun i => h.mem_grad.eval i
  have left : ∀ x, fderiv ℝ φ x v * T x = ∑ i, v i * (T x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
    intro x
    conv_lhs => rw [single_decomp v]
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring
  have right : ∀ x, φ x * inner ℝ (toSpace (G x)) v = ∑ i, v i * (G x i * φ x) := by
    intro x
    conv_lhs => rw [single_decomp v]
    rw [inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_right, inner_toSpace_single]; ring
  simp_rw [left, right]
  have i1 : ∀ i, Integrable (fun x => T x * fderiv ℝ φ x (EuclideanSpace.single i 1)) (volume.restrict Ω) := fun i => h.mem.integrable_mul (hφ' _)
  have i2 : ∀ i, Integrable (fun x => G x i * φ x) (volume.restrict Ω) := fun i => (hGi i).integrable_mul hφ2
  rw [integral_finsetSum _ fun i _ => (i1 i).const_mul _, integral_finsetSum _ fun i _ => (i2 i).const_mul _, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_const_mul, h.weak φ hφ hc hs i]
  ring

set_option maxHeartbeats 1600000 in
/-- The usual chain rule: a `C¹` function with bounded derivative of a function in `H¹(Ω)`. -/
theorem chain_rule_smooth (hΩ : IsOpen Ω) {T : Space → ℝ} {G : Space → Vec} (h : MemH1 Ω T G) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {C : ℝ}
    (hC : ∀ s, |deriv F s| ≤ C) : HasWeakGrad Ω (fun x => F (T x)) (fun x => deriv F (T x) • G x) := by
  let O : TopologicalSpace.Opens Space := ⟨Ω, hΩ⟩
  have hT : MemLp T 2 (volume.restrict (O : Set Space)) := h.mem
  have hG : MemLp (fun x => toSpace (G x)) 2 (volume.restrict (O : Set Space)) := memLp_toSpace h.mem_grad
  have hTl : LocallyIntegrableOn (hT.toLp T) (O : Set Space) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp (hT.toLp T)).locallyIntegrable (by norm_num))
  have hGl : ∀ v : Space, LocallyIntegrableOn (fun x => innerSL ℝ (hG.toLp _ x) v) (O : Set Space) volume := fun v => by
    have hm : MemLp (fun x => innerSL ℝ (hG.toLp _ x) v) 2 (volume.restrict (O : Set Space)) := (Lp.memLp (hG.toLp _)).inner_const v
    exact locallyIntegrableOn_of_locallyIntegrable_restrict (hm.locallyIntegrable (by norm_num))
  have hw : TauCeti.HasWeakFDerivOn volume O (hT.toLp T) (fun x => innerSL ℝ (hG.toLp _ x)) := by
    refine TauCeti.hasWeakFDerivOn_iff.2 fun v => TauCeti.hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hTl, hGl v, fun f => ?_⟩
    obtain ⟨φ, hφ, hc, hs⟩ := f
    change ∫ x, lineDeriv ℝ φ x v • (hT.toLp T) x = -∫ x, φ x • (innerSL ℝ (hG.toLp _ x)) v
    have h0 : ∀ x ∉ Ω, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun hm => hx (hs hm)
    have h1 : ∀ x ∉ Ω, fderiv ℝ φ x v = 0 := fun x hx => by
      have : x ∉ tsupport (fderiv ℝ φ) := fun hm => hx (hs (tsupport_fderiv_subset ℝ hm))
      rw [image_eq_zero_of_notMem_tsupport this]; rfl
    have hl : ∀ x, lineDeriv ℝ φ x v = fderiv ℝ φ x v := fun x => ((hφ.differentiable (by simp)) x).lineDeriv_eq_fderiv
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (f := fun x => lineDeriv ℝ φ x v • (hT.toLp T) x) (fun x hx => by rw [hl, h1 x hx, zero_smul]),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (f := fun x => φ x • (innerSL ℝ (hG.toLp _ x)) v) (fun x hx => by rw [h0 x hx, zero_smul])]
    have e1 : ∫ x in Ω, lineDeriv ℝ φ x v • (hT.toLp T) x = ∫ x in Ω, fderiv ℝ φ x v * T x :=
      integral_congr_ae (hT.coeFn_toLp.mono fun x hx => by simp only [hl, smul_eq_mul]; rw [hx])
    have e2 : ∫ x in Ω, φ x • (innerSL ℝ (hG.toLp _ x)) v = ∫ x in Ω, φ x * inner ℝ (toSpace (G x)) v :=
      integral_congr_ae (hG.coeFn_toLp.mono fun x hx => by simp only [innerSL_apply_apply, smul_eq_mul]; rw [hx])
    rw [e1, e2]
    exact weak_direction h v hφ hc hs
  let u : TauCeti.W1p volume O 2 := TauCeti.W1p.mk (hT.toLp T) (hG.toLp _) hw
  have hM : ∀ s, ‖deriv F s‖₊ ≤ C.toNNReal := fun s => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, Real.coe_toNNReal _ ((abs_nonneg _).trans (hC s))]
    exact hC s
  have key := TauCeti.W1p.hasWeakFDerivOn_comp (by simp) hF hM u
  intro φ hφ hc hs i
  have hid := (key.hasWeakLineDerivOn (EuclideanSpace.single i 1)).integral_lineDeriv_smul_eq_neg_integral_smul ⟨φ, hφ, hc, hs⟩
  have h0 : ∀ x ∉ Ω, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun hm => hx (hs hm)
  have h1 : ∀ x ∉ Ω, fderiv ℝ φ x (EuclideanSpace.single i 1) = 0 := fun x hx => by
    have : x ∉ tsupport (fderiv ℝ φ) := fun hm => hx (hs (tsupport_fderiv_subset ℝ hm))
    rw [image_eq_zero_of_notMem_tsupport this]; rfl
  have hl : ∀ x, lineDeriv ℝ φ x (EuclideanSpace.single i 1) = fderiv ℝ φ x (EuclideanSpace.single i 1) := fun x =>
    ((hφ.differentiable (by simp)) x).lineDeriv_eq_fderiv
  change ∫ x, lineDeriv ℝ φ x (EuclideanSpace.single i 1) • F (TauCeti.W1p.value u x) = -∫ x, φ x • innerSL ℝ (deriv F (TauCeti.W1p.value u x) • TauCeti.W1p.gradient u x) (EuclideanSpace.single i 1) at hid
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (f := fun x => lineDeriv ℝ φ x (EuclideanSpace.single i 1) • F (TauCeti.W1p.value u x)) (fun x hx => by
      rw [hl, h1 x hx, zero_smul]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
      (f := fun x => φ x • innerSL ℝ (deriv F (TauCeti.W1p.value u x) • TauCeti.W1p.gradient u x) (EuclideanSpace.single i 1)) (fun x hx => by rw [h0 x hx, zero_smul])] at hid
  have hv : TauCeti.W1p.value u = hT.toLp T := TauCeti.W1p.value_mk _ _ _
  have hg : TauCeti.W1p.gradient u = hG.toLp _ := TauCeti.W1p.gradient_mk _ _ _
  rw [hv, hg] at hid
  have e1 : ∫ x in Ω, lineDeriv ℝ φ x (EuclideanSpace.single i 1) • F ((hT.toLp T) x) = ∫ x in Ω, F (T x) * fderiv ℝ φ x (EuclideanSpace.single i 1) :=
    integral_congr_ae (hT.coeFn_toLp.mono fun x hx => by simp only [hl, smul_eq_mul]; rw [hx, mul_comm])
  have e2 : ∫ x in Ω, φ x • innerSL ℝ (deriv F ((hT.toLp T) x) • (hG.toLp _ x)) (EuclideanSpace.single i 1) = ∫ x in Ω, (deriv F (T x) • G x) i * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [hT.coeFn_toLp, hG.coeFn_toLp] with x hx hx'
    rw [hx, hx', innerSL_apply_apply, inner_smul_left, inner_toSpace_single, smul_eq_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  exact e1.symm.trans (hid.trans (congrArg Neg.neg e2))

end MaterialSecondLaw
