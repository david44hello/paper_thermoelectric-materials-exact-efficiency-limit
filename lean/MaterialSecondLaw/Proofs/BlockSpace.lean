/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Defs.Main
public import MaterialSecondLaw.Proofs.StageLoss

/-! # The blocks of the converse as bodies in space

A `Block` is described by fields that depend on the height only. Here these fields are put into the box in space that the block fills, and the equations of the paper hold there: `div J = 0`, `div q = J · E` and `curl E = 0` in the
weak sense, with the gradient of the temperature `dT(z) e`. -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory

namespace MaterialSecondLaw

variable {ι : Type*} {mat : ι → ℝ → Coeffs 3} {Thot Tcold : ℝ}

namespace Block

/-- The height of the point `x` above the hot plate. -/
def height (b : Block mat Thot Tcold) (x : Space) : ℝ := (fun i => x i) ⬝ᵥ b.e

/-- The box that the block fills: the cross-section is a square with the area `b.area` and sides along `u` and `v`, and the height goes from `0` to `1`. -/
def box (b : Block mat Thot Tcold) : Set Space :=
  {x | (fun i => x i) ⬝ᵥ b.u ∈ Ioo 0 (√b.area) ∧ (fun i => x i) ⬝ᵥ b.v ∈ Ioo 0 (√b.area) ∧ b.height x ∈ Ioo (0 : ℝ) 1}

/-! ### Coordinates along the frame -/

/-- The point with the height `z` and the coordinates `p` along the sides. -/
private def pt (b : Block mat Thot Tcold) (z : ℝ) (p : Fin 2 → ℝ) : Space :=
  z • WithLp.toLp 2 b.e + (p 0 • WithLp.toLp 2 b.u + p 1 • WithLp.toLp 2 b.v)

private lemma pt_coord (b : Block mat Thot Tcold) (z : ℝ) (p : Fin 2 → ℝ) :
    (fun i => b.pt z p i) = z • b.e + (p 0 • b.u + p 1 • b.v) := by
  ext i; simp [pt]

private lemma height_pt (b : Block mat Thot Tcold) (z : ℝ) (p : Fin 2 → ℝ) : b.height (b.pt z p) = z := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := b.frame
  rw [height, pt_coord]
  simp [add_dotProduct, smul_dotProduct, h1, dotProduct_comm b.u b.e, dotProduct_comm b.v b.e, h4, h5]

private lemma mem_box_pt (b : Block mat Thot Tcold) (z : ℝ) (p : Fin 2 → ℝ) :
    b.pt z p ∈ b.box ↔ p 0 ∈ Ioo 0 (√b.area) ∧ p 1 ∈ Ioo 0 (√b.area) ∧ z ∈ Ioo (0 : ℝ) 1 := by
  have h0 := b.height_pt z p
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := b.frame
  have hu : (fun i => b.pt z p i) ⬝ᵥ b.u = p 0 := by
    rw [pt_coord]; simp [add_dotProduct, smul_dotProduct, h2, h4, dotProduct_comm b.v b.u, h6]
  have hv : (fun i => b.pt z p i) ⬝ᵥ b.v = p 1 := by
    rw [pt_coord]; simp [add_dotProduct, smul_dotProduct, h3, h5, h6]
  rw [box, mem_ofPred_eq, hu, hv, h0]

private lemma inner_toLp (x y : Fin 3 → ℝ) : inner ℝ (WithLp.toLp 2 x : Space) (WithLp.toLp 2 y) = x ⬝ᵥ y := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma frame_orthonormal (b : Block mat Thot Tcold) :
    Orthonormal ℝ (![WithLp.toLp 2 b.e, WithLp.toLp 2 b.u, WithLp.toLp 2 b.v] : Fin 3 → Space) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := b.frame
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [-inner_self_eq_norm_sq_to_K, inner_toLp, h1, h2, h3, h4, h5, h6, dotProduct_comm b.u b.e, dotProduct_comm b.v b.e, dotProduct_comm b.v b.u]

/-- The frame of the block as an orthonormal basis of the space. -/
private def frameBasis (b : Block mat Thot Tcold) : OrthonormalBasis (Fin 3) ℝ Space :=
  OrthonormalBasis.mk b.frame_orthonormal
    (b.frame_orthonormal.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge

private lemma frameBasis_coe (b : Block mat Thot Tcold) :
    (b.frameBasis : Fin 3 → Space) = ![WithLp.toLp 2 b.e, WithLp.toLp 2 b.u, WithLp.toLp 2 b.v] := by
  rw [frameBasis, OrthonormalBasis.coe_mk]

/-- Every vector is the sum of its parts along the frame. -/
private lemma frame_sum (b : Block mat Thot Tcold) (W : Fin 3 → ℝ) :
    (WithLp.toLp 2 W : Space) =
      (W ⬝ᵥ b.e) • WithLp.toLp 2 b.e + (W ⬝ᵥ b.u) • WithLp.toLp 2 b.u + (W ⬝ᵥ b.v) • WithLp.toLp 2 b.v := by
  have h := b.frameBasis.sum_repr' (WithLp.toLp 2 W)
  rw [Fin.sum_univ_three, frameBasis_coe] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_toLp] at h
  rw [← h, dotProduct_comm W, dotProduct_comm W, dotProduct_comm W]

/-- The coordinates `(z, p)` as a measurable equivalence with the space. -/
private def coords (b : Block mat Thot Tcold) : ℝ × (Fin 2 → ℝ) ≃ᵐ Space :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.trans (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))).trans
    b.frameBasis.measurableEquiv.symm

private lemma coords_apply (b : Block mat Thot Tcold) (w : ℝ × (Fin 2 → ℝ)) : b.coords w = b.pt w.1 w.2 := by
  have h : b.coords w = b.frameBasis.repr.symm (WithLp.toLp 2 (Fin.cons w.1 w.2 : Fin 3 → ℝ)) := by
    rw [← Fin.insertNth_zero']; rfl
  rw [h, ← OrthonormalBasis.sum_repr_symm, Fin.sum_univ_three, frameBasis_coe, pt, add_assoc]
  rfl

private lemma measurePreserving_coords (b : Block mat Thot Tcold) : MeasurePreserving b.coords volume volume :=
  (((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm).trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm).trans
      b.frameBasis.measurePreserving_measurableEquiv.symm

/-- The volume of the box is the area of the cross-section, because the height is `1`. -/
theorem volume_box (b : Block mat Thot Tcold) : volume b.box = ENNReal.ofReal b.area := by
  have h : b.coords ⁻¹' b.box = Ioo (0 : ℝ) 1 ×ˢ (univ.pi fun _ : Fin 2 => Ioo (0 : ℝ) (√b.area)) := by
    ext w
    simp only [mem_preimage, coords_apply, mem_box_pt, mem_prod, mem_univ_pi, Fin.forall_fin_two]
    tauto
  rw [← b.measurePreserving_coords.measure_preimage_equiv, h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_pi_Ioo, Real.volume_Ioo]
  simp only [sub_zero, ENNReal.ofReal_one, one_mul, Fin.prod_univ_two]
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt b.area_pos.le]

/-- The height as a linear map. -/
private def heightCLM (b : Block mat Thot Tcold) : Space →L[ℝ] ℝ :=
  ∑ i, b.e i • (EuclideanSpace.proj i : Space →L[ℝ] ℝ)

private lemma hasFDerivAt_height (b : Block mat Thot Tcold) (x : Space) : HasFDerivAt b.height b.heightCLM x := by
  have h : b.height = b.heightCLM := by
    ext y; simp [height, heightCLM, dotProduct, mul_comm]
  rw [h]; exact b.heightCLM.hasFDerivAt

/-- The temperature in the box is differentiable, with the gradient `dT(z) e`. -/
theorem grad_temperature (b : Block mat Thot Tcold) {x : Space} (hx : x ∈ b.box) :
    DifferentiableAt ℝ (fun y => b.T (b.height y)) x ∧ grad (fun y => b.T (b.height y)) x = b.dT (b.height x) • b.e := by
  have hz : b.height x ∈ Ioo (0 : ℝ) 1 := hx.2.2
  have hT : HasDerivAt b.T (b.dT (b.height x)) (b.height x) :=
    (b.T_deriv _ (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)
  have hc := hT.comp_hasFDerivAt x (b.hasFDerivAt_height x)
  refine ⟨hc.differentiableAt, ?_⟩
  ext i
  have hg : fderiv ℝ (fun y => b.T (b.height y)) x = _ := hc.fderiv
  rw [grad, hg]
  simp [heightCLM]

/-! ### Integrals over the cross-section -/

private lemma dot_grad (φ : Space → ℝ) (W : Fin 3 → ℝ) (x : Space) : W ⬝ᵥ grad φ x = fderiv ℝ φ x (WithLp.toLp 2 W) := by
  have h : (WithLp.toLp 2 W : Space) = ∑ i, W i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  rw [h, map_sum]
  simp [dotProduct, grad]

private lemma continuous_pt (b : Block mat Thot Tcold) (z : ℝ) : Continuous (b.pt z) := by
  unfold pt; fun_prop

/-- The part of `pt` along the sides, as a linear map. -/
private def sides (b : Block mat Thot Tcold) : (Fin 2 → ℝ) →L[ℝ] Space :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight (WithLp.toLp 2 b.u) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight (WithLp.toLp 2 b.v)

private lemma hasFDerivAt_pt (b : Block mat Thot Tcold) (z : ℝ) (p : Fin 2 → ℝ) : HasFDerivAt (b.pt z) b.sides p := by
  have h : b.pt z = fun p => z • WithLp.toLp 2 b.e + b.sides p := by
    funext p; simp [pt, sides]
  rw [h]; exact b.sides.hasFDerivAt.const_add _

private lemma hasDerivAt_pt (b : Block mat Thot Tcold) (z : ℝ) (p : Fin 2 → ℝ) :
    HasDerivAt (fun s => b.pt s p) (WithLp.toLp 2 b.e) z := by
  have h := ((hasDerivAt_id z).smul_const (WithLp.toLp 2 b.e : Space)).add_const
    (p 0 • WithLp.toLp 2 b.u + p 1 • WithLp.toLp 2 b.v)
  simpa [pt] using h

private lemma zero_off_box {b : Block mat Thot Tcold} {φ : Space → ℝ} (hs : tsupport φ ⊆ b.box) {x : Space} (hx : x ∉ b.box) :
    φ x = 0 ∧ fderiv ℝ φ x = 0 :=
  ⟨image_eq_zero_of_notMem_tsupport fun h => hx (hs h), fderiv_of_notMem_tsupport ℝ fun h => hx (hs h)⟩

/-- The closed cross-section in the coordinates along the sides. -/
private def side (b : Block mat Thot Tcold) : Set (Fin 2 → ℝ) := Icc 0 fun _ => √b.area

private lemma off_side (b : Block mat Thot Tcold) {z : ℝ} {p : Fin 2 → ℝ} (hp : p ∉ b.side) : b.pt z p ∉ b.box := by
  rw [mem_box_pt]
  rintro ⟨h0, h1, -⟩
  exact hp ⟨Fin.forall_fin_two.2 ⟨h0.1.le, h1.1.le⟩, Fin.forall_fin_two.2 ⟨h0.2.le, h1.2.le⟩⟩

private lemma integrable_section (b : Block mat Thot Tcold) {f : Space → ℝ} (hf : Continuous f) (h0 : ∀ x ∉ b.box, f x = 0) (z : ℝ) :
    Integrable fun p => f (b.pt z p) :=
  (hf.comp (b.continuous_pt z)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (K := b.side) isCompact_Icc fun _ hp => h0 _ (b.off_side hp))

private lemma integral_sides (b : Block mat Thot Tcold) {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) (hs : tsupport φ ⊆ b.box) (z : ℝ) (w : Fin 2 → ℝ) :
    ∫ p, fderiv ℝ φ (b.pt z p) (b.sides w) = 0 := by
  have hd : ∀ p, HasFDerivAt (fun p => φ (b.pt z p)) ((fderiv ℝ φ (b.pt z p)).comp b.sides) p := fun p =>
    ((hφ.differentiable one_ne_zero _).hasFDerivAt).comp p (b.hasFDerivAt_pt z p)
  have hi := b.integrable_section hφ.continuous (fun x hx => (zero_off_box hs hx).1) z
  have hi' := b.integrable_section (f := fun x => fderiv ℝ φ x (b.sides w)) ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (fun x hx => by simp [(zero_off_box hs hx).2]) z
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Fin 2 → ℝ))) (𝕜 := ℝ) (f := fun _ => (1 : ℝ))
    (g := fun p => φ (b.pt z p)) (v := w) (by simp) (by simpa [(hd _).fderiv] using hi') (by simpa using hi)
    (fun _ _ => differentiableAt_const _) (fun p _ => (hd p).differentiableAt)
  simpa [(hd _).fderiv] using h

/-- The integral of `φ` over the cross-section at the height `z`. -/
private def avg (b : Block mat Thot Tcold) (φ : Space → ℝ) (z : ℝ) : ℝ := ∫ p, φ (b.pt z p)

/-- The integral of the derivative of `φ` along the axis over the cross-section at the height `z`. -/
private def davg (b : Block mat Thot Tcold) (φ : Space → ℝ) (z : ℝ) : ℝ := ∫ p, fderiv ℝ φ (b.pt z p) (WithLp.toLp 2 b.e)

private lemma hasDerivAt_avg (b : Block mat Thot Tcold) {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ b.box) (z : ℝ) : HasDerivAt (b.avg φ) (b.davg φ z) z := by
  have hcont : Continuous fun x => fderiv ℝ φ x (WithLp.toLp 2 b.e) := (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨C, hC⟩ := (hc.fderiv_apply ℝ (WithLp.toLp 2 b.e)).exists_bound_of_continuous hcont
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun z p => φ (b.pt z p))
    (F' := fun z p => fderiv ℝ φ (b.pt z p) (WithLp.toLp 2 b.e)) (bound := b.side.indicator fun _ => C) (s := univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun z => (hφ.continuous.comp (b.continuous_pt z)).aestronglyMeasurable)
    (b.integrable_section hφ.continuous (fun x hx => (zero_off_box hs hx).1) z) (hcont.comp (b.continuous_pt z)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p s _ => ?_) ?_ (Filter.Eventually.of_forall fun p s _ => ?_)).2
  · by_cases hp : p ∈ b.side
    · rw [indicator_of_mem hp]; exact hC _
    · rw [indicator_of_notMem hp, (zero_off_box hs (b.off_side hp)).2]; simp
  · exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (isCompact_Icc.measure_lt_top).ne)
  · exact ((hφ.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt s (b.hasDerivAt_pt s p)

private lemma avg_zero (b : Block mat Thot Tcold) {φ : Space → ℝ} (hs : tsupport φ ⊆ b.box) {z : ℝ} (hz : z ∉ Ioo (0 : ℝ) 1) : b.avg φ z = 0 := by
  have h : ∀ p, φ (b.pt z p) = 0 := fun p => (zero_off_box hs fun h => hz ((b.mem_box_pt z p).1 h).2.2).1
  simp [avg, h]

/-- Over a cross-section only the part along the axis of a constant flux `W` contributes. -/
private lemma integral_flux (b : Block mat Thot Tcold) {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) (hs : tsupport φ ⊆ b.box)
    (W : Fin 3 → ℝ) (c z : ℝ) : ∫ p, (W ⬝ᵥ grad φ (b.pt z p) + c * φ (b.pt z p)) = (W ⬝ᵥ b.e) * b.davg φ z + c * b.avg φ z := by
  have hi : ∀ w : Space, Integrable fun p => fderiv ℝ φ (b.pt z p) w := fun w =>
    b.integrable_section (f := fun x => fderiv ℝ φ x w) ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (fun x hx => by simp [(zero_off_box hs hx).2]) z
  have hW : (WithLp.toLp 2 W : Space) = (W ⬝ᵥ b.e) • WithLp.toLp 2 b.e + b.sides ![W ⬝ᵥ b.u, W ⬝ᵥ b.v] := by
    conv_lhs => rw [b.frame_sum W]
    simp [sides, add_assoc]
  simp only [dot_grad, hW, map_add, map_smul, smul_eq_mul]
  have hi2 : Integrable fun p => W ⬝ᵥ b.e * fderiv ℝ φ (b.pt z p) (WithLp.toLp 2 b.e) + fderiv ℝ φ (b.pt z p) (b.sides ![W ⬝ᵥ b.u, W ⬝ᵥ b.v]) :=
    ((hi _).const_mul _).add (hi _)
  rw [integral_add hi2 ((b.integrable_section hφ.continuous (fun x hx => (zero_off_box hs hx).1) z).const_mul _),
    integral_add ((hi _).const_mul _) (hi _), b.integral_sides hφ hs, integral_const_mul, integral_const_mul, add_zero]
  rfl

/-- A function on the box integrates to zero if its integrals over the cross-sections are the derivative of a function that vanishes at both ends. (If the function is not integrable, its integral is `0` by
convention; this does not occur when the material coefficients are continuous.) -/
private lemma integral_box_eq_zero (b : Block mat Thot Tcold) {F : Space → ℝ} {G H : ℝ → ℝ} (hF : ∀ x, x ∉ b.box → F x = 0)
    (hG : ∀ z ∈ Ioo (0 : ℝ) 1, ∫ p, F (b.pt z p) = G z) (hH : ContinuousOn H (Icc 0 1)) (hH' : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt H (G z) z)
    (h0 : H 0 = 0) (h1 : H 1 = 0) : ∫ x in b.box, F x = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hF]
  by_cases hi : Integrable F
  swap
  · exact integral_undef hi
  have hm := b.measurePreserving_coords
  have hi' : Integrable (fun w : ℝ × (Fin 2 → ℝ) => F (b.pt w.1 w.2)) ((volume : Measure ℝ).prod volume) := by
    have h := hm.integrable_comp_of_integrable hi
    simpa only [Function.comp_def, coords_apply, Measure.volume_eq_prod] using h
  have hG' : (fun z => ∫ p, F (b.pt z p)) = (Ioo (0 : ℝ) 1).indicator G := by
    funext z
    by_cases hz : z ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hz, hG z hz]
    · rw [indicator_of_notMem hz]
      have h : ∀ p, F (b.pt z p) = 0 := fun p => hF _ fun h => hz ((b.mem_box_pt z p).1 h).2.2
      simp [h]
  have hiG : IntegrableOn G (Ioo 0 1) := by
    have h := hi'.integral_prod_left
    rw [hG'] at h
    exact (integrable_indicator_iff measurableSet_Ioo).1 h
  calc ∫ x, F x = ∫ w, F (b.coords w) := (hm.integral_comp' F).symm
    _ = ∫ w : ℝ × (Fin 2 → ℝ), F (b.pt w.1 w.2) ∂((volume : Measure ℝ).prod volume) := by simp only [coords_apply, Measure.volume_eq_prod]
    _ = ∫ z, ∫ p, F (b.pt z p) := integral_prod _ hi'
    _ = ∫ z in Ioo (0 : ℝ) 1, G z := by rw [hG', integral_indicator measurableSet_Ioo]
    _ = ∫ z in (0 : ℝ)..1, G z := by rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    _ = H 1 - H 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hH hH'
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hiG)
    _ = 0 := by rw [h0, h1, sub_zero]

/-- The general form of the three equations: a flux `W` with a source `c`, both depending on the height only, with `(W · e)' = c`. -/
private lemma integral_box_flux (b : Block mat Thot Tcold) {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ b.box)
    (W : ℝ → Fin 3 → ℝ) (c : ℝ → ℝ) (hW : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => W s ⬝ᵥ b.e) (c z) (Icc 0 1) z) :
    ∫ x in b.box, (W (b.height x) ⬝ᵥ grad φ x + c (b.height x) * φ x) = 0 := by
  refine b.integral_box_eq_zero (G := fun z => c z * b.avg φ z + (W z ⬝ᵥ b.e) * b.davg φ z) (H := fun z => (W z ⬝ᵥ b.e) * b.avg φ z)
    (fun x hx => ?_) (fun z _ => ?_) (fun z hz => ?_) (fun z hz => ?_) ?_ ?_
  · rw [dot_grad, (zero_off_box hs hx).1, (zero_off_box hs hx).2]; simp
  · simp only [height_pt]
    rw [b.integral_flux hφ hs, add_comm]
  · exact (hW z hz).continuousWithinAt.mul (b.hasDerivAt_avg hφ hc hs z).continuousAt.continuousWithinAt
  · exact ((hW z (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)).mul (b.hasDerivAt_avg hφ hc hs z)
  · simp [b.avg_zero hs (z := 0) (by simp)]
  · simp [b.avg_zero hs (z := 1) (by simp)]

/-- The fields of a block solve the steady equations of the paper in the box: `div J = 0`, `div q = J · E` and `curl E = 0`, each in the weak sense. -/
theorem solves_in_space (b : Block mat Thot Tcold) {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ b.box) :
    ∫ x in b.box, b.J (b.height x) ⬝ᵥ grad φ x = 0 ∧
      ∫ x in b.box, (b.q (b.height x) ⬝ᵥ grad φ x + (b.J (b.height x) ⬝ᵥ b.E (b.height x)) * φ x) = 0 ∧
      ∀ i j, ∫ x in b.box, (b.E (b.height x) i * grad φ x j - b.E (b.height x) j * grad φ x i) = 0 := by
  refine ⟨?_, b.integral_box_flux hφ hc hs b.q (fun z => b.J z ⬝ᵥ b.E z) b.energy, fun i j => ?_⟩
  · have h := b.integral_box_flux hφ hc hs b.J (fun _ => 0) fun z hz =>
      (hasDerivWithinAt_const z _ (b.J 0 ⬝ᵥ b.e)).congr (fun s hs => b.charge s hs) (b.charge z hz)
    simpa using h
  · have hE : ∀ z ∈ Icc (0 : ℝ) 1, (b.E z i • Pi.single j 1 - b.E z j • Pi.single i 1 : Fin 3 → ℝ) ⬝ᵥ b.e =
        (b.E 0 ⬝ᵥ b.u) * (b.u i * b.e j - b.u j * b.e i) + (b.E 0 ⬝ᵥ b.v) * (b.v i * b.e j - b.v j * b.e i) := by
      intro z hz
      have hk : ∀ k, b.E z k = (b.E z ⬝ᵥ b.e) * b.e k + (b.E 0 ⬝ᵥ b.u) * b.u k + (b.E 0 ⬝ᵥ b.v) * b.v k := fun k => by
        have h := congrArg (fun x : Space => x k) (b.frame_sum (b.E z))
        rw [(b.potential z hz).1, (b.potential z hz).2] at h
        simpa using h
      simp only [sub_dotProduct, smul_dotProduct, single_one_dotProduct, smul_eq_mul]
      rw [hk i, hk j]; ring
    have h := b.integral_box_flux hφ hc hs (fun z => b.E z i • Pi.single j 1 - b.E z j • Pi.single i 1) (fun _ => 0) fun z hz =>
      (hasDerivWithinAt_const z _ _).congr (fun s hs => hE s hs) (hE z hz)
    simpa [sub_dotProduct, smul_dotProduct] using h

/-- For a list as in the converse all fields of a block are continuous up to the plates. So the integrals in `solves_in_space` are integrals of continuous functions with compact support. -/
theorem fields_continuous {Tmin Tmax c0 : ℝ} (b : Block mat Thot Tcold) (h : LipschitzList mat Tmin Tmax c0) (hhot : Thot ∈ Icc Tmin Tmax) (hcold : Tcold ∈ Icc Tmin Tmax) :
    ContinuousOn b.J (Icc (0 : ℝ) 1) ∧ ContinuousOn b.E (Icc (0 : ℝ) 1) ∧ ContinuousOn b.q (Icc (0 : ℝ) 1) :=
  ⟨b.J_cont, b.E_cont h hhot hcold, b.q_cont h hhot hcold⟩

end Block

end MaterialSecondLaw
