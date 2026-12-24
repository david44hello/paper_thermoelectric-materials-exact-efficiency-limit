/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.MovingFlow
public import MaterialSecondLaw.Proofs.Weight

/-! # The flow of a moving body and measures -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace MaterialSecondLaw

namespace Motion

variable {τ : ℝ} (M : Motion τ)

/-- The flow, continued by `0` outside the body, so that it is measurable everywhere. -/
def Z (s t : ℝ) (x : Space) : Space := (closure (M.Ω t)).indicator (M.X s t) x

/-- A field on the moving body in the coordinates of the particles, measurable everywhere. -/
def mpull {F : Type*} (f : Space → ℝ → F) (y : Space) (t : ℝ) : F := f (M.Z t 0 y) t

theorem Z_eq {s t : ℝ} {x : Space} (hx : x ∈ closure (M.Ω t)) : M.Z s t x = M.X s t x := indicator_of_mem hx _

theorem mpull_eq {F : Type*} (f : Space → ℝ → F) {y : Space} (hy : y ∈ closure (M.Ω 0)) (t : ℝ) : M.mpull f y t = M.pull f y t := by
  rw [mpull, pull, M.Z_eq hy]

/-- The closed body in space and time is closed. -/
theorem isClosed_body : IsClosed {p : ℝ × Space | p.2 ∈ closure (M.Ω p.1)} := by
  obtain ⟨C, hC⟩ := M.bounded_u
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨q, hq, hlim⟩ := mem_closure_iff_seq_limit.1 hp
  have h1 : Tendsto (fun n => (q n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have h2 : Tendsto (fun n => (q n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  have h3 : Tendsto (fun n => M.X p.1 (q n).1 (q n).2 - (q n).2) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n => C * |p.1 - (q n).1|) atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := p.1)).sub h1).abs.const_mul C
      simpa using this
    refine squeeze_zero_norm (fun n => ?_) h4
    have h5 := M.dist_time hC (hq n) p.1 (q n).1
    rwa [M.start _ _ (hq n)] at h5
  have h6 : Tendsto (fun n => M.X p.1 (q n).1 (q n).2) atTop (𝓝 p.2) := by
    have := h3.add h2
    simpa using this
  exact isClosed_closure.mem_of_tendsto h6 (Eventually.of_forall fun n => (M.mapsTo _ _).2.1 (hq n))

/-- The flow is continuous in all variables on the closed body. -/
theorem continuousOn_flow : ContinuousOn (fun p : ℝ × ℝ × Space => M.X p.1 p.2.1 p.2.2) {p | p.2.2 ∈ closure (M.Ω p.2.1)} := by
  obtain ⟨C, hC⟩ := M.bounded_u
  rintro ⟨s0, t0, x0⟩ hx0
  replace hx0 : x0 ∈ closure (M.Ω t0) := hx0
  obtain ⟨A, hA0, hA⟩ := M.space_lip |s0 - t0|
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun p : ℝ × ℝ × Space => C * |p.1 - s0| + A * (C * |t0 - p.2.1| + ‖p.2.2 - x0‖)) (𝓝 (s0, t0, x0)) (𝓝 0) := by
    have hc : Continuous (fun p : ℝ × ℝ × Space => C * |p.1 - s0| + A * (C * |t0 - p.2.1| + ‖p.2.2 - x0‖)) := by fun_prop
    have := hc.tendsto (s0, t0, x0)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun p => norm_nonneg _) ?_ (hlim.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with p hp
  obtain ⟨s, t, x⟩ := p
  replace hp : x ∈ closure (M.Ω t) := hp
  have h1 := M.dist_time hC hp s s0
  have h2 := M.dist_time hC hp t0 t
  rw [M.start t x hp] at h2
  have h3 := (hA s0 t0 le_rfl (M.X t0 t x) ((M.mapsTo t0 t).2.1 hp) x0 hx0).1
  rw [M.comp s0 t0 t x hp] at h3
  have h4 : ‖M.X t0 t x - x0‖ ≤ C * |t0 - t| + ‖x - x0‖ := by
    have e : M.X t0 t x - x0 = (M.X t0 t x - x) + (x - x0) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (by linarith)
  have e : M.X s t x - M.X s0 t0 x0 = (M.X s t x - M.X s0 t x) + (M.X s0 t x - M.X s0 t0 x0) := by abel
  show ‖M.X s t x - M.X s0 t0 x0‖ ≤ C * |s - s0| + A * (C * |t0 - t| + ‖x - x0‖)
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add h1 (h3.trans (mul_le_mul_of_nonneg_left h4 hA0)))

theorem measurable_Z : Measurable fun p : ℝ × ℝ × Space => M.Z p.1 p.2.1 p.2.2 := by
  classical
  have hS : MeasurableSet {p : ℝ × ℝ × Space | p.2.2 ∈ closure (M.Ω p.2.1)} :=
    (M.isClosed_body.preimage (continuous_snd (X := ℝ) (Y := ℝ × Space))).measurableSet
  have h := M.continuousOn_flow.measurable_piecewise (g := fun _ => (0 : Space)) continuousOn_const hS
  convert h using 1
  funext p
  by_cases hp : p ∈ {p : ℝ × ℝ × Space | p.2.2 ∈ closure (M.Ω p.2.1)}
  · rw [piecewise_eq_of_mem _ _ _ hp]
    exact indicator_of_mem (s := closure (M.Ω p.2.1)) hp _
  · rw [piecewise_eq_of_notMem _ _ _ hp]
    exact indicator_of_notMem (s := closure (M.Ω p.2.1)) hp _

theorem measurable_Z' (s t : ℝ) : Measurable (M.Z s t) :=
  M.measurable_Z.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

theorem measurable_mpull {F : Type*} [MeasurableSpace F] {f : Space → ℝ → F} (hf : Measurable fun p : Space × ℝ => f p.1 p.2) :
    Measurable fun p : Space × ℝ => M.mpull f p.1 p.2 :=
  hf.comp ((M.measurable_Z.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))).prodMk measurable_snd)

/-- The motion keeps the volume. -/
theorem measurePreserving_Z (t s : ℝ) : MeasurePreserving (M.Z t s) (volume.restrict (M.Ω s)) (volume.restrict (M.Ω t)) := by
  refine ⟨M.measurable_Z' t s, Measure.ext fun B hB => ?_⟩
  rw [Measure.map_apply (M.measurable_Z' t s) hB, Measure.restrict_apply (M.measurable_Z' t s hB), Measure.restrict_apply hB]
  have hA : MeasurableSet (M.Z t s ⁻¹' B ∩ M.Ω s) := (M.measurable_Z' t s hB).inter (M.isOpen s).measurableSet
  rw [← M.keeps_volume t s _ inter_subset_right hA]
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨hyB, hy⟩, rfl⟩
    refine ⟨?_, (M.mapsTo t s).1 hy⟩
    rwa [mem_preimage, M.Z_eq (subset_closure hy)] at hyB
  · rintro ⟨hxB, hx⟩
    have hy : M.X s t x ∈ M.Ω s := (M.mapsTo s t).1 hx
    have e : M.X t s (M.X s t x) = x := by rw [M.comp t s t x (subset_closure hx), M.start t x (subset_closure hx)]
    refine ⟨M.X s t x, ⟨?_, hy⟩, e⟩
    rw [mem_preimage, M.Z_eq (subset_closure hy), e]
    exact hxB

theorem isBounded (t : ℝ) : Bornology.IsBounded (M.Ω t) := by
  obtain ⟨C, hC⟩ := M.bounded_u
  obtain ⟨R, hR⟩ := M.domain.isBounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.2 ⟨C * |t - 0| + R, fun x hx => ?_⟩
  have hy := (M.mapsTo 0 t).1 hx
  have h1 := M.dist_time hC (subset_closure hx) t 0
  rw [M.start t x (subset_closure hx)] at h1
  have e : x = (x - M.X 0 t x) + M.X 0 t x := by abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add h1 (hR _ hy))

theorem Ω_τ : M.Ω τ = M.Ω 0 := by
  have := M.periodic_Ω 0
  rwa [zero_add] at this

theorem Ω_neg : M.Ω (-τ) = M.Ω 0 := by
  have := M.periodic_Ω (-τ)
  rw [neg_add_cancel] at this
  exact this.symm

/-- The return map and its inverse stay in the body. -/
theorem return_mem {y : Space} (hy : y ∈ closure (M.Ω 0)) : M.Z τ 0 y ∈ closure (M.Ω 0) ∧ M.Z (-τ) 0 y ∈ closure (M.Ω 0) := by
  rw [M.Z_eq hy, M.Z_eq hy]
  have h1 := (M.mapsTo τ 0).2.1 hy
  have h2 := (M.mapsTo (-τ) 0).2.1 hy
  rw [M.Ω_τ] at h1
  rw [M.Ω_neg] at h2
  exact ⟨h1, h2⟩

theorem mpull_add {F : Type*} {f : Space → ℝ → F} (hf : ∀ x t, f x (t + τ) = f x t) {y : Space} (hy : y ∈ closure (M.Ω 0)) (t : ℝ) :
    M.mpull f y (t + τ) = M.mpull f (M.Z τ 0 y) t := by
  rw [mpull, mpull, M.Z_eq (M.return_mem hy).1, M.Z_eq hy, M.Z_eq hy, hf]
  have h1 := M.periodic_X t 0 (M.X τ 0 y)
  rw [zero_add, M.comp _ _ _ _ hy] at h1
  rw [h1]

theorem mpull_sub {F : Type*} {f : Space → ℝ → F} (hf : ∀ x t, f x (t + τ) = f x t) {y : Space} (hy : y ∈ closure (M.Ω 0)) (t : ℝ) :
    M.mpull f y (t - τ) = M.mpull f (M.Z (-τ) 0 y) t := by
  rw [mpull, mpull, M.Z_eq (M.return_mem hy).2, M.Z_eq hy, M.Z_eq hy, ← hf _ (t - τ), sub_add_cancel]
  have h1 := M.periodic_X (t - τ) (-τ) (M.X (-τ) 0 y)
  rw [neg_add_cancel, sub_add_cancel, M.comp _ _ _ _ hy] at h1
  rw [h1]

/-- A measure on the closed body at the time `0` that the return map and its inverse do not increase by more than a factor. -/
structure Good (μ : Measure Space) (c : ℝ≥0) : Prop where
  finite : IsFiniteMeasure μ
  carried : ∀ᵐ y ∂μ, y ∈ closure (M.Ω 0)
  back : μ.map (M.Z τ 0) ≤ c • μ
  forth : μ.map (M.Z (-τ) 0) ≤ c • μ

theorem good_volume : M.Good (volume.restrict (M.Ω 0)) 1 := by
  refine ⟨⟨?_⟩, ?_, ?_, ?_⟩
  · rw [Measure.restrict_apply_univ]
    exact (M.isBounded 0).measure_lt_top
  · filter_upwards [ae_restrict_mem (M.isOpen 0).measurableSet] with y hy using subset_closure hy
  · have h := (M.measurePreserving_Z τ 0).map_eq
    rw [M.Ω_τ] at h
    rw [h, one_smul]
  · have h := (M.measurePreserving_Z (-τ) 0).map_eq
    rw [M.Ω_neg] at h
    rw [h, one_smul]

theorem area_image_le {A : ℝ≥0} {f : Space → Space} {S : Set Space} (hf : LipschitzOnWith A f S) : area (f '' S) ≤ (A ^ 2 : ℝ≥0) • area S := by
  have key := hf.hausdorffMeasure_image_le (d := ((2 : ℕ) : ℝ)) (Nat.cast_nonneg 2)
  unfold area
  rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, Measure.smul_apply, smul_comm]
  refine smul_le_smul_of_nonneg_left (key.trans (le_of_eq ?_)) (zero_le)
  rw [ENNReal.rpow_natCast, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_pow]

theorem good_area : ∃ c : ℝ≥0, M.Good (area.restrict (frontier (M.Ω 0))) c := by
  obtain ⟨A, hA0, hA⟩ := M.space_lip |τ|
  have hfin := M.domain.area_frontier_lt_top
  have hsub : frontier (M.Ω 0) ⊆ closure (M.Ω 0) := frontier_subset_closure
  have hc : ∃ A' : ℝ≥0, (A' : ℝ) = A := ⟨⟨A, hA0⟩, rfl⟩
  obtain ⟨A', hA'⟩ := hc
  have key : ∀ a b : ℝ, |b - 0| ≤ |τ| → M.Ω a = M.Ω 0 → (∀ y ∈ closure (M.Ω 0), M.X b 0 (M.X a 0 y) = y) →
      (area.restrict (frontier (M.Ω 0))).map (M.Z a 0) ≤ (A' ^ 2) • area.restrict (frontier (M.Ω 0)) := by
    intro a b hb hΩ hinv
    refine Measure.le_iff.2 fun B hB => ?_
    rw [Measure.map_apply (M.measurable_Z' a 0) hB, Measure.restrict_apply (M.measurable_Z' a 0 hB), Measure.smul_apply, Measure.restrict_apply hB]
    have hL : LipschitzOnWith A' (M.X b 0) (B ∩ frontier (M.Ω 0)) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => ?_
      rw [dist_eq_norm, dist_eq_norm, hA']
      exact (hA b 0 hb x (hsub hx.2) x' (hsub hx'.2)).1
    refine le_trans (measure_mono ?_) (area_image_le hL)
    rintro y ⟨hyB, hy⟩
    rw [mem_preimage, M.Z_eq (hsub hy)] at hyB
    have h1 := (M.mapsTo a 0).2.2 hy
    rw [hΩ] at h1
    exact ⟨M.X a 0 y, ⟨hyB, h1⟩, hinv y (hsub hy)⟩
  refine ⟨A' ^ 2, ⟨⟨?_⟩, ?_, ?_, ?_⟩⟩
  · rw [Measure.restrict_apply_univ]
    exact hfin
  · filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy using hsub hy
  · refine key τ (-τ) (by simp) M.Ω_τ fun y hy => ?_
    have h1 := M.periodic_X (-τ) 0 (M.X τ 0 y)
    rw [neg_add_cancel, zero_add] at h1
    rw [← h1, M.comp _ _ _ _ hy, M.start _ _ hy]
  · refine key (-τ) τ (by simp) M.Ω_neg fun y hy => ?_
    have h1 := M.periodic_X 0 (-τ) (M.X (-τ) 0 y)
    rw [neg_add_cancel, zero_add] at h1
    rw [h1, M.comp _ _ _ _ hy, M.start _ _ hy]

end Motion

end MaterialSecondLaw
