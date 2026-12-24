/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.MovingCompose

/-! # The averages along the paths of a function with a trace are test functions -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

open scoped ENNReal NNReal ContDiff

namespace MaterialSecondLaw

open Moving

namespace Motion

variable {τ : ℝ} (M : Motion τ)

theorem measurable_gradx {B : ℝ} {F : Space → ℝ → ℝ} (hF : Nice τ B F) : Measurable fun p : Space × ℝ => gradx F p.1 p.2 := measurable_grad hF.cont

theorem gradx_per {B : ℝ} {F : Space → ℝ → ℝ} (hF : Nice τ B F) (x : Space) (t : ℝ) : gradx F x (t + τ) = gradx F x t := by
  show grad (fun z => F z (t + τ)) x = grad (fun z => F z t) x
  simp only [hF.per]

theorem quasi_nice {B : ℝ} {F : Space → ℝ → ℝ} (hF : Nice τ B F) : M.Quasi (M.mpull F) := M.quasi_mpull hF.cont.measurable hF.per

theorem quasi_grad {B : ℝ} {F : Space → ℝ → ℝ} (hF : Nice τ B F) : M.Quasi (M.mpull (gradx F)) := M.quasi_mpull (measurable_gradx hF) (gradx_per hF)

theorem gradx_bound {F : Space → ℝ → ℝ} (hF : ∃ L : ℝ≥0, ∀ t, LipschitzWith L fun x => F x t) : ∃ C : ℝ, ∀ x t, ‖gradx F x t‖ ≤ C := by
  obtain ⟨L, hL⟩ := hF
  exact ⟨L, fun x t => norm_grad_le (hL t) x⟩

/-- The gradient of a difference, in the coordinates of the particles. -/
theorem mpull_gradx_sub {F F' : Space → ℝ → ℝ} (hF : Continuous fun p : Space × ℝ => F p.1 p.2) (hF' : Continuous fun p : Space × ℝ => F' p.1 p.2)
    (hL : ∃ L : ℝ≥0, ∀ t, LipschitzWith L fun x => F x t) (hL' : ∃ L : ℝ≥0, ∀ t, LipschitzWith L fun x => F' x t) :
    ∀ᵐ p ∂bodyMeasure (M.Ω 0) τ, M.mpull (gradx fun x t => F x t - F' x t) p.1 p.2 = M.mpull (gradx F) p.1 p.2 - M.mpull (gradx F') p.1 p.2 := by
  obtain ⟨L, hL⟩ := hL
  obtain ⟨L', hL'⟩ := hL'
  have m0 : Measurable fun p : Space × ℝ => gradx (fun x t => F x t - F' x t) p.1 p.2 := measurable_grad (F := fun x t => F x t - F' x t) (hF.sub hF')
  have m1 : Measurable fun p : Space × ℝ => gradx F p.1 p.2 := measurable_grad hF
  have m2 : Measurable fun p : Space × ℝ => gradx F' p.1 p.2 := measurable_grad hF'
  refine M.ae_body_of_forall (p := fun x t => gradx (fun x t => F x t - F' x t) x t = gradx F x t - gradx F' x t) ?_ (fun t => ?_) _
  · exact measurableSet_eq_fun (M.measurable_mpull m0) ((M.measurable_mpull m1).sub (M.measurable_mpull m2))
  · filter_upwards [ae_restrict_of_ae (hL t).ae_differentiableAt, ae_restrict_of_ae (hL' t).ae_differentiableAt] with x h1 h2
    funext i
    show fderiv ℝ (fun z => F z t - F' z t) x (EuclideanSpace.single i 1) = fderiv ℝ (fun z => F z t) x (EuclideanSpace.single i 1) - fderiv ℝ (fun z => F' z t) x (EuclideanSpace.single i 1)
    have e : fderiv ℝ (fun z => F z t - F' z t) x = fderiv ℝ (fun z => F z t) x - fderiv ℝ (fun z => F' z t) x := fderiv_sub h1 h2
    rw [e]
    rfl

/-- The averages along the paths of a bounded measurable function are linear at every place of the body. -/
theorem push_average_sub {B : ℝ} {F F' : Space → ℝ → ℝ} (hF : Nice τ B F) (hF' : Nice τ B F') (δ : ℝ) {x : Space} {t : ℝ} (hx : x ∈ closure (M.Ω t)) :
    M.push (timeAverage δ (M.mpull fun x t => F x t - F' x t)) x t = M.push (timeAverage δ (M.mpull F)) x t - M.push (timeAverage δ (M.mpull F')) x t := by
  have hi : ∀ {F : Space → ℝ → ℝ}, Nice τ B F → IntervalIntegrable (fun s => F (M.Z (t - s) t x) (t - s)) volume 0 δ := by
    intro F hF
    have hm : Measurable fun s => F (M.Z (t - s) t x) (t - s) :=
      hF.cont.measurable.comp ((M.measurable_Z.comp ((measurable_const.sub measurable_id).prodMk (measurable_const.prodMk measurable_const))).prodMk (measurable_const.sub measurable_id))
    exact (intervalIntegrable_const (c := B)).mono_fun hm.aestronglyMeasurable (ae_of_all _ fun σ => (hF.bound _ _).trans (le_abs_self B))
  rw [M.push_average _ δ hx, M.push_average _ δ hx, M.push_average _ δ hx, intervalIntegral.integral_sub (hi hF) (hi hF'), smul_sub]

/-- Extensions of the averages along the paths of nice functions, and how near their gradients are to the averages of the gradients. -/
theorem exists_extension (hτ : 0 < τ) {B : ℝ} {δ : ℝ} (hδ : δ ≠ 0) (hδτ : |δ| ≤ τ) {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ t s, |t - s| ≤ |δ| → ∀ x ∈ closure (M.Ω s), ∀ x' ∈ closure (M.Ω s),
      ‖M.X t s x - M.X t s x'‖ ≤ A * ‖x - x'‖ ∧ ‖(M.X t s x - x) - (M.X t s x' - x')‖ ≤ A * |t - s| * ‖x - x'‖)
    {F : ℕ → Space → ℝ → ℝ} (hF : ∀ k, Nice τ B (F k)) :
    ∃ Φ : ℕ → Space → ℝ → ℝ, (∀ k, Continuous (fun p : Space × ℝ => Φ k p.1 p.2) ∧ (∃ L : ℝ≥0, ∀ t, LipschitzWith L fun x => Φ k x t) ∧ (∀ x t, Φ k x (t + τ) = Φ k x t) ∧
        ∀ t, ∀ x ∈ closure (M.Ω t), Φ k x t = M.push (timeAverage δ (M.mpull (F k))) x t) ∧
      (∀ k, eLpNorm (fun p : Space × ℝ => M.mpull (gradx (Φ k)) p.1 p.2 - timeAverage δ (M.mpull (gradx (F k))) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ) ≤
        ENNReal.ofReal (3 * A * |δ|) * (3 * eLpNorm (fun p : Space × ℝ => M.mpull (gradx (F k)) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ))) ∧
      ∀ k l, eLpNorm (fun p : Space × ℝ => M.mpull (gradx (Φ k)) p.1 p.2 - M.mpull (gradx (Φ l)) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ) ≤
        (ENNReal.ofReal (3 * A * |δ|) * 3 + 3) * eLpNorm (fun p : Space × ℝ => M.mpull (gradx (F k)) p.1 p.2 - M.mpull (gradx (F l)) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ) := by
  have hex : ∀ k, ∃ Φ : Space → ℝ → ℝ, Continuous (fun p : Space × ℝ => Φ p.1 p.2) ∧ (∃ L : ℝ≥0, ∀ t, LipschitzWith L fun x => Φ x t) ∧ (∀ x t, Φ x (t + τ) = Φ x t) ∧
        ∀ t, ∀ x ∈ closure (M.Ω t), Φ x t = M.push (timeAverage δ (M.mpull (F k))) x t := by
    intro k
    obtain ⟨L, hL⟩ := (hF k).lip
    obtain ⟨g, L', h1, h2, h3⟩ := M.exists_average_extension (hF k).cont hL (hF k).bound (hF k).per hδ
    refine ⟨fun x t => g (x, t), h1.continuous, ⟨L', fun t => ?_⟩, fun x t => h3 (x, t), h2⟩
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    have h := h1.dist_le_mul (x, t) (x', t)
    rwa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at h
  choose Φ hΦ using hex
  refine ⟨Φ, hΦ, fun k => ?_, fun k l => ?_⟩
  · obtain ⟨L, hL⟩ := (hF k).lip
    obtain ⟨L', hL'⟩ := (hΦ k).2.1
    exact M.grad_average_L2 hτ (hF k).cont hL (hF k).per hδ hδτ hA0 hA (hΦ k).1 hL' (hΦ k).2.2.2
  · obtain ⟨L, hL⟩ := (hF k).lip
    obtain ⟨L', hL'⟩ := (hΦ k).2.1
    obtain ⟨L2, hL2⟩ := (hF l).lip
    obtain ⟨L2', hL2'⟩ := (hΦ l).2.1
    have key := M.grad_average_L2 hτ (F := fun x t => F k x t - F l x t) (g := fun x t => Φ k x t - Φ l x t) ((hF k).cont.sub (hF l).cont) (fun t => (hL t).sub (hL2 t))
      (fun x t => by rw [(hF k).per, (hF l).per]) hδ hδτ hA0 hA ((hΦ k).1.sub (hΦ l).1) (fun t => (hL' t).sub (hL2' t))
      (fun t x hx => by rw [(hΦ k).2.2.2 t x hx, (hΦ l).2.2.2 t x hx, M.push_average_sub (hF k) (hF l) δ hx])
    have hmd : Measurable fun p : Space × ℝ => gradx (fun x t => F k x t - F l x t) p.1 p.2 := measurable_grad (F := fun x t => F k x t - F l x t) ((hF k).cont.sub (hF l).cont)
    have hQ : M.Quasi (M.mpull (gradx fun x t => F k x t - F l x t)) := M.quasi_mpull hmd fun x t => by
      show grad (fun z => F k z (t + τ) - F l z (t + τ)) x = grad (fun z => F k z t - F l z t) x
      simp only [(hF k).per, (hF l).per]
    have key2 := hQ.average_le M hτ M.good_volume hδ hδτ
    have e1 : eLpNorm (fun p : Space × ℝ => M.mpull (gradx fun x t => F k x t - F l x t) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ) =
        eLpNorm (fun p : Space × ℝ => M.mpull (gradx (F k)) p.1 p.2 - M.mpull (gradx (F l)) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ) :=
      eLpNorm_congr_ae (M.mpull_gradx_sub (hF k).cont (hF l).cont (hF k).lip (hF l).lip)
    have e2 : eLpNorm (fun p : Space × ℝ => M.mpull (gradx fun x t => Φ k x t - Φ l x t) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ) =
        eLpNorm (fun p : Space × ℝ => M.mpull (gradx (Φ k)) p.1 p.2 - M.mpull (gradx (Φ l)) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ) :=
      eLpNorm_congr_ae (M.mpull_gradx_sub (hΦ k).1 (hΦ l).1 (hΦ k).2.1 (hΦ l).2.1)
    change eLpNorm _ 2 (bodyMeasure (M.Ω 0) τ) ≤ _ * eLpNorm _ 2 (bodyMeasure (M.Ω 0) τ) at key2
    rw [← e2]
    rw [e1] at key key2
    have e3 : (fun p : Space × ℝ => M.mpull (gradx fun x t => Φ k x t - Φ l x t) p.1 p.2) =
        (fun p : Space × ℝ => M.mpull (gradx fun x t => Φ k x t - Φ l x t) p.1 p.2 - timeAverage δ (M.mpull (gradx fun x t => F k x t - F l x t)) p.1 p.2) +
          fun p : Space × ℝ => timeAverage δ (M.mpull (gradx fun x t => F k x t - F l x t)) p.1 p.2 := by
      funext p
      simp
    rw [e3]
    refine (eLpNorm_add_le (by norm_num)).trans ((add_le_add key key2).trans (le_of_eq ?_))
    rw [ENNReal.coe_one, mul_one, show (1 + 2 : ℝ≥0∞) = 3 by norm_num]
    ring

/-- The averages along the paths are test functions, and their gradients are near the averages of the gradient. -/
theorem exists_test (hτ : 0 < τ) {w ψ : ℝ → ℝ} (hw : ∀ x, HasDerivAt w (ψ x) x) (hψ : Continuous ψ) {B C : ℝ} (hψC : ∀ x, |ψ x| ≤ C) (hwB : ∀ x, |w x| ≤ B)
    {T Tb : Space → ℝ → ℝ} {g : Space → ℝ → Vec} (hTm : Measurable fun p : Space × ℝ => T p.1 p.2) (hgm : Measurable fun p : Space × ℝ => g p.1 p.2)
    (hTbm : Measurable fun p : Space × ℝ => Tb p.1 p.2) (hper : ∀ x t, T x (t + τ) = T x t ∧ g x (t + τ) = g x t ∧ Tb x (t + τ) = Tb x t)
    (hgL : MemLp (fun p : Space × ℝ => M.mpull g p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ)) (htr : M.IsTrace T g Tb)
    {δ : ℝ} (hδ : δ ≠ 0) (hδτ : |δ| ≤ τ) {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ t s, |t - s| ≤ |δ| → ∀ x ∈ closure (M.Ω s), ∀ x' ∈ closure (M.Ω s),
      ‖M.X t s x - M.X t s x'‖ ≤ A * ‖x - x'‖ ∧ ‖(M.X t s x - x) - (M.X t s x' - x')‖ ≤ A * |t - s| * ‖x - x'‖) :
    ∃ G : Space → ℝ → Vec, M.IsTestFunction (M.push (timeAverage δ (M.mpull fun x t => w (T x t)))) G
        (M.push fun y t => δ⁻¹ * (M.mpull (fun x t => w (T x t)) y t - M.mpull (fun x t => w (T x t)) y (t - δ))) (M.push (timeAverage δ (M.mpull fun x t => w (Tb x t)))) ∧
      eLpNorm (fun p : Space × ℝ => M.pull G p.1 p.2 - timeAverage δ (M.mpull fun x t => ψ (T x t) • g x t) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ) ≤
        ENNReal.ofReal (3 * A * |δ|) * (3 * eLpNorm (fun p : Space × ℝ => M.mpull (fun x t => ψ (T x t) • g x t) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ)) := by
  have hfinb : IsFiniteMeasure (bodyMeasure (M.Ω 0) τ) := M.isFinite_body
  have hfin0 : IsFiniteMeasure (volume.restrict (M.Ω 0)) := M.good_volume.finite
  obtain ⟨c, hgood⟩ := M.good_area
  have hfinS : IsFiniteMeasure (area.restrict (frontier (M.Ω 0))) := hgood.finite
  have hfins : IsFiniteMeasure (surfaceMeasure (M.Ω 0) τ) := by unfold surfaceMeasure; infer_instance
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun x => (hw x).continuousAt
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hwB 0)
  have hWm : Measurable fun p : Space × ℝ => (fun x t => w (T x t)) p.1 p.2 := hwc.measurable.comp hTm
  have hWbm : Measurable fun p : Space × ℝ => (fun x t => w (Tb x t)) p.1 p.2 := hwc.measurable.comp hTbm
  have hΓm : Measurable fun p : Space × ℝ => (fun x t => ψ (T x t) • g x t) p.1 p.2 := (hψ.measurable.comp hTm).smul hgm
  have hQW : M.Quasi (M.mpull fun x t => w (T x t)) := M.quasi_mpull hWm fun x t => by show w (T x (t + τ)) = _; rw [(hper x t).1]
  have hQWb : M.Quasi (M.mpull fun x t => w (Tb x t)) := M.quasi_mpull hWbm fun x t => by show w (Tb x (t + τ)) = _; rw [(hper x t).2.2]
  have hQΓ : M.Quasi (M.mpull fun x t => ψ (T x t) • g x t) := M.quasi_mpull hΓm fun x t => by show ψ (T x (t + τ)) • g x (t + τ) = _; rw [(hper x t).1, (hper x t).2.1]
  have hΓL : MemLp (fun p : Space × ℝ => M.mpull (fun x t => ψ (T x t) • g x t) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ) := by
    refine MemLp.of_le_mul (c := C) hgL (M.measurable_mpull hΓm).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    show ‖ψ (M.mpull T p.1 p.2) • M.mpull g p.1 p.2‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hψC _) (norm_nonneg _)
  obtain ⟨F, hF, c1, c2, c3⟩ := M.compose_trace hw hψ hψC hwB hTm hgm hTbm hgL htr
  obtain ⟨Φ, hΦ, d1, d2⟩ := M.exists_extension hτ hδ hδτ hA0 hA hF
  have hgΦm : ∀ k, Measurable fun p : Space × ℝ => gradx (Φ k) p.1 p.2 := fun k => measurable_grad (hΦ k).1
  have hgΦL : ∀ k, MemLp (fun p : Space × ℝ => M.mpull (gradx (Φ k)) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ) := fun k => by
    obtain ⟨C', hC'⟩ := gradx_bound (hΦ k).2.1
    exact memLp_two_of_bound (M.measurable_mpull (hgΦm k)).aestronglyMeasurable C' fun p => hC' _ _
  have hgFL : ∀ k, MemLp (fun p : Space × ℝ => M.mpull (gradx (F k)) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ) := fun k => by
    obtain ⟨C', hC'⟩ := gradx_bound (hF k).lip
    exact memLp_two_of_bound (M.measurable_mpull (measurable_gradx (hF k))).aestronglyMeasurable C' fun p => hC' _ _
  -- the limit of the gradients
  have hK : (ENNReal.ofReal (3 * A * |δ|) * 3 + 3 : ℝ≥0∞) ≠ ⊤ := by finiteness
  obtain ⟨U, hUm, hUL, hU⟩ := exists_L2_limit hgΦL (tendsto_const_mul_zero c2 hK) fun k l => by
    refine (d2 k l).trans ?_
    rw [← mul_add]
    refine mul_le_mul_right ((eLpNorm_tri _ (fun p : Space × ℝ => M.mpull (fun x t => ψ (T x t) • g x t) p.1 p.2) _).trans (le_of_eq ?_)) _
    rw [eLpNorm_symm (fun p : Space × ℝ => M.mpull (fun x t => ψ (T x t) • g x t) p.1 p.2)]
  set G : Space → ℝ → Vec := fun x t => U (M.Z 0 (toIocMod hτ 0 t) x, toIocMod hτ 0 t) with hG
  have hGm : Measurable fun p : Space × ℝ => G p.1 p.2 := by
    have hmod := measurable_toIocMod_zero hτ
    have h1 : Measurable fun p : Space × ℝ => toIocMod hτ 0 p.2 := hmod.comp measurable_snd
    exact hUm.measurable.comp ((M.measurable_Z.comp (measurable_const.prodMk (h1.prodMk measurable_fst))).prodMk h1)
  have hGper : ∀ x t, G x (t + τ) = G x t := fun x t => by
    simp only [hG, toIocMod_add_right]
  have hGU : ∀ y ∈ closure (M.Ω 0), ∀ t ∈ Ioc 0 τ, M.mpull G y t = U (y, t) := by
    intro y hy t ht
    have e : toIocMod hτ 0 t = t := (toIocMod_eq_self hτ).2 (by simpa using ht)
    have hy' := (M.mapsTo t 0).2.1 hy
    show U (M.Z 0 (toIocMod hτ 0 t) (M.Z t 0 y), toIocMod hτ 0 t) = U (y, t)
    rw [e, M.Z_eq hy, M.Z_eq hy', M.comp _ _ _ _ hy, M.start _ _ hy]
  have hbmem : ∀ᵐ p ∂bodyMeasure (M.Ω 0) τ, p.1 ∈ closure (M.Ω 0) ∧ p.2 ∈ Ioc 0 τ := by
    filter_upwards [M.good_volume.ae_mem M (volume.restrict (Ioc 0 τ)), Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with p h1 h2 using ⟨h1, h2⟩
  have hGU' : ∀ᵐ p ∂bodyMeasure (M.Ω 0) τ, M.mpull G p.1 p.2 = U p := by
    filter_upwards [hbmem] with p hp using hGU p.1 hp.1 p.2 hp.2
  have hGL : MemLp (fun p : Space × ℝ => M.mpull G p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ) := (memLp_congr_ae hGU').2 hUL
  have hUG : Tendsto (fun k => eLpNorm (fun p : Space × ℝ => M.mpull (gradx (Φ k)) p.1 p.2 - M.mpull G p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ)) atTop (𝓝 0) := by
    refine hU.congr fun k => eLpNorm_congr_ae ?_
    filter_upwards [hGU'] with p hp
    rw [hp]
  have hbpull : ∀ {F : Type} (f : Space → ℝ → F), ∀ᵐ p ∂bodyMeasure (M.Ω 0) τ, M.pull f p.1 p.2 = M.mpull f p.1 p.2 := fun f => M.good_volume.pull_ae M _ f
  have hspull : ∀ {F : Type} (f : Space → ℝ → F), ∀ᵐ p ∂surfaceMeasure (M.Ω 0) τ, M.pull f p.1 p.2 = M.mpull f p.1 p.2 := fun f => hgood.pull_ae M _ f
  -- the values
  set v := M.push (timeAverage δ (M.mpull fun x t => w (T x t))) with hv
  set γ := M.push (timeAverage δ (M.mpull fun x t => w (Tb x t))) with hγ
  have hvm : Measurable fun p : Space × ℝ => v p.1 p.2 := M.measurable_push (stronglyMeasurable_timeAverage hQW.meas δ).measurable
  have hγm : Measurable fun p : Space × ℝ => γ p.1 p.2 := M.measurable_push (stronglyMeasurable_timeAverage hQWb.meas δ).measurable
  have hbd : ∀ {f : Space → ℝ → ℝ}, (∀ x t, |f x t| ≤ B) → ∀ x t, |M.push (timeAverage δ (M.mpull f)) x t| ≤ B := by
    intro f hf x t
    by_cases hx : x ∈ closure (M.Ω t)
    · rw [M.push_eq _ hx]
      exact average_bound (g := M.mpull f (M.X 0 t x)) (fun t' => hf _ _) δ t
    · rw [push, indicator_of_notMem hx, abs_zero]
      exact hB0
  have hWB : ∀ x t, |(fun x t => w (T x t)) x t| ≤ B := fun x t => hwB _
  have hWbB : ∀ x t, |(fun x t => w (Tb x t)) x t| ≤ B := fun x t => hwB _
  have hWL : ∀ (ν : Measure (Space × ℝ)) [IsFiniteMeasure ν], MemLp (fun p : Space × ℝ => M.mpull (fun x t => w (T x t)) p.1 p.2) 2 ν := fun ν _ =>
    memLp_two_of_bound (M.measurable_mpull hWm).aestronglyMeasurable B fun p => hwB _
  have hWbL : ∀ (ν : Measure (Space × ℝ)) [IsFiniteMeasure ν], MemLp (fun p : Space × ℝ => M.mpull (fun x t => w (Tb x t)) p.1 p.2) 2 ν := fun ν _ =>
    memLp_two_of_bound (M.measurable_mpull hWbm).aestronglyMeasurable B fun p => hwB _
  have hFL : ∀ k (ν : Measure (Space × ℝ)) [IsFiniteMeasure ν], MemLp (fun p : Space × ℝ => M.mpull (F k) p.1 p.2) 2 ν := fun k ν _ =>
    memLp_two_of_bound (M.measurable_mpull (hF k).cont.measurable).aestronglyMeasurable B fun p => (hF k).bound _ _
  have hΦv : ∀ k, ∀ y ∈ closure (M.Ω 0), ∀ t, M.mpull (Φ k) y t = timeAverage δ (M.mpull (F k)) y t := by
    intro k y hy t
    have hy' := (M.mapsTo t 0).2.1 hy
    show Φ k (M.Z t 0 y) t = _
    rw [M.Z_eq hy, (hΦ k).2.2.2 t _ hy', M.push_eq _ hy', M.comp _ _ _ _ hy, M.start _ _ hy]
  have hvv : ∀ y ∈ closure (M.Ω 0), ∀ t, M.mpull v y t = timeAverage δ (M.mpull fun x t => w (T x t)) y t := fun y hy t => M.mpull_push _ hy t
  have hγγ : ∀ y ∈ closure (M.Ω 0), ∀ t, M.mpull γ y t = timeAverage δ (M.mpull fun x t => w (Tb x t)) y t := fun y hy t => M.mpull_push _ hy t
  have hΦL2 : Tendsto (fun k => eLpNorm (fun p : Space × ℝ => M.mpull (Φ k) p.1 p.2 - M.mpull v p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ)) atTop (𝓝 0) := by
    refine tendsto_zero_of_le (tendsto_const_mul_zero c1 (K := 1 + 2 * (1 : ℝ≥0)) (by finiteness)) fun k => ?_
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) ((M.quasi_nice (hF k)).average_sub_le M hQW hτ M.good_volume (hFL k _) (hWL _) hδ hδτ)
    filter_upwards [hbmem] with p hp
    rw [hΦv k _ hp.1, hvv _ hp.1]
  have hΦS : Tendsto (fun k => eLpNorm (fun p : Space × ℝ => M.mpull (Φ k) p.1 p.2 - M.mpull γ p.1 p.2) 2 (surfaceMeasure (M.Ω 0) τ)) atTop (𝓝 0) := by
    refine tendsto_zero_of_le (tendsto_const_mul_zero c3 (K := 1 + 2 * c) (by finiteness)) fun k => ?_
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) ((M.quasi_nice (hF k)).average_sub_le M hQWb hτ hgood (hFL k _) (hWbL _) hδ hδτ)
    filter_upwards [hgood.ae_mem M (volume.restrict (Ioc 0 τ))] with p hp
    rw [hΦv k _ hp, hγγ _ hp]
  have hvper : ∀ x t, v x (t + τ) = v x t := M.push_periodic (hQW.average M δ).add
  have hQvt : ∀ y ∈ closure (M.Ω 0), ∀ t, (fun y t => δ⁻¹ * (M.mpull (fun x t => w (T x t)) y t - M.mpull (fun x t => w (T x t)) y (t - δ))) y (t + τ) =
      (fun y t => δ⁻¹ * (M.mpull (fun x t => w (T x t)) y t - M.mpull (fun x t => w (T x t)) y (t - δ))) (M.Z τ 0 y) t := by
    intro y hy t
    show δ⁻¹ * (M.mpull (fun x t => w (T x t)) y (t + τ) - M.mpull (fun x t => w (T x t)) y (t + τ - δ)) = _
    rw [show t + τ - δ = t - δ + τ by ring, hQW.add y hy, hQW.add y hy]
  have hVtm : Measurable fun p : Space × ℝ => (fun y t => δ⁻¹ * (M.mpull (fun x t => w (T x t)) y t - M.mpull (fun x t => w (T x t)) y (t - δ))) p.1 p.2 :=
    (hQW.meas.measurable.sub (hQW.meas.measurable.comp (measurable_fst.prodMk (measurable_snd.sub_const δ)))).const_mul _
  refine ⟨G, ⟨fun x t => ⟨hvper x t, hGper x t, M.push_periodic hQvt x t, M.push_periodic (hQWb.average M δ).add x t⟩, ⟨hvm, hGm, M.measurable_push hVtm, hγm⟩,
    ⟨B, fun x t => ⟨hbd hWB x t, hbd hWbB x t⟩⟩, (memLp_congr_ae (hbpull G)).2 hGL, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- the time derivative is square integrable
    refine (memLp_congr_ae (hbpull _)).2 (memLp_two_of_bound (M.measurable_mpull (M.measurable_push hVtm)).aestronglyMeasurable (|δ⁻¹| * (B + B)) fun p => ?_)
    have h0 : ∀ x t, ‖M.push (fun y t => δ⁻¹ * (M.mpull (fun x t => w (T x t)) y t - M.mpull (fun x t => w (T x t)) y (t - δ))) x t‖ ≤ |δ⁻¹| * (B + B) := by
      intro x t
      by_cases hx : x ∈ closure (M.Ω t)
      · rw [M.push_eq _ hx, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hwB _) (hwB _))) (abs_nonneg _)
      · rw [push, indicator_of_notMem hx, norm_zero]
        positivity
    exact h0 _ _
  · -- the weak gradient
    have D1m : ∀ k, StronglyMeasurable fun p : Space × ℝ => M.mpull (Φ k) p.1 p.2 - M.mpull v p.1 p.2 := fun k =>
      ((M.measurable_mpull (hΦ k).1.measurable).sub (M.measurable_mpull hvm)).stronglyMeasurable
    have D2m : ∀ k, StronglyMeasurable fun p : Space × ℝ => M.mpull (gradx (Φ k)) p.1 p.2 - M.mpull G p.1 p.2 := fun k =>
      ((M.measurable_mpull (hgΦm k)).sub (M.measurable_mpull hGm)).stronglyMeasurable
    obtain ⟨ns, hns, s1⟩ := exists_slices (D := fun k y t => M.mpull (Φ k) y t - M.mpull v y t) D1m hΦL2
    obtain ⟨ms, hms, s2⟩ := exists_slices (D := fun k y t => M.mpull (gradx (Φ (ns k))) y t - M.mpull G y t) (fun k => D2m (ns k)) (hUG.comp hns.tendsto_atTop)
    refine ae_of_periodic hτ (fun t => ?_) ?_
    · rw [M.periodic_Ω]
      simp only [hvper, hGper]
    filter_upwards [s1, s2] with t h1 h2
    have hmp := M.measurePreserving_Z t 0
    have hsl : ∀ {F : Type} [MeasurableSpace F] {f : Space → ℝ → F}, (Measurable fun p : Space × ℝ => f p.1 p.2) → Measurable fun x => f x t := fun hf =>
      hf.comp (measurable_id.prodMk measurable_const)
    have mΦ : ∀ k, Measurable fun x => Φ k x t := fun k => hsl (hΦ k).1.measurable
    have mv : Measurable fun x => v x t := hsl hvm
    have mg : ∀ k, Measurable fun x => gradx (Φ k) x t := fun k => hsl (hgΦm k)
    have mG : Measurable fun x => G x t := hsl hGm
    have r1 : Tendsto (fun k => eLpNorm (fun x => Φ (ns (ms k)) x t - v x t) 2 (volume.restrict (M.Ω t))) atTop (𝓝 0) :=
      (h1.comp hms.tendsto_atTop).congr fun k => eLpNorm_comp_measurePreserving ((mΦ _).sub mv).aestronglyMeasurable hmp
    have r2 : Tendsto (fun k => eLpNorm (fun x => gradx (Φ (ns (ms k))) x t - G x t) 2 (volume.restrict (M.Ω t))) atTop (𝓝 0) :=
      h2.congr fun k => eLpNorm_comp_measurePreserving ((mg _).sub mG).aestronglyMeasurable hmp
    have hfin : IsFiniteMeasure (volume.restrict (M.Ω t)) := ⟨by rw [Measure.restrict_apply_univ]; exact (M.isBounded t).measure_lt_top⟩
    have LΦ : ∀ k, MemLp (fun x => Φ k x t) 2 (volume.restrict (M.Ω t)) := fun k => by
      refine MemLp.of_bound (mΦ k).aestronglyMeasurable B ?_
      filter_upwards [ae_restrict_mem (M.isOpen t).measurableSet] with x hx
      rw [(hΦ k).2.2.2 t x (subset_closure hx)]
      exact hbd (hF k).bound x t
    have Lv : MemLp (fun x => v x t) 2 (volume.restrict (M.Ω t)) := memLp_two_of_bound mv.aestronglyMeasurable B fun x => hbd hWB x t
    have Lg : ∀ k, MemLp (fun x => gradx (Φ k) x t) 2 (volume.restrict (M.Ω t)) := fun k => by
      obtain ⟨C', hC'⟩ := gradx_bound (hΦ k).2.1
      exact memLp_two_of_bound (mg k).aestronglyMeasurable C' fun x => hC' x t
    have LG : MemLp (fun x => G x t) 2 (volume.restrict (M.Ω t)) := by
      obtain ⟨k, hk⟩ := (r2.eventually_lt_const ENNReal.zero_lt_top).exists
      have h3 := (Lg (ns (ms k))).sub (memLp_iff.2 hk)
      refine h3.ae_eq (ae_of_all _ fun x => ?_)
      show gradx (Φ (ns (ms k))) x t - (gradx (Φ (ns (ms k))) x t - G x t) = G x t
      abel
    refine hasWeakGrad_limit (M.isBounded t) (u := fun k x => Φ (ns (ms k)) x t) (G := fun k x => gradx (Φ (ns (ms k))) x t) (fun k => ?_) (fun k => LΦ _) (fun k => Lg _) Lv LG r1 r2
    obtain ⟨L, hL⟩ := (hΦ (ns (ms k))).2.1
    exact hasWeakGrad_of_lipschitz (hL t)
  · -- the time derivative
    filter_upwards [M.good_volume.carried] with y hy a b
    rw [← M.mpull_eq _ hy, ← M.mpull_eq _ hy, hvv y hy, hvv y hy]
    have hm : Measurable (M.mpull (fun x t => w (T x t)) y) := hQW.meas.measurable.comp (measurable_const.prodMk measurable_id)
    have h := average_sub hm (fun t => hwB _) δ a b
    unfold timeAverage
    rw [h]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    show _ = M.pull _ y σ
    rw [← M.mpull_eq _ hy, M.mpull_push _ hy]
  · -- the trace
    refine ⟨Φ, fun k => gradx (Φ k), fun k => ⟨(hΦ k).1, (hΦ k).2.1, hgΦm k, fun t => ?_, fun x t => ⟨(hΦ k).2.2.1 x t, ?_⟩⟩, ?_, ?_, ?_⟩
    · obtain ⟨L, hL⟩ := (hΦ k).2.1
      filter_upwards [ae_restrict_of_ae (hL t).ae_differentiableAt] with x hx using ⟨hx, rfl⟩
    · show grad (fun z => Φ k z (t + τ)) x = grad (fun z => Φ k z t) x
      simp only [(hΦ k).2.2.1]
    · refine hΦL2.congr fun k => eLpNorm_congr_ae ?_
      filter_upwards [hbpull (Φ k), hbpull v] with p h1 h2
      rw [h1, h2]
    · refine hUG.congr fun k => eLpNorm_congr_ae ?_
      filter_upwards [hbpull (gradx (Φ k)), hbpull G] with p h1 h2
      rw [h1, h2]
    · refine hΦS.congr fun k => eLpNorm_congr_ae ?_
      filter_upwards [hspull (Φ k), hspull γ] with p h1 h2
      rw [h1, h2]
  · -- the bound
    have e0 : eLpNorm (fun p : Space × ℝ => M.pull G p.1 p.2 - timeAverage δ (M.mpull fun x t => ψ (T x t) • g x t) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ) =
        eLpNorm (fun p : Space × ℝ => M.mpull G p.1 p.2 - timeAverage δ (M.mpull fun x t => ψ (T x t) • g x t) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [hbpull G] with p hp
      rw [hp]
    rw [e0]
    set N := eLpNorm (fun p : Space × ℝ => M.mpull (fun x t => ψ (T x t) • g x t) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ) with hN
    have hNf : N ≠ ⊤ := hΓL.eLpNorm_ne_top
    set a : ℕ → ℝ≥0∞ := fun k => eLpNorm (fun p : Space × ℝ => M.mpull (gradx (F k)) p.1 p.2 - M.mpull (fun x t => ψ (T x t) • g x t) p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ) with ha
    set d : ℕ → ℝ≥0∞ := fun k => eLpNorm (fun p : Space × ℝ => M.mpull (gradx (Φ k)) p.1 p.2 - M.mpull G p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ) with hd
    have hlim : Tendsto (fun k => d k + (ENNReal.ofReal (3 * A * |δ|) * (3 * (a k + N)) + 3 * a k)) atTop (𝓝 (0 + (ENNReal.ofReal (3 * A * |δ|) * (3 * (0 + N)) + 3 * 0))) := by
      refine hUG.add ((ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (c2.add_const N) (Or.inr (by finiteness))) (Or.inr ENNReal.ofReal_ne_top)).add (ENNReal.Tendsto.const_mul c2 (Or.inr (by finiteness))))
    rw [zero_add, zero_add, mul_zero, add_zero] at hlim
    refine ge_of_tendsto' hlim fun k => ?_
    refine (eLpNorm_tri _ (fun p : Space × ℝ => M.mpull (gradx (Φ k)) p.1 p.2) _).trans (add_le_add (le_of_eq (eLpNorm_symm _ _)) ?_)
    refine (eLpNorm_tri _ (fun p : Space × ℝ => timeAverage δ (M.mpull (gradx (F k))) p.1 p.2) _).trans (add_le_add ((d1 k).trans ?_) ?_)
    · refine mul_le_mul_right (mul_le_mul_right ?_ _) _
      have e3 : (fun p : Space × ℝ => M.mpull (gradx (F k)) p.1 p.2) = (fun p : Space × ℝ => M.mpull (gradx (F k)) p.1 p.2 - M.mpull (fun x t => ψ (T x t) • g x t) p.1 p.2) +
          fun p : Space × ℝ => M.mpull (fun x t => ψ (T x t) • g x t) p.1 p.2 := by
        funext p
        simp
      rw [e3]
      exact eLpNorm_add_le (by norm_num)
    · have h := (M.quasi_grad (hF k)).average_sub_le M hQΓ hτ M.good_volume (hgFL k) hΓL hδ hδτ
      rw [ENNReal.coe_one, mul_one, show (1 + 2 : ℝ≥0∞) = 3 by norm_num] at h
      exact h

end Motion

end MaterialSecondLaw
