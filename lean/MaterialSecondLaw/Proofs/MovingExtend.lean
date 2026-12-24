/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.MovingShift

/-! # Averages along the paths of a moving body are Lipschitz functions -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace MaterialSecondLaw

namespace Moving

/-- McShane's extension of a Lipschitz function, periodic in time. -/
theorem exists_periodic_extension {S : Set (Space × ℝ)} {Φ : Space × ℝ → ℝ} {L : ℝ≥0} (hΦ : LipschitzOnWith L Φ S) (τ : ℝ)
    (hS : ∀ p : Space × ℝ, (p.1, p.2 + τ) ∈ S ↔ p ∈ S) (hper : ∀ p ∈ S, Φ (p.1, p.2 + τ) = Φ p) :
    ∃ g : Space × ℝ → ℝ, LipschitzWith L g ∧ EqOn Φ g S ∧ ∀ p : Space × ℝ, g (p.1, p.2 + τ) = g p := by
  rcases eq_empty_or_nonempty S with (rfl | hs)
  · exact ⟨fun _ => 0, (LipschitzWith.const _).weaken zero_le, eqOn_empty _ _, fun _ => rfl⟩
  have : Nonempty S := by simp only [hs, nonempty_coe_sort]
  let g := fun y : Space × ℝ => iInf fun x : S => Φ x + L * dist y x
  have B : ∀ y : Space × ℝ, BddBelow (range fun x : S => Φ x + L * dist y x) := fun y => by
    rcases hs with ⟨z, hz⟩
    refine ⟨Φ z - L * dist y z, ?_⟩
    rintro w ⟨t, rfl⟩
    dsimp
    rw [sub_le_iff_le_add, add_assoc, ← mul_add, add_comm (dist y t)]
    calc
      Φ z ≤ Φ t + L * dist z t := hΦ.le_add_mul hz t.2
      _ ≤ Φ t + L * (dist y z + dist y t) := by gcongr; apply dist_triangle_left
  have E : EqOn Φ g S := fun x hx => by
    refine le_antisymm (le_ciInf fun y => hΦ.le_add_mul hx y.2) ?_
    simpa only [add_zero, Subtype.coe_mk, mul_zero, dist_self] using ciInf_le (B x) ⟨x, hx⟩
  refine ⟨g, LipschitzWith.of_le_add_mul L fun x y => ?_, E, fun p => ?_⟩
  · rw [← sub_le_iff_le_add]
    refine le_ciInf fun z => ?_
    rw [sub_le_iff_le_add]
    calc
      g x ≤ Φ z + L * dist x z := ciInf_le (B x) _
      _ ≤ Φ z + L * dist y z + L * dist x y := by
        rw [add_assoc, ← mul_add, add_comm (dist y z)]
        gcongr
        apply dist_triangle
  · let e : S ≃ S :=
      { toFun := fun q => ⟨(q.1.1, q.1.2 + τ), (hS q.1).2 q.2⟩
        invFun := fun q => ⟨(q.1.1, q.1.2 - τ), (hS (q.1.1, q.1.2 - τ)).1 (by simp)⟩
        left_inv := fun q => by ext1; simp
        right_inv := fun q => by ext1; simp }
    refine (Equiv.iInf_congr e fun q => ?_).symm
    show Φ (q.1.1, q.1.2 + τ) + L * dist (p.1, p.2 + τ) (q.1.1, q.1.2 + τ) = Φ q + L * dist p q
    rw [hper q.1 q.2, Prod.dist_eq, Prod.dist_eq, dist_add_right]

/-- The change of an average in time is the integral of a difference quotient. -/
theorem average_sub {g : ℝ → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ t, |g t| ≤ B) (δ a b : ℝ) :
    δ⁻¹ • (∫ s in (0 : ℝ)..δ, g (b - s)) - δ⁻¹ • (∫ s in (0 : ℝ)..δ, g (a - s)) = ∫ σ in a..b, δ⁻¹ * (g σ - g (σ - δ)) := by
  have hi : ∀ c d, IntervalIntegrable g volume c d := fun c d =>
    (intervalIntegrable_const (c := B)).mono_fun hg.aestronglyMeasurable (ae_of_all _ fun σ => (hB σ).trans (le_abs_self B))
  have hi' : IntervalIntegrable (fun σ => g (σ - δ)) volume a b :=
    (intervalIntegrable_const (c := B)).mono_fun (hg.comp (measurable_id.sub_const δ)).aestronglyMeasurable (ae_of_all _ fun σ => (hB _).trans (le_abs_self B))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hi a b) hi', intervalIntegral.integral_comp_sub_right (fun σ => g σ) δ,
    intervalIntegral.integral_comp_sub_left (fun σ => g σ) b, intervalIntegral.integral_comp_sub_left (fun σ => g σ) a, sub_zero, sub_zero, smul_eq_mul, smul_eq_mul, ← mul_sub]
  congr 1
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi a (b - δ)) (hi (b - δ) b)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi (a - δ) a) (hi a (b - δ))
  linarith

/-- Averages of a bounded function are bounded. -/
theorem average_bound {g : ℝ → ℝ} {B : ℝ} (hB : ∀ t, |g t| ≤ B) (δ t : ℝ) : |δ⁻¹ • ∫ s in (0 : ℝ)..δ, g (t - s)| ≤ B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := δ) (f := fun s => g (t - s)) (C := B) fun s _ => hB _
  rw [sub_zero, Real.norm_eq_abs] at h
  rw [smul_eq_mul, abs_mul, abs_inv]
  rcases eq_or_ne δ 0 with rfl | hδ
  · simpa using hB0
  · calc |δ|⁻¹ * |∫ s in (0 : ℝ)..δ, g (t - s)| ≤ |δ|⁻¹ * (B * |δ|) := by gcongr
      _ = B := by field_simp [abs_pos.2 hδ]

end Moving

open Moving

namespace Motion

variable {τ : ℝ} (M : Motion τ)

/-- A function of the particles and the time, as a function on the moving body, continued by `0`. -/
def push {F : Type*} [Zero F] (f : Space → ℝ → F) (x : Space) (t : ℝ) : F := (closure (M.Ω t)).indicator (fun x => f (M.Z 0 t x) t) x

theorem push_eq {F : Type*} [Zero F] (f : Space → ℝ → F) {x : Space} {t : ℝ} (hx : x ∈ closure (M.Ω t)) : M.push f x t = f (M.X 0 t x) t := by
  rw [push, indicator_of_mem hx, M.Z_eq hx]

theorem mpull_push {F : Type*} [Zero F] (f : Space → ℝ → F) {y : Space} (hy : y ∈ closure (M.Ω 0)) (t : ℝ) : M.mpull (M.push f) y t = f y t := by
  rw [mpull, M.Z_eq hy, M.push_eq f ((M.mapsTo t 0).2.1 hy), M.comp _ _ _ _ hy, M.start _ _ hy]

theorem measurable_push {F : Type*} [Zero F] [MeasurableSpace F] {f : Space → ℝ → F} (hf : Measurable fun p : Space × ℝ => f p.1 p.2) :
    Measurable fun p : Space × ℝ => M.push f p.1 p.2 := by
  have hS : MeasurableSet {p : Space × ℝ | p.1 ∈ closure (M.Ω p.2)} := (M.isClosed_body.preimage continuous_swap).measurableSet
  have h : Measurable fun p : Space × ℝ => f (M.Z 0 p.2 p.1) p.2 :=
    hf.comp ((M.measurable_Z.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))).prodMk measurable_snd)
  exact h.indicator hS

theorem closure_add (t : ℝ) : closure (M.Ω (t + τ)) = closure (M.Ω t) := by rw [M.periodic_Ω]

theorem push_periodic {F : Type*} [NormedAddCommGroup F] {f : Space → ℝ → F} (hf : ∀ y ∈ closure (M.Ω 0), ∀ t, f y (t + τ) = f (M.Z τ 0 y) t) (x : Space) (t : ℝ) :
    M.push f x (t + τ) = M.push f x t := by
  by_cases hx : x ∈ closure (M.Ω t)
  · have hx' : x ∈ closure (M.Ω (t + τ)) := by rwa [M.closure_add]
    have hy := (M.mapsTo 0 (t + τ)).2.1 hx'
    rw [M.push_eq f hx, M.push_eq f hx', hf _ hy, M.Z_eq hy, M.comp _ _ _ _ hx']
    have h1 := M.periodic_X 0 t x
    rw [zero_add] at h1
    rw [h1]
  · have hx' : x ∉ closure (M.Ω (t + τ)) := by rwa [M.closure_add]
    rw [push, push, indicator_of_notMem hx, indicator_of_notMem hx']

theorem Quasi.average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space → ℝ → E} (hf : M.Quasi f) (δ : ℝ) : M.Quasi (timeAverage δ f) := by
  refine ⟨stronglyMeasurable_timeAverage hf.meas δ, fun y hy t => ?_, fun y hy t => ?_⟩
  · unfold timeAverage
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    show f y (t + τ - s) = f (M.Z τ 0 y) (t - s)
    rw [← hf.add y hy]
    congr 1
    ring
  · unfold timeAverage
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    show f y (t - τ - s) = f (M.Z (-τ) 0 y) (t - s)
    rw [← hf.sub y hy]
    congr 1
    ring

/-- The average of `F` along the paths, at a place of the body. -/
theorem push_average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Space → ℝ → E) (δ : ℝ) {x : Space} {t : ℝ} (hx : x ∈ closure (M.Ω t)) :
    M.push (timeAverage δ (M.mpull F)) x t = δ⁻¹ • ∫ s in (0 : ℝ)..δ, F (M.Z (t - s) t x) (t - s) := by
  rw [M.push_eq _ hx, timeAverage]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  show F (M.Z (t - s) 0 (M.X 0 t x)) (t - s) = F (M.Z (t - s) t x) (t - s)
  rw [M.Z_eq hx, M.Z_eq ((M.mapsTo 0 t).2.1 hx), M.comp _ _ _ _ hx]

/-- The averages along the paths of a function that is Lipschitz in space are Lipschitz in space and time, and extend to all places. -/
theorem exists_average_extension {F : Space → ℝ → ℝ} (hF : Continuous fun p : Space × ℝ => F p.1 p.2) {L : ℝ≥0} (hL : ∀ t, LipschitzWith L fun x => F x t)
    {B : ℝ} (hB : ∀ x t, |F x t| ≤ B) (hper : ∀ x t, F x (t + τ) = F x t) {δ : ℝ} (hδ : δ ≠ 0) :
    ∃ (g : Space × ℝ → ℝ) (L' : ℝ≥0), LipschitzWith L' g ∧ (∀ t, ∀ x ∈ closure (M.Ω t), g (x, t) = M.push (timeAverage δ (M.mpull F)) x t) ∧
      ∀ p : Space × ℝ, g (p.1, p.2 + τ) = g p := by
  obtain ⟨C, hC⟩ := M.bounded_u
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  obtain ⟨A, hA0, hA⟩ := M.space_lip |δ|
  have hFm := M.measurable_mpull hF.measurable
  have hQ := M.quasi_mpull hF.measurable hper
  have hδ' : 0 < |δ| := abs_pos.2 hδ
  have hZm : ∀ t x, Measurable fun s => F (M.Z (t - s) t x) (t - s) := fun t x =>
    hF.measurable.comp ((M.measurable_Z.comp ((measurable_const.sub measurable_id).prodMk (measurable_const.prodMk measurable_const))).prodMk (measurable_const.sub measurable_id))
  have hZi : ∀ t x, IntervalIntegrable (fun s => F (M.Z (t - s) t x) (t - s)) volume 0 δ := fun t x =>
    (intervalIntegrable_const (c := B)).mono_fun (hZm t x).aestronglyMeasurable (ae_of_all _ fun σ => (hB _ _).trans (le_abs_self B))
  -- the same time
  have h1 : ∀ t, ∀ x ∈ closure (M.Ω t), ∀ x' ∈ closure (M.Ω t),
      |M.push (timeAverage δ (M.mpull F)) x t - M.push (timeAverage δ (M.mpull F)) x' t| ≤ L * A * ‖x - x'‖ := by
    intro t x hx x' hx'
    rw [M.push_average F δ hx, M.push_average F δ hx', ← smul_sub, ← intervalIntegral.integral_sub (hZi t x) (hZi t x'), smul_eq_mul, abs_mul, abs_inv]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := δ) (f := fun s => F (M.Z (t - s) t x) (t - s) - F (M.Z (t - s) t x') (t - s))
      (C := L * A * ‖x - x'‖) fun s hs => ?_
    · rw [sub_zero, Real.norm_eq_abs] at h
      calc |δ|⁻¹ * |∫ s in (0 : ℝ)..δ, (F (M.Z (t - s) t x) (t - s) - F (M.Z (t - s) t x') (t - s))| ≤ |δ|⁻¹ * (L * A * ‖x - x'‖ * |δ|) := by gcongr
        _ = L * A * ‖x - x'‖ := by field_simp
    · have hs' : |(t - s) - t| ≤ |δ| := by
        have := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)
        rw [show t - s - t = -s by ring, abs_neg]
        simpa using this
      have h2 := (hL (t - s)).dist_le_mul (M.Z (t - s) t x) (M.Z (t - s) t x')
      rw [dist_eq_norm, dist_eq_norm, M.Z_eq hx, M.Z_eq hx'] at h2
      rw [M.Z_eq hx, M.Z_eq hx', mul_assoc]
      exact h2.trans (mul_le_mul_of_nonneg_left (hA _ _ hs' x hx x' hx').1 L.coe_nonneg)
  -- the same particle
  have h2 : ∀ y a b, |timeAverage δ (M.mpull F) y b - timeAverage δ (M.mpull F) y a| ≤ 2 * B * |δ|⁻¹ * |b - a| := by
    intro y a b
    have hm : Measurable (M.mpull F y) := hFm.comp (measurable_const.prodMk measurable_id)
    unfold timeAverage
    rw [average_sub hm (fun t => hB _ _) δ a b]
    show ‖∫ σ in a..b, δ⁻¹ * (M.mpull F y σ - M.mpull F y (σ - δ))‖ ≤ 2 * B * |δ|⁻¹ * |b - a|
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ _ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (abs_nonneg _))
    refine (abs_sub _ _).trans ?_
    have h3 := hB (M.Z σ 0 y) σ
    have h4 := hB (M.Z (σ - δ) 0 y) (σ - δ)
    show |F (M.Z σ 0 y) σ| + |F (M.Z (σ - δ) 0 y) (σ - δ)| ≤ 2 * B
    linarith
  have hL'0 : 0 ≤ L * A * (1 + C) + 2 * B * |δ|⁻¹ := by positivity
  obtain ⟨L', hL'⟩ : ∃ L' : ℝ≥0, (L' : ℝ) = L * A * (1 + C) + 2 * B * |δ|⁻¹ := ⟨⟨_, hL'0⟩, rfl⟩
  have hLip : LipschitzOnWith L' (fun p : Space × ℝ => M.push (timeAverage δ (M.mpull F)) p.1 p.2) {p | p.1 ∈ closure (M.Ω p.2)} := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro ⟨x, t⟩ hx ⟨x', t'⟩ hx'
    replace hx : x ∈ closure (M.Ω t) := hx
    replace hx' : x' ∈ closure (M.Ω t') := hx'
    have hx'' : M.X t t' x' ∈ closure (M.Ω t) := (M.mapsTo t t').2.1 hx'
    have e1 : M.push (timeAverage δ (M.mpull F)) (M.X t t' x') t = timeAverage δ (M.mpull F) (M.X 0 t' x') t := by
      rw [M.push_eq _ hx'', M.comp _ _ _ _ hx']
    have e2 : M.push (timeAverage δ (M.mpull F)) x' t' = timeAverage δ (M.mpull F) (M.X 0 t' x') t' := M.push_eq _ hx'
    have h3 := h1 t x hx _ hx''
    have h4 := h2 (M.X 0 t' x') t' t
    have h5 := M.dist_time hC hx' t' t
    rw [M.start _ _ hx'] at h5
    have h6 : ‖x - M.X t t' x'‖ ≤ ‖x - x'‖ + C * |t' - t| := by
      have e : x - M.X t t' x' = (x - x') + (x' - M.X t t' x') := by abel
      rw [e]
      exact (norm_add_le _ _).trans (by linarith)
    have hd1 : ‖x - x'‖ ≤ dist (x, t) (x', t') := by rw [← dist_eq_norm]; exact le_max_left _ _
    have hd2 : |t - t'| ≤ dist (x, t) (x', t') := by rw [← Real.dist_eq]; exact le_max_right _ _
    rw [Real.dist_eq, hL']
    show |M.push (timeAverage δ (M.mpull F)) x t - M.push (timeAverage δ (M.mpull F)) x' t'| ≤ _
    have e : M.push (timeAverage δ (M.mpull F)) x t - M.push (timeAverage δ (M.mpull F)) x' t' =
        (M.push (timeAverage δ (M.mpull F)) x t - M.push (timeAverage δ (M.mpull F)) (M.X t t' x') t) +
          (timeAverage δ (M.mpull F) (M.X 0 t' x') t - timeAverage δ (M.mpull F) (M.X 0 t' x') t') := by rw [e1, e2]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm t' t] at h6
    have hLA : 0 ≤ L * A := by positivity
    have hBδ : 0 ≤ 2 * B * |δ|⁻¹ := by positivity
    calc _ ≤ L * A * (‖x - x'‖ + C * |t - t'|) + 2 * B * |δ|⁻¹ * |t - t'| := add_le_add (h3.trans (mul_le_mul_of_nonneg_left h6 hLA)) h4
      _ ≤ L * A * (dist (x, t) (x', t') + C * dist (x, t) (x', t')) + 2 * B * |δ|⁻¹ * dist (x, t) (x', t') := by gcongr
      _ = _ := by ring
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_periodic_extension hLip τ
    (fun p => by show p.1 ∈ closure (M.Ω (p.2 + τ)) ↔ p.1 ∈ closure (M.Ω p.2); rw [M.closure_add])
    (fun p _ => M.push_periodic (hQ.average M δ).add p.1 p.2)
  exact ⟨g, L', hg1, fun t x hx => (hg2 (show (x, t) ∈ {p : Space × ℝ | p.1 ∈ closure (M.Ω p.2)} from hx)).symm, hg3⟩

end Motion

end MaterialSecondLaw
