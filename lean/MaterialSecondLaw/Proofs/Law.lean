/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.Weight
public import MaterialSecondLaw.Proofs.Chain
public import MaterialSecondLaw.Proofs.Interval

/-! # Theorem 1: the law for smooth devices -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

open scoped ContDiff

namespace MaterialSecondLaw

variable {ι : Type*} {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ}

/-! ### Auxiliary measurability, measure, and calculus lemmas -/

private lemma measurable_ite_of_continuousOn {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] {S : Set α}
    [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) {f : α → β} (hf : ContinuousOn f S) (c : β) :
    Measurable (fun x => if x ∈ S then f x else c) := by
  classical
  refine measurable_of_isOpen fun U hU => ?_
  have h1 : IsOpen ((S.restrict f) ⁻¹' U) := hU.preimage hf.restrict
  rw [isOpen_induced_iff] at h1
  rcases h1 with ⟨V, hV, hVS⟩
  have hSV : ∀ x ∈ S, f x ∈ U ↔ x ∈ V := by
    intro x hx
    have hmem : (⟨x, hx⟩ : S) ∈ Subtype.val ⁻¹' V ↔ (⟨x, hx⟩ : S) ∈ (S.restrict f) ⁻¹' U := by
      rw [hVS]
    simpa [Set.restrict] using hmem.symm
  have hpre : (fun x => if x ∈ S then f x else c) ⁻¹' U =
      (S ∩ V) ∪ (if c ∈ U then Sᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ S <;> by_cases hc : c ∈ U
    · simp [hx, hc, hSV x hx]
    · simp [hx, hc, hSV x hx]
    · simp [hx, hc]
    · simp [hx, hc]
  rw [hpre]
  refine (hS.inter hV.measurableSet).union ?_
  split_ifs
  · exact hS.compl
  · exact MeasurableSet.empty

private lemma exists_nonneg_bound_of_continuousOn {α E : Type*} [TopologicalSpace α]
    [SeminormedAddCommGroup E] {K : Set α} (hK : IsCompact K) {f : α → E}
    (hf : ContinuousOn f K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨R, hR⟩ := (hK.image_of_continuousOn hf).isBounded.subset_closedBall (0 : E)
  refine ⟨max R 0, le_max_right _ _, fun x hx => ?_⟩
  have hmem : f x ∈ Metric.closedBall (0 : E) R := hR ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact hmem.trans (le_max_left _ _)

private lemma vec_dotProduct_abs_le (v n : Vec) (hn : n ⬝ᵥ n = 1) : |v ⬝ᵥ n| ≤ 3 * ‖v‖ := by
  have hn_le : ∀ i : Fin 3, |n i| ≤ 1 := by
    intro i
    have hsq : n i ^ 2 ≤ 1 := by
      calc n i ^ 2 = n i * n i := sq (n i)
        _ ≤ ∑ j : Fin 3, n j * n j :=
          Finset.single_le_sum (f := fun j => n j * n j)
            (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
        _ = 1 := hn
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  calc |v ⬝ᵥ n| = |∑ i : Fin 3, v i * n i| := rfl
    _ ≤ ∑ i : Fin 3, |v i * n i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin 3, |v i| * |n i| := by simp [abs_mul]
    _ ≤ ∑ _i : Fin 3, ‖v‖ * 1 := Finset.sum_le_sum fun i _ =>
        mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i)
          (hn_le i) (abs_nonneg _) (norm_nonneg _)
    _ = 3 * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma isCompact_closure_Ω (s : SmoothDevice mat Tmin Tmax τ) (k : Fin s.N) :
    IsCompact (closure (s.Ω k)) :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, (s.isBounded k).closure⟩

private lemma isFiniteMeasure_Ω (s : SmoothDevice mat Tmin Tmax τ) (k : Fin s.N) :
    IsFiniteMeasure (volume.restrict (s.Ω k)) :=
  ⟨by rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono subset_closure) (isCompact_closure_Ω s k).measure_lt_top⟩

private lemma isFiniteMeasure_frontier (s : SmoothDevice mat Tmin Tmax τ) (k : Fin s.N) :
    IsFiniteMeasure (area.restrict (frontier (s.Ω k))) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact s.finite_area k⟩

private lemma isFiniteMeasure_Ioc (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_Icc (a b : ℝ) : IsFiniteMeasure (volume.restrict (Icc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_body (s : SmoothDevice mat Tmin Tmax τ) (k : Fin s.N) :
    IsFiniteMeasure (bodyMeasure (s.Ω k) τ) := by
  haveI := isFiniteMeasure_Ω s k
  haveI := isFiniteMeasure_Ioc 0 τ
  unfold bodyMeasure
  infer_instance

private lemma isFiniteMeasure_surface (s : SmoothDevice mat Tmin Tmax τ) (k : Fin s.N) :
    IsFiniteMeasure (surfaceMeasure (s.Ω k) τ) := by
  haveI := isFiniteMeasure_frontier s k
  haveI := isFiniteMeasure_Ioc 0 τ
  unfold surfaceMeasure
  infer_instance

private lemma isFiniteMeasure_finset_sum {α κ : Type*} [MeasurableSpace α] (t : Finset κ)
    (μ : κ → Measure α) (h : ∀ i ∈ t, IsFiniteMeasure (μ i)) :
    IsFiniteMeasure (∑ i ∈ t, μ i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp; infer_instance
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    haveI := h a (Finset.mem_insert_self a t)
    haveI := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    infer_instance

private lemma measureReal_add_of_finite {α : Type*} [MeasurableSpace α] (μ₁ μ₂ : Measure α)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (A : Set α) :
    (μ₁ + μ₂).real A = μ₁.real A + μ₂.real A := by
  simp only [Measure.real, Measure.add_apply]
  exact ENNReal.toReal_add (measure_ne_top μ₁ A) (measure_ne_top μ₂ A)

private lemma measureReal_finset_sum_of_finite {α κ : Type*} [MeasurableSpace α] (t : Finset κ)
    (μ : κ → Measure α) (h : ∀ i ∈ t, IsFiniteMeasure (μ i)) (A : Set α) :
    (∑ i ∈ t, μ i).real A = ∑ i ∈ t, (μ i).real A := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Measure.real]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    haveI := h a (Finset.mem_insert_self a t)
    haveI := isFiniteMeasure_finset_sum t μ fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [measureReal_add_of_finite, ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

private lemma integrable_finset_sum_measure {α κ : Type*} [MeasurableSpace α] (t : Finset κ)
    (μ : κ → Measure α) {f : α → ℝ} (hf : ∀ i ∈ t, Integrable f (μ i)) :
    Integrable f (∑ i ∈ t, μ i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add_measure
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure' {α κ : Type*} [MeasurableSpace α] (t : Finset κ)
    (μ : κ → Measure α) {f : α → ℝ} (hf : ∀ i ∈ t, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ t, μ i) = ∑ i ∈ t, ∫ x, f x ∂(μ i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hft := integrable_finset_sum_measure t μ fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add_measure hfa hft, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma measure_eq_of_measureReal_eq {μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : ∀ A : Set ℝ, MeasurableSet A → μ₁.real A = μ₂.real A) : μ₁ = μ₂ := by
  ext A hA
  have h1 : μ₁ A ≠ ⊤ := measure_ne_top μ₁ A
  have h2 : μ₂ A ≠ ⊤ := measure_ne_top μ₂ A
  exact (ENNReal.toReal_eq_toReal_iff' h1 h2).mp (h A hA)

private lemma continuous_hasDerivAt_integral {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    HasDerivAt (fun u => ∫ x in a..u, g x) (g b) b :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a b)
    (hg.stronglyMeasurableAtFilter volume (𝓝 b)) hg.continuousAt

private lemma norm_integral_le_mul_const {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : Integrable f μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖∫ x, f x ∂μ‖ ≤ μ.real univ * C := by
  calc ‖∫ x, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm f
    _ ≤ ∫ _x, C ∂μ := integral_mono_ae hf.norm (integrable_const C) h
    _ = μ.real univ * C := by simp [integral_const, smul_eq_mul]

/-! ### Step (0): Extending `Exchanges` and `no_net_current` to bounded measurable functions -/

private lemma smooth_weighted_exchanges (hτ : 0 < τ) (s : SmoothDevice mat Tmin Tmax τ)
    (Q : HeatExchange) (hQ : s.Exchanges Q) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ T ∈ Icc Tmin Tmax, |φ T| ≤ C) :
    Q.weighted φ =
      ∫ t in (0 : ℝ)..τ, ∑ k, ∫ x in frontier (s.Ω k),
        φ (s.T k x t) * -(s.q k x t ⬝ᵥ s.n k x) ∂area := by
  classical
  haveI : IsFiniteMeasure Q.heatIn := Q.finite_in
  haveI : IsFiniteMeasure Q.heatOut := Q.finite_out
  haveI : IsFiniteMeasure (volume.restrict (Ioc 0 τ)) := isFiniteMeasure_Ioc 0 τ
  let Text : Fin s.N → Space × ℝ → ℝ :=
    fun k p => if p.1 ∈ frontier (s.Ω k) then s.T k p.1 p.2 else T0
  let jext : Fin s.N → Space × ℝ → ℝ :=
    fun k p => if p.1 ∈ frontier (s.Ω k) then -(s.q k p.1 p.2 ⬝ᵥ s.n k p.1) else 0
  have hText_meas : ∀ k, Measurable (Text k) := fun k => by
    have hcont : ContinuousOn (fun p : Space × ℝ => s.T k p.1 p.2) (frontier (s.Ω k) ×ˢ univ) :=
      (s.smooth_T k).continuousOn.mono
        (prod_mono (frontier_subset_closure.trans (s.closure_subset k)) Subset.rfl)
    have hmeas_set : MeasurableSet (frontier (s.Ω k) ×ˢ (univ : Set ℝ)) :=
      isClosed_frontier.measurableSet.prod MeasurableSet.univ
    have heq : Text k = fun p => if p ∈ frontier (s.Ω k) ×ˢ (univ : Set ℝ) then s.T k p.1 p.2 else T0 := by
      ext ⟨x, t⟩; simp [Text]
    rw [heq]
    exact measurable_ite_of_continuousOn hmeas_set hcont T0
  have hjext_int : ∀ k, Integrable (jext k) (surfaceMeasure (s.Ω k) τ) := fun k => by
    haveI : IsFiniteMeasure (area.restrict (frontier (s.Ω k))) := isFiniteMeasure_frontier s k
    haveI : IsFiniteMeasure (surfaceMeasure (s.Ω k) τ) := isFiniteMeasure_surface s k
    have hq_cont : ContinuousOn (fun p : Space × ℝ => s.q k p.1 p.2) (frontier (s.Ω k) ×ˢ univ) :=
      (s.smooth_q k).continuousOn.mono
        (prod_mono (frontier_subset_closure.trans (s.closure_subset k)) Subset.rfl)
    have hqext_meas : Measurable (fun p : Space × ℝ =>
        if p ∈ frontier (s.Ω k) ×ˢ (univ : Set ℝ) then s.q k p.1 p.2 else (0 : Vec)) :=
      measurable_ite_of_continuousOn
        (isClosed_frontier.measurableSet.prod MeasurableSet.univ) hq_cont 0
    have hjext_meas : Measurable (jext k) := by
      have heq : jext k = fun p => -(∑ i : Fin 3,
          (if p ∈ frontier (s.Ω k) ×ˢ (univ : Set ℝ) then s.q k p.1 p.2 else (0 : Vec)) i *
          s.n k p.1 i) := by
        ext ⟨x, t⟩
        dsimp only [jext]
        by_cases hx : x ∈ frontier (s.Ω k) <;> simp [hx, dotProduct]
      rw [heq]
      refine (Finset.measurable_sum Finset.univ fun i _ => ?_).neg
      exact ((measurable_pi_apply i).comp hqext_meas).mul
        (((measurable_pi_apply i).comp (s.normal k).measurable).comp measurable_fst)
    have hK : IsCompact (closure (s.Ω k) ×ˢ Icc 0 τ) :=
      (isCompact_closure_Ω s k).prod isCompact_Icc
    have hq_contK : ContinuousOn (fun p : Space × ℝ => s.q k p.1 p.2) (closure (s.Ω k) ×ˢ Icc 0 τ) :=
      (s.smooth_q k).continuousOn.mono (prod_mono (s.closure_subset k) (subset_univ _))
    obtain ⟨Mq, _, hMq⟩ := exists_nonneg_bound_of_continuousOn hK hq_contK
    have hae1 : ∀ᵐ p ∂surfaceMeasure (s.Ω k) τ,
        p.1 ∈ frontier (s.Ω k) ∧ s.n k p.1 ⬝ᵥ s.n k p.1 = 1 := by
      dsimp only [surfaceMeasure]
      exact Measure.quasiMeasurePreserving_fst.ae
        ((ae_restrict_mem isClosed_frontier.measurableSet).and (s.normal k).unit)
    have hae2 : ∀ᵐ p ∂surfaceMeasure (s.Ω k) τ, p.2 ∈ Ioc 0 τ := by
      dsimp only [surfaceMeasure]
      exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    refine (integrable_const (3 * Mq)).mono' hjext_meas.aestronglyMeasurable ?_
    filter_upwards [hae1, hae2] with ⟨x, t⟩ ⟨hx, hunit⟩ ht
    have hmem : (x, t) ∈ closure (s.Ω k) ×ˢ Icc 0 τ :=
      ⟨frontier_subset_closure hx, Ioc_subset_Icc_self ht⟩
    simp only [jext, hx, ↓reduceIte, Real.norm_eq_abs, abs_neg]
    exact (vec_dotProduct_abs_le _ _ hunit).trans
      (mul_le_mul_of_nonneg_left (hMq (x, t) hmem) (by norm_num))
  let Qk : Fin s.N → HeatExchange := fun k =>
    HeatExchange.ofDensity (surfaceMeasure (s.Ω k) τ) (Text k) (jext k) (hjext_int k)
  let Pplus : Measure ℝ := ∑ k, (Qk k).heatIn
  let Pminus : Measure ℝ := ∑ k, (Qk k).heatOut
  haveI : IsFiniteMeasure Pplus := isFiniteMeasure_finset_sum Finset.univ _ fun k _ => (Qk k).finite_in
  haveI : IsFiniteMeasure Pminus := isFiniteMeasure_finset_sum Finset.univ _ fun k _ => (Qk k).finite_out
  -- Helper: compute `(Qk k).weighted ψ` as an interval integral over `0..τ`
  have hQk_weighted : ∀ (ψ : ℝ → ℝ) (hψ : Measurable ψ) (B : ℝ) (hB : ∀ T, |ψ T| ≤ B),
      (∀ k, (Qk k).weighted ψ =
        ∫ t in (0 : ℝ)..τ, ∫ x in frontier (s.Ω k),
          ψ (s.T k x t) * -(s.q k x t ⬝ᵥ s.n k x) ∂area) ∧
      (∀ k, IntervalIntegrable
        (fun t => ∫ x in frontier (s.Ω k), ψ (s.T k x t) * -(s.q k x t ⬝ᵥ s.n k x) ∂area)
        volume 0 τ) := by
    intro ψ hψ B hB
    have hprod_int : ∀ k, Integrable (fun p => ψ (Text k p) * jext k p) (surfaceMeasure (s.Ω k) τ) := by
      intro k
      haveI : IsFiniteMeasure (surfaceMeasure (s.Ω k) τ) := isFiniteMeasure_surface s k
      have hm : AEStronglyMeasurable (fun p => ψ (Text k p) * jext k p) (surfaceMeasure (s.Ω k) τ) :=
        ((hψ.comp (hText_meas k)).aestronglyMeasurable).mul (hjext_int k).aestronglyMeasurable
      refine ((hjext_int k).norm.const_mul (max B 0)).mono' hm ?_
      refine Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (jext k p)]
      exact mul_le_mul_of_nonneg_right ((hB (Text k p)).trans (le_max_left _ _)) (norm_nonneg _)
    have hcongr : ∀ k t,
        ∫ x in frontier (s.Ω k), ψ (Text k (x, t)) * jext k (x, t) ∂area =
        ∫ x in frontier (s.Ω k), ψ (s.T k x t) * -(s.q k x t ⬝ᵥ s.n k x) ∂area := by
      intro k t
      refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx => ?_
      simp [Text, jext, hx]
    constructor
    · intro k
      haveI : IsFiniteMeasure (area.restrict (frontier (s.Ω k))) := isFiniteMeasure_frontier s k
      haveI : IsFiniteMeasure (surfaceMeasure (s.Ω k) τ) := isFiniteMeasure_surface s k
      rw [HeatExchange.weighted_ofDensity (hText_meas k) (hjext_int k) hψ (fun p => hB (Text k p))]
      rw [surfaceMeasure, MeasureTheory.integral_prod_symm _ (hprod_int k)]
      rw [← intervalIntegral.integral_of_le hτ.le]
      exact intervalIntegral.integral_congr fun t _ => hcongr k t
    · intro k
      haveI : IsFiniteMeasure (area.restrict (frontier (s.Ω k))) := isFiniteMeasure_frontier s k
      have hint_ioc : Integrable
          (fun t => ∫ x in frontier (s.Ω k), ψ (Text k (x, t)) * jext k (x, t) ∂area)
          (volume.restrict (Ioc 0 τ)) :=
        (hprod_int k).integral_prod_right
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le]
      exact hint_ioc.congr (Eventually.of_forall fun t => hcongr k t)
  -- Show `Q.heatIn + Pminus = Q.heatOut + Pplus`
  have hmeas_eq : Q.heatIn + Pminus = Q.heatOut + Pplus := by
    refine measure_eq_of_measureReal_eq fun A hA => ?_
    let indA : ℝ → ℝ := A.indicator (1 : ℝ → ℝ)
    have hindA_meas : Measurable indA := (measurable_const : Measurable (1 : ℝ → ℝ)).indicator hA
    have hindA_bound : ∀ T, |indA T| ≤ 1 := fun T => by
      dsimp only [indA]; by_cases hT : T ∈ A <;> simp [hT]
    have h1 := hQk_weighted indA hindA_meas 1 hindA_bound
    have hQk_real : ∀ k, (Qk k).weighted indA = (Qk k).heatIn.real A - (Qk k).heatOut.real A := by
      intro k
      simp only [HeatExchange.weighted, indA, integral_indicator_one hA]
    have h_sum_real : Pplus.real A - Pminus.real A =
        ∫ t in (0 : ℝ)..τ, ∑ k, ∫ x in frontier (s.Ω k) ∩ {x | s.T k x t ∈ A},
          -(s.q k x t ⬝ᵥ s.n k x) ∂area := by
      dsimp only [Pplus, Pminus]
      rw [measureReal_finset_sum_of_finite Finset.univ _ (fun k _ => (Qk k).finite_in),
          measureReal_finset_sum_of_finite Finset.univ _ (fun k _ => (Qk k).finite_out),
          ← Finset.sum_sub_distrib]
      simp_rw [← hQk_real, h1.1]
      rw [← intervalIntegral.integral_finset_sum fun k _ => h1.2 k]
      refine intervalIntegral.integral_congr fun t _ => Finset.sum_congr rfl fun k _ => ?_
      have hS_meas : MeasurableSet {x : Space | Text k (x, t) ∈ A} :=
        hA.preimage ((hText_meas k).comp (measurable_id.prodMk measurable_const))
      have hfg : ∀ x ∈ frontier (s.Ω k),
          indA (s.T k x t) * -(s.q k x t ⬝ᵥ s.n k x) =
          ({x : Space | Text k (x, t) ∈ A}).indicator (fun y => -(s.q k y t ⬝ᵥ s.n k y)) x := by
        intro x hx
        by_cases hxt : s.T k x t ∈ A
        · have hx' : x ∈ {y : Space | Text k (y, t) ∈ A} := by simp [Text, hx, hxt]
          simp [indA, hxt, hx']
        · have hx' : x ∉ {y : Space | Text k (y, t) ∈ A} := by simp [Text, hx, hxt]
          simp [indA, hxt, hx']
      rw [setIntegral_congr_fun isClosed_frontier.measurableSet hfg,
          integral_indicator hS_meas, Measure.restrict_restrict hS_meas]
      have hset : {x : Space | Text k (x, t) ∈ A} ∩ frontier (s.Ω k) =
          frontier (s.Ω k) ∩ {x | s.T k x t ∈ A} := by
        ext x; by_cases hx : x ∈ frontier (s.Ω k) <;> simp [Text, hx]
      rw [hset]
    have hQ_A := hQ.2.2 A hA
    rw [measureReal_add_of_finite, measureReal_add_of_finite]
    linarith
  -- Integrate `phiExt = (Icc Tmin Tmax).indicator φ` against `hmeas_eq`
  let phiExt : ℝ → ℝ := (Icc Tmin Tmax).indicator φ
  have hphiExt_meas : Measurable phiExt := hφ.indicator measurableSet_Icc
  have hphiExt_bound : ∀ T, |phiExt T| ≤ max C 0 := fun T => by
    dsimp only [phiExt]
    by_cases hT : T ∈ Icc Tmin Tmax
    · simp only [Set.indicator_of_mem hT]
      exact (hC T hT).trans (le_max_left _ _)
    · simp [hT]
  have hint_of_fin : ∀ (μ : Measure ℝ), IsFiniteMeasure μ → Integrable phiExt μ := fun μ _ =>
    (integrable_const (max C 0)).mono' hphiExt_meas.aestronglyMeasurable
      (Eventually.of_forall fun T => by simpa [Real.norm_eq_abs] using hphiExt_bound T)
  have hQ_congr : Q.weighted φ = Q.weighted phiExt := by
    have hin : ∀ᵐ T ∂Q.heatIn, φ T = phiExt T := by
      have hm : ∀ᵐ T ∂Q.heatIn, T ∈ Icc Tmin Tmax := by rw [ae_iff]; exact hQ.1
      exact hm.mono fun T hT => by simp [phiExt, hT]
    have hout : ∀ᵐ T ∂Q.heatOut, φ T = phiExt T := by
      have hm : ∀ᵐ T ∂Q.heatOut, T ∈ Icc Tmin Tmax := by rw [ae_iff]; exact hQ.2.1
      exact hm.mono fun T hT => by simp [phiExt, hT]
    simp only [HeatExchange.weighted, integral_congr_ae hin, integral_congr_ae hout]
  have hint_eq : ∫ T, phiExt T ∂(Q.heatIn + Pminus) = ∫ T, phiExt T ∂(Q.heatOut + Pplus) := by
    rw [hmeas_eq]
  rw [integral_add_measure (hint_of_fin Q.heatIn inferInstance) (hint_of_fin Pminus inferInstance),
      integral_add_measure (hint_of_fin Q.heatOut inferInstance) (hint_of_fin Pplus inferInstance)]
      at hint_eq
  have hQ_eq_P : Q.weighted phiExt = ∫ T, phiExt T ∂Pplus - ∫ T, phiExt T ∂Pminus := by
    dsimp only [HeatExchange.weighted]; linarith
  rw [hQ_congr, hQ_eq_P]
  dsimp only [Pplus, Pminus]
  rw [integral_finset_sum_measure' Finset.univ _ (fun k _ => hint_of_fin _ (Qk k).finite_in),
      integral_finset_sum_measure' Finset.univ _ (fun k _ => hint_of_fin _ (Qk k).finite_out),
      ← Finset.sum_sub_distrib]
  have h2 := hQk_weighted phiExt hphiExt_meas (max C 0) hphiExt_bound
  have hsum : ∑ k, (∫ T, phiExt T ∂(Qk k).heatIn - ∫ T, phiExt T ∂(Qk k).heatOut) =
      ∫ t in (0 : ℝ)..τ, ∑ k, ∫ x in frontier (s.Ω k),
        phiExt (s.T k x t) * -(s.q k x t ⬝ᵥ s.n k x) ∂area := by
    simp_rw [show ∀ k, ∫ T, phiExt T ∂(Qk k).heatIn - ∫ T, phiExt T ∂(Qk k).heatOut = (Qk k).weighted phiExt
        from fun _ => rfl, h2.1]
    exact (intervalIntegral.integral_finset_sum fun k _ => h2.2 k).symm
  rw [hsum]
  refine intervalIntegral.integral_congr fun t _ => Finset.sum_congr rfl fun k _ => ?_
  refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx => ?_
  have hTm : s.T k x t ∈ Icc Tmin Tmax := s.T_mem k x (frontier_subset_closure hx) t
  simp [phiExt, hTm]

private lemma smooth_no_net_current_weighted (s : SmoothDevice mat Tmin Tmax τ)
    {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) (t : ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ T ∈ Icc Tmin Tmax, |φ T| ≤ C) :
    ∑ k, ∫ x in frontier (s.Ω k), φ (s.T k x t) * (s.J k x t ⬝ᵥ s.n k x) ∂area = 0 := by
  classical
  let Text : Fin s.N → Space → ℝ :=
    fun k x => if x ∈ frontier (s.Ω k) then s.T k x t else T0
  let jext : Fin s.N → Space → ℝ :=
    fun k x => if x ∈ frontier (s.Ω k) then s.J k x t ⬝ᵥ s.n k x else 0
  have hText_meas : ∀ k, Measurable (Text k) := fun k => by
    have hcont : ContinuousOn (fun x => s.T k x t) (frontier (s.Ω k)) :=
      ((s.smooth_T k).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx => ⟨s.closure_subset k (frontier_subset_closure hx), trivial⟩))
    exact measurable_ite_of_continuousOn isClosed_frontier.measurableSet hcont T0
  have hjext_int : ∀ k, Integrable (jext k) (area.restrict (frontier (s.Ω k))) := fun k => by
    haveI : IsFiniteMeasure (area.restrict (frontier (s.Ω k))) := isFiniteMeasure_frontier s k
    have hJ_cont : ContinuousOn (fun x => s.J k x t) (closure (s.Ω k)) :=
      (s.smooth_J k).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx => ⟨s.closure_subset k hx, trivial⟩)
    have hJext_meas : Measurable (fun x => if x ∈ frontier (s.Ω k) then s.J k x t else (0 : Vec)) :=
      measurable_ite_of_continuousOn isClosed_frontier.measurableSet
        (hJ_cont.mono frontier_subset_closure) 0
    have hjext_meas : Measurable (jext k) := by
      have heq : jext k = fun x => ∑ i : Fin 3,
          (if x ∈ frontier (s.Ω k) then s.J k x t else (0 : Vec)) i * s.n k x i := by
        ext x; dsimp only [jext]
        by_cases hx : x ∈ frontier (s.Ω k) <;> simp [hx, dotProduct]
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun i _ =>
        ((measurable_pi_apply i).comp hJext_meas).mul
          ((measurable_pi_apply i).comp (s.normal k).measurable)
    obtain ⟨MJ, _, hMJ⟩ := exists_nonneg_bound_of_continuousOn (isCompact_closure_Ω s k) hJ_cont
    refine (integrable_const (3 * MJ)).mono' hjext_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet, (s.normal k).unit] with x hx hunit
    simp only [jext, hx, ↓reduceIte, Real.norm_eq_abs]
    exact (vec_dotProduct_abs_le _ _ hunit).trans
      (mul_le_mul_of_nonneg_left (hMJ x (frontier_subset_closure hx)) (by norm_num))
  let Jk : Fin s.N → HeatExchange := fun k =>
    HeatExchange.ofDensity (area.restrict (frontier (s.Ω k))) (Text k) (jext k) (hjext_int k)
  let Rplus : Measure ℝ := ∑ k, (Jk k).heatIn
  let Rminus : Measure ℝ := ∑ k, (Jk k).heatOut
  haveI : IsFiniteMeasure Rplus := isFiniteMeasure_finset_sum Finset.univ _ fun k _ => (Jk k).finite_in
  haveI : IsFiniteMeasure Rminus := isFiniteMeasure_finset_sum Finset.univ _ fun k _ => (Jk k).finite_out
  have hR_eq : Rplus = Rminus := by
    refine measure_eq_of_measureReal_eq fun A hA => ?_
    let indA : ℝ → ℝ := A.indicator (1 : ℝ → ℝ)
    have hindA_meas : Measurable indA := (measurable_const : Measurable (1 : ℝ → ℝ)).indicator hA
    have hindA_bound : ∀ T, |indA T| ≤ 1 := fun T => by
      dsimp only [indA]; by_cases hT : T ∈ A <;> simp [hT]
    have hdiff : Rplus.real A - Rminus.real A = 0 := by
      dsimp only [Rplus, Rminus]
      rw [measureReal_finset_sum_of_finite Finset.univ _ (fun k _ => (Jk k).finite_in),
          measureReal_finset_sum_of_finite Finset.univ _ (fun k _ => (Jk k).finite_out),
          ← Finset.sum_sub_distrib]
      have hterm : ∀ k, (Jk k).heatIn.real A - (Jk k).heatOut.real A =
          ∫ x in frontier (s.Ω k) ∩ {x | s.T k x t ∈ A}, s.J k x t ⬝ᵥ s.n k x ∂area := by
        intro k
        haveI : IsFiniteMeasure (area.restrict (frontier (s.Ω k))) := isFiniteMeasure_frontier s k
        have hw : (Jk k).weighted indA = (Jk k).heatIn.real A - (Jk k).heatOut.real A := by
          simp only [HeatExchange.weighted, indA, integral_indicator_one hA]
        rw [← hw, HeatExchange.weighted_ofDensity (hText_meas k) (hjext_int k) hindA_meas
          (fun x => hindA_bound (Text k x))]
        have hS_meas : MeasurableSet {x : Space | Text k x ∈ A} := hA.preimage (hText_meas k)
        have hfg : ∀ x ∈ frontier (s.Ω k),
            indA (Text k x) * jext k x =
            ({x : Space | Text k x ∈ A}).indicator (fun y => s.J k y t ⬝ᵥ s.n k y) x := by
          intro x hx
          by_cases hxt : s.T k x t ∈ A
          · have hx' : x ∈ {y : Space | Text k y ∈ A} := by simp [Text, hx, hxt]
            simp [indA, Text, jext, hx, hxt, hx']
          · have hx' : x ∉ {y : Space | Text k y ∈ A} := by simp [Text, hx, hxt]
            simp [indA, Text, jext, hx, hxt, hx']
        rw [setIntegral_congr_fun isClosed_frontier.measurableSet hfg,
            integral_indicator hS_meas, Measure.restrict_restrict hS_meas]
        have hset : {x : Space | Text k x ∈ A} ∩ frontier (s.Ω k) =
            frontier (s.Ω k) ∩ {x | s.T k x t ∈ A} := by
          ext x; by_cases hx : x ∈ frontier (s.Ω k) <;> simp [Text, hx]
        rw [hset]
      simp_rw [hterm]
      exact s.no_net_current t A hA
    linarith
  let phiExt : ℝ → ℝ := (Icc Tmin Tmax).indicator φ
  have hphiExt_meas : Measurable phiExt := hφ.indicator measurableSet_Icc
  have hphiExt_bound : ∀ T, |phiExt T| ≤ max C 0 := fun T => by
    dsimp only [phiExt]
    by_cases hT : T ∈ Icc Tmin Tmax
    · simp only [Set.indicator_of_mem hT]
      exact (hC T hT).trans (le_max_left _ _)
    · simp [hT]
  have hint_of_fin : ∀ (μ : Measure ℝ), IsFiniteMeasure μ → Integrable phiExt μ := fun μ _ =>
    (integrable_const (max C 0)).mono' hphiExt_meas.aestronglyMeasurable
      (Eventually.of_forall fun T => by simpa [Real.norm_eq_abs] using hphiExt_bound T)
  have h0 : ∫ T, phiExt T ∂Rplus - ∫ T, phiExt T ∂Rminus = 0 := by rw [hR_eq, sub_self]
  dsimp only [Rplus, Rminus] at h0
  rw [integral_finset_sum_measure' Finset.univ _ (fun k _ => hint_of_fin _ (Jk k).finite_in),
      integral_finset_sum_measure' Finset.univ _ (fun k _ => hint_of_fin _ (Jk k).finite_out),
      ← Finset.sum_sub_distrib] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun k _ => ?_
  haveI : IsFiniteMeasure (area.restrict (frontier (s.Ω k))) := isFiniteMeasure_frontier s k
  have hw := HeatExchange.weighted_ofDensity (hText_meas k) (hjext_int k) hphiExt_meas
    (fun x => hphiExt_bound (Text k x))
  change ∫ x in frontier (s.Ω k), φ (s.T k x t) * (s.J k x t ⬝ᵥ s.n k x) ∂area = (Jk k).weighted phiExt
  rw [hw]
  refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx => ?_
  have hTm : s.T k x t ∈ Icc Tmin Tmax := s.T_mem k x (frontier_subset_closure hx) t
  simp [phiExt, Text, jext, hx, hTm]

/-! ### Step (1): Gauss-Green product rule for `W(T) F` -/

private lemma contDiffOn_T_space (s : SmoothDevice mat Tmin Tmax τ) (k : Fin s.N) (t : ℝ) :
    ContDiffOn ℝ 1 (fun x => s.T k x t) (s.U k) :=
  (s.smooth_T k).comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hx => ⟨hx, trivial⟩

private lemma contDiffOn_J_space (s : SmoothDevice mat Tmin Tmax τ) (k : Fin s.N) (t : ℝ) :
    ContDiffOn ℝ 1 (fun x => s.J k x t) (s.U k) :=
  (s.smooth_J k).comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hx => ⟨hx, trivial⟩

private lemma contDiffOn_q_space (s : SmoothDevice mat Tmin Tmax τ) (k : Fin s.N) (t : ℝ) :
    ContDiffOn ℝ 1 (fun x => s.q k x t) (s.U k) :=
  (s.smooth_q k).comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hx => ⟨hx, trivial⟩

private lemma gauss_green_smul {Ω U : Set Space} {n : Space → Vec} (hn : IsOutwardNormal Ω n)
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {W : ℝ → ℝ} (hW : ContDiff ℝ 1 W)
    {T : Space → ℝ} (hT : ContDiffOn ℝ 1 T U)
    {F : Space → Vec} (hF : ContDiffOn ℝ 1 F U) :
    ∫ x in frontier Ω, W (T x) * (F x ⬝ᵥ n x) ∂area =
      ∫ x in Ω, (W (T x) * divergence F x + deriv W (T x) * (grad T x ⬝ᵥ F x)) := by
  have hG : ContDiffOn ℝ 1 (fun x => W (T x) • F x) U := (hW.comp_contDiffOn hT).smul hF
  have hgg := hn.gauss_green U (fun x => W (T x) • F x) hU hsub hG
  have h_bdry : ∫ x in frontier Ω, W (T x) * (F x ⬝ᵥ n x) ∂area =
      ∫ x in frontier Ω, (W (T x) • F x) ⬝ᵥ n x ∂area := by
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x _ => ?_
    rw [smul_dotProduct, smul_eq_mul]
  rw [h_bdry, ← hgg]
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
  have hxU : x ∈ U := hsub (subset_closure hx)
  have hW' : HasDerivAt W (deriv W (T x)) (T x) := (hW.differentiable (by simp) (T x)).hasDerivAt
  have hT' : HasFDerivAt T (fderiv ℝ T x) x :=
    ((hT.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hxU)).hasFDerivAt
  have hF' : HasFDerivAt F (fderiv ℝ F x) x :=
    ((hF.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hxU)).hasFDerivAt
  have hWT' := hW'.comp_hasFDerivAt x hT'
  have hG_fd : fderiv ℝ (fun y => W (T y) • F y) x = _ := (hWT'.smul hF').fderiv
  rw [hG_fd]
  simp only [Function.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib]
  simp only [divergence, grad, dotProduct, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

/-! ### Partial derivatives, joint continuity, and body integrability -/

private lemma hasFDerivAt_T_space (s : SmoothDevice mat Tmin Tmax τ) (k : Fin s.N) {x : Space}
    (hx : x ∈ s.U k) (t : ℝ) :
    HasFDerivAt (fun y => s.T k y t)
      ((fderiv ℝ (fun p : Space × ℝ => s.T k p.1 p.2) (x, t)).comp
        ((ContinuousLinearMap.id ℝ Space).prod (0 : Space →L[ℝ] ℝ))) x := by
  have hopen : IsOpen (s.U k ×ˢ (univ : Set ℝ)) := (s.isOpen_U k).prod isOpen_univ
  have hdiff : DifferentiableAt ℝ (fun p : Space × ℝ => s.T k p.1 p.2) (x, t) :=
    ((s.smooth_T k).differentiableOn (by simp)).differentiableAt (hopen.mem_nhds ⟨hx, trivial⟩)
  exact hdiff.hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x))

private lemma hasDerivAt_T_time (s : SmoothDevice mat Tmin Tmax τ) (k : Fin s.N) {x : Space}
    (hx : x ∈ s.U k) (t : ℝ) :
    HasDerivAt (fun u => s.T k x u)
      (fderiv ℝ (fun p : Space × ℝ => s.T k p.1 p.2) (x, t) (0, 1)) t := by
  have hopen : IsOpen (s.U k ×ˢ (univ : Set ℝ)) := (s.isOpen_U k).prod isOpen_univ
  have hdiff : DifferentiableAt ℝ (fun p : Space × ℝ => s.T k p.1 p.2) (x, t) :=
    ((s.smooth_T k).differentiableOn (by simp)).differentiableAt (hopen.mem_nhds ⟨hx, trivial⟩)
  exact hdiff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))

private lemma hasDerivAt_h_temp (s : SmoothDevice mat Tmin Tmax τ) (k : Fin s.N) {x : Space}
    (hx : x ∈ s.U k) {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun u => s.h k x u)
      (fderiv ℝ (fun p : Space × ℝ => s.h k p.1 p.2) (x, σ) (0, 1)) σ := by
  have hopen : IsOpen (s.U k ×ˢ Ioi (0 : ℝ)) := (s.isOpen_U k).prod isOpen_Ioi
  have hdiff : DifferentiableAt ℝ (fun p : Space × ℝ => s.h k p.1 p.2) (x, σ) :=
    ((s.smooth_h k).differentiableOn (by simp)).differentiableAt (hopen.mem_nhds ⟨hx, hσ⟩)
  exact hdiff.hasFDerivAt.comp_hasDerivAt σ ((hasDerivAt_const σ x).prodMk (hasDerivAt_id σ))

private lemma deriv_hT_eq (hpos : 0 < Tmin) (s : SmoothDevice mat Tmin Tmax τ) (k : Fin s.N)
    {x : Space} (hx : x ∈ closure (s.Ω k)) (t : ℝ) :
    deriv (fun u => s.h k x (s.T k x u)) t =
      fderiv ℝ (fun p : Space × ℝ => s.h k p.1 p.2) (x, s.T k x t) (0, 1) *
      fderiv ℝ (fun p : Space × ℝ => s.T k p.1 p.2) (x, t) (0, 1) := by
  have hxU : x ∈ s.U k := s.closure_subset k hx
  have hTpos : 0 < s.T k x t := hpos.trans_le (s.T_mem k x hx t).1
  exact ((hasDerivAt_h_temp s k hxU hTpos).comp t (hasDerivAt_T_time s k hxU t)).deriv

private lemma continuousOn_grad_T (s : SmoothDevice mat Tmin Tmax τ) (k : Fin s.N) :
    ContinuousOn (fun p : Space × ℝ => grad (fun y => s.T k y p.2) p.1) (s.U k ×ˢ univ) := by
  have hopen : IsOpen (s.U k ×ˢ (univ : Set ℝ)) := (s.isOpen_U k).prod isOpen_univ
  have hfderiv : ContinuousOn (fderiv ℝ (fun p : Space × ℝ => s.T k p.1 p.2)) (s.U k ×ˢ univ) :=
    (s.smooth_T k).continuousOn_fderiv_of_isOpen hopen le_rfl
  refine continuousOn_pi.mpr fun i => ?_
  refine (hfderiv.clm_apply
    (continuousOn_const (c := (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))))).congr ?_
  rintro ⟨x, t⟩ ⟨hx, _⟩
  simp [grad, (hasFDerivAt_T_space s k hx t).fderiv]

private lemma continuousOn_deriv_hT (hpos : 0 < Tmin) (s : SmoothDevice mat Tmin Tmax τ)
    (k : Fin s.N) :
    ContinuousOn (fun p : Space × ℝ => deriv (fun u => s.h k p.1 (s.T k p.1 u)) p.2)
      (closure (s.Ω k) ×ˢ univ) := by
  have hopenT : IsOpen (s.U k ×ˢ (univ : Set ℝ)) := (s.isOpen_U k).prod isOpen_univ
  have hopenH : IsOpen (s.U k ×ˢ Ioi (0 : ℝ)) := (s.isOpen_U k).prod isOpen_Ioi
  have hfT : ContinuousOn (fderiv ℝ (fun p : Space × ℝ => s.T k p.1 p.2)) (s.U k ×ˢ univ) :=
    (s.smooth_T k).continuousOn_fderiv_of_isOpen hopenT le_rfl
  have hfH : ContinuousOn (fderiv ℝ (fun p : Space × ℝ => s.h k p.1 p.2)) (s.U k ×ˢ Ioi 0) :=
    (s.smooth_h k).continuousOn_fderiv_of_isOpen hopenH le_rfl
  have hmap : ContinuousOn (fun p : Space × ℝ => (p.1, s.T k p.1 p.2))
      (closure (s.Ω k) ×ˢ univ) :=
    continuousOn_fst.prodMk
      ((s.smooth_T k).continuousOn.mono (prod_mono (s.closure_subset k) Subset.rfl))
  have hmap_in : MapsTo (fun p : Space × ℝ => (p.1, s.T k p.1 p.2))
      (closure (s.Ω k) ×ˢ univ) (s.U k ×ˢ Ioi 0) := fun ⟨x, t⟩ ⟨hx, _⟩ =>
    ⟨s.closure_subset k hx, hpos.trans_le (s.T_mem k x hx t).1⟩
  have h1 : ContinuousOn
      (fun p : Space × ℝ => fderiv ℝ (fun q : Space × ℝ => s.h k q.1 q.2) (p.1, s.T k p.1 p.2) (0, 1))
      (closure (s.Ω k) ×ˢ univ) :=
    (hfH.comp hmap hmap_in).clm_apply continuousOn_const
  have h2 : ContinuousOn
      (fun p : Space × ℝ => fderiv ℝ (fun q : Space × ℝ => s.T k q.1 q.2) p (0, 1))
      (closure (s.Ω k) ×ˢ univ) :=
    (hfT.mono (prod_mono (s.closure_subset k) Subset.rfl)).clm_apply continuousOn_const
  refine (h1.mul h2).congr ?_
  rintro ⟨x, t⟩ ⟨hx, _⟩
  exact deriv_hT_eq hpos s k hx t

private lemma integrable_body_of_continuousOn (s : SmoothDevice mat Tmin Tmax τ) (k : Fin s.N)
    {f : Space × ℝ → ℝ} (hf : ContinuousOn f (closure (s.Ω k) ×ˢ Icc 0 τ)) :
    Integrable f (bodyMeasure (s.Ω k) τ) := by
  classical
  haveI : IsFiniteMeasure (volume.restrict (s.Ω k)) := isFiniteMeasure_Ω s k
  haveI : IsFiniteMeasure (volume.restrict (Ioc 0 τ)) := isFiniteMeasure_Ioc 0 τ
  haveI : IsFiniteMeasure (bodyMeasure (s.Ω k) τ) := isFiniteMeasure_body s k
  have hK : IsCompact (closure (s.Ω k) ×ˢ Icc 0 τ) := (isCompact_closure_Ω s k).prod isCompact_Icc
  obtain ⟨C, _, hC⟩ := exists_nonneg_bound_of_continuousOn hK hf
  have hS_meas : MeasurableSet (closure (s.Ω k) ×ˢ Icc 0 τ) :=
    isClosed_closure.measurableSet.prod measurableSet_Icc
  let fext : Space × ℝ → ℝ := fun p => if p ∈ closure (s.Ω k) ×ˢ Icc 0 τ then f p else 0
  have hfext_meas : Measurable fext := measurable_ite_of_continuousOn hS_meas hf 0
  have hae_mem : ∀ᵐ p ∂bodyMeasure (s.Ω k) τ, p ∈ closure (s.Ω k) ×ˢ Icc 0 τ := by
    have h1 : ∀ᵐ p ∂bodyMeasure (s.Ω k) τ, p.1 ∈ s.Ω k := by
      dsimp only [bodyMeasure]
      exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (s.isOpen k).measurableSet)
    have h2 : ∀ᵐ p ∂bodyMeasure (s.Ω k) τ, p.2 ∈ Ioc 0 τ := by
      dsimp only [bodyMeasure]
      exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h1, h2] with ⟨x, t⟩ hx ht
    exact ⟨subset_closure hx, Ioc_subset_Icc_self ht⟩
  have hf_aem : AEStronglyMeasurable f (bodyMeasure (s.Ω k) τ) :=
    hfext_meas.aestronglyMeasurable.congr (hae_mem.mono fun p hp => by
      dsimp only [fext]; exact if_pos hp)
  exact (integrable_const C).mono' hf_aem (hae_mem.mono fun p hp => hC p hp)

private lemma integrable_Ω_of_continuousOn (s : SmoothDevice mat Tmin Tmax τ) (k : Fin s.N)
    {f : Space → ℝ} (hf : ContinuousOn f (closure (s.Ω k))) :
    Integrable f (volume.restrict (s.Ω k)) := by
  classical
  haveI : IsFiniteMeasure (volume.restrict (s.Ω k)) := isFiniteMeasure_Ω s k
  obtain ⟨C, _, hC⟩ := exists_nonneg_bound_of_continuousOn (isCompact_closure_Ω s k) hf
  let fext : Space → ℝ := fun x => if x ∈ closure (s.Ω k) then f x else 0
  have hfext_meas : Measurable fext := measurable_ite_of_continuousOn isClosed_closure.measurableSet hf 0
  have hae : ∀ᵐ x ∂volume.restrict (s.Ω k), x ∈ closure (s.Ω k) :=
    (ae_restrict_mem (s.isOpen k).measurableSet).mono fun _ hx => subset_closure hx
  have hf_aem : AEStronglyMeasurable f (volume.restrict (s.Ω k)) :=
    hfext_meas.aestronglyMeasurable.congr (hae.mono fun x hx => by simp [fext, hx])
  exact (integrable_const C).mono' hf_aem (hae.mono fun x hx => hC x hx)

/-! ### Step (2): Periodicity kills the stored-energy time derivative -/

private lemma integral_W_mul_deriv_h_eq_zero (hpos : 0 < Tmin) (hτ : 0 < τ)
    (s : SmoothDevice mat Tmin Tmax τ) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax)
    {W : ℝ → ℝ} (hW : Continuous W) (k : Fin s.N) :
    ∫ t in (0 : ℝ)..τ, ∫ x in s.Ω k, W (s.T k x t) * deriv (fun u => s.h k x (s.T k x u)) t = 0 := by
  haveI : IsFiniteMeasure (volume.restrict (s.Ω k)) := isFiniteMeasure_Ω s k
  haveI : IsFiniteMeasure (volume.restrict (Ioc 0 τ)) := isFiniteMeasure_Ioc 0 τ
  let F : Space × ℝ → ℝ := fun p => W (s.T k p.1 p.2) * deriv (fun u => s.h k p.1 (s.T k p.1 u)) p.2
  have hF_cont : ContinuousOn F (closure (s.Ω k) ×ˢ Icc 0 τ) :=
    (hW.comp_continuousOn
      ((s.smooth_T k).continuousOn.mono (prod_mono (s.closure_subset k) (subset_univ _)))).mul
      ((continuousOn_deriv_hT hpos s k).mono (prod_mono Subset.rfl (subset_univ _)))
  have hF_int : Integrable F (bodyMeasure (s.Ω k) τ) := integrable_body_of_continuousOn s k hF_cont
  calc ∫ t in (0 : ℝ)..τ, ∫ x in s.Ω k, F (x, t)
      = ∫ t in Ioc 0 τ, ∫ x in s.Ω k, F (x, t) := intervalIntegral.integral_of_le hτ.le
    _ = ∫ p, F p ∂bodyMeasure (s.Ω k) τ := (MeasureTheory.integral_prod_symm F hF_int).symm
    _ = ∫ x in s.Ω k, ∫ t in Ioc 0 τ, F (x, t) := MeasureTheory.integral_prod F hF_int
    _ = ∫ x in s.Ω k, ∫ t in (0 : ℝ)..τ, F (x, t) := by
          congr 1; ext x; exact (intervalIntegral.integral_of_le hτ.le).symm
    _ = ∫ x in s.Ω k, (0 : ℝ) := by
          refine setIntegral_congr_fun (s.isOpen k).measurableSet fun x hx => ?_
          have hxcl : x ∈ closure (s.Ω k) := subset_closure hx
          have hxU : x ∈ s.U k := s.closure_subset k hxcl
          have hopenH : IsOpen (s.U k ×ˢ Ioi (0 : ℝ)) := (s.isOpen_U k).prod isOpen_Ioi
          have hfH : ContinuousOn (fderiv ℝ (fun p : Space × ℝ => s.h k p.1 p.2))
              (s.U k ×ˢ Ioi 0) :=
            (s.smooth_h k).continuousOn_fderiv_of_isOpen hopenH le_rfl
          let clamp : ℝ → ℝ := fun σ => max (Tmin / 2) σ
          have hclamp_cont : Continuous clamp := continuous_const.max continuous_id
          have hclamp_pos : ∀ σ, 0 < clamp σ := fun σ =>
            lt_of_lt_of_le (half_pos hpos) (le_max_left _ _)
          let gext : ℝ → ℝ := fun σ =>
            W σ * fderiv ℝ (fun p : Space × ℝ => s.h k p.1 p.2) (x, clamp σ) (0, 1)
          have hgext_cont : Continuous gext := by
            have h1 : Continuous (fun σ => fderiv ℝ (fun p : Space × ℝ => s.h k p.1 p.2)
                (x, clamp σ)) :=
              hfH.comp_continuous (continuous_const.prodMk hclamp_cont)
                fun σ => ⟨hxU, hclamp_pos σ⟩
            exact hW.mul (h1.clm_apply continuous_const)
          let Hext : ℝ → ℝ := fun y => ∫ σ in T0..y, gext σ
          have hderiv_H : ∀ t ∈ uIcc (0 : ℝ) τ, HasDerivAt (fun u => Hext (s.T k x u)) (F (x, t)) t := by
            intro t _
            have h1 := continuous_hasDerivAt_integral hgext_cont T0 (s.T k x t)
            have h2 := hasDerivAt_T_time s k hxU t
            have h3 := h1.comp t h2
            have hclamp_eq : clamp (s.T k x t) = s.T k x t := by
              have hle : Tmin ≤ s.T k x t := (s.T_mem k x hxcl t).1
              exact max_eq_right (by linarith)
            have hval : gext (s.T k x t) *
                fderiv ℝ (fun p : Space × ℝ => s.T k p.1 p.2) (x, t) (0, 1) = F (x, t) := by
              simp only [gext, hclamp_eq, F, deriv_hT_eq hpos s k hxcl t]
              ring
            rwa [hval] at h3
          have hF_t_cont : Continuous (fun t => F (x, t)) := by
            have h1 : Continuous (fun t => W (s.T k x t)) :=
              hW.comp ((s.smooth_T k).continuousOn.comp_continuous
                (continuous_const.prodMk continuous_id) fun _ => ⟨hxU, trivial⟩)
            have h2 : Continuous (fun t => deriv (fun u => s.h k x (s.T k x u)) t) :=
              (continuousOn_deriv_hT hpos s k).comp_continuous
                (continuous_const.prodMk continuous_id) fun _ => ⟨hxcl, trivial⟩
            exact h1.mul h2
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_H (hF_t_cont.intervalIntegrable 0 τ)]
          have hper : s.T k x τ = s.T k x 0 := by
            have := (s.periodic k x 0).1
            simpa using this
          rw [hper, sub_self]
    _ = 0 := integral_zero _ _

/-! ### Steps (3) and (4): Smooth-weight identities for heat and current -/

private lemma smooth_weight_identity (hpos : 0 < Tmin) (hτ : 0 < τ)
    (s : SmoothDevice mat Tmin Tmax τ) (Q : HeatExchange) (hQ : s.Exchanges Q)
    {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) {W : ℝ → ℝ} (hW : ContDiff ℝ 1 W) :
    Q.weighted W = -∫ t in (0 : ℝ)..τ, ∑ k, ∫ x in s.Ω k,
      (W (s.T k x t) * (s.J k x t ⬝ᵥ s.E k x t) +
        deriv W (s.T k x t) * (grad (fun y => s.T k y t) x ⬝ᵥ s.q k x t)) := by
  have hW_cont : Continuous W := hW.continuous
  have hW'_cont : Continuous (deriv W) := (contDiff_one_iff_deriv.mp hW).2
  obtain ⟨CW, _, hCW⟩ := exists_nonneg_bound_of_continuousOn isCompact_Icc hW_cont.continuousOn
  rw [smooth_weighted_exchanges hτ s Q hQ hT0 hW_cont.measurable
    (fun T hT => by simpa [Real.norm_eq_abs] using hCW T hT)]
  let A : Fin s.N → Space × ℝ → ℝ := fun k p =>
    W (s.T k p.1 p.2) * (s.J k p.1 p.2 ⬝ᵥ s.E k p.1 p.2) +
      deriv W (s.T k p.1 p.2) * (grad (fun y => s.T k y p.2) p.1 ⬝ᵥ s.q k p.1 p.2)
  let B : Fin s.N → Space × ℝ → ℝ := fun k p =>
    W (s.T k p.1 p.2) * deriv (fun u => s.h k p.1 (s.T k p.1 u)) p.2
  have hA_cont : ∀ k, ContinuousOn (A k) (closure (s.Ω k) ×ˢ Icc 0 τ) := fun k => by
    have hsub : closure (s.Ω k) ×ˢ Icc 0 τ ⊆ s.U k ×ˢ univ :=
      prod_mono (s.closure_subset k) (subset_univ _)
    have hTc := (s.smooth_T k).continuousOn.mono hsub
    have hJc := (s.smooth_J k).continuousOn.mono hsub
    have hqc := (s.smooth_q k).continuousOn.mono hsub
    have hEc := (s.cont_E k).mono hsub
    have hgc := (continuousOn_grad_T s k).mono hsub
    have hJE : ContinuousOn (fun p => s.J k p.1 p.2 ⬝ᵥ s.E k p.1 p.2) (closure (s.Ω k) ×ˢ Icc 0 τ) :=
      continuousOn_finset_sum Finset.univ fun i _ =>
        ((continuous_apply i).comp_continuousOn hJc).mul ((continuous_apply i).comp_continuousOn hEc)
    have hgq : ContinuousOn (fun p => grad (fun y => s.T k y p.2) p.1 ⬝ᵥ s.q k p.1 p.2)
        (closure (s.Ω k) ×ˢ Icc 0 τ) :=
      continuousOn_finset_sum Finset.univ fun i _ =>
        ((continuous_apply i).comp_continuousOn hgc).mul ((continuous_apply i).comp_continuousOn hqc)
    exact ((hW_cont.comp_continuousOn hTc).mul hJE).add ((hW'_cont.comp_continuousOn hTc).mul hgq)
  have hB_cont : ∀ k, ContinuousOn (B k) (closure (s.Ω k) ×ˢ Icc 0 τ) := fun k => by
    have hsub : closure (s.Ω k) ×ˢ Icc 0 τ ⊆ s.U k ×ˢ univ :=
      prod_mono (s.closure_subset k) (subset_univ _)
    exact (hW_cont.comp_continuousOn ((s.smooth_T k).continuousOn.mono hsub)).mul
      ((continuousOn_deriv_hT hpos s k).mono (prod_mono Subset.rfl (subset_univ _)))
  have hA_int_t : ∀ k, IntervalIntegrable (fun t => ∫ x in s.Ω k, A k (x, t)) volume 0 τ := fun k => by
    haveI : IsFiniteMeasure (volume.restrict (s.Ω k)) := isFiniteMeasure_Ω s k
    haveI : IsFiniteMeasure (volume.restrict (Ioc 0 τ)) := isFiniteMeasure_Ioc 0 τ
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le]
    exact (integrable_body_of_continuousOn s k (hA_cont k)).integral_prod_right
  have hB_int_t : ∀ k, IntervalIntegrable (fun t => ∫ x in s.Ω k, B k (x, t)) volume 0 τ := fun k => by
    haveI : IsFiniteMeasure (volume.restrict (s.Ω k)) := isFiniteMeasure_Ω s k
    haveI : IsFiniteMeasure (volume.restrict (Ioc 0 τ)) := isFiniteMeasure_Ioc 0 τ
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le]
    exact (integrable_body_of_continuousOn s k (hB_cont k)).integral_prod_right
  have hstep : ∀ t ∈ Icc (0 : ℝ) τ, ∀ k,
      ∫ x in frontier (s.Ω k), W (s.T k x t) * -(s.q k x t ⬝ᵥ s.n k x) ∂area =
        -((∫ x in s.Ω k, A k (x, t)) - (∫ x in s.Ω k, B k (x, t))) := by
    intro t ht k
    have hneg : ∫ x in frontier (s.Ω k), W (s.T k x t) * -(s.q k x t ⬝ᵥ s.n k x) ∂area =
        -∫ x in frontier (s.Ω k), W (s.T k x t) * (s.q k x t ⬝ᵥ s.n k x) ∂area := by
      simp_rw [mul_neg, integral_neg]
    rw [hneg, gauss_green_smul (s.normal k) (s.isOpen k) (s.isOpen_U k) (s.closure_subset k)
      hW (contDiffOn_T_space s k t) (contDiffOn_q_space s k t)]
    congr 1
    have hA_x : Integrable (fun x => A k (x, t)) (volume.restrict (s.Ω k)) :=
      integrable_Ω_of_continuousOn s k
        ((hA_cont k).comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, ht⟩)
    have hB_x : Integrable (fun x => B k (x, t)) (volume.restrict (s.Ω k)) :=
      integrable_Ω_of_continuousOn s k
        ((hB_cont k).comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, ht⟩)
    rw [← integral_sub hA_x hB_x]
    refine setIntegral_congr_fun (s.isOpen k).measurableSet fun x hx => ?_
    have he := s.energy k x hx t
    dsimp only [A, B]
    have hdiv : divergence (fun y => s.q k y t) x =
        s.J k x t ⬝ᵥ s.E k x t - deriv (fun u => s.h k x (s.T k x u)) t := by linarith
    rw [hdiv]; ring
  have hcongr_t : ∫ t in (0 : ℝ)..τ, ∑ k,
        ∫ x in frontier (s.Ω k), W (s.T k x t) * -(s.q k x t ⬝ᵥ s.n k x) ∂area =
      ∫ t in (0 : ℝ)..τ, ∑ k, -((∫ x in s.Ω k, A k (x, t)) - (∫ x in s.Ω k, B k (x, t))) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hτ.le] at ht
    exact Finset.sum_congr rfl fun k _ => hstep t ht k
  rw [hcongr_t]
  simp_rw [Finset.sum_neg_distrib, intervalIntegral.integral_neg]
  congr 1
  rw [intervalIntegral.integral_finset_sum fun k _ => (hA_int_t k).sub (hB_int_t k)]
  have hsub_zero : ∀ k,
      ∫ t in (0 : ℝ)..τ, ((∫ x in s.Ω k, A k (x, t)) - (∫ x in s.Ω k, B k (x, t))) =
      ∫ t in (0 : ℝ)..τ, ∫ x in s.Ω k, A k (x, t) := by
    intro k
    rw [intervalIntegral.integral_sub (hA_int_t k) (hB_int_t k),
        integral_W_mul_deriv_h_eq_zero hpos hτ s hT0 hW_cont k, sub_zero]
  simp_rw [hsub_zero]
  exact (intervalIntegral.integral_finset_sum fun k _ => hA_int_t k).symm

private lemma smooth_current_identity (s : SmoothDevice mat Tmin Tmax τ)
    {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V) (t : ℝ) :
    ∑ k, ∫ x in s.Ω k, deriv V (s.T k x t) * (grad (fun y => s.T k y t) x ⬝ᵥ s.J k x t) = 0 := by
  obtain ⟨CV, _, hCV⟩ := exists_nonneg_bound_of_continuousOn isCompact_Icc hV.continuous.continuousOn
  have h0 := smooth_no_net_current_weighted s hT0 t hV.continuous.measurable
    (fun T hT => by simpa [Real.norm_eq_abs] using hCV T hT)
  rw [← h0]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [gauss_green_smul (s.normal k) (s.isOpen k) (s.isOpen_U k) (s.closure_subset k)
    hV (contDiffOn_T_space s k t) (contDiffOn_J_space s k t)]
  refine setIntegral_congr_fun (s.isOpen k).measurableSet fun x hx => ?_
  rw [s.charge k x hx t, mul_zero, zero_add]

/-! ### Step (5a): `s.T k · t` belongs to `H¹(Ω_k)` with weak gradient `grad` -/

private lemma memH1_T (s : SmoothDevice mat Tmin Tmax τ) (k : Fin s.N) (t : ℝ) :
    MemH1 (s.Ω k) (fun x => s.T k x t) (fun x => grad (fun y => s.T k y t) x) := by
  classical
  haveI : IsFiniteMeasure (volume.restrict (s.Ω k)) := isFiniteMeasure_Ω s k
  have hT_cont : ContinuousOn (fun x => s.T k x t) (closure (s.Ω k)) :=
    (contDiffOn_T_space s k t).continuousOn.mono (s.closure_subset k)
  have hG_cont : ContinuousOn (fun x => grad (fun y => s.T k y t) x) (closure (s.Ω k)) :=
    (continuousOn_grad_T s k).comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx => ⟨s.closure_subset k hx, trivial⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, hC0, hC⟩ := exists_nonneg_bound_of_continuousOn (isCompact_closure_Ω s k) hT_cont
    have hae : ∀ᵐ x ∂volume.restrict (s.Ω k), x ∈ closure (s.Ω k) :=
      (ae_restrict_mem (s.isOpen k).measurableSet).mono fun _ hx => subset_closure hx
    have haem : AEStronglyMeasurable (fun x => s.T k x t) (volume.restrict (s.Ω k)) :=
      (integrable_Ω_of_continuousOn s k hT_cont).aestronglyMeasurable
    exact (memLp_const C).mono haem (hae.mono fun x hx => by
      simpa [Real.norm_of_nonneg hC0] using hC x hx)
  · obtain ⟨C, hC0, hC⟩ := exists_nonneg_bound_of_continuousOn (isCompact_closure_Ω s k) hG_cont
    have hae : ∀ᵐ x ∂volume.restrict (s.Ω k), x ∈ closure (s.Ω k) :=
      (ae_restrict_mem (s.isOpen k).measurableSet).mono fun _ hx => subset_closure hx
    let Gext : Space → Vec := fun x => if x ∈ closure (s.Ω k) then grad (fun y => s.T k y t) x else 0
    have hGext_meas : Measurable Gext :=
      measurable_ite_of_continuousOn isClosed_closure.measurableSet hG_cont 0
    have haem : AEStronglyMeasurable (fun x => grad (fun y => s.T k y t) x)
        (volume.restrict (s.Ω k)) :=
      hGext_meas.aestronglyMeasurable.congr (hae.mono fun x hx => by simp [Gext, hx])
    exact (memLp_const C).mono haem (hae.mono fun x hx => by
      simpa [Real.norm_of_nonneg hC0] using hC x hx)
  · intro φ hφ _hsupp htsupp i
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
    let ei : Vec := Pi.single i (1 : ℝ)
    let F : Space → Vec := fun x => (φ x * s.T k x t) • ei
    have hF : ContDiffOn ℝ 1 F (s.U k) :=
      (hφ1.contDiffOn.mul (contDiffOn_T_space s k t)).smul contDiffOn_const
    have hgg := (s.normal k).gauss_green (s.U k) F (s.isOpen_U k) (s.closure_subset k) hF
    have hbdry : ∫ x in frontier (s.Ω k), F x ⬝ᵥ s.n k x ∂area = 0 := by
      have hzero : ∀ x ∈ frontier (s.Ω k), F x ⬝ᵥ s.n k x = 0 := by
        intro x hx
        have hnotΩ : x ∉ s.Ω k := by
          rw [(s.isOpen k).frontier_eq] at hx; exact hx.2
        have hφ0 : φ x = 0 := by
          by_contra hne
          exact hnotΩ (htsupp (subset_tsupport φ hne))
        simp [F, hφ0]
      rw [setIntegral_congr_fun isClosed_frontier.measurableSet hzero, integral_zero]
    rw [hbdry] at hgg
    have hdiv : ∀ x ∈ s.Ω k,
        ∑ j : Fin 3, fderiv ℝ F x (EuclideanSpace.single j 1) j =
          s.T k x t * fderiv ℝ φ x (EuclideanSpace.single i 1) +
            grad (fun y => s.T k y t) x i * φ x := by
      intro x hx
      have hxU : x ∈ s.U k := s.closure_subset k (subset_closure hx)
      have hφ' : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ1.differentiable (by simp) x).hasFDerivAt
      have hT' : HasFDerivAt (fun y => s.T k y t) (fderiv ℝ (fun y => s.T k y t) x) x :=
        (((contDiffOn_T_space s k t).differentiableOn (by simp)).differentiableAt
          ((s.isOpen_U k).mem_nhds hxU)).hasFDerivAt
      have hF_fd : fderiv ℝ F x = _ :=
        ((hφ'.mul hT').smul (hasFDerivAt_const (𝕜 := ℝ) ei x)).fderiv
      rw [hF_fd]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.zero_apply,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.mul_apply,
        smul_eq_mul, smul_zero, mul_zero, zero_add]
      rw [Finset.sum_eq_single i]
      · simp [ei, grad]; ring
      · intro j _ hji; simp [ei, Pi.single_eq_of_ne hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [setIntegral_congr_fun (s.isOpen k).measurableSet hdiv] at hgg
    have hint1 : Integrable (fun x => s.T k x t * fderiv ℝ φ x (EuclideanSpace.single i 1))
        (volume.restrict (s.Ω k)) := by
      have hfc : ContinuousOn (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) (closure (s.Ω k)) :=
        ((hφ1.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
      exact integrable_Ω_of_continuousOn s k (hT_cont.mul hfc)
    have hint2 : Integrable (fun x => grad (fun y => s.T k y t) x i * φ x)
        (volume.restrict (s.Ω k)) :=
      integrable_Ω_of_continuousOn s k
        (((continuous_apply i).comp_continuousOn hG_cont).mul hφ1.continuous.continuousOn)
    rw [integral_add hint1 hint2] at hgg
    linarith

/-! ### Step (5b): Continuous bounded a.e.-convergent approximation via `GoodRatio.wr_deriv` -/

private lemma exists_continuous_approx (hpos : 0 < Tmin) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax)
    {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ T ∈ Icc Tmin Tmax, |f T| ≤ M) :
    ∃ (fn : ℕ → ℝ → ℝ) (N : Set ℝ), volume N = 0 ∧
      (∀ n, Continuous (fn n)) ∧
      (∀ n s, |fn n s| ≤ M) ∧
      (∀ s ∈ Icc Tmin Tmax, s ∉ N → Tendsto (fun n => fn n s) atTop (𝓝 (f s))) := by
  let hfun : ℝ → ℝ := (Icc Tmin Tmax).indicator (fun u => f u + M)
  let g : ℝ → ℝ := fun s => hfun s * s
  have hfun_bounds : ∀ s, 0 ≤ hfun s ∧ hfun s ≤ 2 * M := by
    intro s
    dsimp only [hfun]
    by_cases hs : s ∈ Icc Tmin Tmax
    · simp only [Set.indicator_of_mem hs]
      have h1 := abs_le.mp (hM s hs)
      exact ⟨by linarith, by linarith⟩
    · simp only [Set.indicator_of_notMem hs]
      exact ⟨le_rfl, by linarith⟩
  have hfun_meas : Measurable hfun := (hf.add measurable_const).indicator measurableSet_Icc
  have hg : GoodRatio Tmin Tmax g := by
    refine ⟨hfun_meas.mul measurable_id, ⟨(2 * M) * Tmax, fun T hT => ?_⟩, fun T hT => ?_⟩
    · have hTp : 0 ≤ T := hpos.le.trans hT.1
      have h0 := hfun_bounds T
      rw [abs_mul, abs_of_nonneg h0.1, abs_of_nonneg hTp]
      exact mul_le_mul h0.2 hT.2 hTp (by linarith)
    · exact mul_nonneg (hfun_bounds T).1 (hpos.le.trans hT.1)
  have hg_div : ∀ s : ℝ, g s / s = hfun s := by
    intro s
    by_cases hs : s ∈ Icc Tmin Tmax
    · have hs0 : s ≠ 0 := (hpos.trans_le hs.1).ne'
      exact mul_div_cancel_right₀ (hfun s) hs0
    · simp [g, hfun, hs]
  let F : ℝ → ℝ := fun T => ∫ s in T0..T, hfun s
  have hF_eq : ∀ T : ℝ, -Real.log (wr g T0 T) = F T := by
    intro T
    simp only [wr, hg_div, Real.log_exp, neg_neg, F]
  have hderiv_ae : ∀ᵐ T ∂volume.restrict (Icc Tmin Tmax), HasDerivAt F (f T + M) T := by
    filter_upwards [hg.wr_deriv hpos hT0, ae_restrict_mem measurableSet_Icc] with T hD hT
    have hw_ne : wr g T0 T ≠ 0 := (wr_pos g T0 T).ne'
    have hD_log : HasDerivAt (fun x => -Real.log (wr g T0 x))
        (-(-(g T * wr g T0 T / T) / wr g T0 T)) T := (hD.log hw_ne).neg
    have hfun_eq : (fun x => -Real.log (wr g T0 x)) = F := funext hF_eq
    have hval : -(-(g T * wr g T0 T / T) / wr g T0 T) = f T + M := by
      have hT0' : T ≠ 0 := (hpos.trans_le hT.1).ne'
      have h1 : -(-(g T * wr g T0 T / T) / wr g T0 T) = g T / T := by
        field_simp [hw_ne, hT0']
      rw [h1, hg_div T]
      simp [hfun, hT]
    rwa [hfun_eq, hval] at hD_log
  have hfun_int : Integrable hfun volume := by
    haveI : IsFiniteMeasure (volume.restrict (Icc Tmin Tmax)) := isFiniteMeasure_Icc Tmin Tmax
    have hint_on : IntegrableOn (fun u => f u + M) (Icc Tmin Tmax) volume := by
      refine (integrable_const (2 * M)).mono' (hf.add measurable_const).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have h1 := abs_le.mp (hM s hs)
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    exact hint_on.integrable_indicator measurableSet_Icc
  have hF_sub : ∀ x y : ℝ, F y - F x = ∫ s in x..y, hfun s := fun x y => by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hfun_int.intervalIntegrable (a := T0) (b := x))
      (hfun_int.intervalIntegrable (a := x) (b := y))
    dsimp only [F]; linarith
  have hF_cont : Continuous F := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (2 * M + 1), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq, hF_sub x y]
    have hnorm : ‖∫ s in x..y, hfun s‖ ≤ (2 * M) * |y - x| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hfun_bounds s).1]
      exact (hfun_bounds s).2
    rw [Real.norm_eq_abs] at hnorm
    rw [Real.dist_eq] at hy
    have hpos1 : 0 < 2 * M + 1 := by linarith
    calc |∫ s in x..y, hfun s| ≤ (2 * M) * |y - x| := hnorm
      _ ≤ (2 * M + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (2 * M + 1) * (ε / (2 * M + 1)) := mul_lt_mul_of_pos_left hy hpos1
      _ = ε := mul_div_cancel₀ ε hpos1.ne'
  let fn : ℕ → ℝ → ℝ := fun n x => ((n : ℝ) + 1) * (F (x + 1 / ((n : ℝ) + 1)) - F x) - M
  let N : Set ℝ := {s | s ∈ Icc Tmin Tmax ∧ ¬ HasDerivAt F (f s + M) s}
  have hN_vol : volume N = 0 := by
    have h1 : ∀ᵐ s ∂volume, s ∈ Icc Tmin Tmax → HasDerivAt F (f s + M) s :=
      (ae_restrict_iff' measurableSet_Icc).mp hderiv_ae
    rw [ae_iff] at h1
    have hset : N = {s | ¬ (s ∈ Icc Tmin Tmax → HasDerivAt F (f s + M) s)} := by
      ext s; simp only [N, mem_setOf_eq, not_imp]
    rw [hset]; exact h1
  refine ⟨fn, N, hN_vol, ?_, ?_, ?_⟩
  · intro n
    exact (continuous_const.mul ((hF_cont.comp (continuous_id.add continuous_const)).sub hF_cont)).sub
      continuous_const
  · intro n x
    let δ : ℝ := 1 / ((n : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    have hinv : ((n : ℝ) + 1) * δ = 1 := by
      dsimp only [δ]; field_simp
    have hsub_eq : F (x + δ) - F x = ∫ s in x..(x + δ), hfun s := hF_sub x (x + δ)
    have hlow : 0 ≤ ∫ s in x..(x + δ), hfun s :=
      intervalIntegral.integral_nonneg (by linarith) fun s _ => (hfun_bounds s).1
    have hhigh : ∫ s in x..(x + δ), hfun s ≤ δ * (2 * M) := by
      calc ∫ s in x..(x + δ), hfun s
          ≤ ∫ _s in x..(x + δ), (2 * M) :=
            intervalIntegral.integral_mono_on (by linarith)
              hfun_int.intervalIntegrable intervalIntegrable_const fun s _ => (hfun_bounds s).2
        _ = δ * (2 * M) := by simp [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hn1_pos : 0 ≤ (n : ℝ) + 1 := by positivity
    have hprod_low : 0 ≤ ((n : ℝ) + 1) * (F (x + δ) - F x) := by
      rw [hsub_eq]; exact mul_nonneg hn1_pos hlow
    have hprod_high : ((n : ℝ) + 1) * (F (x + δ) - F x) ≤ 2 * M := by
      rw [hsub_eq]
      calc ((n : ℝ) + 1) * ∫ s in x..(x + δ), hfun s
          ≤ ((n : ℝ) + 1) * (δ * (2 * M)) := mul_le_mul_of_nonneg_left hhigh hn1_pos
        _ = (((n : ℝ) + 1) * δ) * (2 * M) := by ring
        _ = 2 * M := by rw [hinv, one_mul]
    dsimp only [fn]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro s hs hnotN
    have hDs : HasDerivAt F (f s + M) s := by
      by_contra hnot; exact hnotN ⟨hs, hnot⟩
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hDs
    have hseq : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun n => ne_of_gt (by positivity))
    have hcomp := (hslope.comp hseq).sub_const M
    rw [add_sub_cancel_right] at hcomp
    exact hcomp.congr fun n => by simp [fn, smul_eq_mul]

/-! ### Step (5c) and (6): Passing to the limit and proving Theorem 1 -/

/-- The loss formula for smooth devices, with a pair `(r, λ)` of bounded measurable functions. -/
theorem smooth_loss_formula (hpos : 0 < Tmin) (hτ : 0 < τ) (s : SmoothDevice mat Tmin Tmax τ) (Q : HeatExchange) (hQ : s.Exchanges Q) {r lam : ℝ → ℝ}
    (hr : BoundedRatio Tmin Tmax r) (hlam : Measurable lam) (hlamb : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |lam T| ≤ C) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) :
    Q.weighted (wr r T0) = -∫ t in (0 : ℝ)..τ, ∑ k, ∫ x in s.Ω k, s.loss r lam T0 k x t := by
  classical
  haveI : IsFiniteMeasure Q.heatIn := Q.finite_in
  haveI : IsFiniteMeasure Q.heatOut := Q.finite_out
  haveI : IsFiniteMeasure (volume.restrict (Ioc 0 τ)) := isFiniteMeasure_Ioc 0 τ
  have hTle : Tmin ≤ Tmax := hT0.1.trans hT0.2
  -- Approximate `ρ(T) = r(T) / T`
  obtain ⟨Cr, hCr⟩ := hr.bounded
  let Mρ : ℝ := max Cr 0 / Tmin
  have hMρ0 : 0 ≤ Mρ := div_nonneg (le_max_right _ _) hpos.le
  have hρ_bound : ∀ T ∈ Icc Tmin Tmax, |r T / T| ≤ Mρ := by
    intro T hT
    have hTp : 0 < T := hpos.trans_le hT.1
    rw [abs_div, abs_of_pos hTp]
    exact div_le_div₀ (le_max_right _ _) ((hCr T hT).trans (le_max_left _ _)) hpos hT.1
  obtain ⟨ρn, N1, hN1, hρn_cont, hρn_bound, hρn_lim⟩ :=
    exists_continuous_approx hpos hT0 (hr.measurable.div measurable_id) hMρ0 hρ_bound
  -- Approximate `wr r T0 T * lam T`
  obtain ⟨Kw, hKw⟩ := hr.wr_lipschitz hpos hT0
  obtain ⟨Clam, hClam⟩ := hlamb
  let wr0 : ℝ → ℝ := fun T => if T ∈ Icc Tmin Tmax then wr r T0 T else 0
  have hwr0_meas : Measurable wr0 :=
    measurable_ite_of_continuousOn measurableSet_Icc hKw.continuousOn 0
  obtain ⟨Bw, hwr_le⟩ : ∃ Bw : ℝ, ∀ T ∈ Icc Tmin Tmax, |wr r T0 T| ≤ Bw := isCompact_Icc.exists_bound_of_continuousOn hKw.continuousOn
  have hBw : 0 ≤ Bw := (abs_nonneg _).trans (hwr_le T0 hT0)
  let Mlw : ℝ := Bw * max Clam 0
  have hMlw0 : 0 ≤ Mlw := mul_nonneg hBw (le_max_right _ _)
  have hlw_bound : ∀ T ∈ Icc Tmin Tmax, |wr0 T * lam T| ≤ Mlw := by
    intro T hT
    simp only [wr0, hT, ↓reduceIte, abs_mul]
    exact mul_le_mul (hwr_le T hT) ((hClam T hT).trans (le_max_left _ _))
      (abs_nonneg _) hBw
  obtain ⟨lwn, N2, hN2, hlwn_cont, hlwn_bound, hlwn_lim⟩ :=
    exists_continuous_approx hpos hT0 (hwr0_meas.mul hlam) hMlw0 hlw_bound
  -- Define smooth approximations `Wn n` to `wr r T0`
  let Wn : ℕ → ℝ → ℝ := fun n u => Real.exp (-∫ z in T0..u, ρn n z)
  have hWn_deriv : ∀ n u, HasDerivAt (Wn n) (-ρn n u * Wn n u) u := by
    intro n u
    have h1 := continuous_hasDerivAt_integral (hρn_cont n) T0 u
    have h2 := h1.neg.exp
    simp only [Pi.neg_apply] at h2
    have hval : Real.exp (-∫ z in T0..u, ρn n z) * -ρn n u = -ρn n u * Wn n u := by
      dsimp only [Wn]; ring
    rwa [hval] at h2
  have hWn_smooth : ∀ n, ContDiff ℝ 1 (Wn n) := by
    intro n
    rw [contDiff_one_iff_deriv]
    have hdiff : Differentiable ℝ (Wn n) := fun u => (hWn_deriv n u).differentiableAt
    have hder : deriv (Wn n) = fun u => -ρn n u * Wn n u := funext fun u => (hWn_deriv n u).deriv
    refine ⟨hdiff, ?_⟩
    rw [hder]
    exact (hρn_cont n).neg.mul hdiff.continuous
  let MW : ℝ := Real.exp (Mρ * (Tmax - Tmin))
  have hMW0 : 0 ≤ MW := (Real.exp_pos _).le
  have hWn_bound : ∀ n, ∀ u ∈ Icc Tmin Tmax, |Wn n u| ≤ MW := by
    intro n u hu
    dsimp only [Wn, MW]
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h1 : ‖∫ z in T0..u, ρn n z‖ ≤ Mρ * |u - T0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun z _ => by
        simpa [Real.norm_eq_abs] using hρn_bound n z
    rw [Real.norm_eq_abs] at h1
    have h2 : |u - T0| ≤ Tmax - Tmin := abs_le.mpr ⟨by linarith [hu.1, hT0.2], by linarith [hu.2, hT0.1]⟩
    have h3 : -(∫ z in T0..u, ρn n z) ≤ |∫ z in T0..u, ρn n z| := neg_le_abs _
    exact h3.trans (h1.trans (mul_le_mul_of_nonneg_left h2 hMρ0))
  have hWn_lim : ∀ u ∈ Icc Tmin Tmax, Tendsto (fun n => Wn n u) atTop (𝓝 (wr r T0 u)) := by
    intro u hu
    have hint_lim : Tendsto (fun n => ∫ z in T0..u, ρn n z) atTop (𝓝 (∫ z in T0..u, r z / z)) := by
      have hIoc_lim : ∀ a b, a ∈ Icc Tmin Tmax → b ∈ Icc Tmin Tmax → a ≤ b →
          Tendsto (fun n => ∫ z in Ioc a b, ρn n z) atTop (𝓝 (∫ z in Ioc a b, r z / z)) := by
        intro a b ha hb hab
        haveI : IsFiniteMeasure (volume.restrict (Ioc a b)) := isFiniteMeasure_Ioc a b
        have hsub : Ioc a b ⊆ Icc Tmin Tmax := fun z hz => ⟨ha.1.trans hz.1.le, hz.2.trans hb.2⟩
        have hae_notN1 : ∀ᵐ z ∂volume.restrict (Ioc a b), z ∉ N1 := by
          have : ∀ᵐ z ∂volume, z ∉ N1 := by rw [ae_iff]; simpa using hN1
          exact ae_restrict_of_ae this
        refine tendsto_integral_of_dominated_convergence (fun _ => Mρ)
          (fun n => (hρn_cont n).aestronglyMeasurable) (integrable_const Mρ)
          (fun n => Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hρn_bound n z) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_notN1] with z hz hzN1
        exact hρn_lim z (hsub hz) hzN1
      rcases le_total T0 u with hle | hle
      · simp_rw [intervalIntegral.integral_of_le hle]
        exact hIoc_lim T0 u hT0 hu hle
      · simp_rw [intervalIntegral.integral_symm u T0, intervalIntegral.integral_of_le hle]
        exact (hIoc_lim u T0 hu hT0 hle).neg
    exact (Real.continuous_exp.tendsto _).comp hint_lim.neg
  -- Limit of LHS: `Q.weighted (Wn n) → Q.weighted (wr r T0)`
  have hLHS_lim : Tendsto (fun n => Q.weighted (Wn n)) atTop (𝓝 (Q.weighted (wr r T0))) := by
    have h_meas_lim : ∀ (μ : Measure ℝ), IsFiniteMeasure μ → μ (Icc Tmin Tmax)ᶜ = 0 →
        Tendsto (fun n => ∫ T, Wn n T ∂μ) atTop (𝓝 (∫ T, wr r T0 T ∂μ)) := by
      intro μ hμ hsupp
      have hmem : ∀ᵐ T ∂μ, T ∈ Icc Tmin Tmax := by rw [ae_iff]; exact hsupp
      refine tendsto_integral_of_dominated_convergence (fun _ => MW)
        (fun n => (hWn_smooth n).continuous.aestronglyMeasurable) (integrable_const MW)
        (fun n => hmem.mono fun T hT => by simpa [Real.norm_eq_abs] using hWn_bound n T hT)
        (hmem.mono fun T hT => hWn_lim T hT)
    exact (h_meas_lim Q.heatIn inferInstance hQ.1).sub
      (h_meas_lim Q.heatOut inferInstance hQ.2.1)
  -- Per-piece joint bounds on `closure (s.Ω k) ×ˢ Icc 0 τ`
  let F_JE : Fin s.N → Space × ℝ → ℝ := fun k p => s.J k p.1 p.2 ⬝ᵥ s.E k p.1 p.2
  let F_gq : Fin s.N → Space × ℝ → ℝ := fun k p => grad (fun y => s.T k y p.2) p.1 ⬝ᵥ s.q k p.1 p.2
  let F_gJ : Fin s.N → Space × ℝ → ℝ := fun k p => grad (fun y => s.T k y p.2) p.1 ⬝ᵥ s.J k p.1 p.2
  have hF_cont : ∀ k, ContinuousOn (F_JE k) (closure (s.Ω k) ×ˢ Icc 0 τ) ∧
      ContinuousOn (F_gq k) (closure (s.Ω k) ×ˢ Icc 0 τ) ∧
      ContinuousOn (F_gJ k) (closure (s.Ω k) ×ˢ Icc 0 τ) := by
    intro k
    have hsub : closure (s.Ω k) ×ˢ Icc 0 τ ⊆ s.U k ×ˢ univ :=
      prod_mono (s.closure_subset k) (subset_univ _)
    have hJc := (s.smooth_J k).continuousOn.mono hsub
    have hqc := (s.smooth_q k).continuousOn.mono hsub
    have hEc := (s.cont_E k).mono hsub
    have hgc := (continuousOn_grad_T s k).mono hsub
    refine ⟨?_, ?_, ?_⟩
    · exact continuousOn_finset_sum Finset.univ fun i _ =>
        ((continuous_apply i).comp_continuousOn hJc).mul ((continuous_apply i).comp_continuousOn hEc)
    · exact continuousOn_finset_sum Finset.univ fun i _ =>
        ((continuous_apply i).comp_continuousOn hgc).mul ((continuous_apply i).comp_continuousOn hqc)
    · exact continuousOn_finset_sum Finset.univ fun i _ =>
        ((continuous_apply i).comp_continuousOn hgc).mul ((continuous_apply i).comp_continuousOn hJc)
  -- Limit 1 on RHS: `I_n n k (x, t) → I_lim k (x, t)`
  let In : ℕ → Fin s.N → Space × ℝ → ℝ := fun n k p =>
    Wn n (s.T k p.1 p.2) * F_JE k p + (-ρn n (s.T k p.1 p.2) * Wn n (s.T k p.1 p.2)) * F_gq k p
  let Ilim : Fin s.N → Space × ℝ → ℝ := fun k p =>
    wr r T0 (s.T k p.1 p.2) * F_JE k p +
      (-(r (s.T k p.1 p.2) / s.T k p.1 p.2) * wr r T0 (s.T k p.1 p.2)) * F_gq k p
  have hIn_lim_piece : ∀ k,
      Tendsto (fun n => ∫ t in (0 : ℝ)..τ, ∫ x in s.Ω k, In n k (x, t)) atTop
        (𝓝 (∫ t in (0 : ℝ)..τ, ∫ x in s.Ω k, Ilim k (x, t))) ∧
      (∀ t ∈ Icc (0 : ℝ) τ, Integrable (fun x => Ilim k (x, t)) (volume.restrict (s.Ω k))) ∧
      IntervalIntegrable (fun t => ∫ x in s.Ω k, Ilim k (x, t)) volume 0 τ := by
    intro k
    haveI : IsFiniteMeasure (volume.restrict (s.Ω k)) := isFiniteMeasure_Ω s k
    have hK : IsCompact (closure (s.Ω k) ×ˢ Icc 0 τ) := (isCompact_closure_Ω s k).prod isCompact_Icc
    obtain ⟨M1, hM10, hM1⟩ := exists_nonneg_bound_of_continuousOn hK (hF_cont k).1
    obtain ⟨M2, hM20, hM2⟩ := exists_nonneg_bound_of_continuousOn hK (hF_cont k).2.1
    let Ck : ℝ := MW * M1 + (Mρ * MW) * M2
    have hCk0 : 0 ≤ Ck := by dsimp only [Ck]; positivity
    have hIn_cont : ∀ n, ContinuousOn (In n k) (closure (s.Ω k) ×ˢ Icc 0 τ) := fun n => by
      have hTc : ContinuousOn (fun p : Space × ℝ => s.T k p.1 p.2) (closure (s.Ω k) ×ˢ Icc 0 τ) :=
        (s.smooth_T k).continuousOn.mono (prod_mono (s.closure_subset k) (subset_univ _))
      exact (((hWn_smooth n).continuous.comp_continuousOn hTc).mul (hF_cont k).1).add
        (((((hρn_cont n).comp_continuousOn hTc).neg).mul
          ((hWn_smooth n).continuous.comp_continuousOn hTc)).mul (hF_cont k).2.1)
    have hIn_bound : ∀ n, ∀ p ∈ closure (s.Ω k) ×ˢ Icc 0 τ, ‖In n k p‖ ≤ Ck := by
      intro n ⟨x, t⟩ ⟨hx, ht⟩
      have hTm : s.T k x t ∈ Icc Tmin Tmax := s.T_mem k x hx t
      dsimp only [In, Ck]
      rw [Real.norm_eq_abs]
      calc |Wn n (s.T k x t) * F_JE k (x, t) +
              (-ρn n (s.T k x t) * Wn n (s.T k x t)) * F_gq k (x, t)|
          ≤ |Wn n (s.T k x t) * F_JE k (x, t)| +
              |(-ρn n (s.T k x t) * Wn n (s.T k x t)) * F_gq k (x, t)| := abs_add_le _ _
        _ = |Wn n (s.T k x t)| * |F_JE k (x, t)| +
              (|ρn n (s.T k x t)| * |Wn n (s.T k x t)|) * |F_gq k (x, t)| := by
                simp only [abs_mul, abs_neg]
        _ ≤ MW * M1 + (Mρ * MW) * M2 := add_le_add
              (mul_le_mul (hWn_bound n _ hTm) (by simpa [Real.norm_eq_abs] using hM1 (x, t) ⟨hx, ht⟩)
                (abs_nonneg _) hMW0)
              (mul_le_mul
                (mul_le_mul (hρn_bound n _) (hWn_bound n _ hTm) (abs_nonneg _) hMρ0)
                (by simpa [Real.norm_eq_abs] using hM2 (x, t) ⟨hx, ht⟩)
                (abs_nonneg _) (mul_nonneg hMρ0 hMW0))
    have h_x_lim : ∀ t ∈ Icc (0 : ℝ) τ,
        Tendsto (fun n => ∫ x in s.Ω k, In n k (x, t)) atTop
          (𝓝 (∫ x in s.Ω k, Ilim k (x, t))) ∧
        Integrable (fun x => Ilim k (x, t)) (volume.restrict (s.Ω k)) := by
      intro t ht
      have hT_ae : ∀ᵐ x ∂volume.restrict (s.Ω k), s.T k x t ∈ Icc Tmin Tmax :=
        (ae_restrict_mem (s.isOpen k).measurableSet).mono fun x hx => s.T_mem k x (subset_closure hx) t
      have hgrad0 : ∀ᵐ x ∂volume.restrict (s.Ω k),
          s.T k x t ∈ N1 → grad (fun y => s.T k y t) x = 0 :=
        grad_eq_zero_on_null (s.isOpen k) (s.isBounded k) (memH1_T s k t) hT_ae hN1
      have hIn_x_int : ∀ n, Integrable (fun x => In n k (x, t)) (volume.restrict (s.Ω k)) := fun n =>
        integrable_Ω_of_continuousOn s k
          ((hIn_cont n).comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, ht⟩)
      have hae_conv : ∀ᵐ x ∂volume.restrict (s.Ω k),
          Tendsto (fun n => In n k (x, t)) atTop (𝓝 (Ilim k (x, t))) := by
        filter_upwards [ae_restrict_mem (s.isOpen k).measurableSet, hgrad0] with x hx hnull
        have hTm : s.T k x t ∈ Icc Tmin Tmax := s.T_mem k x (subset_closure hx) t
        have h1 : Tendsto (fun n => Wn n (s.T k x t) * F_JE k (x, t)) atTop
            (𝓝 (wr r T0 (s.T k x t) * F_JE k (x, t))) :=
          (hWn_lim _ hTm).mul_const _
        by_cases hmemN : s.T k x t ∈ N1
        · have hg0 : F_gq k (x, t) = 0 := by simp [F_gq, hnull hmemN]
          simpa [In, Ilim, hg0] using h1
        · have h2 : Tendsto (fun n => (-ρn n (s.T k x t) * Wn n (s.T k x t)) * F_gq k (x, t)) atTop
              (𝓝 ((-(r (s.T k x t) / s.T k x t) * wr r T0 (s.T k x t)) * F_gq k (x, t))) :=
            (((hρn_lim _ hTm hmemN).neg).mul (hWn_lim _ hTm)).mul_const _
          exact h1.add h2
      have hae_bound : ∀ n, ∀ᵐ x ∂volume.restrict (s.Ω k), ‖In n k (x, t)‖ ≤ Ck := fun n =>
        (ae_restrict_mem (s.isOpen k).measurableSet).mono fun x hx =>
          hIn_bound n (x, t) ⟨subset_closure hx, ht⟩
      have hlim := tendsto_integral_of_dominated_convergence (fun _ => Ck)
        (fun n => (hIn_x_int n).aestronglyMeasurable) (integrable_const Ck) hae_bound hae_conv
      have hIlim_aem : AEStronglyMeasurable (fun x => Ilim k (x, t)) (volume.restrict (s.Ω k)) :=
        aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hIn_x_int n).aestronglyMeasurable) hae_conv
      have hIlim_bound : ∀ᵐ x ∂volume.restrict (s.Ω k), ‖Ilim k (x, t)‖ ≤ Ck := by
        filter_upwards [hae_conv, ae_restrict_mem (s.isOpen k).measurableSet] with x hcx hx
        exact le_of_tendsto hcx.norm (Eventually.of_forall fun n =>
          hIn_bound n (x, t) ⟨subset_closure hx, ht⟩)
      exact ⟨hlim, (integrable_const Ck).mono' hIlim_aem hIlim_bound⟩
    have hgn_int : ∀ n, Integrable (fun t => ∫ x in s.Ω k, In n k (x, t))
        (volume.restrict (Ioc 0 τ)) := fun n =>
      (integrable_body_of_continuousOn s k (hIn_cont n)).integral_prod_right
    let Btk : ℝ := (volume.restrict (s.Ω k)).real univ * Ck
    have hgn_bound : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 τ),
        ‖∫ x in s.Ω k, In n k (x, t)‖ ≤ Btk := by
      intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hIntx : Integrable (fun x => In n k (x, t)) (volume.restrict (s.Ω k)) :=
        integrable_Ω_of_continuousOn s k
          ((hIn_cont n).comp (continuousOn_id.prodMk continuousOn_const)
            fun x hx => ⟨hx, Ioc_subset_Icc_self ht⟩)
      exact norm_integral_le_mul_const hCk0 hIntx
        ((ae_restrict_mem (s.isOpen k).measurableSet).mono fun x hx =>
          hIn_bound n (x, t) ⟨subset_closure hx, Ioc_subset_Icc_self ht⟩)
    have hgn_conv : ∀ᵐ t ∂volume.restrict (Ioc 0 τ),
        Tendsto (fun n => ∫ x in s.Ω k, In n k (x, t)) atTop
          (𝓝 (∫ x in s.Ω k, Ilim k (x, t))) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht => (h_x_lim t (Ioc_subset_Icc_self ht)).1
    have ht_lim := tendsto_integral_of_dominated_convergence (fun _ => Btk)
      (fun n => (hgn_int n).aestronglyMeasurable) (integrable_const Btk) hgn_bound hgn_conv
    have hglim_aem : AEStronglyMeasurable (fun t => ∫ x in s.Ω k, Ilim k (x, t))
        (volume.restrict (Ioc 0 τ)) :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hgn_int n).aestronglyMeasurable) hgn_conv
    have hglim_bound : ∀ᵐ t ∂volume.restrict (Ioc 0 τ),
        ‖∫ x in s.Ω k, Ilim k (x, t)‖ ≤ Btk := by
      filter_upwards [hgn_conv, ae_restrict_mem measurableSet_Ioc] with t hct ht
      have hnt : ∀ n, ‖∫ x in s.Ω k, In n k (x, t)‖ ≤ Btk := fun n => by
        have hIntx : Integrable (fun x => In n k (x, t)) (volume.restrict (s.Ω k)) :=
          integrable_Ω_of_continuousOn s k
            ((hIn_cont n).comp (continuousOn_id.prodMk continuousOn_const)
              fun x hx => ⟨hx, Ioc_subset_Icc_self ht⟩)
        exact norm_integral_le_mul_const hCk0 hIntx
          ((ae_restrict_mem (s.isOpen k).measurableSet).mono fun x hx =>
            hIn_bound n (x, t) ⟨subset_closure hx, Ioc_subset_Icc_self ht⟩)
      exact le_of_tendsto hct.norm (Eventually.of_forall hnt)
    have hglim_int : IntervalIntegrable (fun t => ∫ x in s.Ω k, Ilim k (x, t)) volume 0 τ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le]
      exact (integrable_const Btk).mono' hglim_aem hglim_bound
    refine ⟨?_, fun t ht => (h_x_lim t ht).2, hglim_int⟩
    simpa only [intervalIntegral.integral_of_le hτ.le] using ht_lim
  -- Conclude `Q.weighted (wr r T0) = -∫ t in 0..τ, ∑ k, ∫ x in s.Ω k, Ilim k (x, t)`
  have hQ_eq_Ilim : Q.weighted (wr r T0) =
      -∫ t in (0 : ℝ)..τ, ∑ k, ∫ x in s.Ω k, Ilim k (x, t) := by
    have hRHS_lim : Tendsto
        (fun n => -∫ t in (0 : ℝ)..τ, ∑ k, ∫ x in s.Ω k, In n k (x, t)) atTop
        (𝓝 (-∫ t in (0 : ℝ)..τ, ∑ k, ∫ x in s.Ω k, Ilim k (x, t))) := by
      have hsum_lim : Tendsto
          (fun n => ∑ k, ∫ t in (0 : ℝ)..τ, ∫ x in s.Ω k, In n k (x, t)) atTop
          (𝓝 (∑ k, ∫ t in (0 : ℝ)..τ, ∫ x in s.Ω k, Ilim k (x, t))) :=
        tendsto_finset_sum Finset.univ fun k _ => (hIn_lim_piece k).1
      have hswap_n : ∀ n,
          ∑ k, ∫ t in (0 : ℝ)..τ, ∫ x in s.Ω k, In n k (x, t) =
            ∫ t in (0 : ℝ)..τ, ∑ k, ∫ x in s.Ω k, In n k (x, t) := fun n => by
        refine (intervalIntegral.integral_finset_sum fun k _ => ?_).symm
        haveI : IsFiniteMeasure (volume.restrict (s.Ω k)) := isFiniteMeasure_Ω s k
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le]
        have hTc : ContinuousOn (fun p : Space × ℝ => s.T k p.1 p.2) (closure (s.Ω k) ×ˢ Icc 0 τ) :=
          (s.smooth_T k).continuousOn.mono (prod_mono (s.closure_subset k) (subset_univ _))
        have hInc : ContinuousOn (In n k) (closure (s.Ω k) ×ˢ Icc 0 τ) :=
          (((hWn_smooth n).continuous.comp_continuousOn hTc).mul (hF_cont k).1).add
            (((((hρn_cont n).comp_continuousOn hTc).neg).mul
              ((hWn_smooth n).continuous.comp_continuousOn hTc)).mul (hF_cont k).2.1)
        exact (integrable_body_of_continuousOn s k hInc).integral_prod_right
      have hswap_lim : ∑ k, ∫ t in (0 : ℝ)..τ, ∫ x in s.Ω k, Ilim k (x, t) =
          ∫ t in (0 : ℝ)..τ, ∑ k, ∫ x in s.Ω k, Ilim k (x, t) :=
        (intervalIntegral.integral_finset_sum fun k _ => (hIn_lim_piece k).2.2).symm
      simp_rw [hswap_n, hswap_lim] at hsum_lim
      exact hsum_lim.neg
    have hseq_eq : ∀ n, Q.weighted (Wn n) = -∫ t in (0 : ℝ)..τ, ∑ k, ∫ x in s.Ω k, In n k (x, t) := by
      intro n
      rw [smooth_weight_identity hpos hτ s Q hQ hT0 (hWn_smooth n)]
      congr 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      refine setIntegral_congr_fun (s.isOpen k).measurableSet fun x _ => ?_
      simp [In, F_JE, F_gq, (hWn_deriv n (s.T k x t)).deriv]
    simp_rw [hseq_eq] at hLHS_lim
    exact tendsto_nhds_unique hLHS_lim hRHS_lim
  -- Limit 2: `∑ k, ∫ x in s.Ω k, (wr r T0 (s.T k x t) * lam (s.T k x t)) * F_gJ k (x, t) = 0`
  let Jlim : Fin s.N → Space × ℝ → ℝ := fun k p =>
    (wr r T0 (s.T k p.1 p.2) * lam (s.T k p.1 p.2)) * F_gJ k p
  have hJlim_zero : ∀ t ∈ Icc (0 : ℝ) τ,
      (∑ k, ∫ x in s.Ω k, Jlim k (x, t) = 0) ∧
      (∀ k, Integrable (fun x => Jlim k (x, t)) (volume.restrict (s.Ω k))) := by
    intro t ht
    let Vn : ℕ → ℝ → ℝ := fun n u => ∫ z in T0..u, lwn n z
    have hVn_deriv : ∀ n u, HasDerivAt (Vn n) (lwn n u) u := fun n u =>
      continuous_hasDerivAt_integral (hlwn_cont n) T0 u
    have hVn_smooth : ∀ n, ContDiff ℝ 1 (Vn n) := fun n => by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun u => (hVn_deriv n u).differentiableAt, ?_⟩
      have hder : deriv (Vn n) = lwn n := funext fun u => (hVn_deriv n u).deriv
      rw [hder]; exact hlwn_cont n
    have hpiece : ∀ k,
        Tendsto (fun n => ∫ x in s.Ω k, lwn n (s.T k x t) * F_gJ k (x, t)) atTop
          (𝓝 (∫ x in s.Ω k, Jlim k (x, t))) ∧
        Integrable (fun x => Jlim k (x, t)) (volume.restrict (s.Ω k)) := by
      intro k
      haveI : IsFiniteMeasure (volume.restrict (s.Ω k)) := isFiniteMeasure_Ω s k
      have hK : IsCompact (closure (s.Ω k) ×ˢ Icc 0 τ) := (isCompact_closure_Ω s k).prod isCompact_Icc
      obtain ⟨M3, _, hM3⟩ := exists_nonneg_bound_of_continuousOn hK (hF_cont k).2.2
      have hT_ae : ∀ᵐ x ∂volume.restrict (s.Ω k), s.T k x t ∈ Icc Tmin Tmax :=
        (ae_restrict_mem (s.isOpen k).measurableSet).mono fun x hx => s.T_mem k x (subset_closure hx) t
      have hgrad0 : ∀ᵐ x ∂volume.restrict (s.Ω k),
          s.T k x t ∈ N2 → grad (fun y => s.T k y t) x = 0 :=
        grad_eq_zero_on_null (s.isOpen k) (s.isBounded k) (memH1_T s k t) hT_ae hN2
      have hJn_int : ∀ n, Integrable (fun x => lwn n (s.T k x t) * F_gJ k (x, t))
          (volume.restrict (s.Ω k)) := fun n => by
        have hTc : ContinuousOn (fun x => s.T k x t) (closure (s.Ω k)) :=
          (contDiffOn_T_space s k t).continuousOn.mono (s.closure_subset k)
        have hFc : ContinuousOn (fun x => F_gJ k (x, t)) (closure (s.Ω k)) :=
          (hF_cont k).2.2.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, ht⟩
        exact integrable_Ω_of_continuousOn s k (((hlwn_cont n).comp_continuousOn hTc).mul hFc)
      have hJn_bound : ∀ n, ∀ x ∈ closure (s.Ω k), ‖lwn n (s.T k x t) * F_gJ k (x, t)‖ ≤ Mlw * M3 := by
        intro n x hx
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hlwn_bound n _)
          (by simpa [Real.norm_eq_abs] using hM3 (x, t) ⟨hx, ht⟩) (abs_nonneg _) hMlw0
      have hae_conv : ∀ᵐ x ∂volume.restrict (s.Ω k),
          Tendsto (fun n => lwn n (s.T k x t) * F_gJ k (x, t)) atTop (𝓝 (Jlim k (x, t))) := by
        filter_upwards [ae_restrict_mem (s.isOpen k).measurableSet, hgrad0] with x hx hnull
        have hTm : s.T k x t ∈ Icc Tmin Tmax := s.T_mem k x (subset_closure hx) t
        by_cases hmemN : s.T k x t ∈ N2
        · have hg0 : F_gJ k (x, t) = 0 := by simp [F_gJ, hnull hmemN]
          simp [Jlim, hg0]
        · have hlimlw := hlwn_lim _ hTm hmemN
          simp only [Pi.mul_apply, wr0, hTm, ↓reduceIte] at hlimlw
          exact hlimlw.mul_const _
      have hae_bound : ∀ n, ∀ᵐ x ∂volume.restrict (s.Ω k),
          ‖lwn n (s.T k x t) * F_gJ k (x, t)‖ ≤ Mlw * M3 := fun n =>
        (ae_restrict_mem (s.isOpen k).measurableSet).mono fun x hx =>
          hJn_bound n x (subset_closure hx)
      have hlim := tendsto_integral_of_dominated_convergence (fun _ => Mlw * M3)
        (fun n => (hJn_int n).aestronglyMeasurable) (integrable_const (Mlw * M3)) hae_bound hae_conv
      have hJlim_aem : AEStronglyMeasurable (fun x => Jlim k (x, t)) (volume.restrict (s.Ω k)) :=
        aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hJn_int n).aestronglyMeasurable) hae_conv
      have hJlim_bound : ∀ᵐ x ∂volume.restrict (s.Ω k), ‖Jlim k (x, t)‖ ≤ Mlw * M3 := by
        filter_upwards [hae_conv, ae_restrict_mem (s.isOpen k).measurableSet] with x hcx hx
        exact le_of_tendsto hcx.norm (Eventually.of_forall fun n =>
          hJn_bound n x (subset_closure hx))
      exact ⟨hlim, (integrable_const (Mlw * M3)).mono' hJlim_aem hJlim_bound⟩
    have hsum_lim : Tendsto
        (fun n => ∑ k, ∫ x in s.Ω k, lwn n (s.T k x t) * F_gJ k (x, t)) atTop
        (𝓝 (∑ k, ∫ x in s.Ω k, Jlim k (x, t))) :=
      tendsto_finset_sum Finset.univ fun k _ => (hpiece k).1
    have hsum_zero : ∀ n, ∑ k, ∫ x in s.Ω k, lwn n (s.T k x t) * F_gJ k (x, t) = 0 := by
      intro n
      have hci := smooth_current_identity s hT0 (hVn_smooth n) t
      have hder : ∀ k x, deriv (Vn n) (s.T k x t) = lwn n (s.T k x t) := fun k x =>
        (hVn_deriv n (s.T k x t)).deriv
      simpa only [F_gJ, hder] using hci
    simp_rw [hsum_zero] at hsum_lim
    exact ⟨tendsto_nhds_unique hsum_lim tendsto_const_nhds, fun k => (hpiece k).2⟩
  -- Step (6): Combine `Ilim - Jlim = s.loss` on `s.Ω k` for each `t ∈ Icc 0 τ`
  rw [hQ_eq_Ilim]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hτ.le] at ht
  have hloss_eq : ∀ k, ∫ x in s.Ω k, s.loss r lam T0 k x t =
      (∫ x in s.Ω k, Ilim k (x, t)) - (∫ x in s.Ω k, Jlim k (x, t)) := by
    intro k
    rw [← integral_sub ((hIn_lim_piece k).2.1 t ht) ((hJlim_zero t ht).2 k)]
    refine setIntegral_congr_fun (s.isOpen k).measurableSet fun x hx => ?_
    obtain ⟨hE, hq⟩ := s.transport k x hx t
    dsimp only [SmoothPieces.loss, Coeffs.M, Ilim, Jlim, F_JE, F_gq, F_gJ]
    rw [← hE, ← hq]
    have h1 : s.q k x t ⬝ᵥ -grad (fun y => s.T k y t) x =
        -(grad (fun y => s.T k y t) x ⬝ᵥ s.q k x t) := by
      rw [dotProduct_neg, dotProduct_comm]
    have h2 : s.J k x t ⬝ᵥ -grad (fun y => s.T k y t) x =
        -(grad (fun y => s.T k y t) x ⬝ᵥ s.J k x t) := by
      rw [dotProduct_neg, dotProduct_comm]
    rw [h1, h2]
    ring
  calc ∑ k, ∫ x in s.Ω k, Ilim k (x, t)
      = (∑ k, ∫ x in s.Ω k, Ilim k (x, t)) - (∑ k, ∫ x in s.Ω k, Jlim k (x, t)) := by
        rw [(hJlim_zero t ht).1, sub_zero]
    _ = ∑ k, ((∫ x in s.Ω k, Ilim k (x, t)) - (∫ x in s.Ω k, Jlim k (x, t))) := by
        rw [Finset.sum_sub_distrib]
    _ = ∑ k, ∫ x in s.Ω k, s.loss r lam T0 k x t :=
        Finset.sum_congr rfl fun k _ => (hloss_eq k).symm

end MaterialSecondLaw
