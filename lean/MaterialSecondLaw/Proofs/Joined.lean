/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Defs.Main

/-! # Where pieces touch, currents and heat fluxes cancel -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

namespace MaterialSecondLaw

variable {ι : Type*} {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ}

private lemma ae_iff_of_ae_eq_set {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (h : s =ᵐ[μ] t) : ∀ᵐ x ∂μ, x ∈ s ↔ x ∈ t := by
  have hst := ae_eq_set.mp h
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) (measure_union_null hst.1 hst.2)
  by_cases hs : x ∈ s
  · exact Or.inl ⟨hs, fun ht => hx ⟨fun _ => ht, fun _ => hs⟩⟩
  · by_cases ht : x ∈ t
    · exact Or.inr ⟨ht, hs⟩
    · exact False.elim (hx ⟨fun h => False.elim (hs h), fun h => False.elim (ht h)⟩)

private lemma ae_eq_set_of_ae_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (h : ∀ᵐ x ∂μ, x ∈ s ↔ x ∈ t) : s =ᵐ[μ] t := by
  filter_upwards [h] with x hx
  exact propext hx

private lemma measurableSet_inter_preimage_of_continuousOn {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : X → ℝ} {s : Set X} {A : Set ℝ}
    (hs : MeasurableSet s) (hf : ContinuousOn f s) (hA : MeasurableSet A) :
    MeasurableSet (s ∩ {x | f x ∈ A}) := by
  have hm : Measurable (s.restrict f) := (continuousOn_iff_continuous_restrict.mp hf).measurable
  have himg : MeasurableSet (((↑) : s → X) '' (s.restrict f ⁻¹' A)) :=
    (MeasurableEmbedding.subtype_coe hs).measurableSet_image' (hm hA)
  have heq : ((↑) : s → X) '' (s.restrict f ⁻¹' A) = s ∩ {x | f x ∈ A} := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, hfy, rfl⟩
      exact ⟨hy, hfy⟩
    · rintro ⟨hx, hfx⟩
      exact ⟨⟨x, hx⟩, hfx, rfl⟩
  rwa [heq] at himg

private lemma measurable_indicator_of_continuousOn {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [Zero Y] {s : Set X} {f : X → Y}
    (hs : MeasurableSet s) (hf : ContinuousOn f s) :
    Measurable (s.indicator f) := by
  intro t ht
  have h1 : MeasurableSet (s ∩ f ⁻¹' t) := by
    have hm : Measurable (s.restrict f) := (continuousOn_iff_continuous_restrict.mp hf).measurable
    have himg : MeasurableSet (((↑) : s → X) '' (s.restrict f ⁻¹' t)) :=
      (MeasurableEmbedding.subtype_coe hs).measurableSet_image' (hm ht)
    have heq : ((↑) : s → X) '' (s.restrict f ⁻¹' t) = s ∩ f ⁻¹' t := by
      ext x
      constructor
      · rintro ⟨⟨y, hy⟩, hfy, rfl⟩
        exact ⟨hy, hfy⟩
      · rintro ⟨hx, hfx⟩
        exact ⟨⟨x, hx⟩, hfx, rfl⟩
    rwa [heq] at himg
  by_cases h0 : (0 : Y) ∈ t
  · have heq : s.indicator f ⁻¹' t = (s ∩ f ⁻¹' t) ∪ sᶜ := by
      ext x
      by_cases hx : x ∈ s
      · simp [Set.indicator, hx]
      · simp [Set.indicator, hx, h0]
    rw [heq]
    exact h1.union hs.compl
  · have heq : s.indicator f ⁻¹' t = s ∩ f ⁻¹' t := by
      ext x
      by_cases hx : x ∈ s
      · simp [Set.indicator, hx]
      · simp [Set.indicator, hx, h0]
    rw [heq]
    exact h1

private lemma ofReal_max_zero (r : ℝ) : ENNReal.ofReal (max r 0) = ENNReal.ofReal r := by
  rcases le_total 0 r with hr | hr
  · rw [max_eq_left hr]
  · rw [max_eq_right hr, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hr]

private lemma integral_eq_toReal_lintegral_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) :
    ∫ x, f x ∂μ =
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal - (∫⁻ x, ENNReal.ofReal (-f x) ∂μ).toReal := by
  have hf_pos : Integrable (fun x => max (f x) 0) μ := by
    have hmeas : AEStronglyMeasurable (fun x => max (f x) 0) μ :=
      ((continuous_id (X := ℝ)).max (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))).comp_aestronglyMeasurable
        hf.aestronglyMeasurable
    refine hf.norm.mono' hmeas (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]
    · rw [max_eq_right h, abs_zero]
      exact abs_nonneg _
  have hf_neg : Integrable (fun x => max (-f x) 0) μ := by
    have hmeas : AEStronglyMeasurable (fun x => max (-f x) 0) μ :=
      ((continuous_id (X := ℝ)).max (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))).comp_aestronglyMeasurable
        hf.neg.aestronglyMeasurable
    refine hf.norm.mono' hmeas (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_right (neg_nonpos.mpr h), abs_zero]
      exact abs_nonneg _
    · rw [max_eq_left (neg_nonneg.mpr h), abs_of_nonneg (neg_nonneg.mpr h), abs_of_nonpos h]
  have hsub : ∀ x, f x = max (f x) 0 - max (-f x) 0 := by
    intro x
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  calc ∫ x, f x ∂μ
      = ∫ x, (max (f x) 0 - max (-f x) 0) ∂μ := by
        congr 1
        ext x
        exact hsub x
    _ = ∫ x, max (f x) 0 ∂μ - ∫ x, max (-f x) 0 ∂μ := integral_sub hf_pos hf_neg
    _ = (∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ).toReal -
          (∫⁻ x, ENNReal.ofReal (max (-f x) 0) ∂μ).toReal := by
        have hpos_nn : (0 : α → ℝ) ≤ᵐ[μ] fun x => max (f x) 0 :=
          Eventually.of_forall fun x => le_max_right (f x) (0 : ℝ)
        have hneg_nn : (0 : α → ℝ) ≤ᵐ[μ] fun x => max (-f x) 0 :=
          Eventually.of_forall fun x => le_max_right (-f x) (0 : ℝ)
        rw [integral_eq_lintegral_of_nonneg_ae hpos_nn hf_pos.aestronglyMeasurable,
            integral_eq_lintegral_of_nonneg_ae hneg_nn hf_neg.aestronglyMeasurable]
    _ = (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal - (∫⁻ x, ENNReal.ofReal (-f x) ∂μ).toReal := by
        simp_rw [ofReal_max_zero]

private lemma setIntegral_iUnion_fintype' {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    {μ : Measure α} {s : κ → Set α} {f : α → ℝ}
    (hm : ∀ i, MeasurableSet (s i)) (hd : Pairwise fun i j => Disjoint (s i) (s j))
    (hf : IntegrableOn f (⋃ i, s i) μ) :
    ∫ x in ⋃ i, s i, f x ∂μ = ∑ i, ∫ x in s i, f x ∂μ := by
  classical
  have h : ∀ t : Finset κ,
      ∫ x in ⋃ i ∈ t, s i, f x ∂μ = ∑ i ∈ t, ∫ x in s i, f x ∂μ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      have hemp : (⋃ i ∈ (∅ : Finset κ), s i) = ∅ := by ext x; simp
      rw [hemp, Measure.restrict_empty, integral_zero_measure, Finset.sum_empty]
    | @insert a t ha ih =>
      have hins : (⋃ i ∈ insert a t, s i) = s a ∪ ⋃ i ∈ t, s i := by ext x; simp
      rw [hins, Finset.sum_insert ha]
      have hdisj : Disjoint (s a) (⋃ i ∈ t, s i) :=
        Set.disjoint_iUnion_right.mpr fun i => Set.disjoint_iUnion_right.mpr fun hi =>
          hd (fun h => ha (h ▸ hi))
      have hmt : MeasurableSet (⋃ i ∈ t, s i) :=
        MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hm i
      rw [Measure.restrict_union hdisj hmt,
          integral_add_measure (hf.mono_set (subset_iUnion s a))
            (hf.mono_set (iUnion₂_subset fun i _ => subset_iUnion s i)),
          ih]
  have huniv : (⋃ i, s i) = ⋃ i ∈ (Finset.univ : Finset κ), s i := by ext x; simp
  rw [huniv, h Finset.univ]

private lemma abs_dotProduct_le_of_unit {u v : Vec} {C : ℝ} (hC : 0 ≤ C) (hu : ‖u‖ ≤ C)
    (hv : v ⬝ᵥ v = 1) : |u ⬝ᵥ v| ≤ 3 * C := by
  have hvi : ∀ i : Fin 3, |v i| ≤ 1 := by
    intro i
    have hsq : v i * v i ≤ 1 := by
      have hle : v i * v i ≤ ∑ j : Fin 3, v j * v j :=
        Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      exact hle.trans_eq hv
    by_contra h
    push_neg at h
    have habs : |v i| * |v i| = v i * v i := by rw [← sq, sq_abs, sq]
    nlinarith
  have hterm : ∀ i : Fin 3, |u i * v i| ≤ C := by
    intro i
    rw [abs_mul]
    have hui : |u i| ≤ C := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm u i).trans hu
    calc |u i| * |v i| ≤ C * 1 := mul_le_mul hui (hvi i) (abs_nonneg _) hC
      _ = C := mul_one C
  calc |u ⬝ᵥ v| = |∑ i : Fin 3, u i * v i| := rfl
    _ ≤ ∑ i : Fin 3, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, C := Finset.sum_le_sum fun i _ => hterm i
    _ = 3 * C := by rw [Fin.sum_univ_three]; ring

private lemma SmoothPieces.continuousOn_T (D : SmoothPieces mat Tmin Tmax τ) (k : Fin D.N) (t : ℝ) :
    ContinuousOn (fun x => D.T k x t) (closure (D.Ω k)) :=
  (D.smooth_T k).continuousOn.comp (f := fun x : Space => ((x, t) : Space × ℝ))
    (Continuous.prodMk_left t).continuousOn fun _ hx => ⟨D.closure_subset k hx, mem_univ t⟩

private lemma SmoothPieces.continuousOn_q (D : SmoothPieces mat Tmin Tmax τ) (k : Fin D.N) (t : ℝ) :
    ContinuousOn (fun x => D.q k x t) (closure (D.Ω k)) :=
  (D.smooth_q k).continuousOn.comp (f := fun x : Space => ((x, t) : Space × ℝ))
    (Continuous.prodMk_left t).continuousOn fun _ hx => ⟨D.closure_subset k hx, mem_univ t⟩

private lemma SmoothPieces.continuousOn_T_prod (D : SmoothPieces mat Tmin Tmax τ) (k : Fin D.N) :
    ContinuousOn (fun p : Space × ℝ => D.T k p.1 p.2) (frontier (D.Ω k) ×ˢ univ) :=
  (D.smooth_T k).continuousOn.mono (Set.prod_mono (frontier_subset_closure.trans (D.closure_subset k)) le_rfl)

private lemma SmoothPieces.continuousOn_q_prod (D : SmoothPieces mat Tmin Tmax τ) (k : Fin D.N) :
    ContinuousOn (fun p : Space × ℝ => D.q k p.1 p.2) (frontier (D.Ω k) ×ˢ univ) :=
  (D.smooth_q k).continuousOn.mono (Set.prod_mono (frontier_subset_closure.trans (D.closure_subset k)) le_rfl)

private lemma SmoothPieces.aestronglyMeasurable_dot_normal (D : SmoothPieces mat Tmin Tmax τ)
    (k : Fin D.N) {g : Space → Vec} (hg : ContinuousOn g (closure (D.Ω k))) :
    AEStronglyMeasurable (fun x => g x ⬝ᵥ D.n k x) (area.restrict (frontier (D.Ω k))) := by
  have hg' : ContinuousOn g (frontier (D.Ω k)) := hg.mono frontier_subset_closure
  have hcomp : ∀ i : Fin 3,
      AEStronglyMeasurable (fun x => g x i * D.n k x i) (area.restrict (frontier (D.Ω k))) := by
    intro i
    have h1 : AEStronglyMeasurable (fun x => g x i) (area.restrict (frontier (D.Ω k))) :=
      ((continuous_apply i).comp_continuousOn hg').aestronglyMeasurable isClosed_frontier.measurableSet
    have h2 : AEStronglyMeasurable (fun x => D.n k x i) (area.restrict (frontier (D.Ω k))) :=
      ((measurable_pi_apply i).comp (D.normal k).measurable).aestronglyMeasurable
    exact h1.mul h2
  have heq : (fun x => g x ⬝ᵥ D.n k x) =
      fun x => (g x 0 * D.n k x 0 + g x 1 * D.n k x 1) + g x 2 * D.n k x 2 := by
    ext x
    exact Fin.sum_univ_three _
  rw [heq]
  exact ((hcomp 0).add (hcomp 1)).add (hcomp 2)

private lemma SmoothPieces.integrableOn_dot_normal (D : SmoothPieces mat Tmin Tmax τ)
    (k : Fin D.N) {g : Space → Vec} (hg : ContinuousOn g (closure (D.Ω k))) :
    IntegrableOn (fun x => g x ⬝ᵥ D.n k x) (frontier (D.Ω k)) area := by
  haveI : IsFiniteMeasure (area.restrict (frontier (D.Ω k))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact D.finite_area k⟩
  have hcomp : IsCompact (closure (D.Ω k)) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, (D.isBounded k).closure⟩
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hg
  set C' := max C 0
  have hC'0 : 0 ≤ C' := le_max_right C 0
  refine (integrable_const (3 * C')).mono' (D.aestronglyMeasurable_dot_normal k hg) ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet, (D.normal k).unit] with x hx hunit
  rw [Real.norm_eq_abs]
  exact abs_dotProduct_le_of_unit hC'0 ((hC x (frontier_subset_closure hx)).trans (le_max_left C 0)) hunit

private lemma JoinedDevice.outer_ae_subset_frontier (D : JoinedDevice mat Tmin Tmax τ) (k : Fin D.N) :
    ∀ᵐ x ∂area, x ∈ D.outer k → x ∈ frontier (D.Ω k) :=
  (ae_iff_of_ae_eq_set (D.surface k)).mono fun _ hx h => hx.mpr (Or.inl h)

private lemma JoinedDevice.inner_ae_subset_frontier (D : JoinedDevice mat Tmin Tmax τ) (k l : Fin D.N) :
    ∀ᵐ x ∂area, x ∈ D.inner k l → x ∈ frontier (D.Ω k) :=
  (ae_iff_of_ae_eq_set (D.surface k)).mono fun _ hx h => hx.mpr (Or.inr (mem_iUnion.mpr ⟨l, h⟩))

/-- At the inner surfaces of a joined device the fluxes `F · n` of the two sides cancel, for every set of temperatures. So the sum over all surfaces is the sum over the outer surfaces. -/
theorem JoinedDevice.sum_surface (D : JoinedDevice mat Tmin Tmax τ) (F : Fin D.N → Space → ℝ → Vec) (t : ℝ) (A : Set ℝ) (hA : MeasurableSet A)
    (hF : ∀ k, ContinuousOn (fun x => F k x t) (closure (D.Ω k)))
    (hmatch : ∀ k l, ∀ᵐ x ∂area.restrict (D.inner k l), D.T k x t = D.T l x t ∧ F k x t ⬝ᵥ D.n k x + F l x t ⬝ᵥ D.n l x = 0) :
    ∑ k, ∫ x in frontier (D.Ω k) ∩ {x | D.T k x t ∈ A}, F k x t ⬝ᵥ D.n k x ∂area = ∑ k, ∫ x in D.outer k ∩ {x | D.T k x t ∈ A}, F k x t ⬝ᵥ D.n k x ∂area := by
  let M : Fin D.N → Set Space := fun k => frontier (D.Ω k) ∩ {x | D.T k x t ∈ A}
  have hM_meas : ∀ k, MeasurableSet (M k) := fun k =>
    measurableSet_inter_preimage_of_continuousOn isClosed_frontier.measurableSet
      ((D.continuousOn_T k t).mono frontier_subset_closure) hA
  let I : Fin D.N → Fin D.N → ℝ := fun k l =>
    ∫ x in D.inner k l ∩ M k, F k x t ⬝ᵥ D.n k x ∂area
  have hpiece : ∀ k,
      ∫ x in frontier (D.Ω k) ∩ {x | D.T k x t ∈ A}, F k x t ⬝ᵥ D.n k x ∂area =
        ∫ x in D.outer k ∩ {x | D.T k x t ∈ A}, F k x t ⬝ᵥ D.n k x ∂area + ∑ l, I k l := by
    intro k
    have hsplit : M k =ᵐ[area] (D.outer k ∩ M k) ∪ ⋃ l, D.inner k l ∩ M k := by
      refine ae_eq_set_of_ae_iff ((ae_iff_of_ae_eq_set (D.surface k)).mono fun x hx => ?_)
      constructor
      · rintro ⟨hfr, hT⟩
        rcases hx.mp hfr with hout | hin
        · exact Or.inl ⟨hout, hfr, hT⟩
        · rcases mem_iUnion.mp hin with ⟨l, hl⟩
          exact Or.inr (mem_iUnion.mpr ⟨l, hl, hfr, hT⟩)
      · rintro (⟨_, hM⟩ | hin)
        · exact hM
        · rcases mem_iUnion.mp hin with ⟨l, _, hM⟩
          exact hM
    have hout_ae : D.outer k ∩ {x | D.T k x t ∈ A} =ᵐ[area] D.outer k ∩ M k :=
      ae_eq_set_of_ae_iff ((D.outer_ae_subset_frontier k).mono fun _ hx =>
        ⟨fun ⟨ho, hT⟩ => ⟨ho, hx ho, hT⟩, fun ⟨ho, _, hT⟩ => ⟨ho, hT⟩⟩)
    have hdisj : Disjoint (D.outer k ∩ M k) (⋃ l, D.inner k l ∩ M k) :=
      Set.disjoint_iUnion_right.mpr fun l => (D.outer_inner k l).mono inter_subset_left inter_subset_left
    have hmin_meas : ∀ l, MeasurableSet (D.inner k l ∩ M k) := fun l =>
      (D.inner_measurable k l).inter (hM_meas k)
    have huni_meas : MeasurableSet (⋃ l, D.inner k l ∩ M k) :=
      MeasurableSet.iUnion hmin_meas
    have hint_fr := D.integrableOn_dot_normal k (hF k)
    have hint_out : IntegrableOn (fun x => F k x t ⬝ᵥ D.n k x) (D.outer k ∩ M k) area :=
      hint_fr.mono_set fun _ h => h.2.1
    have hint_uni : IntegrableOn (fun x => F k x t ⬝ᵥ D.n k x) (⋃ l, D.inner k l ∩ M k) area :=
      hint_fr.mono_set (iUnion_subset fun _ _ h => h.2.1)
    have hpair : Pairwise fun l l' => Disjoint (D.inner k l ∩ M k) (D.inner k l' ∩ M k) :=
      fun _ _ hne => (D.inner_inner k hne).mono inter_subset_left inter_subset_left
    change ∫ x in M k, F k x t ⬝ᵥ D.n k x ∂area = _
    rw [Measure.restrict_congr_set hsplit, Measure.restrict_union hdisj huni_meas,
        integral_add_measure hint_out hint_uni, Measure.restrict_congr_set hout_ae,
        setIntegral_iUnion_fintype' hmin_meas hpair hint_uni]
  have hcancel : ∀ k l, I k l + I l k = 0 := by
    intro k l
    have hm : ∀ᵐ x ∂area, x ∈ D.inner k l →
        D.T k x t = D.T l x t ∧ F k x t ⬝ᵥ D.n k x + F l x t ⬝ᵥ D.n l x = 0 :=
      (ae_restrict_iff' (D.inner_measurable k l)).mp (hmatch k l)
    have heq_set : D.inner k l ∩ M k =ᵐ[area] D.inner l k ∩ M l := by
      refine ae_eq_set_of_ae_iff
        ((hm.and ((D.inner_ae_subset_frontier k l).and (D.inner_ae_subset_frontier l k))).mono
          fun x ⟨hxm, hxk, hxl⟩ => ?_)
      constructor
      · rintro ⟨hin, _, hTk⟩
        have hin' : x ∈ D.inner l k := by rwa [← D.inner_symm k l]
        have hTl : D.T l x t ∈ A := by
          have hTk' : D.T k x t ∈ A := hTk
          rwa [← (hxm hin).1]
        exact ⟨hin', hxl hin', hTl⟩
      · rintro ⟨hin', _, hTl⟩
        have hin : x ∈ D.inner k l := by rwa [D.inner_symm k l]
        have hTk : D.T k x t ∈ A := by
          have hTl' : D.T l x t ∈ A := hTl
          rwa [(hxm hin).1]
        exact ⟨hin, hxk hin, hTk⟩
    have hint_k : Integrable (fun x => F k x t ⬝ᵥ D.n k x) (area.restrict (D.inner k l ∩ M k)) :=
      (D.integrableOn_dot_normal k (hF k)).mono_set fun _ h => h.2.1
    have hint_l : Integrable (fun x => F l x t ⬝ᵥ D.n l x) (area.restrict (D.inner k l ∩ M k)) := by
      rw [Measure.restrict_congr_set heq_set]
      exact (D.integrableOn_dot_normal l (hF l)).mono_set fun _ h => h.2.1
    have hzero : ∀ᵐ x ∂area.restrict (D.inner k l ∩ M k),
        F k x t ⬝ᵥ D.n k x + F l x t ⬝ᵥ D.n l x = 0 := by
      rw [ae_restrict_iff' ((D.inner_measurable k l).inter (hM_meas k))]
      exact hm.mono fun x hx hmem => (hx hmem.1).2
    dsimp only [I]
    rw [← Measure.restrict_congr_set heq_set, ← integral_add hint_k hint_l,
        integral_congr_ae hzero, integral_zero]
  have hS : ∑ k, ∑ l, I k l = 0 := by
    have h2 : (∑ k, ∑ l, I k l) + (∑ k, ∑ l, I k l) = 0 := by
      calc (∑ k, ∑ l, I k l) + (∑ k, ∑ l, I k l)
          = (∑ k, ∑ l, I k l) + (∑ k, ∑ l, I l k) := by
            congr 1
            exact Finset.sum_comm
        _ = ∑ k, ∑ l, (I k l + I l k) := by simp_rw [← Finset.sum_add_distrib]
        _ = 0 := by simp_rw [hcancel, Finset.sum_const_zero]
    linarith
  calc ∑ k, ∫ x in frontier (D.Ω k) ∩ {x | D.T k x t ∈ A}, F k x t ⬝ᵥ D.n k x ∂area
      = ∑ k, (∫ x in D.outer k ∩ {x | D.T k x t ∈ A}, F k x t ⬝ᵥ D.n k x ∂area + ∑ l, I k l) :=
        Finset.sum_congr rfl fun k _ => hpiece k
    _ = (∑ k, ∫ x in D.outer k ∩ {x | D.T k x t ∈ A}, F k x t ⬝ᵥ D.n k x ∂area) +
          ∑ k, ∑ l, I k l := Finset.sum_add_distrib
    _ = ∑ k, ∫ x in D.outer k ∩ {x | D.T k x t ∈ A}, F k x t ⬝ᵥ D.n k x ∂area := by
        rw [hS, add_zero]

theorem SmoothPieces.continuousOn_J (D : SmoothPieces mat Tmin Tmax τ) (k : Fin D.N) (t : ℝ) : ContinuousOn (fun x => D.J k x t) (closure (D.Ω k)) :=
  (D.smooth_J k).continuousOn.comp (f := fun x : Space => ((x, t) : Space × ℝ)) (Continuous.prodMk_left t).continuousOn fun _ hx => ⟨D.closure_subset k hx, mem_univ t⟩

/-- A joined device is a smooth device in the general sense. -/
def JoinedDevice.toSmoothDevice (D : JoinedDevice mat Tmin Tmax τ) : SmoothDevice mat Tmin Tmax τ where
  toSmoothPieces := D.toSmoothPieces
  no_net_current t A hA := by
    rw [D.sum_surface D.J t A hA (fun k => D.continuousOn_J k t) fun k l => (D.matching t k l).mono fun x hx => ⟨hx.1, hx.2.1⟩]
    exact D.no_net_current_outer t A hA

private lemma JoinedDevice.outer_lintegral_props (D : JoinedDevice mat Tmin Tmax τ)
    (k : Fin D.N) {A : Set ℝ} (hA : MeasurableSet A)
    (σ : ℝ → ℝ) (hσ_meas : Measurable σ) (hσ_bound : ∀ r, |σ r| ≤ |r|) :
    let f : ℝ → ENNReal := fun t =>
      ∫⁻ x in D.outer k ∩ {x | D.T k x t ∈ A}, ENNReal.ofReal (σ (D.q k x t ⬝ᵥ D.n k x)) ∂area
    Measurable f ∧
    IntegrableOn (fun t => (f t).toReal) (Ioc 0 τ) volume ∧
    ∀ t ∈ Ioc 0 τ, f t ≠ ⊤ := by
  intro f
  let μk : Measure Space := area.restrict (frontier (D.Ω k))
  haveI : IsFiniteMeasure μk :=
    ⟨by rw [Measure.restrict_apply_univ]; exact D.finite_area k⟩
  let E : ℝ → Set Space := fun t => D.outer k ∩ (frontier (D.Ω k) ∩ {x | D.T k x t ∈ A})
  have hE_meas : ∀ t, MeasurableSet (E t) := fun t =>
    (D.outer_measurable k).inter
      (measurableSet_inter_preimage_of_continuousOn isClosed_frontier.measurableSet
        ((D.continuousOn_T k t).mono frontier_subset_closure) hA)
  have hE_sub : ∀ t, E t ⊆ frontier (D.Ω k) := fun _ _ h => h.2.1
  have hres_eq : ∀ t, area.restrict (D.outer k ∩ {x | D.T k x t ∈ A}) = μk.restrict (E t) := by
    intro t
    have hE_ae : D.outer k ∩ {x | D.T k x t ∈ A} =ᵐ[area] E t :=
      ae_eq_set_of_ae_iff ((D.outer_ae_subset_frontier k).mono fun _ hx =>
        ⟨fun ⟨ho, hT⟩ => ⟨ho, hx ho, hT⟩, fun ⟨ho, _, hT⟩ => ⟨ho, hT⟩⟩)
    calc area.restrict (D.outer k ∩ {x | D.T k x t ∈ A})
        = area.restrict (E t) := Measure.restrict_congr_set hE_ae
      _ = area.restrict (E t ∩ frontier (D.Ω k)) := by rw [inter_eq_left.mpr (hE_sub t)]
      _ = μk.restrict (E t) := (Measure.restrict_restrict (hE_meas t)).symm
  let P : Set (Space × ℝ) :=
    (D.outer k ×ˢ univ) ∩ ((frontier (D.Ω k) ×ˢ univ) ∩ {p : Space × ℝ | D.T k p.1 p.2 ∈ A})
  have hP_meas : MeasurableSet P :=
    ((D.outer_measurable k).prod MeasurableSet.univ).inter
      (measurableSet_inter_preimage_of_continuousOn
        (isClosed_frontier.measurableSet.prod MeasurableSet.univ) (D.continuousOn_T_prod k) hA)
  let q_ext : Space × ℝ → Vec :=
    (frontier (D.Ω k) ×ˢ (univ : Set ℝ)).indicator (fun p => D.q k p.1 p.2)
  have hq_ext_meas : Measurable q_ext :=
    measurable_indicator_of_continuousOn
      (isClosed_frontier.measurableSet.prod MeasurableSet.univ) (D.continuousOn_q_prod k)
  have hdot_meas : Measurable (fun p : Space × ℝ => q_ext p ⬝ᵥ D.n k p.1) := by
    have hcomp : ∀ i : Fin 3, Measurable (fun p : Space × ℝ => q_ext p i * D.n k p.1 i) := fun i =>
      ((measurable_pi_apply i).comp hq_ext_meas).mul
        (((measurable_pi_apply i).comp (D.normal k).measurable).comp measurable_fst)
    have heq : (fun p : Space × ℝ => q_ext p ⬝ᵥ D.n k p.1) =
        fun p => (q_ext p 0 * D.n k p.1 0 + q_ext p 1 * D.n k p.1 1) + q_ext p 2 * D.n k p.1 2 := by
      ext p
      exact Fin.sum_univ_three _
    rw [heq]
    exact ((hcomp 0).add (hcomp 1)).add (hcomp 2)
  let Φ : Space × ℝ → ENNReal :=
    P.indicator (fun p => ENNReal.ofReal (σ (q_ext p ⬝ᵥ D.n k p.1)))
  have hΦ_meas : Measurable Φ :=
    (ENNReal.measurable_ofReal.comp (hσ_meas.comp hdot_meas)).indicator hP_meas
  have hf_eq : ∀ t, f t = ∫⁻ x, Φ (x, t) ∂μk := by
    intro t
    dsimp only [f]
    rw [hres_eq t, ← lintegral_indicator (hE_meas t)]
    congr 1
    ext x
    by_cases hx : x ∈ E t
    · have hxP : (x, t) ∈ P := ⟨⟨hx.1, mem_univ t⟩, ⟨hx.2.1, mem_univ t⟩, hx.2.2⟩
      have hxK : (x, t) ∈ frontier (D.Ω k) ×ˢ (univ : Set ℝ) := ⟨hx.2.1, mem_univ t⟩
      simp [Φ, q_ext, Set.indicator, hx, hxP, hxK]
    · have hxP : (x, t) ∉ P := fun h => hx ⟨h.1.1, h.2.1.1, h.2.2⟩
      simp [Φ, Set.indicator, hx, hxP]
  have hf_meas : Measurable f := by
    rw [funext hf_eq]
    exact hΦ_meas.lintegral_prod_left'
  have hcomp_prod : IsCompact (closure (D.Ω k) ×ˢ Icc (0 : ℝ) τ) :=
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, (D.isBounded k).closure⟩).prod isCompact_Icc
  have hq_cont : ContinuousOn (fun p : Space × ℝ => D.q k p.1 p.2) (closure (D.Ω k) ×ˢ Icc (0 : ℝ) τ) :=
    (D.smooth_q k).continuousOn.mono (Set.prod_mono (D.closure_subset k) (subset_univ _))
  obtain ⟨C, hC⟩ := hcomp_prod.exists_bound_of_continuousOn hq_cont
  set C' := max C 0
  have hC'0 : 0 ≤ C' := le_max_right C 0
  set B : ENNReal := ENNReal.ofReal (3 * C') * area (frontier (D.Ω k))
  have hB_ne : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt (D.finite_area k))
  have hf_le : ∀ t ∈ Icc (0 : ℝ) τ, f t ≤ B := by
    intro t ht
    rw [hf_eq t]
    calc ∫⁻ x, Φ (x, t) ∂μk
        ≤ ∫⁻ _x, ENNReal.ofReal (3 * C') ∂μk := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet, (D.normal k).unit] with x hx hunit
          by_cases hxP : (x, t) ∈ P
          · have hxK : (x, t) ∈ frontier (D.Ω k) ×ˢ (univ : Set ℝ) := ⟨hx, mem_univ t⟩
            have hval : Φ (x, t) = ENNReal.ofReal (σ (D.q k x t ⬝ᵥ D.n k x)) := by
              simp [Φ, q_ext, Set.indicator, hxP, hxK]
            rw [hval]
            refine ENNReal.ofReal_le_ofReal ?_
            have hq_le : ‖D.q k x t‖ ≤ C' :=
              (hC (x, t) ⟨frontier_subset_closure hx, ht⟩).trans (le_max_left C 0)
            exact (le_abs_self _).trans ((hσ_bound _).trans (abs_dotProduct_le_of_unit hC'0 hq_le hunit))
          · simp [Φ, Set.indicator, hxP]
      _ = B := by rw [lintegral_const, Measure.restrict_apply_univ]
  have hf_ne_top : ∀ t ∈ Ioc 0 τ, f t ≠ ⊤ := fun t ht =>
    ne_top_of_le_ne_top hB_ne (hf_le t (Ioc_subset_Icc_self ht))
  have hf_int : IntegrableOn (fun t => (f t).toReal) (Ioc 0 τ) volume := by
    haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) τ)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine (integrable_const B.toReal).mono'
      (ENNReal.measurable_toReal.comp hf_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hB_ne (hf_le t (Ioc_subset_Icc_self ht))
  exact ⟨hf_meas, hf_int, hf_ne_top⟩

/-- The heat that enters and leaves a joined device accounts for its net heat. -/
theorem JoinedDevice.exchanges (D : JoinedDevice mat Tmin Tmax τ) (hτ : 0 < τ) {Q : HeatExchange} (hQ : D.IsExchange Q) : D.toSmoothDevice.Exchanges Q := by
  have hzero_compl : ∀ (g : Fin D.N → Space → ℝ → ℝ),
      ∫⁻ t in Ioc 0 τ, ∑ k, ∫⁻ x in D.outer k ∩ {x | D.T k x t ∈ (Icc Tmin Tmax)ᶜ},
        ENNReal.ofReal (g k x t) ∂area = 0 := by
    intro g
    have hinner : ∀ t k,
        ∫⁻ x in D.outer k ∩ {x | D.T k x t ∈ (Icc Tmin Tmax)ᶜ},
          ENNReal.ofReal (g k x t) ∂area = 0 := by
      intro t k
      have hnull : D.outer k ∩ {x | D.T k x t ∈ (Icc Tmin Tmax)ᶜ} =ᵐ[area] (∅ : Set Space) := by
        refine ae_eq_set_of_ae_iff ((D.outer_ae_subset_frontier k).mono fun x hx => ?_)
        constructor
        · rintro ⟨hout, hTc⟩
          have hmem : D.T k x t ∈ Icc Tmin Tmax :=
            D.T_mem k x (frontier_subset_closure (hx hout)) t
          exact False.elim (hTc hmem)
        · intro h
          exact False.elim h
      rw [Measure.restrict_congr_set hnull, Measure.restrict_empty, lintegral_zero_measure]
    simp_rw [hinner, Finset.sum_const_zero, lintegral_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [hQ.1 _ measurableSet_Icc.compl]
    exact hzero_compl (fun k x t => -(D.q k x t ⬝ᵥ D.n k x))
  · rw [hQ.2 _ measurableSet_Icc.compl]
    exact hzero_compl (fun k x t => D.q k x t ⬝ᵥ D.n k x)
  · intro A hA
    let p : Fin D.N → ℝ → ENNReal := fun k t =>
      ∫⁻ x in D.outer k ∩ {x | D.T k x t ∈ A}, ENNReal.ofReal (-(D.q k x t ⬝ᵥ D.n k x)) ∂area
    let m : Fin D.N → ℝ → ENNReal := fun k t =>
      ∫⁻ x in D.outer k ∩ {x | D.T k x t ∈ A}, ENNReal.ofReal (D.q k x t ⬝ᵥ D.n k x) ∂area
    have hp_props : ∀ k, IntegrableOn (fun t => (p k t).toReal) (Ioc 0 τ) volume ∧
        ∀ t ∈ Ioc 0 τ, p k t ≠ ⊤ := fun k => by
      have h := D.outer_lintegral_props k hA (fun r => -r) measurable_neg (fun r => by rw [abs_neg])
      exact ⟨h.2.1, h.2.2⟩
    have hm_props : ∀ k, IntegrableOn (fun t => (m k t).toReal) (Ioc 0 τ) volume ∧
        ∀ t ∈ Ioc 0 τ, m k t ≠ ⊤ := fun k => by
      have h := D.outer_lintegral_props k hA id measurable_id (fun _ => le_rfl)
      exact ⟨h.2.1, h.2.2⟩
    let P : ℝ → ℝ := fun t => ∑ k, (p k t).toReal
    let M : ℝ → ℝ := fun t => ∑ k, (m k t).toReal
    have hP_int : IntegrableOn P (Ioc 0 τ) volume :=
      integrable_finset_sum Finset.univ fun k _ => (hp_props k).1
    have hM_int : IntegrableOn M (Ioc 0 τ) volume :=
      integrable_finset_sum Finset.univ fun k _ => (hm_props k).1
    have hIn : Q.heatIn.real A = ∫ t in Ioc 0 τ, P t := by
      rw [Measure.real_def, hQ.1 A hA]
      have hae : (fun t => ∑ k, p k t) =ᵐ[volume.restrict (Ioc 0 τ)]
          fun t => ENNReal.ofReal (P t) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        dsimp only [P]
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => ENNReal.toReal_nonneg]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact (ENNReal.ofReal_toReal ((hp_props k).2 t ht)).symm
      rw [lintegral_congr_ae hae,
          ← integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall fun t => Finset.sum_nonneg fun k _ => ENNReal.toReal_nonneg)
            hP_int.aestronglyMeasurable]
    have hOut : Q.heatOut.real A = ∫ t in Ioc 0 τ, M t := by
      rw [Measure.real_def, hQ.2 A hA]
      have hae : (fun t => ∑ k, m k t) =ᵐ[volume.restrict (Ioc 0 τ)]
          fun t => ENNReal.ofReal (M t) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        dsimp only [M]
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => ENNReal.toReal_nonneg]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact (ENNReal.ofReal_toReal ((hm_props k).2 t ht)).symm
      rw [lintegral_congr_ae hae,
          ← integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall fun t => Finset.sum_nonneg fun k _ => ENNReal.toReal_nonneg)
            hM_int.aestronglyMeasurable]
    have hPM_eq : ∀ t, P t - M t =
        ∑ k, ∫ x in frontier (D.Ω k) ∩ {x | D.T k x t ∈ A}, -(D.q k x t ⬝ᵥ D.n k x) ∂area := by
      intro t
      have hterm : ∀ k, (p k t).toReal - (m k t).toReal =
          ∫ x in D.outer k ∩ {x | D.T k x t ∈ A}, -(D.q k x t ⬝ᵥ D.n k x) ∂area := by
        intro k
        have hE_ae : D.outer k ∩ {x | D.T k x t ∈ A} =ᵐ[area]
            D.outer k ∩ (frontier (D.Ω k) ∩ {x | D.T k x t ∈ A}) :=
          ae_eq_set_of_ae_iff ((D.outer_ae_subset_frontier k).mono fun _ hx =>
            ⟨fun ⟨ho, hT⟩ => ⟨ho, hx ho, hT⟩, fun ⟨ho, _, hT⟩ => ⟨ho, hT⟩⟩)
        have hint : Integrable (fun x => -(D.q k x t ⬝ᵥ D.n k x))
            (area.restrict (D.outer k ∩ {x | D.T k x t ∈ A})) := by
          rw [Measure.restrict_congr_set hE_ae]
          exact ((D.integrableOn_dot_normal k (D.continuousOn_q k t)).mono_set fun _ h => h.2.1).neg
        have hsub := integral_eq_toReal_lintegral_sub hint
        simp only [neg_neg] at hsub
        exact hsub.symm
      have hsurf := D.sum_surface (fun k x s => -D.q k x s) t A hA
        (fun k => (D.continuousOn_q k t).neg)
        (fun k l => (D.matching t k l).mono fun x hx => by
          refine ⟨hx.1, ?_⟩
          rw [neg_dotProduct, neg_dotProduct]
          linarith [hx.2.2])
      simp_rw [neg_dotProduct] at hsurf
      dsimp only [P, M]
      rw [← Finset.sum_sub_distrib]
      calc ∑ k, ((p k t).toReal - (m k t).toReal)
          = ∑ k, ∫ x in D.outer k ∩ {x | D.T k x t ∈ A}, -(D.q k x t ⬝ᵥ D.n k x) ∂area :=
            Finset.sum_congr rfl fun k _ => hterm k
        _ = ∑ k, ∫ x in frontier (D.Ω k) ∩ {x | D.T k x t ∈ A}, -(D.q k x t ⬝ᵥ D.n k x) ∂area :=
            hsurf.symm
    rw [intervalIntegral.integral_of_le hτ.le, hIn, hOut, ← integral_sub hP_int hM_int]
    exact integral_congr_ae (Eventually.of_forall hPM_eq)

end MaterialSecondLaw
