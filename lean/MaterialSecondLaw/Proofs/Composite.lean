/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Defs.Main
public import MaterialSecondLaw.Proofs.WeakLaw

/-! # Lemma 9 and Proposition 2, parts (a), (b), (c) and (e) -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory

namespace MaterialSecondLaw

variable {ι : Type*} {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ}

/-- `∫ w dμ`: the heat that the device takes in from outside, at its surface and through the supply inside, weighted with a function of the temperature. -/
def CompositeDevice.weightedHeat (D : CompositeDevice mat Tmin Tmax τ) (w : ℝ → ℝ) : ℝ :=
  ∑ k, (∫ y, w ((D.body k).Tb y.1 y.2) * D.outer k y.1 y.2 ∂surfaceMeasure (D.Ω k) τ + ∫ y, w ((D.body k).T y.1 y.2) * D.supply k y.1 y.2 ∂bodyMeasure (D.Ω k) τ)

namespace CompositeAux


variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

lemma cmeas {φ : ℝ → ℝ} {a b : ℝ} (hφ : ContinuousOn φ (Icc a b)) {u : X → ℝ} (hu : Measurable u)
    (hm : ∀ x, u x ∈ Icc a b) : Measurable fun x => φ (u x) := by
  have h1 : Continuous (φ ∘ fun x : Icc a b => (x : ℝ)) := hφ.comp_continuous continuous_subtype_val fun x => x.2
  have h2 : Measurable fun x => (⟨u x, hm x⟩ : Icc a b) := hu.subtype_mk
  exact h1.measurable.comp h2

lemma nullP {T : ℝ → ℝ} {N : Set ℝ} (hN : volume N = 0) (K : NNReal) (P : Set ℝ) (hP : ∀ x ∈ P, ∀ y ∈ P, |x - y| ≤ K * |T x - T y|)
    (hPN : ∀ x ∈ P, T x ∈ N) : volume P = 0 := by
  have hi : InjOn T P := by
    intro x hx y hy hxy
    have h := hP x hx y hy
    rw [hxy, sub_self, abs_zero, mul_zero] at h
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
  have hl : LipschitzOnWith K (Function.invFunOn T P) (T '' P) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hi.leftInvOn_invFunOn hx, hi.leftInvOn_invFunOn hy]
    exact hP x hx y hy
  have hg : (Function.invFunOn T P) '' (T '' P) = P := hi.invFunOn_image Subset.rfl
  have hTP : volume (T '' P) = 0 := measure_mono_null (image_subset_iff.2 hPN) hN
  have h := hl.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hg, hausdorffMeasure_real, hTP, mul_zero] at h
  exact nonpos_iff_eq_zero.1 h

lemma nullD {T d : ℝ → ℝ} {N : Set ℝ} (hN : volume N = 0) : volume {x | T x ∈ N ∧ HasDerivAt T (d x) x ∧ d x ≠ 0} = 0 := by
  have cv : {x | T x ∈ N ∧ HasDerivAt T (d x) x ∧ d x ≠ 0} ⊆ ⋃ (n : ℕ), ⋃ (q : ℚ), {x | T x ∈ N ∧ |x - (q : ℝ)| < (n : ℝ)⁻¹ ∧
      ∀ y : ℝ, |y - x| < 2 * (n : ℝ)⁻¹ → |y - x| ≤ n * |T y - T x|} := by
    rintro x ⟨hxN, hd, hne⟩
    have hdp : 0 < |d x| := abs_pos.2 hne
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 ((hasDerivAt_iff_isLittleO.1 hd).def (half_pos hdp))
    obtain ⟨n, hn⟩ := exists_nat_ge (max (2 / ε) (2 / |d x|))
    have hn0 : (0 : ℝ) < n := (div_pos two_pos hε).trans_le ((le_max_left _ _).trans hn)
    have hn1 : 2 ≤ (n : ℝ) * ε := (div_le_iff₀ hε).1 ((le_max_left _ _).trans hn)
    have hn2 : 2 ≤ (n : ℝ) * |d x| := (div_le_iff₀ hdp).1 ((le_max_right _ _).trans hn)
    have hi := inv_pos.2 hn0
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right x hi)
    refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨q, hxN, abs_lt.2 ⟨by linarith, by linarith⟩, fun y hy => ?_⟩⟩
    have h2 := hb (show dist y x < ε from hy.trans_le (by rw [← div_eq_mul_inv, div_le_iff₀ hn0]; linarith))
    simp only [Real.norm_eq_abs, smul_eq_mul] at h2
    have h3 := norm_sub_le (T y - T x) (T y - T x - (y - x) * d x)
    simp only [sub_sub_cancel, Real.norm_eq_abs, abs_mul] at h3
    have h4 : |y - x| * |d x| ≤ 2 * |T y - T x| := by linarith
    have h5 := mul_le_mul_of_nonneg_right hn2 (abs_nonneg (y - x))
    have h6 := mul_le_mul_of_nonneg_left h4 hn0.le
    linarith
  refine measure_mono_null cv (measure_iUnion_null fun n => measure_iUnion_null fun q => ?_)
  refine nullP hN (n : NNReal) _ (fun x hx y hy => ?_) fun x hx => hx.1
  have a := abs_lt.1 hx.2.1
  have b := abs_lt.1 hy.2.1
  have h := hy.2.2 x (abs_lt.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩)
  rwa [NNReal.coe_natCast]

lemma cder {T d F ψ : ℝ → ℝ} {a b : ℝ} {K : NNReal} (hF : LipschitzOnWith K F (Icc Tmin Tmax)) (hψ : ∀ᵐ s ∂volume.restrict (Icc Tmin Tmax), HasDerivAt F (ψ s) s)
    (hT : ∀ᵐ x : ℝ, x ∈ Ioo a b → HasDerivAt T (d x) x) (hm : ∀ x ∈ Ioo a b, T x ∈ (Icc Tmin Tmax)) :
    ∀ᵐ x : ℝ, x ∈ Ioo a b → HasDerivAt (fun y => F (T y)) (ψ (T x) * d x) x := by
  have hN := ae_iff.1 (((ae_restrict_iff' measurableSet_Icc)).1 hψ)
  filter_upwards [hT, measure_eq_zero_iff_ae_notMem.1 (nullD (T := T) (d := d) hN)] with x hx hx0 hxm
  have hd := hx hxm
  by_cases hg : HasDerivAt F (ψ (T x)) (T x)
  · exact hg.comp x hd
  · have hd0 : d x = 0 := by
      by_contra hne
      have h1 : ¬(T x ∈ (Icc Tmin Tmax) → HasDerivAt F (ψ (T x)) (T x)) := fun h => hg (h (hm x hxm))
      exact hx0 ⟨h1, hd, hne⟩
    rw [hd0] at hd
    rw [hd0, mul_zero]
    simp only [hasDerivAt_iff_isLittleO, smul_zero, sub_zero] at hd ⊢
    refine (Asymptotics.IsBigO.of_bound (K : ℝ) ?_).trans_isLittleO hd
    filter_upwards [Ioo_mem_nhds hxm.1 hxm.2] with y hy
    exact lipschitzOnWith_iff_dist_le_mul.1 hF _ (hm y hy) _ (hm x hxm)

lemma ac_mono {φ : ℝ → ℝ} {l : ℝ} (hl : 0 ≤ l) (hφ : AbsolutelyContinuousOnInterval φ 0 l)
    (h : ∀ᵐ x : ℝ, x ∈ Ioo 0 l → ∃ d, 0 ≤ d ∧ HasDerivAt φ d x) : 0 ≤ φ l - φ 0 := by
  rw [← hφ.integral_deriv_eq_sub]
  refine intervalIntegral.integral_nonneg_of_ae_restrict hl (((ae_restrict_iff' measurableSet_Icc)).2 ?_)
  have hc : ∀ c : ℝ, ∀ᵐ x : ℝ, x ≠ c := fun c => by simp [ae_iff, measure_singleton]
  filter_upwards [h, hc 0, hc l] with x hx h0 hl' hxI
  obtain ⟨d, hd, hD⟩ := hx ⟨lt_of_le_of_ne hxI.1 (Ne.symm h0), lt_of_le_of_ne hxI.2 hl'⟩
  exact hd.trans_eq hD.deriv.symm

lemma bdd {b f : X → ℝ} (hb : Measurable b) {C : ℝ} (hC : ∀ x, |b x| ≤ C) (hf : Integrable f μ) : Integrable (fun x => b x * f x) μ :=
  hf.bdd_mul hb.aestronglyMeasurable ((ae_of_all _) hC)

lemma doti {A B : X → Vec} (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) : Integrable (fun x => A x ⬝ᵥ B x) μ :=
  integrable_finsetSum _ fun i _ => (memLp_pi_iff.1 hA i).integrable_mul (memLp_pi_iff.1 hB i)

lemma ipiece {Y : Type*} [MeasurableSpace Y] {h : X → ℝ} (hh : Integrable h μ) (h0 : ∀ x, 0 ≤ h x) {e : X → Y} (he : Measurable e) {F : Y → ℝ}
    (hF : Measurable F) : ∫ y, F y ∂((μ.withDensity fun x => ENNReal.ofReal (h x)).map e) = ∫ x, F (e x) * h x ∂μ := by
  rw [integral_map he.aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hh.aemeasurable.ennreal_ofReal ((ae_of_all _) fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((ae_of_all _) fun x => ?_)
  show (ENNReal.ofReal (h x)).toReal • F (e x) = F (e x) * h x
  rw [ENNReal.toReal_ofReal (h0 x), smul_eq_mul, mul_comm]

lemma ite1 {b g : X → ℝ} {v : ℝ} (c : Prop) [Decidable c] (h : c → Integrable g μ ∧ ∫ y, b y * g y ∂μ = v) :
    Integrable (fun y => if c then g y else 0) μ ∧ ∫ y, b y * (if c then g y else 0) ∂μ = if c then v else 0 := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]
    exact h hc
  · simp [hc]

lemma ite2 {b g g' : X → ℝ} {v v' : ℝ} (ha : ∀ {f : X → ℝ}, Integrable f μ → Integrable (fun y => b y * f y) μ) (c c' : Prop)
    [Decidable c] [Decidable c'] (h : c → Integrable g μ ∧ ∫ y, b y * g y ∂μ = v) (h' : c' → Integrable g' μ ∧ ∫ y, b y * g' y ∂μ = v') :
    Integrable (fun y => (if c then g y else 0) - if c' then g' y else 0) μ ∧
      ∫ y, b y * ((if c then g y else 0) - if c' then g' y else 0) ∂μ = (if c then v else 0) - if c' then v' else 0 := by
  obtain ⟨i, e⟩ := ite1 c h
  obtain ⟨i', e'⟩ := ite1 c' h'
  refine ⟨i.sub i', ?_⟩
  rw [← e, ← e', ← integral_sub (ha i) (ha i')]
  simp only [mul_sub]

lemma ssum {P : ℕ} {b j o t g : X → ℝ} {F : Fin P → X → ℝ} (h : ∀ᵐ y ∂μ, j y = o y + t y - g y + ∑ p, F p y)
    (h1 : Integrable (fun y => b y * o y) μ) (h2 : Integrable (fun y => b y * t y) μ) (h3 : Integrable (fun y => b y * g y) μ)
    (h4 : ∀ p, Integrable (fun y => b y * F p y) μ) :
    ∫ y, b y * j y ∂μ = ∫ y, b y * o y ∂μ + ∫ y, b y * t y ∂μ - ∫ y, b y * g y ∂μ + ∑ p, ∫ y, b y * F p y ∂μ := by
  have h5 : Integrable (fun y => b y * o y + b y * t y) μ := h1.add h2
  have h6 : Integrable (fun y => b y * o y + b y * t y - b y * g y) μ := h5.sub h3
  rw [← integral_add h1 h2, ← integral_sub h5 h3, ← integral_finsetSum _ fun p _ => h4 p, ← integral_add h6 (integrable_finsetSum _ fun p _ => h4 p)]
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  simp only [hy, mul_add, mul_sub, Finset.mul_sum]

lemma iexch {N : ℕ} {Ω : Fin N → Set Space} {ν : Measure (Place N)} (hfin : IsFiniteMeasure ν) {a b : Fin N → Space → ℝ → ℝ}
    (ha : ∀ k, Integrable (fun y : (Space × ℝ) => a k y.1 y.2) (bodyMeasure (Ω k) τ)) (hb : ∀ k, Integrable (fun y : (Space × ℝ) => b k y.1 y.2) (surfaceMeasure (Ω k) τ))
    (h0 : ∀ k x t, 0 ≤ a k x t ∧ 0 ≤ b k x t)
    (hν : ν = (Measure.sum fun k => ((bodyMeasure (Ω k) τ).withDensity fun y => ENNReal.ofReal (a k y.1 y.2)).map fun y => Sum.inl (k, y.1, y.2)) +
      Measure.sum fun k => ((surfaceMeasure (Ω k) τ).withDensity fun y => ENNReal.ofReal (b k y.1 y.2)).map fun y => Sum.inr (k, y.1, y.2))
    {F : Place N → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ y, |F y| ≤ C) :
    ∫ y, F y ∂ν = ∑ k, ∫ y, F (Sum.inl (k, y.1, y.2)) * a k y.1 y.2 ∂bodyMeasure (Ω k) τ +
      ∑ k, ∫ y, F (Sum.inr (k, y.1, y.2)) * b k y.1 y.2 ∂surfaceMeasure (Ω k) τ := by
  have hi : Integrable F ν := Integrable.of_bound hF.aestronglyMeasurable C ((ae_of_all _) hC)
  rw [hν, Measure.sum_fintype, Measure.sum_fintype] at hi
  obtain ⟨h1, h2⟩ := integrable_add_measure.1 hi
  rw [hν, Measure.sum_fintype, Measure.sum_fintype, integral_add_measure h1 h2, integral_finsetSum_measure (integrable_finsetSum_measure.1 h1),
    integral_finsetSum_measure (integrable_finsetSum_measure.1 h2)]
  have hin : ∀ k : Fin N, Measurable fun y : (Space × ℝ) => (k, y.1, y.2) := fun k => measurable_const.prodMk (measurable_fst.prodMk measurable_snd)
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ipiece (ha k) (fun y => (h0 k y.1 y.2).1) (measurable_inl.comp (hin k)) hF)
    (Finset.sum_congr rfl fun k _ => ipiece (hb k) (fun y => (h0 k y.1 y.2).2) (measurable_inr.comp (hin k)) hF)

lemma iface {Ω Γ : Set Space} (hΩ : IsBoundedLipschitzDomain Ω) (hΓm : MeasurableSet Γ) (hΓs : Γ ⊆ frontier Ω) {f : Space → ℝ → ℝ}
    (hf : Integrable (fun y : (Space × ℝ) => f y.1 y.2) ((area.restrict Γ).prod (Measure.restrict volume (Ioc 0 τ)))) (b : (Space × ℝ) → ℝ) :
    Integrable (fun y : (Space × ℝ) => Γ.indicator (fun x => f x y.2) y.1) (surfaceMeasure Ω τ) ∧
      ∫ y, b y * Γ.indicator (fun x => f x y.2) y.1 ∂surfaceMeasure Ω τ = ∫ y, b y * f y.1 y.2 ∂(area.restrict Γ).prod (Measure.restrict volume (Ioc 0 τ)) := by
  obtain ⟨G, hG⟩ : ∃ G : Set (Space × ℝ), G = Γ ×ˢ (univ : Set ℝ) := ⟨_, rfl⟩
  have hs : MeasurableSet G := by rw [hG]; exact hΓm.prod MeasurableSet.univ
  have hM : (surfaceMeasure Ω τ).restrict G = (area.restrict Γ).prod (Measure.restrict volume (Ioc 0 τ)) := by
    haveI : IsFiniteMeasure (area.restrict (frontier Ω)) := isFiniteMeasure_restrict.2 hΩ.area_frontier_lt_top.ne
    unfold surfaceMeasure
    rw [hG, ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict_of_subset hΓs]
  have e : ∀ c : (Space × ℝ) → ℝ, (fun y : (Space × ℝ) => c y * Γ.indicator (fun x => f x y.2) y.1) = G.indicator fun y => c y * f y.1 y.2 := by
    intro c
    ext y
    by_cases hy : y.1 ∈ Γ <;> simp [indicator, hy, hG]
  have e1 := e fun _ => 1
  simp only [one_mul] at e1
  rw [← hM] at hf ⊢
  rw [e1, e b, integral_indicator hs]
  exact ⟨(integrable_indicator_iff hs).2 hf, rfl⟩

lemma book {N P : ℕ} (O TO GO S Fr TI GI M L A loss : Fin N → ℝ) (Q l br : Fin P → ℝ) (x : ℝ)
    (h : ∀ k, O k + TO k - GO k + A k + (S k + Fr k - GI k + TI k) = -M k) (hA : ∑ k, A k = ∑ p, Q p) (hl : ∀ k, loss k = M k + L k)
    (hb : ∀ p, br p = Q p - l p) (hn : ∑ k, -L k + ∑ p, l p = 0) (hX : x = ∑ k, TI k + ∑ k, TO k - (∑ k, GI k + ∑ k, GO k)) :
    ∑ k, (O k + S k) = -(∑ k, loss k) - (∑ p, br p) - (∑ k, Fr k) - x := by
  have h1 := Fintype.sum_congr _ _ h
  simp only [hl, hb, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at h1 hn ⊢
  linarith

variable (D : CompositeDevice mat Tmin Tmax τ)

lemma tmem (y : Place D.N) : D.temperature y ∈ (Icc Tmin Tmax) := by
  rcases y with z | z
  exacts [(D.body z.1).T_mem z.2.1 z.2.2, (D.body z.1).Tb_mem z.2.1 z.2.2]

lemma tms : Measurable D.temperature := by
  have h1 : Measurable fun z : Fin D.N × (Space × ℝ) => (D.body z.1).T z.2.1 z.2.2 := measurable_from_prod_countable_right fun k => (D.body k).measurable_T
  have h2 : Measurable fun z : Fin D.N × (Space × ℝ) => (D.body z.1).Tb z.2.1 z.2.2 := measurable_from_prod_countable_right fun k => (D.body k).measurable_Tb
  exact h1.sumElim h2

variable {r lam : ℝ → ℝ} {T0 : ℝ} (hp : 0 < Tmin) (hr : GoodRatio Tmin Tmax r) (h0 : T0 ∈ (Icc Tmin Tmax))
include hp hr h0

lemma wbd : ∃ C : ℝ, ∀ T ∈ (Icc Tmin Tmax), |(wr r T0) T| ≤ C :=
  ⟨(wr r T0) Tmin, fun T hT => by
    rw [abs_of_pos (wr_pos r T0 T)]
    exact hr.wr_antitone hp h0 ⟨le_rfl, hT.1.trans hT.2⟩ hT hT.1⟩

lemma wms {u : X → ℝ} (hu : Measurable u) (hm : ∀ x, u x ∈ (Icc Tmin Tmax)) : Measurable fun x => (wr r T0) (u x) := by
  obtain ⟨K, hK⟩ := hr.wr_lipschitz hp h0
  exact cmeas hK.continuousOn hu hm

lemma wint {u : X → ℝ} (hu : Measurable u) (hm : ∀ x, u x ∈ (Icc Tmin Tmax)) {f : X → ℝ} (hf : Integrable f μ) :
    Integrable (fun x => (wr r T0) (u x) * f x) μ := by
  obtain ⟨C, hC⟩ := wbd hp hr h0
  exact bdd (wms hp hr h0 hu hm) (fun x => hC _ (hm x)) hf

lemma lamF (hL : Measurable lam) (hB : ∃ C : ℝ, ∀ T ∈ (Icc Tmin Tmax), |lam T| ≤ C) :
    ∃ (ψ : ℝ → ℝ) (C : ℝ) (K : NNReal), Measurable ψ ∧ (∀ T ∈ (Icc Tmin Tmax), ψ T = (wr r T0) T * lam T) ∧ (∀ T ∈ (Icc Tmin Tmax), |ψ T| ≤ C) ∧ LipschitzOnWith K (primitiveLam r lam T0) (Icc Tmin Tmax) ∧
      ∀ᵐ s ∂volume.restrict (Icc Tmin Tmax), HasDerivAt (primitiveLam r lam T0) (ψ s) s := by
  have hle : Tmin ≤ Tmax := h0.1.trans h0.2
  obtain ⟨Cw, hCw⟩ := wbd hp hr h0
  obtain ⟨Cl, hCl⟩ := hB
  obtain ⟨ψ, hm1, he⟩ : ∃ ψ : ℝ → ℝ, Measurable ψ ∧ ∀ T ∈ (Icc Tmin Tmax), ψ T = (wr r T0) T * lam T :=
    ⟨fun s => (wr r T0) (max Tmin (min Tmax s)) * lam s, Measurable.mul (wms hp hr h0 (measurable_const.max (measurable_const.min measurable_id)) fun s =>
      ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩) hL, fun T hT => by simp only [min_eq_right hT.2, max_eq_right hT.1]⟩
  have hfC : ∀ T ∈ (Icc Tmin Tmax), |(wr r T0) T * lam T| ≤ Cw * Cl := by
    intro T hT
    rw [abs_mul]
    exact mul_le_mul (hCw T hT) (hCl T hT) (abs_nonneg _) ((abs_nonneg _).trans (hCw T hT))
  have hC1 : ∀ T ∈ (Icc Tmin Tmax), |ψ T| ≤ Cw * Cl := fun T hT => by rw [he T hT]; exact hfC T hT
  have hfi : IntervalIntegrable (fun s => (wr r T0) s * lam s) volume Tmin Tmax := by
    have hψi : IntervalIntegrable ψ volume Tmin Tmax := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
      exact Integrable.of_bound hm1.aestronglyMeasurable (Cw * Cl) ((ae_restrict_iff' measurableSet_Ioc).2 ((ae_of_all _) fun T hT => hC1 T ⟨hT.1.le, hT.2⟩))
    refine (intervalIntegrable_congr fun T hT => ?_).1 hψi
    rw [uIoc_of_le hle] at hT
    exact he T ⟨hT.1.le, hT.2⟩
  have hu : uIcc Tmin Tmax = (Icc Tmin Tmax) := uIcc_of_le hle
  refine ⟨ψ, Cw * Cl, Real.toNNReal (Cw * Cl), hm1, he, hC1, ?_, ((ae_restrict_iff' measurableSet_Icc)).2 ?_⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hs : ∀ z ∈ (Icc Tmin Tmax), IntervalIntegrable (fun s => (wr r T0) s * lam s) volume T0 z := fun z hz =>
      hfi.mono_set (uIcc_subset_uIcc (hu.ge h0) (hu.ge hz))
    have h1 : (primitiveLam r lam T0) x - (primitiveLam r lam T0) y = ∫ s in y..x, (wr r T0) s * lam s := intervalIntegral.integral_interval_sub_left (hs x hx) (hs y hy)
    rw [Real.dist_eq, h1, Real.coe_toNNReal _ ((abs_nonneg _).trans (hfC T0 h0))]
    have h2 : ∀ s ∈ uIoc y x, ‖wr r T0 s * lam s‖ ≤ Cw * Cl := fun s hs => hfC s (uIcc_subset_Icc hy hx (uIoc_subset_uIcc hs))
    exact intervalIntegral.norm_integral_le_of_norm_le_const h2
  · filter_upwards [hfi.ae_hasDerivAt_integral] with x hx hxI
    rw [he x hxI]
    exact hx (hu.ge hxI) T0 (hu.ge h0)

lemma blayer (hL : Measurable lam) (hB : ∃ C : ℝ, ∀ T ∈ (Icc Tmin Tmax), |lam T| ≤ C) (hA0 : ∀ T ∈ (Icc Tmin Tmax), Admissible mat T (r T) (lam T))
    (s : InterfaceState) (L : ThinLayer mat Tmin Tmax s) : 0 ≤ s.bracket r lam T0 := by
  obtain ⟨Kw, hw⟩ := hr.wr_lipschitz hp h0
  obtain ⟨ψ, C, KΛ, -, he, -, hK, hd1⟩ := lamF hp hr h0 hL hB
  have hl := L.l_pos.le
  have hu : uIcc 0 L.l = Icc 0 L.l := uIcc_of_le hl
  have hu' : ∀ (c : ℝ) (f v : ℝ → ℝ), IntervalIntegrable f volume 0 L.l → (∀ ζ ∈ Icc 0 L.l, v ζ = c + ∫ x in (0 : ℝ)..ζ, f x) → ∃ u : ℝ → ℝ,
      u 0 = c ∧ (∀ ζ ∈ Icc 0 L.l, u ζ = v ζ) ∧ AbsolutelyContinuousOnInterval u 0 L.l ∧ ∀ᵐ x : ℝ, x ∈ Ioo 0 L.l → HasDerivAt u (f x) x := by
    intro c f v hf hv
    have h1 : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 L.l := (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
    refine ⟨fun ζ => c + ∫ x in (0 : ℝ)..ζ, f x, by simp, fun ζ hζ => (hv ζ hζ).symm,
      h1.add (hf.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc), ?_⟩
    filter_upwards [hf.ae_hasDerivAt_integral] with x hx hxm
    exact (hx (hu.ge (Ioo_subset_Icc_self hxm)) 0 left_mem_uIcc).const_add c
  obtain ⟨T, hT, hTe, hTac, hTd⟩ := hu' _ _ _ L.integrable_dT L.T_eq
  obtain ⟨q, hq, hqe, hqac, hqd⟩ := hu' _ _ _ L.integrable_dq L.q_eq
  have hm : MapsTo T (uIcc 0 L.l) (Icc Tmin Tmax) := fun x hx => by rw [hu] at hx; rw [hTe x hx]; exact L.T_mem x hx
  have hm' : ∀ x ∈ Ioo 0 L.l, T x ∈ (Icc Tmin Tmax) := fun x hx => hm (hu.ge (Ioo_subset_Icc_self hx))
  have key : 0 ≤ (wr r T0) (T L.l) * q L.l - s.jn * (primitiveLam r lam T0) (T L.l) - ((wr r T0) (T 0) * q 0 - s.jn * (primitiveLam r lam T0) (T 0)) := by
    refine ac_mono (φ := fun ζ => (wr r T0) (T ζ) * q ζ - s.jn * (primitiveLam r lam T0) (T ζ)) hl
      (((hw.comp_absolutelyContinuousOnInterval hm hTac).mul hqac).sub ((hK.comp_absolutelyContinuousOnInterval hm hTac).const_mul s.jn)) ?_
    filter_upwards [hTd, hqd, cder hw (hr.wr_deriv hp h0) hTd hm', cder hK hd1 hTd hm', ((ae_restrict_iff' measurableSet_Icc)).1 L.transport,
      ((ae_restrict_iff' measurableSet_Icc)).1 L.energy] with x h1 h2 h3 h4 h5 h6 hx
    have hxI : x ∈ Icc 0 L.l := Ioo_subset_Icc_self hx
    refine ⟨-(r (T x) * (wr r T0) (T x) / T x) * L.dT x * q x + (wr r T0) (T x) * L.dq x - s.jn * (ψ (T x) * L.dT x), ?_,
      ((h3 hx).mul (h2 hx)).sub ((h4 hx).const_mul s.jn)⟩
    rw [hTe x hxI, hqe x hxI, he _ (L.T_mem x hxI)]
    have hA := hA0 _ (L.T_mem x hxI) (L.entry x) (s.jn • L.n) (-L.dT x • L.n)
    have e1 : (mat (L.entry x) (L.T x)).q (s.jn • L.n) (-L.dT x • L.n) ⬝ᵥ (-L.dT x • L.n) = -L.dT x * L.q x := by
      rw [h5 hxI, dotProduct_smul, smul_eq_mul]
    have e2 : (s.jn • L.n) ⬝ᵥ (-L.dT x • L.n) = -(s.jn * L.dT x) := by
      rw [smul_dotProduct, dotProduct_smul, L.unit, smul_eq_mul, smul_eq_mul]
      ring
    unfold Coeffs.M at hA
    rw [e1, e2, ← h6 hxI] at hA
    refine (mul_nonneg (wr_pos r T0 (L.T x)).le hA).trans_eq ?_
    ring
  rw [hTe _ (right_mem_Icc.2 hl), L.T_end, hqe _ (right_mem_Icc.2 hl), L.q_end, hT, hq] at key
  unfold InterfaceState.bracket
  linarith

lemma bH1 {Ω : Set Space} (s : WeakBody mat Tmin Tmax τ Ω) : ∀ᵐ t ∂(Measure.restrict volume (Ioc 0 τ)), MemH1 Ω (fun x => s.T x t) (fun x => -s.g x t) := by
  haveI : IsFiniteMeasure (volume.restrict Ω : Measure Space) := isFiniteMeasure_restrict.2 s.domain.isBounded.measure_lt_top.ne
  have hsq : ∀ i, ∀ᵐ t ∂(Measure.restrict volume (Ioc 0 τ)), Integrable (fun x => s.g x t i ^ 2) (volume.restrict Ω) := by
    intro i
    have h1 : Integrable (fun p : (Space × ℝ) => s.g p.1 p.2 i ^ 2) ((volume.restrict Ω).prod (Measure.restrict volume (Ioc 0 τ))) := (memLp_pi_iff.1 s.mem_g i).integrable_sq
    exact h1.prod_left_ae
  filter_upwards [ae_all_iff.2 hsq, ae_restrict_of_ae s.weak_grad] with t ht hw
  have hin : Measurable fun x : Space => (x, t) := measurable_id.prodMk measurable_const
  have hm : Measurable fun x => s.T x t := s.measurable_T.comp hin
  have hm' : Measurable fun x => s.g x t := s.measurable_g.comp hin
  have hg : MemLp (fun x => s.g x t) 2 (volume.restrict Ω) :=
    memLp_pi_iff.2 fun i => (memLp_two_iff_integrable_sq ((measurable_pi_apply i).comp hm').aestronglyMeasurable).2 (ht i)
  refine ⟨MemLp.of_bound hm.aestronglyMeasurable Tmax ((ae_of_all _) fun x => ?_), hg.neg, hw⟩
  rw [Real.norm_eq_abs, abs_of_pos (hp.trans_le (s.T_mem x t).1)]
  exact (s.T_mem x t).2


lemma bloss {Ω : Set Space} (s : WeakBody mat Tmin Tmax τ Ω) {ψ : ℝ → ℝ} (hm1 : Measurable ψ) (he : ∀ T ∈ (Icc Tmin Tmax), ψ T = (wr r T0) T * lam T) {C : ℝ}
    (hC1 : ∀ T ∈ (Icc Tmin Tmax), |ψ T| ≤ C) :
    ∫ y, s.loss r lam T0 y.1 y.2 ∂bodyMeasure Ω τ =
      ∫ y, (wr r T0) (s.T y.1 y.2) * ((mat (s.entry y.1 y.2) (s.T y.1 y.2)).M (s.T y.1 y.2) (r (s.T y.1 y.2)) (s.J y.1 y.2) (s.g y.1 y.2)) ∂bodyMeasure Ω τ + ∫ y, ψ (s.T y.1 y.2) * (s.J y.1 y.2 ⬝ᵥ s.g y.1 y.2) ∂bodyMeasure Ω τ := by
  obtain ⟨Cr, hCr⟩ := hr.bounded
  have hib : ∀ y : (Space × ℝ), |(s.T y.1 y.2)⁻¹| ≤ Tmin⁻¹ := by
    intro y
    have hT := (s.T_mem y.1 y.2).1
    rw [abs_of_pos (inv_pos.2 (hp.trans_le hT))]
    exact inv_anti₀ hp hT
  have h1 : Integrable (fun y : (Space × ℝ) => r (s.T y.1 y.2) * ((s.T y.1 y.2)⁻¹ * (s.q y.1 y.2 ⬝ᵥ s.g y.1 y.2)) + s.J y.1 y.2 ⬝ᵥ s.E y.1 y.2) (bodyMeasure Ω τ) :=
    (bdd (hr.measurable.comp s.measurable_T) (fun _ => hCr _ (s.T_mem _ _)) (bdd s.measurable_T.inv hib (doti s.mem_q s.mem_g))).add
      (doti s.mem_J s.mem_E)
  have h2 : Integrable (fun y : (Space × ℝ) => ((mat (s.entry y.1 y.2) (s.T y.1 y.2)).M (s.T y.1 y.2) (r (s.T y.1 y.2)) (s.J y.1 y.2) (s.g y.1 y.2))) (bodyMeasure Ω τ) := by
    refine h1.congr ?_
    filter_upwards [s.transport] with y hy
    simp only [Coeffs.M]
    rw [← hy.1, ← hy.2]
    ring
  have h3 := wint hp hr h0 s.measurable_T (fun _ => s.T_mem _ _) h2
  have h4 := bdd (hm1.comp s.measurable_T) (fun _ => hC1 _ (s.T_mem _ _)) (doti s.mem_J s.mem_g)
  refine Eq.trans (integral_congr_ae ((ae_of_all _) fun y => ?_)) (integral_add h3 h4)
  show s.loss r lam T0 y.1 y.2 = _ + ψ (s.T y.1 y.2) * (s.J y.1 y.2 ⬝ᵥ s.g y.1 y.2)
  unfold WeakBody.loss
  rw [he _ (s.T_mem y.1 y.2)]
  ring


lemma csum {Λ ψ : ℝ → ℝ} {C : ℝ} {K : NNReal} (hm1 : Measurable ψ) (hC1 : ∀ T ∈ (Icc Tmin Tmax), |ψ T| ≤ C) (hK : LipschitzOnWith K Λ (Icc Tmin Tmax))
    (hd1 : ∀ᵐ s ∂volume.restrict (Icc Tmin Tmax), HasDerivAt Λ (ψ s) s) :
    ∑ k, -∫ y, ψ ((D.body k).T y.1 y.2) * ((D.body k).J y.1 y.2 ⬝ᵥ (D.body k).g y.1 y.2) ∂(bodyMeasure (D.Ω k) τ) +
      ∑ p, ∫ y, D.jn p y.1 y.2 * (Λ ((D.body (D.side2 p)).Tb y.1 y.2) - Λ ((D.body (D.side1 p)).Tb y.1 y.2)) ∂((area.restrict (D.Γ p)).prod (volume.restrict (Ioc 0 τ))) = 0 := by
  have h := D.no_net_current K Λ hK (fun k x t => ψ ((D.body k).T x t) • -(D.body k).g x t) (fun k => by
    have hm : Measurable fun y : (Space × ℝ) => ψ ((D.body k).T y.1 y.2) • -(D.body k).g y.1 y.2 := (hm1.comp (D.body k).measurable_T).smul (D.body k).measurable_g.neg
    refine ⟨hm, (D.body k).mem_g.of_le_mul hm.aestronglyMeasurable (c := C) ((ae_of_all _) fun y => ?_), ?_⟩
    · rw [norm_smul, norm_neg]
      exact mul_le_mul_of_nonneg_right (hC1 _ ((D.body k).T_mem y.1 y.2)) (norm_nonneg _)
    · filter_upwards [bH1 hp hr h0 (D.body k)] with t ht
      exact (prove_chain (D.body k).domain.isOpen (D.body k).domain.isBounded (h0.1.trans h0.2) ht ((ae_of_all _) fun x => (D.body k).T_mem x t) hK hm1 hC1 hd1).weak)
  refine Eq.trans (congrArg (· + _) (Finset.sum_congr rfl fun k _ => ?_)) h
  rw [← integral_neg]
  refine integral_congr_ae ((ae_of_all _) fun y => ?_)
  show -(ψ ((D.body k).T y.1 y.2) * ((D.body k).J y.1 y.2 ⬝ᵥ (D.body k).g y.1 y.2)) = (D.body k).J y.1 y.2 ⬝ᵥ (ψ ((D.body k).T y.1 y.2) • -(D.body k).g y.1 y.2)
  rw [dotProduct_smul, dotProduct_neg, smul_eq_mul, mul_neg]

lemma bsurf (k : Fin D.N) :
    ∫ y, (wr r T0) ((D.body k).Tb y.1 y.2) * (D.body k).j y.1 y.2 ∂(surfaceMeasure (D.Ω k) τ) = (∫ y, wr r T0 ((D.body k).Tb y.1 y.2) * D.outer k y.1 y.2 ∂surfaceMeasure (D.Ω k) τ) + (∫ y, wr r T0 ((D.body k).Tb y.1 y.2) * D.takeOn k y.1 y.2 ∂surfaceMeasure (D.Ω k) τ) - (∫ y, wr r T0 ((D.body k).Tb y.1 y.2) * D.giveOn k y.1 y.2 ∂surfaceMeasure (D.Ω k) τ) +
        ∑ p, ((if D.side2 p = k then (∫ y, wr r T0 ((D.body k).Tb y.1 y.2) * D.q2 p y.1 y.2 ∂(area.restrict (D.Γ p)).prod (volume.restrict (Ioc 0 τ))) else 0) - if D.side1 p = k then (∫ y, wr r T0 ((D.body k).Tb y.1 y.2) * D.q1 p y.1 y.2 ∂(area.restrict (D.Γ p)).prod (volume.restrict (Ioc 0 τ))) else 0) := by
  have a : ∀ f : (Space × ℝ) → ℝ, Integrable f (surfaceMeasure (D.Ω k) τ) → Integrable (fun y => (wr r T0) ((D.body k).Tb y.1 y.2) * f y) (surfaceMeasure (D.Ω k) τ) :=
    fun f hf => wint hp hr h0 (D.body k).measurable_Tb (fun y => (D.body k).Tb_mem y.1 y.2) hf
  have hgo : Integrable (fun y : (Space × ℝ) => D.giveOn k y.1 y.2) (surfaceMeasure (D.Ω k) τ) := (D.integrable_exchange k).2.2.1
  have hto : Integrable (fun y : (Space × ℝ) => D.takeOn k y.1 y.2) (surfaceMeasure (D.Ω k) τ) := (D.integrable_exchange k).2.2.2
  have t2 : ∀ p, D.side2 p = k → Integrable (fun y : (Space × ℝ) => (D.Γ p).indicator (fun x => D.q2 p x y.2) y.1) (surfaceMeasure (D.Ω k) τ) ∧
      ∫ y, (wr r T0) ((D.body k).Tb y.1 y.2) * (D.Γ p).indicator (fun x => D.q2 p x y.2) y.1 ∂(surfaceMeasure (D.Ω k) τ) = (∫ y, wr r T0 ((D.body k).Tb y.1 y.2) * D.q2 p y.1 y.2 ∂(area.restrict (D.Γ p)).prod (volume.restrict (Ioc 0 τ))) := by
    intro p h
    have hs : D.Γ p ⊆ frontier (D.Ω k) := by
      rw [← h]
      exact fun _ hx => (D.Γ_subset p hx).2
    exact iface (D.body k).domain (D.Γ_measurable p) hs (D.integrable_interface p).2.2 fun y => (wr r T0) ((D.body k).Tb y.1 y.2)
  have t1 : ∀ p, D.side1 p = k → Integrable (fun y : (Space × ℝ) => (D.Γ p).indicator (fun x => D.q1 p x y.2) y.1) (surfaceMeasure (D.Ω k) τ) ∧
      ∫ y, (wr r T0) ((D.body k).Tb y.1 y.2) * (D.Γ p).indicator (fun x => D.q1 p x y.2) y.1 ∂(surfaceMeasure (D.Ω k) τ) = (∫ y, wr r T0 ((D.body k).Tb y.1 y.2) * D.q1 p y.1 y.2 ∂(area.restrict (D.Γ p)).prod (volume.restrict (Ioc 0 τ))) := by
    intro p h
    have hs : D.Γ p ⊆ frontier (D.Ω k) := by
      rw [← h]
      exact fun _ hx => (D.Γ_subset p hx).1
    exact iface (D.body k).domain (D.Γ_measurable p) hs (D.integrable_interface p).2.1 fun y => (wr r T0) ((D.body k).Tb y.1 y.2)
  have t := fun p => ite2 (μ := (surfaceMeasure (D.Ω k) τ)) (b := fun y => (wr r T0) ((D.body k).Tb y.1 y.2)) (fun {f} hf => a f hf) (D.side2 p = k) (D.side1 p = k) (t2 p) (t1 p)
  have hS := ssum (μ := (surfaceMeasure (D.Ω k) τ)) (b := fun y => (wr r T0) ((D.body k).Tb y.1 y.2)) (j := fun y => (D.body k).j y.1 y.2) (o := fun y => D.outer k y.1 y.2) (t := fun y => D.takeOn k y.1 y.2)
    (g := fun y => D.giveOn k y.1 y.2) (F := fun p y => (if D.side2 p = k then (D.Γ p).indicator (fun x => D.q2 p x y.2) y.1 else 0) -
      if D.side1 p = k then (D.Γ p).indicator (fun x => D.q1 p x y.2) y.1 else 0)
    (D.surface_heat k) (a _ (D.integrable_outer k)) (a _ hto) (a _ hgo) fun p => a _ (t p).1
  rw [hS]
  congr 1
  exact Finset.sum_congr rfl fun p _ => (t p).2

lemma bbody (k : Fin D.N) :
    ∫ y, (wr r T0) ((D.body k).T y.1 y.2) * (D.body k).f y.1 y.2 ∂(bodyMeasure (D.Ω k) τ) = (∫ y, wr r T0 ((D.body k).T y.1 y.2) * D.supply k y.1 y.2 ∂bodyMeasure (D.Ω k) τ) + (∫ y, wr r T0 ((D.body k).T y.1 y.2) * D.friction k y.1 y.2 ∂bodyMeasure (D.Ω k) τ) - (∫ y, wr r T0 ((D.body k).T y.1 y.2) * D.giveIn k y.1 y.2 ∂bodyMeasure (D.Ω k) τ) + (∫ y, wr r T0 ((D.body k).T y.1 y.2) * D.takeIn k y.1 y.2 ∂bodyMeasure (D.Ω k) τ) := by
  have a : ∀ f : (Space × ℝ) → ℝ, Integrable f (bodyMeasure (D.Ω k) τ) → Integrable (fun y => (wr r T0) ((D.body k).T y.1 y.2) * f y) (bodyMeasure (D.Ω k) τ) :=
    fun f hf => wint hp hr h0 (D.body k).measurable_T (fun y => (D.body k).T_mem y.1 y.2) hf
  have hgi : Integrable (fun y : (Space × ℝ) => D.giveIn k y.1 y.2) (bodyMeasure (D.Ω k) τ) := (D.integrable_exchange k).1
  have hti : Integrable (fun y : (Space × ℝ) => D.takeIn k y.1 y.2) (bodyMeasure (D.Ω k) τ) := (D.integrable_exchange k).2.1
  have h : ∀ᵐ y ∂(bodyMeasure (D.Ω k) τ), (D.body k).f y.1 y.2 = D.supply k y.1 y.2 + D.friction k y.1 y.2 - D.giveIn k y.1 y.2 + ∑ _p : Fin 1, D.takeIn k y.1 y.2 := by
    filter_upwards [D.inner_heat k] with y hy
    rw [hy, Fin.sum_univ_one]
    ring
  have hB := ssum (μ := (bodyMeasure (D.Ω k) τ)) (b := fun y => (wr r T0) ((D.body k).T y.1 y.2)) (j := fun y => (D.body k).f y.1 y.2) (o := fun y => D.supply k y.1 y.2) (t := fun y => D.friction k y.1 y.2)
    (g := fun y => D.giveIn k y.1 y.2) (F := fun (_ : Fin 1) y => D.takeIn k y.1 y.2) h
    (a _ (D.integrable_supply k)) (a _ (D.integrable_friction k)) (a _ hgi) fun _ => a _ hti
  rw [hB, Fin.sum_univ_one]

lemma bsum (k : Fin D.N) :
    (∫ y, wr r T0 ((D.body k).Tb y.1 y.2) * D.outer k y.1 y.2 ∂surfaceMeasure (D.Ω k) τ) + (∫ y, wr r T0 ((D.body k).Tb y.1 y.2) * D.takeOn k y.1 y.2 ∂surfaceMeasure (D.Ω k) τ) - (∫ y, wr r T0 ((D.body k).Tb y.1 y.2) * D.giveOn k y.1 y.2 ∂surfaceMeasure (D.Ω k) τ) +
        ∑ p, ((if D.side2 p = k then (∫ y, wr r T0 ((D.body k).Tb y.1 y.2) * D.q2 p y.1 y.2 ∂(area.restrict (D.Γ p)).prod (volume.restrict (Ioc 0 τ))) else 0) - if D.side1 p = k then (∫ y, wr r T0 ((D.body k).Tb y.1 y.2) * D.q1 p y.1 y.2 ∂(area.restrict (D.Γ p)).prod (volume.restrict (Ioc 0 τ))) else 0) +
      ((∫ y, wr r T0 ((D.body k).T y.1 y.2) * D.supply k y.1 y.2 ∂bodyMeasure (D.Ω k) τ) + (∫ y, wr r T0 ((D.body k).T y.1 y.2) * D.friction k y.1 y.2 ∂bodyMeasure (D.Ω k) τ) - (∫ y, wr r T0 ((D.body k).T y.1 y.2) * D.giveIn k y.1 y.2 ∂bodyMeasure (D.Ω k) τ) + (∫ y, wr r T0 ((D.body k).T y.1 y.2) * D.takeIn k y.1 y.2 ∂bodyMeasure (D.Ω k) τ)) = -∫ y, (wr r T0) ((D.body k).T y.1 y.2) * ((mat ((D.body k).entry y.1 y.2) ((D.body k).T y.1 y.2)).M ((D.body k).T y.1 y.2) (r ((D.body k).T y.1 y.2)) ((D.body k).J y.1 y.2) ((D.body k).g y.1 y.2)) ∂(bodyMeasure (D.Ω k) τ) := by
  rw [← bsurf D hp hr h0 k, ← bbody D hp hr h0 k]
  exact (D.body k).balance hp hr h0

lemma xsum :
    ∫ y, ((wr r T0) (D.temperature y.2) - (wr r T0) (D.temperature y.1)) ∂D.exchange =
      ∑ k, (∫ y, wr r T0 ((D.body k).T y.1 y.2) * D.takeIn k y.1 y.2 ∂bodyMeasure (D.Ω k) τ) + ∑ k, (∫ y, wr r T0 ((D.body k).Tb y.1 y.2) * D.takeOn k y.1 y.2 ∂surfaceMeasure (D.Ω k) τ) - (∑ k, (∫ y, wr r T0 ((D.body k).T y.1 y.2) * D.giveIn k y.1 y.2 ∂bodyMeasure (D.Ω k) τ) + ∑ k, (∫ y, wr r T0 ((D.body k).Tb y.1 y.2) * D.giveOn k y.1 y.2 ∂surfaceMeasure (D.Ω k) τ)) := by
  haveI := D.finite_exchange
  obtain ⟨C, hC⟩ := wbd hp hr h0
  have hF : Measurable fun y => (wr r T0) (D.temperature y) := wms hp hr h0 (tms D) (tmem D)
  have hC' : ∀ y, |(wr r T0) (D.temperature y)| ≤ C := fun y => hC _ (tmem D y)
  have i : ∀ {e : Place D.N × Place D.N → Place D.N}, Measurable e → Integrable (fun y => (wr r T0) (D.temperature (e y))) D.exchange ∧
      ∫ y, (wr r T0) (D.temperature (e y)) ∂D.exchange = ∫ y, (wr r T0) (D.temperature y) ∂D.exchange.map e := fun he =>
    ⟨Integrable.of_bound (hF.comp he).aestronglyMeasurable C ((ae_of_all _) fun y => hC' _), (integral_map he.aemeasurable hF.aestronglyMeasurable).symm⟩
  have q := D.integrable_exchange
  have n := D.exchange_nonneg
  rw [integral_sub (i measurable_snd).1 (i measurable_fst).1, (i measurable_snd).2, (i measurable_fst).2,
    iexch inferInstance (fun k => (q k).2.1) (fun k => (q k).2.2.2) (fun k x t => ⟨(n k x t).2.1, (n k x t).2.2.2⟩) D.take_density hF hC',
    iexch inferInstance (fun k => (q k).1) (fun k => (q k).2.2.1) (fun k x t => ⟨(n k x t).1, (n k x t).2.2.1⟩) D.give_density hF hC']
  rfl

lemma bint {K : NNReal} (hK : LipschitzOnWith K (primitiveLam r lam T0) (Icc Tmin Tmax)) (p : Fin D.P) :
    ∫ y, (D.interfaceState p y.1 y.2).bracket r lam T0 ∂((area.restrict (D.Γ p)).prod (volume.restrict (Ioc 0 τ))) = ((∫ y, wr r T0 ((D.body (D.side2 p)).Tb y.1 y.2) * D.q2 p y.1 y.2 ∂(area.restrict (D.Γ p)).prod (volume.restrict (Ioc 0 τ))) - (∫ y, wr r T0 ((D.body (D.side1 p)).Tb y.1 y.2) * D.q1 p y.1 y.2 ∂(area.restrict (D.Γ p)).prod (volume.restrict (Ioc 0 τ)))) -
      ∫ y, D.jn p y.1 y.2 * ((primitiveLam r lam T0) ((D.body (D.side2 p)).Tb y.1 y.2) - (primitiveLam r lam T0) ((D.body (D.side1 p)).Tb y.1 y.2)) ∂((area.restrict (D.Γ p)).prod (volume.restrict (Ioc 0 τ))) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hK.continuousOn
  obtain ⟨hj, h1, h2⟩ := D.integrable_interface p
  have m := fun k (y : (Space × ℝ)) => (D.body k).Tb_mem y.1 y.2
  have lm := fun k => cmeas hK.continuousOn (D.body k).measurable_Tb (m k)
  have i2 := wint hp hr h0 (D.body (D.side2 p)).measurable_Tb (m _) h2
  have i1 := wint hp hr h0 (D.body (D.side1 p)).measurable_Tb (m _) h1
  have i3 := (bdd ((lm (D.side2 p)).sub (lm (D.side1 p))) (C := C + C)
    (fun y => (norm_sub_le _ _).trans (add_le_add (hC _ (m _ y)) (hC _ (m _ y)))) hj).congr ((ae_of_all _) fun y => mul_comm _ _)
  exact (integral_sub (i2.sub i1) i3).trans (congrArg (· - _) (integral_sub i2 i1))

end CompositeAux

open CompositeAux

/-- The bracket of the interface term is not negative in each of the cases (a), (b) and (c). -/
theorem prove_interface_bracket (hpos : 0 < Tmin) {r lam : ℝ → ℝ} (hr : GoodRatio Tmin Tmax r) (hlam : Measurable lam)
    (hlamb : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |lam T| ≤ C) (hadm : ∀ T ∈ Icc Tmin Tmax, Admissible mat T (r T) (lam T)) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax)
    (s : InterfaceState) (h1 : s.T1 ∈ Icc Tmin Tmax) (h2 : s.T2 ∈ Icc Tmin Tmax) (h : InterfaceCase mat Tmin Tmax s) : 0 ≤ s.bracket r lam T0 := by
  cases h with
  | resistance hT hP =>
    unfold InterfaceState.bracket
    rw [hT]
    linarith [mul_nonneg (wr_pos r T0 s.T2).le hP]
  | thermal hj hP h12 h21 =>
    unfold InterfaceState.bracket
    rw [hj]
    rcases lt_trichotomy s.T1 s.T2 with hlt | heq | hgt
    · have hw := hr.wr_antitone hpos hT0 h1 h2 hlt.le
      have a1 := mul_nonneg (wr_pos r T0 s.T2).le hP
      have a2 := mul_nonneg (sub_nonneg.2 hw) (neg_nonneg.2 (h21 hlt))
      linarith
    · rw [heq]
      linarith [mul_nonneg (wr_pos r T0 s.T2).le hP]
    · have hw := hr.wr_antitone hpos hT0 h2 h1 hgt.le
      have a1 := mul_nonneg (wr_pos r T0 s.T1).le hP
      have a2 := mul_nonneg (sub_nonneg.2 hw) (h12 hgt)
      linarith
  | layer L => exact blayer hpos hr hT0 hlam hlamb hadm s L

/-- The loss formula for a device of several bodies: to the losses inside the bodies come the interface term, friction, and the exchange of heat at a distance. -/
theorem prove_composite_formula (D : CompositeDevice mat Tmin Tmax τ) (hpos : 0 < Tmin) {r lam : ℝ → ℝ} (hr : GoodRatio Tmin Tmax r) (hlam : Measurable lam)
    (hlamb : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |lam T| ≤ C) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) :
    D.weightedHeat (wr r T0) = -(∑ k, ∫ y, (D.body k).loss r lam T0 y.1 y.2 ∂bodyMeasure (D.Ω k) τ) -
      (∑ p, ∫ y, (D.interfaceState p y.1 y.2).bracket r lam T0 ∂(area.restrict (D.Γ p)).prod (volume.restrict (Ioc 0 τ))) -
      (∑ k, ∫ y, wr r T0 ((D.body k).T y.1 y.2) * D.friction k y.1 y.2 ∂bodyMeasure (D.Ω k) τ) -
      ∫ y, (wr r T0 (D.temperature y.2) - wr r T0 (D.temperature y.1)) ∂D.exchange := by
  obtain ⟨ψ, C, K, hm, he, hC, hK, hd⟩ := lamF hpos hr hT0 hlam hlamb
  unfold CompositeDevice.weightedHeat
  refine book _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun k => bsum D hpos hr hT0 k) ?_ (fun k => bloss hpos hr hT0 (D.body k) hm he hC)
    (fun p => bint D hpos hr hT0 hK p) (csum D hpos hr hT0 hm hC hK hd) (xsum D hpos hr hT0)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]

/-- The law for a device of several bodies, if at almost every place of the interfaces one of the cases (a), (b), (c) holds. -/
theorem prove_composite_law (D : CompositeDevice mat Tmin Tmax τ) (hpos : 0 < Tmin) {r lam : ℝ → ℝ} (hr : GoodRatio Tmin Tmax r) (hlam : Measurable lam)
    (hlamb : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |lam T| ≤ C) (hadm : ∀ T ∈ Icc Tmin Tmax, Admissible mat T (r T) (lam T)) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax)
    (hcase : ∀ p, ∀ᵐ y ∂(area.restrict (D.Γ p)).prod (volume.restrict (Ioc 0 τ)), InterfaceCase mat Tmin Tmax (D.interfaceState p y.1 y.2)) :
    D.weightedHeat (wr r T0) ≤ 0 := by
  rw [prove_composite_formula D hpos hr hlam hlamb hT0]
  have h1 : 0 ≤ ∑ k, ∫ y, (D.body k).loss r lam T0 y.1 y.2 ∂bodyMeasure (D.Ω k) τ :=
    Finset.sum_nonneg fun k _ => integral_nonneg fun y =>
      mul_nonneg (wr_pos _ _ _).le (hadm _ ((D.body k).T_mem y.1 y.2) _ _ _)
  have h2 : 0 ≤ ∑ p, ∫ y, (D.interfaceState p y.1 y.2).bracket r lam T0 ∂(area.restrict (D.Γ p)).prod (volume.restrict (Ioc 0 τ)) := by
    refine Finset.sum_nonneg fun p _ => integral_nonneg_of_ae ?_
    filter_upwards [hcase p] with y hy
    exact prove_interface_bracket hpos hr hlam hlamb hadm hT0 _ ((D.body _).Tb_mem _ _) ((D.body _).Tb_mem _ _) hy
  have h3 : 0 ≤ ∑ k, ∫ y, wr r T0 ((D.body k).T y.1 y.2) * D.friction k y.1 y.2 ∂bodyMeasure (D.Ω k) τ :=
    Finset.sum_nonneg fun k _ => integral_nonneg fun y => mul_nonneg (wr_pos _ _ _).le (D.friction_nonneg k y.1 y.2)
  have h4 : 0 ≤ ∫ y, (wr r T0 (D.temperature y.2) - wr r T0 (D.temperature y.1)) ∂D.exchange := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [D.downhill] with y hy
    exact sub_nonneg.2 (hr.wr_antitone hpos hT0 (tmem D y.2) (tmem D y.1) hy)
  linarith

end MaterialSecondLaw
