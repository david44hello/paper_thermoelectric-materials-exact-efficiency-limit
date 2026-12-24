/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.Composite
public import MaterialSecondLaw.Proofs.ExchangeHeat
public import MaterialSecondLaw.Proofs.Moving

/-! # Proposition 2 for devices of moving bodies -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

namespace MaterialSecondLaw

open CompositeAux

namespace MovingDeviceAux

variable {ι : Type*} {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ} {X : Type*} [MeasurableSpace X] {μ : Measure X}

lemma surf_mem {Ω : Set Space} (hΩ : IsBoundedLipschitzDomain Ω) : ∀ᵐ y ∂surfaceMeasure Ω τ, y.1 ∈ closure Ω := by
  have h : ∀ᵐ x ∂area.restrict (frontier Ω), x ∈ closure Ω := (ae_restrict_mem isClosed_frontier.measurableSet).mono fun x hx => frontier_subset_closure hx
  exact Measure.quasiMeasurePreserving_fst.ae h

lemma body_mem {Ω : Set Space} (hΩ : IsBoundedLipschitzDomain Ω) : ∀ᵐ y ∂bodyMeasure Ω τ, y.1 ∈ closure Ω := by
  have h : ∀ᵐ x ∂(volume : Measure Space).restrict Ω, x ∈ closure Ω := (ae_restrict_mem hΩ.isOpen.measurableSet).mono fun x hx => subset_closure hx
  exact Measure.quasiMeasurePreserving_fst.ae h

/-- A field of the body `s` on the surface or inside is almost everywhere equal to its measurable version. -/
lemma pull_surf (s : MovingBody mat Tmin Tmax τ) {F : Type*} (f : Space → ℝ → F) : ∀ᵐ y ∂surfaceMeasure (s.Ω 0) τ, s.pull f y.1 y.2 = s.mpull f y.1 y.2 := by
  filter_upwards [surf_mem s.domain] with y hy
  exact (s.mpull_eq f hy y.2).symm

lemma pull_body (s : MovingBody mat Tmin Tmax τ) {F : Type*} (f : Space → ℝ → F) : ∀ᵐ y ∂bodyMeasure (s.Ω 0) τ, s.pull f y.1 y.2 = s.mpull f y.1 y.2 := by
  filter_upwards [body_mem s.domain] with y hy
  exact (s.mpull_eq f hy y.2).symm

variable (D : MovingDevice mat Tmin Tmax τ)

/-- The surface temperature of the body `k` at the place of the particle `y` of side 1 of the contact `p`. -/
def U (k : Fin D.N) (p : Fin D.P) (y : Space × ℝ) : ℝ := (D.body k).Tb ((D.body (D.side1 p)).Z y.2 0 y.1) y.2

lemma U_meas (k : Fin D.N) (p : Fin D.P) : Measurable (U D k p) :=
  (D.body k).measurable.2.2.2.comp (((D.body (D.side1 p)).measurable_Z.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))).prodMk measurable_snd)

lemma U_mem (k : Fin D.N) (p : Fin D.P) (y : Space × ℝ) : U D k p y ∈ Icc Tmin Tmax := (D.body k).Tb_mem _ _

lemma U_eq (k : Fin D.N) (p : Fin D.P) : ∀ᵐ y ∂(surfaceMeasure ((D.body (D.side1 p)).Ω 0) τ).restrict (D.Γ p),
    (D.body k).Tb ((D.body (D.side1 p)).X y.2 0 y.1) y.2 = U D k p y := by
  filter_upwards [ae_restrict_of_ae (surf_mem (D.body (D.side1 p)).domain)] with y hy
  rw [U, (D.body (D.side1 p)).Z_eq hy]

/-- The measurable version of the temperature of a particle. -/
def temp (y : Place D.N) : ℝ := Sum.elim (fun z => (D.body z.1).mpull (D.body z.1).T z.2.1 z.2.2) (fun z => (D.body z.1).mpull (D.body z.1).Tb z.2.1 z.2.2) y

lemma temp_mem (y : Place D.N) : temp D y ∈ Icc Tmin Tmax := by
  rcases y with z | z
  exacts [(D.body z.1).T_mem _ _, (D.body z.1).Tb_mem _ _]

lemma temp_meas : Measurable (temp D) := by
  have h1 : Measurable fun z : Fin D.N × (Space × ℝ) => (D.body z.1).mpull (D.body z.1).T z.2.1 z.2.2 := measurable_from_prod_countable_right fun k => (D.body k).measurable_mpull (D.body k).measurable.1
  have h2 : Measurable fun z : Fin D.N × (Space × ℝ) => (D.body z.1).mpull (D.body z.1).Tb z.2.1 z.2.2 := measurable_from_prod_countable_right fun k => (D.body k).measurable_mpull (D.body k).measurable.2.2.2
  exact h1.sumElim h2

lemma temperature_mem (y : Place D.N) : D.temperature y ∈ Icc Tmin Tmax := by
  rcases y with z | z
  exacts [(D.body z.1).T_mem _ _, (D.body z.1).Tb_mem _ _]

/-- Both versions of the temperature agree almost everywhere for a measure with densities on the bodies and their surfaces. -/
lemma temp_ae {ν : Measure (Place D.N)} {a b : Fin D.N → Space → ℝ → ℝ}
    (hν : ν = (Measure.sum fun k => ((bodyMeasure ((D.body k).Ω 0) τ).withDensity fun y => ENNReal.ofReal (a k y.1 y.2)).map fun y => Sum.inl (k, y.1, y.2)) +
      Measure.sum fun k => ((surfaceMeasure ((D.body k).Ω 0) τ).withDensity fun y => ENNReal.ofReal (b k y.1 y.2)).map fun y => Sum.inr (k, y.1, y.2)) :
    ∀ᵐ z ∂ν, D.temperature z = temp D z := by
  have hin : ∀ k : Fin D.N, Measurable fun y : Space × ℝ => (k, y.1, y.2) := fun k => measurable_const.prodMk (measurable_fst.prodMk measurable_snd)
  -- the places that are no particles of the bodies
  obtain ⟨S, hS⟩ : ∃ S : Set (Fin D.N × Space × ℝ), S = {z | z.2.1 ∈ closure ((D.body z.1).Ω 0)} := ⟨_, rfl⟩
  have hSm : MeasurableSet S := by
    have e : S = ⋃ k, ({k} : Set (Fin D.N)) ×ˢ (closure ((D.body k).Ω 0) ×ˢ (univ : Set ℝ)) := by
      ext z
      simp [hS]
    rw [e]
    exact MeasurableSet.iUnion fun k => (measurableSet_singleton k).prod (isClosed_closure.measurableSet.prod MeasurableSet.univ)
  obtain ⟨V, hV⟩ : ∃ V : Set (Place D.N), V = Sum.inl '' S ∪ Sum.inr '' S := ⟨_, rfl⟩
  have hVm : MeasurableSet V := by rw [hV]; exact (hSm.inl_image).union hSm.inr_image
  have good : ∀ z ∈ V, D.temperature z = temp D z := by
    rw [hV]
    rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · rw [hS] at hz
      exact ((D.body z.1).mpull_eq (D.body z.1).T hz z.2.2).symm
    · rw [hS] at hz
      exact ((D.body z.1).mpull_eq (D.body z.1).Tb hz z.2.2).symm
  have h1 : ∀ᵐ z ∂ν, z ∈ V := by
    rw [hν, ae_add_measure_iff, Measure.ae_sum_iff, Measure.ae_sum_iff]
    constructor
    · intro k
      refine (ae_map_iff (p := fun z => z ∈ V) (measurable_inl.comp (hin k)).aemeasurable hVm).2 ((withDensity_absolutelyContinuous _ _).ae_le ?_)
      filter_upwards [body_mem (D.body k).domain] with y hy
      rw [hV, hS]
      exact Or.inl ⟨_, hy, rfl⟩
    · intro k
      refine (ae_map_iff (p := fun z => z ∈ V) (measurable_inr.comp (hin k)).aemeasurable hVm).2 ((withDensity_absolutelyContinuous _ _).ae_le ?_)
      filter_upwards [surf_mem (D.body k).domain] with y hy
      rw [hV, hS]
      exact Or.inr ⟨_, hy, rfl⟩
  exact h1.mono good

variable {r lam : ℝ → ℝ} {T0 : ℝ} (hp : 0 < Tmin) (hr : GoodRatio Tmin Tmax r) (h0 : T0 ∈ Icc Tmin Tmax)
include hp hr h0

lemma wint' {u u' : X → ℝ} (hu : Measurable u') (hm : ∀ x, u' x ∈ Icc Tmin Tmax) (he : ∀ᵐ x ∂μ, u x = u' x) {f : X → ℝ} (hf : Integrable f μ) : Integrable (fun x => wr r T0 (u x) * f x) μ :=
  (wint hp hr h0 hu hm hf).congr (he.mono fun x hx => by simp only [hx])

lemma surfInt (k : Fin D.N) {f : Space × ℝ → ℝ} (hf : Integrable f (surfaceMeasure ((D.body k).Ω 0) τ)) :
    Integrable (fun y => wr r T0 ((D.body k).pull (D.body k).Tb y.1 y.2) * f y) (surfaceMeasure ((D.body k).Ω 0) τ) :=
  wint' hp hr h0 (u' := fun y => (D.body k).mpull (D.body k).Tb y.1 y.2) ((D.body k).measurable_mpull (D.body k).measurable.2.2.2) (fun _ => (D.body k).Tb_mem _ _) (pull_surf (D.body k) _) hf

lemma bodyInt (k : Fin D.N) {f : Space × ℝ → ℝ} (hf : Integrable f (bodyMeasure ((D.body k).Ω 0) τ)) :
    Integrable (fun y => wr r T0 ((D.body k).pull (D.body k).T y.1 y.2) * f y) (bodyMeasure ((D.body k).Ω 0) τ) :=
  wint' hp hr h0 (u' := fun y => (D.body k).mpull (D.body k).T y.1 y.2) ((D.body k).measurable_mpull (D.body k).measurable.1) (fun _ => (D.body k).T_mem _ _) (pull_body (D.body k) _) hf

/-- The surface heat of one body, weighted. -/
lemma surf_sum (k : Fin D.N) :
    ∫ y, wr r T0 ((D.body k).pull (D.body k).Tb y.1 y.2) * (D.body k).j y.1 y.2 ∂surfaceMeasure ((D.body k).Ω 0) τ =
      ∫ y, wr r T0 ((D.body k).pull (D.body k).Tb y.1 y.2) * D.outer k y.1 y.2 ∂surfaceMeasure ((D.body k).Ω 0) τ +
        ∫ y, wr r T0 ((D.body k).pull (D.body k).Tb y.1 y.2) * D.takeOn k y.1 y.2 ∂surfaceMeasure ((D.body k).Ω 0) τ -
        ∫ y, wr r T0 ((D.body k).pull (D.body k).Tb y.1 y.2) * D.giveOn k y.1 y.2 ∂surfaceMeasure ((D.body k).Ω 0) τ +
        ∑ p, ((if D.side2 p = k then ∫ y in D.Γ p, wr r T0 ((D.body k).Tb ((D.body (D.side1 p)).X y.2 0 y.1) y.2) * D.q2 p y.1 y.2 ∂surfaceMeasure ((D.body (D.side1 p)).Ω 0) τ else 0) -
          if D.side1 p = k then ∫ y in D.Γ p, wr r T0 ((D.body k).Tb ((D.body (D.side1 p)).X y.2 0 y.1) y.2) * D.q1 p y.1 y.2 ∂surfaceMeasure ((D.body (D.side1 p)).Ω 0) τ else 0) := by
  obtain ⟨C, hC⟩ := wbd hp hr h0
  have h := D.surface_heat k (fun x => wr r T0 ((D.body k).Tb x.1 x.2)) (wms hp hr h0 (D.body k).measurable.2.2.2 fun x => (D.body k).Tb_mem _ _) ⟨C, fun x => hC _ ((D.body k).Tb_mem _ _)⟩
  have hgo : Integrable (fun y : Space × ℝ => D.giveOn k y.1 y.2) (surfaceMeasure ((D.body k).Ω 0) τ) := (D.integrable_exchange k).2.2.1
  have hto : Integrable (fun y : Space × ℝ => D.takeOn k y.1 y.2) (surfaceMeasure ((D.body k).Ω 0) τ) := (D.integrable_exchange k).2.2.2
  have i1 := surfInt D hp hr h0 k (D.integrable_outer k)
  have i2 := surfInt D hp hr h0 k hto
  have i3 := surfInt D hp hr h0 k hgo
  refine h.trans (congrArg (· + _) ?_)
  have i12 : Integrable (fun y : Space × ℝ => wr r T0 ((D.body k).pull (D.body k).Tb y.1 y.2) * D.outer k y.1 y.2 + wr r T0 ((D.body k).pull (D.body k).Tb y.1 y.2) * D.takeOn k y.1 y.2)
      (surfaceMeasure ((D.body k).Ω 0) τ) := i1.add i2
  rw [← integral_add i1 i2, ← integral_sub i12 i3]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show wr r T0 ((D.body k).pull (D.body k).Tb y.1 y.2) * _ = _
  ring

/-- The heat inside one body, weighted. -/
lemma body_sum (k : Fin D.N) :
    ∫ y, wr r T0 ((D.body k).pull (D.body k).T y.1 y.2) * (D.body k).pull (D.body k).f y.1 y.2 ∂bodyMeasure ((D.body k).Ω 0) τ =
      ∫ y, wr r T0 ((D.body k).pull (D.body k).T y.1 y.2) * D.supply k y.1 y.2 ∂bodyMeasure ((D.body k).Ω 0) τ +
        ∫ y, wr r T0 ((D.body k).pull (D.body k).T y.1 y.2) * D.friction k y.1 y.2 ∂bodyMeasure ((D.body k).Ω 0) τ -
        ∫ y, wr r T0 ((D.body k).pull (D.body k).T y.1 y.2) * D.giveIn k y.1 y.2 ∂bodyMeasure ((D.body k).Ω 0) τ +
        ∫ y, wr r T0 ((D.body k).pull (D.body k).T y.1 y.2) * D.takeIn k y.1 y.2 ∂bodyMeasure ((D.body k).Ω 0) τ := by
  have hgi : Integrable (fun y : Space × ℝ => D.giveIn k y.1 y.2) (bodyMeasure ((D.body k).Ω 0) τ) := (D.integrable_exchange k).1
  have hti : Integrable (fun y : Space × ℝ => D.takeIn k y.1 y.2) (bodyMeasure ((D.body k).Ω 0) τ) := (D.integrable_exchange k).2.1
  have i1 := bodyInt D hp hr h0 k (D.integrable_supply k)
  have i2 := bodyInt D hp hr h0 k (D.integrable_friction k)
  have i3 := bodyInt D hp hr h0 k hgi
  have i4 := bodyInt D hp hr h0 k hti
  have i12 : Integrable (fun y : Space × ℝ => wr r T0 ((D.body k).pull (D.body k).T y.1 y.2) * D.supply k y.1 y.2 + wr r T0 ((D.body k).pull (D.body k).T y.1 y.2) * D.friction k y.1 y.2)
      (bodyMeasure ((D.body k).Ω 0) τ) := i1.add i2
  have i123 : Integrable (fun y : Space × ℝ => wr r T0 ((D.body k).pull (D.body k).T y.1 y.2) * D.supply k y.1 y.2 + wr r T0 ((D.body k).pull (D.body k).T y.1 y.2) * D.friction k y.1 y.2 -
      wr r T0 ((D.body k).pull (D.body k).T y.1 y.2) * D.giveIn k y.1 y.2) (bodyMeasure ((D.body k).Ω 0) τ) := i12.sub i3
  rw [← integral_add i1 i2, ← integral_sub i12 i3, ← integral_add i123 i4]
  refine integral_congr_ae ?_
  filter_upwards [D.inner_heat k] with y hy
  rw [hy]
  ring

/-- The loss inside one body. -/
lemma loss_split (k : Fin D.N) {ψ : ℝ → ℝ} (hψ : Measurable ψ) (he : ∀ T ∈ Icc Tmin Tmax, ψ T = wr r T0 T * lam T) {C : ℝ} (hC : ∀ T ∈ Icc Tmin Tmax, |ψ T| ≤ C) :
    ∫ y, D.loss r lam T0 k y.1 y.2 ∂bodyMeasure ((D.body k).Ω 0) τ =
      ∫ y, wr r T0 ((D.body k).pull (D.body k).T y.1 y.2) * (mat ((D.body k).pull (D.body k).entry y.1 y.2) ((D.body k).pull (D.body k).T y.1 y.2)).M ((D.body k).pull (D.body k).T y.1 y.2)
        (r ((D.body k).pull (D.body k).T y.1 y.2)) ((D.body k).pull (D.body k).J y.1 y.2) ((D.body k).pull (D.body k).g y.1 y.2) ∂bodyMeasure ((D.body k).Ω 0) τ +
      ∫ y, ψ ((D.body k).pull (D.body k).T y.1 y.2) * ((D.body k).pull (D.body k).J y.1 y.2 ⬝ᵥ (D.body k).pull (D.body k).g y.1 y.2) ∂bodyMeasure ((D.body k).Ω 0) τ := by
  obtain ⟨Cr, hCr⟩ := hr.bounded
  generalize hs : D.body k = s
  have hTm : Measurable fun y : Space × ℝ => s.mpull s.T y.1 y.2 := s.measurable_mpull s.measurable.1
  have hTe := pull_body s s.T
  have hib : ∀ y : Space × ℝ, |(s.mpull s.T y.1 y.2)⁻¹| ≤ Tmin⁻¹ := by
    intro y
    have hT := (s.T_mem (s.Z y.2 0 y.1) y.2).1
    show |(s.T (s.Z y.2 0 y.1) y.2)⁻¹| ≤ _
    rw [abs_of_pos (inv_pos.2 (hp.trans_le hT))]
    exact inv_anti₀ hp hT
  have h1 := (bdd (hr.measurable.comp hTm) (fun y => hCr _ (s.T_mem _ _)) (bdd hTm.inv hib (doti s.mem.2.2.2.1 s.mem.1))).add (doti s.mem.2.1 s.mem.2.2.1)
  have h2 : Integrable (fun y : Space × ℝ => (mat (s.pull s.entry y.1 y.2) (s.pull s.T y.1 y.2)).M (s.pull s.T y.1 y.2) (r (s.pull s.T y.1 y.2)) (s.pull s.J y.1 y.2) (s.pull s.g y.1 y.2))
      (bodyMeasure (s.Ω 0) τ) := by
    refine h1.congr ?_
    filter_upwards [s.transport, hTe] with y hy hT
    show r (s.mpull s.T y.1 y.2) * ((s.mpull s.T y.1 y.2)⁻¹ * (s.pull s.q y.1 y.2 ⬝ᵥ s.pull s.g y.1 y.2)) + s.pull s.J y.1 y.2 ⬝ᵥ s.pull s.E y.1 y.2 = _
    rw [Coeffs.M, ← hy.1, ← hy.2, hT]
    ring
  have h3 := wint' hp hr h0 hTm (fun _ => s.T_mem _ _) hTe h2
  have h4 : Integrable (fun y : Space × ℝ => ψ (s.pull s.T y.1 y.2) * (s.pull s.J y.1 y.2 ⬝ᵥ s.pull s.g y.1 y.2)) (bodyMeasure (s.Ω 0) τ) :=
    (bdd (hψ.comp hTm) (fun _ => hC _ (s.T_mem _ _)) (doti s.mem.2.1 s.mem.1)).congr (hTe.mono fun y hy => by simp only [Function.comp, hy])
  rw [← integral_add h3 h4]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [MovingDevice.loss, hs]
  rw [he (s.pull s.T y.1 y.2) (s.T_mem _ _)]
  ring

/-- No net current, for the function `Λ`. -/
lemma current_sum {Λ ψ : ℝ → ℝ} {C : ℝ} {K : NNReal} (hψ : Measurable ψ) (hC : ∀ T ∈ Icc Tmin Tmax, |ψ T| ≤ C) (hK : LipschitzOnWith K Λ (Icc Tmin Tmax))
    (hd : ∀ᵐ s ∂volume.restrict (Icc Tmin Tmax), HasDerivAt Λ (ψ s) s) :
    ∑ k, -∫ y, ψ ((D.body k).pull (D.body k).T y.1 y.2) * ((D.body k).pull (D.body k).J y.1 y.2 ⬝ᵥ (D.body k).pull (D.body k).g y.1 y.2) ∂bodyMeasure ((D.body k).Ω 0) τ +
      ∑ p, ∫ y in D.Γ p, D.jn p y.1 y.2 * (Λ ((D.body (D.side2 p)).Tb ((D.body (D.side1 p)).X y.2 0 y.1) y.2) - Λ ((D.body (D.side1 p)).Tb ((D.body (D.side1 p)).X y.2 0 y.1) y.2))
        ∂surfaceMeasure ((D.body (D.side1 p)).Ω 0) τ = 0 := by
  have h := D.no_net_current K Λ hK (fun k x t => ψ ((D.body k).T x t) • -(D.body k).g x t) (fun k => by
    generalize D.body k = s
    have hm : Measurable fun y : Space × ℝ => ψ (s.T y.1 y.2) • -s.g y.1 y.2 := (hψ.comp s.measurable.1).smul s.measurable.2.1.neg
    refine ⟨hm, ?_, s.chain (h0.1.trans h0.2) hK hψ hC hd⟩
    have hm' : AEStronglyMeasurable (fun y : Space × ℝ => s.pull (fun x t => ψ (s.T x t) • -s.g x t) y.1 y.2) (bodyMeasure (s.Ω 0) τ) :=
      (s.measurable_mpull (f := fun x t => ψ (s.T x t) • -s.g x t) hm).aestronglyMeasurable.congr ((pull_body s _).mono fun y hy => hy.symm)
    refine s.mem.1.of_le_mul hm' (c := C) (ae_of_all _ fun y => ?_)
    show ‖ψ _ • -s.pull s.g y.1 y.2‖ ≤ _
    rw [norm_smul, norm_neg]
    exact mul_le_mul_of_nonneg_right (hC _ (s.T_mem _ _)) (norm_nonneg _))
  refine Eq.trans (congrArg (· + _) (Finset.sum_congr rfl fun k _ => ?_)) h
  rw [← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show -(ψ _ * ((D.body k).pull (D.body k).J y.1 y.2 ⬝ᵥ (D.body k).pull (D.body k).g y.1 y.2)) = (D.body k).pull (D.body k).J y.1 y.2 ⬝ᵥ (ψ _ • -(D.body k).pull (D.body k).g y.1 y.2)
  rw [dotProduct_smul, dotProduct_neg, smul_eq_mul, mul_neg]
  rfl

/-- The heat that is exchanged at a distance. -/
lemma exchange_sum :
    ∫ y, (wr r T0 (D.temperature y.2) - wr r T0 (D.temperature y.1)) ∂D.exchange =
      ∑ k, ∫ y, wr r T0 ((D.body k).pull (D.body k).T y.1 y.2) * D.takeIn k y.1 y.2 ∂bodyMeasure ((D.body k).Ω 0) τ +
        ∑ k, ∫ y, wr r T0 ((D.body k).pull (D.body k).Tb y.1 y.2) * D.takeOn k y.1 y.2 ∂surfaceMeasure ((D.body k).Ω 0) τ -
      (∑ k, ∫ y, wr r T0 ((D.body k).pull (D.body k).T y.1 y.2) * D.giveIn k y.1 y.2 ∂bodyMeasure ((D.body k).Ω 0) τ +
        ∑ k, ∫ y, wr r T0 ((D.body k).pull (D.body k).Tb y.1 y.2) * D.giveOn k y.1 y.2 ∂surfaceMeasure ((D.body k).Ω 0) τ) := by
  haveI := D.finite_exchange
  obtain ⟨C, hC⟩ := wbd hp hr h0
  have hF : Measurable fun y => wr r T0 (temp D y) := wms hp hr h0 (temp_meas D) (temp_mem D)
  have hC' : ∀ y, |wr r T0 (temp D y)| ≤ C := fun y => hC _ (temp_mem D y)
  have i : ∀ {e : Place D.N × Place D.N → Place D.N}, Measurable e → Integrable (fun y => wr r T0 (temp D (e y))) D.exchange ∧
      ∫ y, wr r T0 (temp D (e y)) ∂D.exchange = ∫ y, wr r T0 (temp D y) ∂D.exchange.map e := fun he =>
    ⟨Integrable.of_bound (hF.comp he).aestronglyMeasurable C (ae_of_all _ fun y => hC' _), (integral_map he.aemeasurable hF.aestronglyMeasurable).symm⟩
  have q := D.integrable_exchange
  have n := D.exchange_nonneg
  have e2 : ∀ᵐ y ∂D.exchange, D.temperature y.2 = temp D y.2 := ae_of_ae_map measurable_snd.aemeasurable (temp_ae D D.take_density)
  have e1 : ∀ᵐ y ∂D.exchange, D.temperature y.1 = temp D y.1 := ae_of_ae_map measurable_fst.aemeasurable (temp_ae D D.give_density)
  have e : ∫ y, (wr r T0 (D.temperature y.2) - wr r T0 (D.temperature y.1)) ∂D.exchange = ∫ y, (wr r T0 (temp D y.2) - wr r T0 (temp D y.1)) ∂D.exchange := by
    refine integral_congr_ae ?_
    filter_upwards [e1, e2] with y h1 h2
    rw [h1, h2]
  rw [e, integral_sub (i measurable_snd).1 (i measurable_fst).1, (i measurable_snd).2, (i measurable_fst).2,
    iexch inferInstance (fun k => (q k).2.1) (fun k => (q k).2.2.2) (fun k x t => ⟨(n k x t).2.1, (n k x t).2.2.2⟩) D.take_density hF hC',
    iexch inferInstance (fun k => (q k).1) (fun k => (q k).2.2.1) (fun k x t => ⟨(n k x t).1, (n k x t).2.2.1⟩) D.give_density hF hC']
  have b1 : ∀ (k : Fin D.N) (a : Space → ℝ → ℝ), ∫ y, wr r T0 (temp D (Sum.inl (k, y.1, y.2))) * a y.1 y.2 ∂bodyMeasure ((D.body k).Ω 0) τ =
      ∫ y, wr r T0 ((D.body k).pull (D.body k).T y.1 y.2) * a y.1 y.2 ∂bodyMeasure ((D.body k).Ω 0) τ := fun k a => by
    refine integral_congr_ae ?_
    filter_upwards [pull_body (D.body k) (D.body k).T] with y hy
    rw [hy]
    rfl
  have b2 : ∀ (k : Fin D.N) (a : Space → ℝ → ℝ), ∫ y, wr r T0 (temp D (Sum.inr (k, y.1, y.2))) * a y.1 y.2 ∂surfaceMeasure ((D.body k).Ω 0) τ =
      ∫ y, wr r T0 ((D.body k).pull (D.body k).Tb y.1 y.2) * a y.1 y.2 ∂surfaceMeasure ((D.body k).Ω 0) τ := fun k a => by
    refine integral_congr_ae ?_
    filter_upwards [pull_surf (D.body k) (D.body k).Tb] with y hy
    rw [hy]
    rfl
  simp only [b1, b2]

/-- The term of one contact. -/
lemma contact_split {K : NNReal} (hK : LipschitzOnWith K (primitiveLam r lam T0) (Icc Tmin Tmax)) (p : Fin D.P) :
    ∫ y in D.Γ p, (D.contactState p y.1 y.2).bracket r lam T0 ∂surfaceMeasure ((D.body (D.side1 p)).Ω 0) τ =
      (∫ y in D.Γ p, wr r T0 ((D.body (D.side2 p)).Tb ((D.body (D.side1 p)).X y.2 0 y.1) y.2) * D.q2 p y.1 y.2 ∂surfaceMeasure ((D.body (D.side1 p)).Ω 0) τ -
        ∫ y in D.Γ p, wr r T0 ((D.body (D.side1 p)).Tb ((D.body (D.side1 p)).X y.2 0 y.1) y.2) * D.q1 p y.1 y.2 ∂surfaceMeasure ((D.body (D.side1 p)).Ω 0) τ) -
      ∫ y in D.Γ p, D.jn p y.1 y.2 * (primitiveLam r lam T0 ((D.body (D.side2 p)).Tb ((D.body (D.side1 p)).X y.2 0 y.1) y.2) -
        primitiveLam r lam T0 ((D.body (D.side1 p)).Tb ((D.body (D.side1 p)).X y.2 0 y.1) y.2)) ∂surfaceMeasure ((D.body (D.side1 p)).Ω 0) τ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hK.continuousOn
  obtain ⟨hj, h1, h2⟩ := D.integrable_contact p
  have lm := fun k => cmeas hK.continuousOn (U_meas D k p) (U_mem D k p)
  have i2 := wint' hp hr h0 (U_meas D (D.side2 p) p) (U_mem D _ p) (U_eq D (D.side2 p) p) h2
  have i1 := wint' hp hr h0 (U_meas D (D.side1 p) p) (U_mem D _ p) (U_eq D (D.side1 p) p) h1
  have i3 : IntegrableOn (fun y : Space × ℝ => D.jn p y.1 y.2 * (primitiveLam r lam T0 ((D.body (D.side2 p)).Tb ((D.body (D.side1 p)).X y.2 0 y.1) y.2) -
      primitiveLam r lam T0 ((D.body (D.side1 p)).Tb ((D.body (D.side1 p)).X y.2 0 y.1) y.2))) (D.Γ p) (surfaceMeasure ((D.body (D.side1 p)).Ω 0) τ) := by
    refine (bdd ((lm (D.side2 p)).sub (lm (D.side1 p))) (C := C + C) (fun y => (norm_sub_le _ _).trans (add_le_add (hC _ (U_mem D _ p y)) (hC _ (U_mem D _ p y)))) hj).congr ?_
    filter_upwards [U_eq D (D.side2 p) p, U_eq D (D.side1 p) p] with y e2 e1
    rw [e1, e2]
    exact mul_comm _ _
  exact (integral_sub (i2.sub i1) i3).trans (congrArg (· - _) (integral_sub i2 i1))

end MovingDeviceAux

open MovingDeviceAux

variable {ι : Type*} {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ}

/-- The heat that a device of moving bodies exchanges, weighted with a continuous function. -/
theorem MovingDevice.weighted_exchangeHeat (D : MovingDevice mat Tmin Tmax τ) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc Tmin Tmax)) (hle : Tmin ≤ Tmax) :
    D.exchangeHeat.weighted w = ∑ k, (∫ y, w ((D.body k).pull (D.body k).Tb y.1 y.2) * D.outer k y.1 y.2 ∂surfaceMeasure ((D.body k).Ω 0) τ +
        ∫ y, w ((D.body k).pull (D.body k).T y.1 y.2) * D.supply k y.1 y.2 ∂bodyMeasure ((D.body k).Ω 0) τ) ∧
      D.exchangeHeat.heatIn (Icc Tmin Tmax)ᶜ = 0 ∧ D.exchangeHeat.heatOut (Icc Tmin Tmax)ᶜ = 0 := by
  have hQ : D.exchangeHeat = HeatExchange.sum fun i : Fin 2 => HeatExchange.sum fun k : Fin D.N =>
      if i = 0 then HeatExchange.ofDensity (surfaceMeasure ((D.body k).Ω 0) τ) (fun y => (D.body k).mpull (D.body k).Tb y.1 y.2) (fun y => D.outer k y.1 y.2) (D.integrable_outer k)
      else HeatExchange.ofDensity (bodyMeasure ((D.body k).Ω 0) τ) (fun y => (D.body k).mpull (D.body k).T y.1 y.2) (fun y => D.supply k y.1 y.2) (D.integrable_supply k) := by
    unfold MovingDevice.exchangeHeat
    congr 1; ext i : 1; congr 1; ext k : 1
    split_ifs
    · exact ofDensity_congr (pull_surf (D.body k) _) _
    · exact ofDensity_congr (pull_body (D.body k) _) _
  obtain ⟨h1, h2⟩ := weighted_two_families (fun k => surfaceMeasure_sfinite (D.body k).domain τ) (fun k => bodyMeasure_sfinite ((D.body k).Ω 0) τ)
    (fun k => (D.body k).measurable_mpull (D.body k).measurable.2.2.2) (fun k => (D.body k).measurable_mpull (D.body k).measurable.1)
    (fun k y => (D.body k).Tb_mem _ _) (fun k y => (D.body k).T_mem _ _) D.integrable_outer D.integrable_supply hw hle hQ
  refine ⟨h1.trans (Finset.sum_congr rfl fun k _ => congrArg₂ (· + ·) (integral_congr_ae ?_) (integral_congr_ae ?_)), h2⟩
  · filter_upwards [pull_surf (D.body k) (D.body k).Tb] with y hy
    rw [hy]
  · filter_upwards [pull_body (D.body k) (D.body k).T] with y hy
    rw [hy]

/-- The loss formula for a device of moving bodies. -/
theorem prove_moving_formula (D : MovingDevice mat Tmin Tmax τ) (hpos : 0 < Tmin) {r lam : ℝ → ℝ} (hr : GoodRatio Tmin Tmax r) (hlam : Measurable lam)
    (hlamb : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |lam T| ≤ C) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) :
    D.exchangeHeat.weighted (wr r T0) = -(∑ k, ∫ y, D.loss r lam T0 k y.1 y.2 ∂bodyMeasure ((D.body k).Ω 0) τ) -
      (∑ p, ∫ y in D.Γ p, (D.contactState p y.1 y.2).bracket r lam T0 ∂surfaceMeasure ((D.body (D.side1 p)).Ω 0) τ) -
      (∑ k, ∫ y, wr r T0 ((D.body k).pull (D.body k).T y.1 y.2) * D.friction k y.1 y.2 ∂bodyMeasure ((D.body k).Ω 0) τ) -
      ∫ y, (wr r T0 (D.temperature y.2) - wr r T0 (D.temperature y.1)) ∂D.exchange := by
  obtain ⟨Kw, hKw⟩ := hr.wr_lipschitz hpos hT0
  obtain ⟨ψ, C, K, hm, he, hC, hK, hd⟩ := lamF hpos hr hT0 hlam hlamb
  rw [(D.weighted_exchangeHeat hKw.continuousOn (hT0.1.trans hT0.2)).1]
  have h := fun k => by
    have e := (D.body k).balance hpos hr hT0
    rw [surf_sum D hpos hr hT0 k, body_sum D hpos hr hT0 k] at e
    exact e
  refine book _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h ?_ (fun k => loss_split D hpos hr hT0 k hm he hC) (fun p => contact_split D hpos hr hT0 hK p) (current_sum D hpos hr hT0 hm hC hK hd)
    (exchange_sum D hpos hr hT0)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]

/-- The law for a device of moving bodies, if at almost every place of the contacts one of the cases (a), (b), (c) holds. -/
theorem prove_moving_law (D : MovingDevice mat Tmin Tmax τ) (hpos : 0 < Tmin) {r lam : ℝ → ℝ} (hr : GoodRatio Tmin Tmax r) (hlam : Measurable lam)
    (hlamb : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |lam T| ≤ C) (hadm : ∀ T ∈ Icc Tmin Tmax, Admissible mat T (r T) (lam T)) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax)
    (hcase : ∀ p, ∀ᵐ y ∂(surfaceMeasure ((D.body (D.side1 p)).Ω 0) τ).restrict (D.Γ p), InterfaceCase mat Tmin Tmax (D.contactState p y.1 y.2)) :
    D.exchangeHeat.weighted (wr r T0) ≤ 0 := by
  rw [prove_moving_formula D hpos hr hlam hlamb hT0]
  have h1 : 0 ≤ ∑ k, ∫ y, D.loss r lam T0 k y.1 y.2 ∂bodyMeasure ((D.body k).Ω 0) τ :=
    Finset.sum_nonneg fun k _ => integral_nonneg fun y => mul_nonneg (wr_pos _ _ _).le (hadm _ ((D.body k).T_mem _ _) _ _ _)
  have h2 : 0 ≤ ∑ p, ∫ y in D.Γ p, (D.contactState p y.1 y.2).bracket r lam T0 ∂surfaceMeasure ((D.body (D.side1 p)).Ω 0) τ := by
    refine Finset.sum_nonneg fun p _ => integral_nonneg_of_ae ?_
    filter_upwards [hcase p] with y hy
    exact prove_interface_bracket hpos hr hlam hlamb hadm hT0 _ ((D.body _).Tb_mem _ _) ((D.body _).Tb_mem _ _) hy
  have h3 : 0 ≤ ∑ k, ∫ y, wr r T0 ((D.body k).pull (D.body k).T y.1 y.2) * D.friction k y.1 y.2 ∂bodyMeasure ((D.body k).Ω 0) τ :=
    Finset.sum_nonneg fun k _ => integral_nonneg fun y => mul_nonneg (wr_pos _ _ _).le (D.friction_nonneg k y.1 y.2)
  have h4 : 0 ≤ ∫ y, (wr r T0 (D.temperature y.2) - wr r T0 (D.temperature y.1)) ∂D.exchange := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [D.downhill] with y hy
    exact sub_nonneg.2 (hr.wr_antitone hpos hT0 (temperature_mem D y.2) (temperature_mem D y.1) hy)
  linarith

end MaterialSecondLaw
