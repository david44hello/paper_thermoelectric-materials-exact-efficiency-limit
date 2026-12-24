/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Defs.Main
public import MaterialSecondLaw.Proofs.Weight

/-! # Examples: the assumptions of the theorems can be satisfied

A list of two materials satisfies all assumptions of the converse and of Proposition 1, and each kind of device has a natural example. The devices are at one temperature and at rest or, for moving bodies, swing to and fro. -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

namespace MaterialSecondLaw

/-- Two isotropic materials with `ρ = κ = 1` and the Seebeck coefficients `1` and `-1`, at all temperatures. -/
def twoMaterials (m : Bool) (T : ℝ) : Coeffs 3 := Coeffs.isotropic 3 T 1 (if m then 1 else -1) 1

private theorem twoMaterials_E (m : Bool) (T : ℝ) (J g : Fin 3 → ℝ) : (twoMaterials m T).E J g = J - (if m then (1 : ℝ) else -1) • g := by
  simp only [twoMaterials, Coeffs.isotropic, Coeffs.E, smul_mulVec, one_mulVec, one_smul]

private theorem twoMaterials_q (m : Bool) (T : ℝ) (J g : Fin 3 → ℝ) : (twoMaterials m T).q J g = (T * if m then (1 : ℝ) else -1) • J + g := by
  simp only [twoMaterials, Coeffs.isotropic, Coeffs.q, smul_mulVec, one_mulVec, one_smul]

private theorem dot_self_nonneg' (x : Fin 3 → ℝ) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem dot_self_pos' {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (dot_self_nonneg' x) fun h => hx (dotProduct_self_eq_zero.1 h.symm)

private theorem twoMaterials_M (m : Bool) {T : ℝ} (hT : T ≠ 0) (r : ℝ) (J g : Fin 3 → ℝ) :
    (twoMaterials m T).M T r J g = J ⬝ᵥ J + r / T * (g ⬝ᵥ g) + (r - 1) * (if m then (1 : ℝ) else -1) * (J ⬝ᵥ g) := by
  rw [Coeffs.M, twoMaterials_E, twoMaterials_q]
  simp only [add_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp
  ring

/-- The list of two materials satisfies the assumptions of Theorem 1. -/
theorem twoMaterials_compact : CompactList twoMaterials 1 2 := by
  have hS : Continuous fun p : Bool × ℝ => (if p.1 then (1 : ℝ) else -1) :=
    (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp continuous_fst
  refine ⟨one_pos, one_le_two, continuousOn_const, (hS.smul continuous_const).continuousOn, ((continuous_snd.mul hS).smul continuous_const).continuousOn, continuousOn_const, ?_⟩
  intro m T hT
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT.1
  refine ⟨fun J hJ => ?_, fun g hg => ?_, fun J g => ?_⟩
  · simpa [twoMaterials, Coeffs.isotropic] using dot_self_pos' hJ
  · simpa [twoMaterials, Coeffs.isotropic] using dot_self_pos' hg
  · have h := twoMaterials_M m hT0.ne' 1 J g
    rw [Coeffs.M, one_mul, add_comm] at h
    rw [h]
    have h1 := dot_self_nonneg' J
    have h2 : 0 ≤ 1 / T * (g ⬝ᵥ g) := mul_nonneg (by positivity) (dot_self_nonneg' g)
    simp only [sub_self, zero_mul, add_zero]
    exact add_nonneg h1 h2

/-- The list of two materials satisfies the assumptions of Theorem 2, with a bounded `b`. -/
theorem twoMaterials_lipschitz : LipschitzList twoMaterials 1 2 (1 / 2) ∧ HighBounded twoMaterials (Icc 1 2) := by
  refine ⟨⟨one_pos, one_le_two, by norm_num, ⟨1, ?_⟩, ?_⟩, 6, ?_⟩
  · intro m T _ T' _ i j
    have h0 : 0 ≤ |T - T'| := abs_nonneg _
    have hs : |(if m then (1 : ℝ) else -1)| = 1 := by cases m <;> simp
    have h1 : |(1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    refine ⟨by simp [twoMaterials, Coeffs.isotropic], by simp [twoMaterials, Coeffs.isotropic], ?_, by simp [twoMaterials, Coeffs.isotropic]⟩
    have h2 : (twoMaterials m T).Pi i j - (twoMaterials m T').Pi i j = (T - T') * (if m then (1 : ℝ) else -1) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      simp only [twoMaterials, Coeffs.isotropic, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h2, abs_mul, abs_mul, hs, mul_one, one_mul]
    exact mul_le_of_le_one_right h0 h1
  · intro m T hT J g
    have hT0 : 0 < T := lt_of_lt_of_le one_pos hT.1
    rw [twoMaterials_M m hT0.ne']
    have h1 := dot_self_nonneg' J
    have h2 := dot_self_nonneg' g
    have h3 : 1 / 2 ≤ 1 / T := one_div_le_one_div_of_le hT0 hT.2
    have h4 := mul_le_mul_of_nonneg_right h3 h2
    simp only [sub_self, zero_mul, add_zero]
    linarith
  · intro T hT
    have hT0 : 0 < T := lt_of_lt_of_le one_pos hT.1
    refine iSup₂_le fun r hr => ENNReal.ofReal_le_ofReal ?_
    obtain ⟨hr0, lam, h⟩ := hr
    set e : Fin 3 → ℝ := Pi.single 0 1 with he
    have hee : e ⬝ᵥ e = 1 := by simp [he]
    have h1 := h true (-(2 : ℝ) • e) e
    have h2 := h false ((2 : ℝ) • e) e
    rw [twoMaterials_M _ hT0.ne'] at h1 h2
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hee, ite_true, Bool.false_eq_true, ite_false] at h1 h2
    have h3 : r / T ≤ r := div_le_self hr0 hT.1
    linarith

/-- The list of two materials satisfies the assumptions of Proposition 1. -/
theorem twoMaterials_couple : Nonempty (BestCouple twoMaterials 1 2 true false) := by
  refine ⟨⟨fun _ _ => 1, fun m _ => if m then 1 else -1, fun _ _ => 1, fun m T _ => rfl, fun T _ => by norm_num, fun T _ m n => ?_⟩⟩
  cases m <;> cases n <;> norm_num

/-- The weak gradient of a constant is zero. -/
theorem hasWeakGrad_const (Ω : Set Space) (c : ℝ) : HasWeakGrad Ω (fun _ => c) (fun _ => 0) := by
  intro φ hφ hφc hφs i
  have hs : ∀ x ∉ Ω, fderiv ℝ φ x = 0 := fun x hx => by
    by_contra h
    exact hx (hφs (support_fderiv_subset ℝ h))
  have h1 : ∫ x in Ω, c * fderiv ℝ φ x (EuclideanSpace.single i 1) = ∫ x, c * fderiv ℝ φ x (EuclideanSpace.single i 1) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hs x hx]
  have hd : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) := hφc.fderiv_apply ℝ _
  have h2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Space)) (f := fun _ : Space => c) (g := φ) (v := EuclideanSpace.single i 1)
    (by simp) ((hd.integrable_of_hasCompactSupport hdc).const_mul c) ((hφ.continuous.integrable_of_hasCompactSupport hφc).const_mul c)
    (fun _ _ => differentiableAt_const _) (fun x _ => hφ.differentiable (by simp) x)
  rw [h1, h2]
  simp

variable {ι : Type*} {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ T1 : ℝ} {Ω : Set Space}

/-- One piece of material at the temperature `T1`, without current and heat. -/
theorem exists_joined (hΩ : IsBoundedLipschitzDomain Ω) {n : Space → Vec} (hn : IsOutwardNormal Ω n) (hT : T1 ∈ Icc Tmin Tmax) (m : ι) :
    ∃ D : JoinedDevice mat Tmin Tmax τ, D.N = 1 ∧ (∀ k, D.Ω k = Ω) ∧ ∀ k x t, D.T k x t = T1 := by
  refine ⟨{
    N := 1
    Ω := fun _ => Ω
    isOpen := fun _ => hΩ.isOpen
    isBounded := fun _ => hΩ.isBounded
    disjoint := fun k l h => (h (Subsingleton.elim k l)).elim
    finite_area := fun _ => hΩ.area_frontier_lt_top
    n := fun _ => n
    normal := fun _ => hn
    U := fun _ => univ
    isOpen_U := fun _ => isOpen_univ
    closure_subset := fun _ => subset_univ _
    T := fun _ _ _ => T1
    J := fun _ _ _ => 0
    q := fun _ _ _ => 0
    E := fun _ _ _ => 0
    h := fun _ _ _ => 0
    entry := fun _ _ _ => m
    smooth_T := fun _ => contDiffOn_const
    smooth_J := fun _ => contDiffOn_const
    smooth_q := fun _ => contDiffOn_const
    smooth_h := fun _ => contDiffOn_const
    cont_E := fun _ => continuousOn_const
    periodic := fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
    T_mem := fun _ _ _ _ => hT
    charge := fun _ _ _ _ => by simp [divergence]
    energy := fun _ _ _ _ => by simp [divergence]
    transport := fun _ x _ _ => by
      have h : -grad (fun _ : Space => T1) x = 0 := by
        funext i
        simp [grad]
      rw [h]
      simp [Coeffs.E, Coeffs.q]
    outer := fun _ => frontier Ω
    outer_measurable := fun _ => isClosed_frontier.measurableSet
    inner := fun _ _ => ∅
    inner_measurable := fun _ _ => MeasurableSet.empty
    inner_symm := fun _ _ => rfl
    inner_self := fun _ => rfl
    surface := fun _ => by simp
    outer_inner := fun _ _ => disjoint_empty _
    inner_inner := fun _ _ _ _ => disjoint_empty _
    matching := fun _ _ _ => by simp
    no_net_current_outer := fun _ _ _ => by simp }, rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- A body at the temperature `T1`, without current and heat. -/
def restBody (mat : ι → ℝ → Coeffs 3) (hΩ : IsBoundedLipschitzDomain Ω) (hτ : 0 < τ) (hT : T1 ∈ Icc Tmin Tmax) (m : ι) : WeakBody mat Tmin Tmax τ Ω where
  T := fun _ _ => T1
  g := fun _ _ => 0
  J := fun _ _ => 0
  E := fun _ _ => 0
  q := fun _ _ => 0
  h := fun _ _ => 0
  θ := fun _ _ => T1
  entry := fun _ _ => m
  Tb := fun _ _ => T1
  j := fun _ _ => 0
  f := fun _ _ => 0
  domain := hΩ
  τ_pos := hτ
  periodic := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  measurable_T := measurable_const
  measurable_g := measurable_const
  measurable_h := measurable_const
  measurable_Tb := measurable_const
  T_mem := fun _ _ => hT
  Tb_mem := fun _ _ => hT
  mem_g := MemLp.zero'
  weak_grad := Eventually.of_forall fun _ => by simpa using hasWeakGrad_const _ T1
  trace := by
    refine ⟨fun _ _ _ => T1, fun _ => ⟨continuous_const, fun _ => contDiff_const, ?_, fun _ _ => rfl⟩, ?_, ?_, ?_⟩
    · simpa using (continuous_const : Continuous fun _ : Space × ℝ => (0 : Space →L[ℝ] ℝ))
    · simp
    · have h : ∀ x : Space, grad (fun _ : Space => T1) x = 0 := fun x => by
        funext i
        simp [grad]
      simp [h]
    · simp
  mem_J := MemLp.zero'
  mem_E := MemLp.zero'
  mem_q := MemLp.zero'
  mem_h := MemLp.zero'
  transport := Eventually.of_forall fun _ => by simp [Coeffs.E, Coeffs.q]
  θ_measurable := fun _ => measurable_const
  θ_continuous := fun _ => continuous_const
  θ_monotone := fun _ => monotone_const
  storage := fun _ _ _ => rfl
  integrable_j := integrable_zero _ _ _
  integrable_f := integrable_zero _ _ _
  energy := fun _ _ _ _ _ => by simp

/-- A weak periodic state at the temperature `T1` in any bounded Lipschitz domain. -/
theorem exists_weak (hΩ : IsBoundedLipschitzDomain Ω) (hτ : 0 < τ) (hT : T1 ∈ Icc Tmin Tmax) (m : ι) :
    ∃ s : WeakPeriodicState mat Tmin Tmax τ Ω, ∀ x t, s.T x t = T1 :=
  ⟨{ toWeakBody := restBody mat hΩ hτ hT m
     no_supply := fun _ _ => rfl
     no_net_current := fun _ _ _ _ _ _ _ => by simp [restBody] }, fun _ _ => rfl⟩

/-- Two bodies that touch at a surface `Γ` with friction: heat is made at the contact at the rate `c ≥ 0` per area, goes into the second body, and leaves it at the same places. -/
theorem exists_composite {Ω' Γ : Set Space} (hΩ : IsBoundedLipschitzDomain Ω) (hΩ' : IsBoundedLipschitzDomain Ω') (hΓ : MeasurableSet Γ) (hΓs : Γ ⊆ frontier Ω ∩ frontier Ω') (hτ : 0 < τ)
    (hT : T1 ∈ Icc Tmin Tmax) (m : ι) {c : ℝ} (hc : 0 ≤ c) :
    ∃ D : CompositeDevice mat Tmin Tmax τ, D.N = 2 ∧ D.P = 1 ∧ (∀ p, D.Γ p = Γ) ∧ (∀ p x t, D.q1 p x t = 0 ∧ D.q2 p x t = c) ∧
      ∀ p x t, InterfaceCase mat Tmin Tmax (D.interfaceState p x t) := by
  have hΩs : ∀ k : Fin 2, IsBoundedLipschitzDomain ((![Ω, Ω'] : Fin 2 → Set Space) k) := Fin.forall_fin_two.2 ⟨hΩ, hΩ'⟩
  have hfin : ∀ k : Fin 2, IsFiniteMeasure (surfaceMeasure ((![Ω, Ω'] : Fin 2 → Set Space) k) τ) := fun k => by
    have : IsFiniteMeasure (area.restrict (frontier ((![Ω, Ω'] : Fin 2 → Set Space) k))) := isFiniteMeasure_restrict.2 (hΩs k).area_frontier_lt_top.ne
    unfold surfaceMeasure
    infer_instance
  have hfinΓ : IsFiniteMeasure (area.restrict Γ) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top hΩ.area_frontier_lt_top.ne (measure_mono fun x hx => (hΓs hx).1))
  refine ⟨{
    N := 2
    Ω := ![Ω, Ω']
    body := fun k => restBody mat (hΩs k) hτ hT m
    P := 1
    Γ := fun _ => Γ
    side1 := fun _ => 0
    side2 := fun _ => 1
    Γ_measurable := fun _ => hΓ
    Γ_subset := fun _ => hΓs
    jn := fun _ _ _ => 0
    q1 := fun _ _ _ => 0
    q2 := fun _ _ _ => c
    integrable_interface := fun _ => ⟨integrable_zero _ _ _, integrable_zero _ _ _, integrable_const _⟩
    outer := fun k x _ => if k = 1 then Γ.indicator (fun _ => -c) x else 0
    integrable_outer := fun k => by
      have := hfin k
      by_cases hk : k = 1
      · simp only [hk, ite_true]
        exact (integrable_const (-c)).indicator (hΓ.preimage measurable_fst)
      · simp only [hk, ite_false]
        exact integrable_zero _ _ _
    supply := fun _ _ _ => 0
    integrable_supply := fun _ => integrable_zero _ _ _
    friction := fun _ _ _ => 0
    integrable_friction := fun _ => integrable_zero _ _ _
    friction_nonneg := fun _ _ _ => le_rfl
    exchange := 0
    finite_exchange := inferInstance
    giveIn := fun _ _ _ => 0
    takeIn := fun _ _ _ => 0
    giveOn := fun _ _ _ => 0
    takeOn := fun _ _ _ => 0
    integrable_exchange := fun _ => ⟨integrable_zero _ _ _, integrable_zero _ _ _, integrable_zero _ _ _, integrable_zero _ _ _⟩
    exchange_nonneg := fun _ _ _ => ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    give_density := by simp
    take_density := by simp
    downhill := by simp
    surface_heat := fun k => Eventually.of_forall fun y => by
      by_cases hy : y.1 ∈ Γ <;> fin_cases k <;> simp [restBody, hy]
    inner_heat := fun _ => Eventually.of_forall fun _ => by simp [restBody]
    no_net_current := fun _ _ _ _ _ => by simp [restBody] }, rfl, rfl, fun _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ?_⟩
  exact InterfaceCase.resistance rfl (by simpa [CompositeDevice.interfaceState] using hc)

private theorem closure_translate (A : Set Space) (c : Space) : closure ((fun x => x + c) '' A) = (fun x => x + c) '' closure A :=
  ((Homeomorph.addRight c).image_closure A).symm

private theorem frontier_translate (A : Set Space) (c : Space) : frontier ((fun x => x + c) '' A) = (fun x => x + c) '' frontier A :=
  ((Homeomorph.addRight c).image_frontier A).symm

private theorem mapsTo_translate (A : Set Space) (a : ℝ → Space) (t s : ℝ) :
    MapsTo (fun x => x + (a t - a s)) ((fun x => x + (a s - a 0)) '' A) ((fun x => x + (a t - a 0)) '' A) := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, hy, by simp only; abel⟩

/-- A body that swings to and fro: its place at the time `t` is moved by `a t`, where `a` has the period `τ`. -/
def swing (hΩ : IsBoundedLipschitzDomain Ω) (a : ℝ → Space) (ha : ContDiff ℝ 1 a) (hper : ∀ t, a (t + τ) = a t) (hτ : 0 < τ) : Motion τ where
  Ω := fun t => (fun x => x + (a t - a 0)) '' Ω
  u := fun _ t => deriv a t
  X := fun t s x => x + (a t - a s)
  domain := by simpa using hΩ
  isOpen := fun t => (Homeomorph.addRight (a t - a 0)).isOpenMap _ hΩ.isOpen
  periodic_Ω := fun t => by simp only [hper]
  periodic_u := fun _ t => by
    have h : (fun s => a (s + τ)) = a := funext hper
    rw [← deriv_comp_add_const, h]
  periodic_X := fun t s x => by simp only [hper]
  measurable_u := (ha.continuous_deriv le_rfl).measurable.comp measurable_snd
  bounded_u := by
    have h : Function.Periodic (deriv a) τ := fun t => by
      have h : (fun s => a (s + τ)) = a := funext hper
      rw [← deriv_comp_add_const, h]
    obtain ⟨C, hC⟩ := (h.isBounded_of_continuous hτ.ne' (ha.continuous_deriv le_rfl)).exists_norm_le
    exact ⟨C, fun _ t => hC _ (mem_range_self t)⟩
  lipschitz_u := ⟨0, fun t => (LipschitzWith.const (deriv a t)).lipschitzOnWith⟩
  start := fun t x _ => by simp
  mapsTo := fun t s => by
    refine ⟨mapsTo_translate Ω a t s, ?_, ?_⟩
    · rw [closure_translate, closure_translate]
      exact mapsTo_translate _ a t s
    · rw [frontier_translate, frontier_translate]
      exact mapsTo_translate _ a t s
  comp := fun r t s x _ => by abel
  path := fun t s x _ => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => (ha.differentiable one_ne_zero r).hasDerivAt) ((ha.continuous_deriv le_rfl).intervalIntegrable _ _)]
  keeps_volume := fun t s A _ _ => by
    rw [Set.image_add_right, measure_preimage_add_right]

/-- A moving body at the temperature `T1`, without current and heat. -/
def calmBody (mat : ι → ℝ → Coeffs 3) (M : Motion τ) (hτ : 0 < τ) (hT : T1 ∈ Icc Tmin Tmax) (m : ι) : MovingBody mat Tmin Tmax τ where
  toMotion := M
  T := fun _ _ => T1
  g := fun _ _ => 0
  J := fun _ _ => 0
  E := fun _ _ => 0
  q := fun _ _ => 0
  h := fun _ _ => 0
  θ := fun _ _ _ => T1
  entry := fun _ _ => m
  Tb := fun _ _ => T1
  j := fun _ _ => 0
  f := fun _ _ => 0
  τ_pos := hτ
  periodic := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  measurable := ⟨measurable_const, measurable_const, measurable_const, measurable_const⟩
  T_mem := fun _ _ => hT
  Tb_mem := fun _ _ => hT
  weak_grad := Eventually.of_forall fun _ => by simpa using hasWeakGrad_const _ T1
  trace := by
    have h : ∀ x : Space, grad (fun _ : Space => T1) x = 0 := fun x => by
      funext i
      simp [grad]
    refine ⟨fun _ _ _ => T1, fun _ _ _ => 0, fun _ => ⟨continuous_const, ⟨0, fun _ => LipschitzWith.const T1⟩, measurable_const,
      fun _ => Eventually.of_forall fun x => ⟨differentiableAt_const _, (h x).symm⟩, fun _ _ => ⟨rfl, rfl⟩⟩, ?_, ?_, ?_⟩ <;> simp [Motion.pull]
  mem := ⟨MemLp.zero', MemLp.zero', MemLp.zero', MemLp.zero', MemLp.zero'⟩
  transport := Eventually.of_forall fun _ => by simp [Motion.pull, Coeffs.E, Coeffs.q]
  θ_measurable := fun _ => measurable_const
  θ_continuous := fun _ _ => continuous_const
  θ_monotone := fun _ _ => monotone_const
  θ_periodic := fun _ _ => rfl
  θ_moves := fun _ _ _ _ => rfl
  storage := fun _ _ _ => rfl
  integrable_j := integrable_zero _ _ _
  integrable_f := integrable_zero _ _ _
  energy := fun _ _ _ _ _ => by simp [Motion.pull]

/-- A device of moving bodies: a body that swings to and fro on a body at rest, both at the temperature `T1`. `Γ` is any measurable set of particles of the first body, with times, at which they touch the second one. -/
theorem exists_moving {Ω' : Set Space} (hΩ : IsBoundedLipschitzDomain Ω) (hΩ' : IsBoundedLipschitzDomain Ω') (a : ℝ → Space) (ha : ContDiff ℝ 1 a) (hper : ∀ t, a (t + τ) = a t) (hτ : 0 < τ) {Γ : Set (Space × ℝ)}
    (hΓ : MeasurableSet Γ) (hΓs : ∀ y ∈ Γ, y.1 ∈ frontier Ω ∧ y.1 + (a y.2 - a 0) ∈ frontier Ω') (hT : T1 ∈ Icc Tmin Tmax) (m : ι) :
    ∃ D : MovingDevice mat Tmin Tmax τ, D.N = 2 ∧ D.P = 1 ∧ (∀ p, D.Γ p = Γ) ∧ (∀ p, (D.body (D.side1 p)).toMotion = swing hΩ a ha hper hτ) ∧
      ∀ p y t, InterfaceCase mat Tmin Tmax (D.contactState p y t) := by
  refine ⟨{
    N := 2
    body := fun k => calmBody mat ((![swing hΩ a ha hper hτ, swing hΩ' (fun _ => 0) contDiff_const (fun _ => rfl) hτ] : Fin 2 → Motion τ) k) hτ hT m
    P := 1
    side1 := fun _ => 0
    side2 := fun _ => 1
    Γ := fun _ => Γ
    Γ_measurable := fun _ => hΓ
    Γ_touch := fun _ y hy => by simpa [calmBody, swing] using hΓs y hy
    jn := fun _ _ _ => 0
    q1 := fun _ _ _ => 0
    q2 := fun _ _ _ => 0
    integrable_contact := fun _ => ⟨integrable_zero _ _ _, integrable_zero _ _ _, integrable_zero _ _ _⟩
    outer := fun _ _ _ => 0
    integrable_outer := fun _ => integrable_zero _ _ _
    supply := fun _ _ _ => 0
    integrable_supply := fun _ => integrable_zero _ _ _
    friction := fun _ _ _ => 0
    integrable_friction := fun _ => integrable_zero _ _ _
    friction_nonneg := fun _ _ _ => le_rfl
    exchange := 0
    finite_exchange := inferInstance
    giveIn := fun _ _ _ => 0
    takeIn := fun _ _ _ => 0
    giveOn := fun _ _ _ => 0
    takeOn := fun _ _ _ => 0
    integrable_exchange := fun _ => ⟨integrable_zero _ _ _, integrable_zero _ _ _, integrable_zero _ _ _, integrable_zero _ _ _⟩
    exchange_nonneg := fun _ _ _ => ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    give_density := by simp
    take_density := by simp
    downhill := by simp
    surface_heat := fun _ _ _ _ => by simp [calmBody]
    inner_heat := fun _ => Eventually.of_forall fun _ => by simp [calmBody, Motion.pull]
    no_net_current := fun _ _ _ _ _ => by simp [calmBody, Motion.pull] }, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => ?_⟩
  exact InterfaceCase.resistance rfl (by simp [MovingDevice.contactState])

end MaterialSecondLaw
