/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.Regular

/-! # Best local states at an end of the interval of admissible ratios (Lemma 7, steps 1 to 3) -/

@[expose] public section

noncomputable section

open Matrix Set

namespace MaterialSecondLaw

variable {ι : Type*} [Finite ι] [Nonempty ι] {mat : ι → ℝ → Coeffs 3} {Tmin Tmax c0 : ℝ}

/-- One or two states of materials of the list with `|e i| = 1` and shares `A i` of the area, in which the form `M_r + λ J · g` vanishes and whose
currents along the gradient add up to zero. -/
structure BestStates (mat : ι → ℝ → Coeffs 3) (T r lam : ℝ) where
  /-- number of states -/
  n : ℕ
  one_or_two : n = 1 ∨ n = 2
  /-- materials -/
  m : Fin n → ι
  /-- current densities for the gradient `e i` -/
  j : Fin n → Fin 3 → ℝ
  /-- directions of `g` -/
  e : Fin n → Fin 3 → ℝ
  /-- shares of the area -/
  A : Fin n → ℝ
  A_pos : ∀ i, 0 < A i
  A_sum : ∑ i, A i = 1
  unit : ∀ i, e i ⬝ᵥ e i = 1
  null : ∀ i, (mat (m i) T).M T r (j i) (e i) + lam * (j i ⬝ᵥ e i) = 0
  current : ∑ i, A i * (j i ⬝ᵥ e i) = 0

private def e0 : Fin 3 → ℝ := Pi.single 0 1

private lemma e0_dot : e0 ⬝ᵥ e0 = 1 := by
  unfold e0 dotProduct
  simp [Pi.single_apply, ite_mul]

private lemma dot_self_nonneg (x : Fin 3 → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma sq_coord_le_dot_self (x : Fin 3 → ℝ) (i : Fin 3) : x i * x i ≤ x ⬝ᵥ x :=
  Finset.single_le_sum (f := fun k : Fin 3 => x k * x k)
    (fun k _ => mul_self_nonneg (x k)) (Finset.mem_univ i)

private lemma abs_coord_le_one {x : Fin 3 → ℝ} (hx : x ⬝ᵥ x ≤ 1) (i : Fin 3) : |x i| ≤ 1 := by
  have h1 : x i * x i ≤ 1 := le_trans (sq_coord_le_dot_self x i) hx
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (x i + 1)]
  · nlinarith [sq_nonneg (x i - 1)]

private lemma sum_abs_le_three {x : Fin 3 → ℝ} (hx : x ⬝ᵥ x ≤ 1) : (∑ i : Fin 3, |x i|) ≤ 3 := by
  have h : (∑ i : Fin 3, |x i|) ≤ ∑ _i : Fin 3, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => abs_coord_le_one hx i
  simpa using h

private lemma sum_abs_sq_le (x : Fin 3 → ℝ) : (∑ i : Fin 3, |x i|) ^ 2 ≤ 3 * (x ⬝ᵥ x) := by
  simp only [dotProduct, Fin.sum_univ_three]
  have h0 : |x 0| ^ 2 = x 0 * x 0 := by rw [sq_abs]; ring
  have h1 : |x 1| ^ 2 = x 1 * x 1 := by rw [sq_abs]; ring
  have h2 : |x 2| ^ 2 = x 2 * x 2 := by rw [sq_abs]; ring
  have hkey : 3 * (|x 0| ^ 2 + |x 1| ^ 2 + |x 2| ^ 2) - (|x 0| + |x 1| + |x 2|) ^ 2 =
      (|x 0| - |x 1|) ^ 2 + (|x 1| - |x 2|) ^ 2 + (|x 2| - |x 0|) ^ 2 := by ring
  linarith [sq_nonneg (|x 0| - |x 1|), sq_nonneg (|x 1| - |x 2|), sq_nonneg (|x 2| - |x 0|)]

private lemma abs_dot_le_one {J g : Fin 3 → ℝ} (h : J ⬝ᵥ J + g ⬝ᵥ g = 1) : |J ⬝ᵥ g| ≤ 1 := by
  simp only [dotProduct, Fin.sum_univ_three] at h ⊢
  rw [abs_le]
  constructor <;>
    nlinarith [sq_nonneg (J 0 + g 0), sq_nonneg (J 1 + g 1), sq_nonneg (J 2 + g 2),
      sq_nonneg (J 0 - g 0), sq_nonneg (J 1 - g 1), sq_nonneg (J 2 - g 2)]

private lemma abs_dot_le_sum_abs {j e : Fin 3 → ℝ} (he : e ⬝ᵥ e = 1) :
    |j ⬝ᵥ e| ≤ ∑ i : Fin 3, |j i| := by
  calc |j ⬝ᵥ e|
      = |∑ i : Fin 3, j i * e i| := rfl
    _ ≤ ∑ i : Fin 3, |j i * e i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 3, |j i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        calc |j i| * |e i| ≤ |j i| * 1 := mul_le_mul_of_nonneg_left (abs_coord_le_one he.le i) (abs_nonneg _)
          _ = |j i| := mul_one _

private lemma abs_dotProduct_mulVec_le {A : Matrix (Fin 3) (Fin 3) ℝ} {M : ℝ}
    (hA : ∀ i j, |A i j| ≤ M) (u v : Fin 3 → ℝ) :
    |u ⬝ᵥ (A *ᵥ v)| ≤ M * (∑ i : Fin 3, |u i|) * (∑ j : Fin 3, |v j|) := by
  calc |u ⬝ᵥ (A *ᵥ v)|
      = |∑ i : Fin 3, u i * (∑ j : Fin 3, A i j * v j)| := rfl
    _ ≤ ∑ i : Fin 3, |u i * (∑ j : Fin 3, A i j * v j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin 3, |u i| * |∑ j : Fin 3, A i j * v j| := by simp only [abs_mul]
    _ ≤ ∑ i : Fin 3, |u i| * (∑ j : Fin 3, |A i j * v j|) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ ≤ ∑ i : Fin 3, |u i| * (∑ j : Fin 3, M * |v j|) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (abs_nonneg _)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hA i j) (abs_nonneg _)
    _ = M * (∑ i : Fin 3, |u i|) * (∑ j : Fin 3, |v j|) := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        ring

private lemma E_smul (c : Coeffs 3) (t : ℝ) (J g : Fin 3 → ℝ) :
    c.E (t • J) (t • g) = t • c.E J g := by
  simp only [Coeffs.E, Matrix.mulVec_smul, smul_sub]

private lemma q_smul (c : Coeffs 3) (t : ℝ) (J g : Fin 3 → ℝ) :
    c.q (t • J) (t • g) = t • c.q J g := by
  simp only [Coeffs.q, Matrix.mulVec_smul, smul_add]

private lemma M_smul (c : Coeffs 3) (T r t : ℝ) (J g : Fin 3 → ℝ) :
    c.M T r (t • J) (t • g) = t ^ 2 * c.M T r J g := by
  simp only [Coeffs.M, E_smul, q_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

private lemma M_zero (c : Coeffs 3) (T r : ℝ) : c.M T r 0 0 = 0 := by
  simp only [Coeffs.M, Coeffs.E, Coeffs.q, Matrix.mulVec_zero, sub_self, add_zero, zero_dotProduct,
    zero_div, mul_zero]

private lemma M_zero_right (c : Coeffs 3) (T r : ℝ) (J : Fin 3 → ℝ) :
    c.M T r J 0 = J ⬝ᵥ (c.rho *ᵥ J) := by
  simp only [Coeffs.M, Coeffs.E, Matrix.mulVec_zero, sub_zero, dotProduct_zero, zero_div, mul_zero,
    zero_add]

private lemma smul_one_mulVec (a : ℝ) (v : Fin 3 → ℝ) :
    (a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ v = a • v := by
  funext i
  change ∑ j : Fin 3, (a * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) * v j = a * v i
  simp [Matrix.one_apply, mul_ite, ite_mul]

private lemma isotropic_form (T r lam rho S kappa : ℝ) (hT : T ≠ 0) (J g : Fin 3 → ℝ) :
    (Coeffs.isotropic 3 T rho S kappa).M T r J g + lam * (J ⬝ᵥ g) =
      rho * (J ⬝ᵥ J) + ((r - 1) * S + lam) * (J ⬝ᵥ g) + (r * kappa / T) * (g ⬝ᵥ g) := by
  simp only [Coeffs.M, Coeffs.E, Coeffs.q, Coeffs.isotropic, smul_one_mulVec,
    add_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp
  ring

private lemma entry_bound (h : LipschitzList mat Tmin Tmax c0) :
    ∃ M : ℝ, 0 < M ∧ ∀ m : ι, ∀ T ∈ Icc Tmin Tmax, ∀ i j : Fin 3,
      |(mat m T).rho i j| ≤ M ∧ |(mat m T).S i j| ≤ M ∧
      |(mat m T).Pi i j| ≤ M ∧ |(mat m T).kappa i j| ≤ M := by
  haveI : Fintype ι := Fintype.ofFinite ι
  obtain ⟨K, hK⟩ := h.lip
  let M0 : ℝ := ∑ m : ι, ∑ i : Fin 3, ∑ j : Fin 3,
    (|(mat m Tmin).rho i j| + |(mat m Tmin).S i j| +
      |(mat m Tmin).Pi i j| + |(mat m Tmin).kappa i j|)
  have hM0_nonneg : 0 ≤ M0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      by positivity
  let M : ℝ := max K 0 * (Tmax - Tmin) + M0 + 1
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ max K 0 := le_max_right K 0
    have h2 : 0 ≤ Tmax - Tmin := sub_nonneg.mpr h.le
    dsimp only [M]
    nlinarith
  refine ⟨M, hM_pos, fun m T hT i j => ?_⟩
  have hTmin : Tmin ∈ Icc Tmin Tmax := ⟨le_rfl, h.le⟩
  have hlip := hK m T hT Tmin hTmin i j
  have hdiff : K * |T - Tmin| ≤ max K 0 * (Tmax - Tmin) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hT.1)]
    calc K * (T - Tmin)
        ≤ max K 0 * (T - Tmin) := mul_le_mul_of_nonneg_right (le_max_left K 0) (sub_nonneg.mpr hT.1)
      _ ≤ max K 0 * (Tmax - Tmin) := mul_le_mul_of_nonneg_left (by linarith [hT.2]) (le_max_right K 0)
  have hbase : |(mat m Tmin).rho i j| + |(mat m Tmin).S i j| +
      |(mat m Tmin).Pi i j| + |(mat m Tmin).kappa i j| ≤ M0 := by
    have h3 : |(mat m Tmin).rho i j| + |(mat m Tmin).S i j| +
        |(mat m Tmin).Pi i j| + |(mat m Tmin).kappa i j| ≤
        ∑ j' : Fin 3, (|(mat m Tmin).rho i j'| + |(mat m Tmin).S i j'| +
          |(mat m Tmin).Pi i j'| + |(mat m Tmin).kappa i j'|) :=
      Finset.single_le_sum
        (f := fun j' : Fin 3 => |(mat m Tmin).rho i j'| + |(mat m Tmin).S i j'| +
          |(mat m Tmin).Pi i j'| + |(mat m Tmin).kappa i j'|)
        (fun _ _ => by positivity) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin 3, (|(mat m Tmin).rho i j'| + |(mat m Tmin).S i j'| +
        |(mat m Tmin).Pi i j'| + |(mat m Tmin).kappa i j'|) ≤
        ∑ i' : Fin 3, ∑ j' : Fin 3, (|(mat m Tmin).rho i' j'| + |(mat m Tmin).S i' j'| +
          |(mat m Tmin).Pi i' j'| + |(mat m Tmin).kappa i' j'|) :=
      Finset.single_le_sum
        (f := fun i' : Fin 3 => ∑ j' : Fin 3, (|(mat m Tmin).rho i' j'| + |(mat m Tmin).S i' j'| +
          |(mat m Tmin).Pi i' j'| + |(mat m Tmin).kappa i' j'|))
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i)
    have h1 : ∑ i' : Fin 3, ∑ j' : Fin 3, (|(mat m Tmin).rho i' j'| + |(mat m Tmin).S i' j'| +
        |(mat m Tmin).Pi i' j'| + |(mat m Tmin).kappa i' j'|) ≤ M0 :=
      Finset.single_le_sum
        (f := fun m' : ι => ∑ i' : Fin 3, ∑ j' : Fin 3, (|(mat m' Tmin).rho i' j'| +
          |(mat m' Tmin).S i' j'| + |(mat m' Tmin).Pi i' j'| + |(mat m' Tmin).kappa i' j'|))
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
        (Finset.mem_univ m)
    linarith
  have habs : ∀ a b : ℝ, |a - b| ≤ max K 0 * (Tmax - Tmin) → |b| ≤ M0 → |a| ≤ M := fun a b h1 h2 => by
    have htri : |a| ≤ |a - b| + |b| := by
      simpa only [sub_add_cancel] using abs_add_le (a - b) b
    dsimp only [M]
    linarith
  exact ⟨habs _ _ (le_trans hlip.1 hdiff)
      (by linarith [abs_nonneg ((mat m Tmin).S i j), abs_nonneg ((mat m Tmin).Pi i j), abs_nonneg ((mat m Tmin).kappa i j)]),
    habs _ _ (le_trans hlip.2.1 hdiff)
      (by linarith [abs_nonneg ((mat m Tmin).rho i j), abs_nonneg ((mat m Tmin).Pi i j), abs_nonneg ((mat m Tmin).kappa i j)]),
    habs _ _ (le_trans hlip.2.2.1 hdiff)
      (by linarith [abs_nonneg ((mat m Tmin).rho i j), abs_nonneg ((mat m Tmin).S i j), abs_nonneg ((mat m Tmin).kappa i j)]),
    habs _ _ (le_trans hlip.2.2.2 hdiff)
      (by linarith [abs_nonneg ((mat m Tmin).rho i j), abs_nonneg ((mat m Tmin).S i j), abs_nonneg ((mat m Tmin).Pi i j)])⟩

private lemma continuous_dotProduct_pair {α : Type*} [TopologicalSpace α] {f g : α → Fin 3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => f x ⬝ᵥ g x) :=
  continuous_finset_sum _ fun i _ => ((continuous_apply i).comp hf).mul ((continuous_apply i).comp hg)

private lemma continuous_mulVec_const {α : Type*} [TopologicalSpace α] (A : Matrix (Fin 3) (Fin 3) ℝ)
    {f : α → Fin 3 → ℝ} (hf : Continuous f) : Continuous (fun x => A *ᵥ f x) :=
  continuous_pi fun i => show Continuous (fun x => A i ⬝ᵥ f x) from
    continuous_dotProduct_pair continuous_const hf

private lemma continuous_form (c : Coeffs 3) (T r lam : ℝ) :
    Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => c.M T r p.1 p.2 + lam * (p.1 ⬝ᵥ p.2)) := by
  have hq : Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => c.q p.1 p.2) :=
    (continuous_mulVec_const c.Pi continuous_fst).add (continuous_mulVec_const c.kappa continuous_snd)
  have hE : Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => c.E p.1 p.2) :=
    (continuous_mulVec_const c.rho continuous_fst).sub (continuous_mulVec_const c.S continuous_snd)
  have hM : Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => c.M T r p.1 p.2) :=
    (continuous_const.mul ((continuous_dotProduct_pair hq continuous_snd).div_const T)).add
      (continuous_dotProduct_pair continuous_fst hE)
  exact hM.add (continuous_const.mul (continuous_dotProduct_pair continuous_fst continuous_snd))

private def unitSphere3 : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {p | p.1 ⬝ᵥ p.1 + p.2 ⬝ᵥ p.2 = 1}

private lemma isCompact_unitSphere3 : IsCompact unitSphere3 := by
  have hcont : Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => p.1 ⬝ᵥ p.1 + p.2 ⬝ᵥ p.2) :=
    (continuous_dotProduct_pair continuous_fst continuous_fst).add
      (continuous_dotProduct_pair continuous_snd continuous_snd)
  have hclosed : IsClosed unitSphere3 := isClosed_singleton.preimage hcont
  have hsub : unitSphere3 ⊆ Metric.closedBall (0 : (Fin 3 → ℝ) × (Fin 3 → ℝ)) 1 := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    have h1 : p.1 ⬝ᵥ p.1 ≤ 1 := by linarith [dot_self_nonneg p.2, show p.1 ⬝ᵥ p.1 + p.2 ⬝ᵥ p.2 = 1 from hp]
    have h2 : p.2 ⬝ᵥ p.2 ≤ 1 := by linarith [dot_self_nonneg p.1, show p.1 ⬝ᵥ p.1 + p.2 ⬝ᵥ p.2 = 1 from hp]
    refine max_le ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs]
      exact abs_coord_le_one h1 i
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs]
      exact abs_coord_le_one h2 i
  exact (isCompact_closedBall (0 : (Fin 3 → ℝ) × (Fin 3 → ℝ)) 1).of_isClosed_subset hclosed hsub

private lemma unitSphere3_nonempty : unitSphere3.Nonempty := by
  refine ⟨(0, e0), ?_⟩
  change (0 : Fin 3 → ℝ) ⬝ᵥ 0 + e0 ⬝ᵥ e0 = 1
  rw [zero_dotProduct, zero_add, e0_dot]

private lemma admissible_perturb (h : LipschitzList mat Tmin Tmax c0) {T r lam : ℝ}
    (dir sgn : ℝ) (hT : T ∈ Icc Tmin Tmax) (hlam : Admissible mat T r lam)
    (hdir : |dir| ≤ 1) (hsgn : |sgn| ≤ 1)
    (hpos : ∀ m : ι, ∀ p ∈ unitSphere3,
      (mat m T).M T r p.1 p.2 + lam * (p.1 ⬝ᵥ p.2) = 0 → 0 < sgn * (p.1 ⬝ᵥ p.2)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      Admissible mat T (r + dir * ε ^ 2) (lam + sgn * ε) := by
  haveI : Fintype ι := Fintype.ofFinite ι
  let N : ι → (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ :=
    fun m p => (mat m T).M T r p.1 p.2 + lam * (p.1 ⬝ᵥ p.2)
  let F : ι → (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ :=
    fun m p => max (N m p) (sgn * (p.1 ⬝ᵥ p.2))
  have hex_eta : ∀ m : ι, ∃ ηm : ℝ, 0 < ηm ∧ ∀ p ∈ unitSphere3, ηm ≤ F m p := by
    intro m
    have hF_cont : Continuous (F m) :=
      (continuous_form (mat m T) T r lam).max
        (continuous_const.mul (continuous_dotProduct_pair continuous_fst continuous_snd))
    obtain ⟨pm, hpm_mem, hpm_min⟩ :=
      isCompact_unitSphere3.exists_isMinOn unitSphere3_nonempty hF_cont.continuousOn
    have hFm_pos : 0 < F m pm := by
      have hN_nn : 0 ≤ N m pm := hlam m pm.1 pm.2
      rcases eq_or_lt_of_le hN_nn with h0 | hlt
      · exact lt_of_lt_of_le (hpos m pm hpm_mem h0.symm) (le_max_right _ _)
      · exact lt_of_lt_of_le hlt (le_max_left _ _)
    exact ⟨F m pm, hFm_pos, fun p hp => hpm_min hp⟩
  let η_fn : ι → ℝ := fun m => Classical.choose (hex_eta m)
  have hη_pos : ∀ m : ι, 0 < η_fn m := fun m => (Classical.choose_spec (hex_eta m)).1
  have hη_le : ∀ m : ι, ∀ p ∈ unitSphere3, η_fn m ≤ F m p :=
    fun m => (Classical.choose_spec (hex_eta m)).2
  obtain ⟨m0, _, hm0⟩ := Finset.exists_min_image Finset.univ η_fn Finset.univ_nonempty
  let η : ℝ := η_fn m0
  have hη0 : 0 < η := hη_pos m0
  have hη : ∀ m : ι, ∀ p ∈ unitSphere3, η ≤ F m p :=
    fun m p hp => le_trans (hm0 m (Finset.mem_univ m)) (hη_le m p hp)
  obtain ⟨M, hM_pos, hM⟩ := entry_bound h
  have hT_pos : 0 < T := lt_of_lt_of_le h.pos hT.1
  let C : ℝ := 18 * M / T + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hc_bound : ∀ m : ι, ∀ p ∈ unitSphere3, |(mat m T).q p.1 p.2 ⬝ᵥ p.2 / T| ≤ C := by
    intro m p hp
    have h1 : p.1 ⬝ᵥ p.1 ≤ 1 := by linarith [dot_self_nonneg p.2, show p.1 ⬝ᵥ p.1 + p.2 ⬝ᵥ p.2 = 1 from hp]
    have h2 : p.2 ⬝ᵥ p.2 ≤ 1 := by linarith [dot_self_nonneg p.1, show p.1 ⬝ᵥ p.1 + p.2 ⬝ᵥ p.2 = 1 from hp]
    have s1 : (∑ i : Fin 3, |p.1 i|) ≤ 3 := sum_abs_le_three h1
    have s2 : (∑ i : Fin 3, |p.2 i|) ≤ 3 := sum_abs_le_three h2
    have s1_nn : 0 ≤ ∑ i : Fin 3, |p.1 i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have s2_nn : 0 ≤ ∑ i : Fin 3, |p.2 i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hPi : |((mat m T).Pi *ᵥ p.1) ⬝ᵥ p.2| ≤ 9 * M := by
      rw [dotProduct_comm]
      calc |p.2 ⬝ᵥ ((mat m T).Pi *ᵥ p.1)|
          ≤ M * (∑ i : Fin 3, |p.2 i|) * (∑ j : Fin 3, |p.1 j|) :=
            abs_dotProduct_mulVec_le (fun i j => (hM m T hT i j).2.2.1) p.2 p.1
        _ ≤ M * 3 * 3 := mul_le_mul (mul_le_mul_of_nonneg_left s2 hM_pos.le) s1 s1_nn (by positivity)
        _ = 9 * M := by ring
    have hkap : |((mat m T).kappa *ᵥ p.2) ⬝ᵥ p.2| ≤ 9 * M := by
      rw [dotProduct_comm]
      calc |p.2 ⬝ᵥ ((mat m T).kappa *ᵥ p.2)|
          ≤ M * (∑ i : Fin 3, |p.2 i|) * (∑ j : Fin 3, |p.2 j|) :=
            abs_dotProduct_mulVec_le (fun i j => (hM m T hT i j).2.2.2) p.2 p.2
        _ ≤ M * 3 * 3 := mul_le_mul (mul_le_mul_of_nonneg_left s2 hM_pos.le) s2 s2_nn (by positivity)
        _ = 9 * M := by ring
    have hq : |(mat m T).q p.1 p.2 ⬝ᵥ p.2| ≤ 18 * M := by
      rw [Coeffs.q, add_dotProduct]
      linarith [abs_add_le (((mat m T).Pi *ᵥ p.1) ⬝ᵥ p.2) (((mat m T).kappa *ᵥ p.2) ⬝ᵥ p.2)]
    rw [abs_div, abs_of_pos hT_pos]
    have hd : |(mat m T).q p.1 p.2 ⬝ᵥ p.2| / T ≤ 18 * M / T :=
      div_le_div_of_nonneg_right hq hT_pos.le
    dsimp only [C]
    linarith
  let ε₀ : ℝ := min (η / (2 * (C + 1))) 1
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) zero_lt_one
  refine ⟨ε₀, hε₀_pos, fun ε hε_pos hε_le => ?_⟩
  have hε1 : ε ≤ 1 := le_trans hε_le (min_le_right _ _)
  have hε2 : ε ≤ η / (2 * (C + 1)) := le_trans hε_le (min_le_left _ _)
  have hεC : ε * (C + 1) ≤ η / 2 := by
    have h1 : ε * (2 * (C + 1)) ≤ η := (le_div_iff₀ (by positivity)).mp hε2
    linarith
  have hεsq : ε ^ 2 ≤ ε := by nlinarith
  have hsphere : ∀ m : ι, ∀ p ∈ unitSphere3,
      0 ≤ (mat m T).M T (r + dir * ε ^ 2) p.1 p.2 + (lam + sgn * ε) * (p.1 ⬝ᵥ p.2) := by
    intro m p hp
    let c := (mat m T).q p.1 p.2 ⬝ᵥ p.2 / T
    have hsplit : (mat m T).M T (r + dir * ε ^ 2) p.1 p.2 + (lam + sgn * ε) * (p.1 ⬝ᵥ p.2) =
        N m p + dir * ε ^ 2 * c + ε * (sgn * (p.1 ⬝ᵥ p.2)) := by
      simp only [N, c, Coeffs.M]
      ring
    have habs1 : |dir * c| ≤ C := by
      rw [abs_mul]
      calc |dir| * |c| ≤ 1 * C := mul_le_mul hdir (hc_bound m p hp) (abs_nonneg _) zero_le_one
        _ = C := one_mul C
    have hdir_c : -(ε ^ 2 * C) ≤ dir * ε ^ 2 * c := by
      nlinarith [(abs_le.mp habs1).1, sq_nonneg ε]
    have habs2 : |sgn * (p.1 ⬝ᵥ p.2)| ≤ 1 := by
      rw [abs_mul]
      calc |sgn| * |p.1 ⬝ᵥ p.2| ≤ 1 * 1 := mul_le_mul hsgn (abs_dot_le_one hp) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hsgn_d : -ε ≤ ε * (sgn * (p.1 ⬝ᵥ p.2)) := by
      nlinarith [(abs_le.mp habs2).1]
    rw [hsplit]
    rcases le_max_iff.mp (hη m p hp) with hN | hD
    · have hεsqC : ε ^ 2 * C ≤ ε * C := mul_le_mul_of_nonneg_right hεsq hC_pos.le
      linarith
    · have hN0 : 0 ≤ N m p := hlam m p.1 p.2
      have hεC' : ε * C ≤ η / 2 := by linarith
      have h1 : ε ^ 2 * C ≤ (ε * η) / 2 := by
        calc ε ^ 2 * C = ε * (ε * C) := by ring
          _ ≤ ε * (η / 2) := mul_le_mul_of_nonneg_left hεC' hε_pos.le
          _ = (ε * η) / 2 := by ring
      have h2 : ε * η ≤ ε * (sgn * (p.1 ⬝ᵥ p.2)) := mul_le_mul_of_nonneg_left hD hε_pos.le
      have h3 : 0 ≤ ε * η := mul_nonneg hε_pos.le hη0.le
      linarith
  intro m J g
  let s2 := J ⬝ᵥ J + g ⬝ᵥ g
  have hs2 : 0 ≤ s2 := add_nonneg (dot_self_nonneg J) (dot_self_nonneg g)
  rcases eq_or_lt_of_le hs2 with h0 | hpos_s2
  · have hJ0 : J ⬝ᵥ J = 0 := by linarith [dot_self_nonneg J, dot_self_nonneg g]
    have hg0 : g ⬝ᵥ g = 0 := by linarith [dot_self_nonneg J, dot_self_nonneg g]
    rw [dotProduct_self_eq_zero.mp hJ0, dotProduct_self_eq_zero.mp hg0, M_zero, zero_dotProduct,
      mul_zero, add_zero]
  · let s := √s2
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos_s2
    have hs_sq : s ^ 2 = s2 := Real.sq_sqrt hs2
    let p : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (s⁻¹ • J, s⁻¹ • g)
    have hp : p ∈ unitSphere3 := by
      change (s⁻¹ • J) ⬝ᵥ (s⁻¹ • J) + (s⁻¹ • g) ⬝ᵥ (s⁻¹ • g) = 1
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hne : s ≠ 0 := hs_pos.ne'
      calc s⁻¹ * (s⁻¹ * (J ⬝ᵥ J)) + s⁻¹ * (s⁻¹ * (g ⬝ᵥ g))
          = s⁻¹ ^ 2 * s2 := by dsimp only [s2]; ring
        _ = s⁻¹ ^ 2 * s ^ 2 := by rw [hs_sq]
        _ = 1 := by field_simp
    have hsp := hsphere m p hp
    have hsc : (mat m T).M T (r + dir * ε ^ 2) p.1 p.2 + (lam + sgn * ε) * (p.1 ⬝ᵥ p.2) =
        (s⁻¹) ^ 2 * ((mat m T).M T (r + dir * ε ^ 2) J g + (lam + sgn * ε) * (J ⬝ᵥ g)) := by
      simp only [p, M_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [hsc] at hsp
    exact nonneg_of_mul_nonneg_right hsp (sq_pos_of_pos (inv_pos.mpr hs_pos))

private lemma normalize_null_state (h : LipschitzList mat Tmin Tmax c0) {T r lam : ℝ}
    (hT : T ∈ Icc Tmin Tmax) {m : ι} {p : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hp : p ∈ unitSphere3) (hn : (mat m T).M T r p.1 p.2 + lam * (p.1 ⬝ᵥ p.2) = 0) :
    ∃ (j e : Fin 3 → ℝ) (t : ℝ), 0 < t ∧ e ⬝ᵥ e = 1 ∧
      (mat m T).M T r j e + lam * (j ⬝ᵥ e) = 0 ∧ j ⬝ᵥ e = t * (p.1 ⬝ᵥ p.2) := by
  have hg_pos : 0 < p.2 ⬝ᵥ p.2 := by
    rcases eq_or_lt_of_le (dot_self_nonneg p.2) with h0 | hpos
    · exfalso
      have hg0 : p.2 = 0 := dotProduct_self_eq_zero.mp h0.symm
      have hJ1 : p.1 ⬝ᵥ p.1 = 1 := by
        have : p.1 ⬝ᵥ p.1 + p.2 ⬝ᵥ p.2 = 1 := hp
        linarith
      have hstrict := h.strict m T hT p.1 0
      rw [M_zero_right, zero_dotProduct, add_zero, hJ1] at hstrict
      rw [hg0, M_zero_right, dotProduct_zero, mul_zero, add_zero] at hn
      linarith [h.c0_pos]
    · exact hpos
  let s := √(p.2 ⬝ᵥ p.2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hg_pos
  have hs_sq : s ^ 2 = p.2 ⬝ᵥ p.2 := Real.sq_sqrt hg_pos.le
  refine ⟨s⁻¹ • p.1, s⁻¹ • p.2, (s⁻¹) ^ 2, sq_pos_of_pos (inv_pos.mpr hs_pos), ?_, ?_, ?_⟩
  · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hne : s ≠ 0 := hs_pos.ne'
    calc s⁻¹ * (s⁻¹ * (p.2 ⬝ᵥ p.2))
        = s⁻¹ ^ 2 * s ^ 2 := by rw [hs_sq]; ring
      _ = 1 := by field_simp
  · simp only [M_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    calc s⁻¹ ^ 2 * (mat m T).M T r p.1 p.2 + lam * (s⁻¹ * (s⁻¹ * (p.1 ⬝ᵥ p.2)))
        = s⁻¹ ^ 2 * ((mat m T).M T r p.1 p.2 + lam * (p.1 ⬝ᵥ p.2)) := by ring
      _ = 0 := by rw [hn, mul_zero]
  · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring

private lemma best_states_of_pair (h : LipschitzList mat Tmin Tmax c0) {T r lam : ℝ}
    (hT : T ∈ Icc Tmin Tmax)
    {m1 m2 : ι} {p1 p2 : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hp1 : p1 ∈ unitSphere3) (hn1 : (mat m1 T).M T r p1.1 p1.2 + lam * (p1.1 ⬝ᵥ p1.2) = 0)
    (hd1 : p1.1 ⬝ᵥ p1.2 ≤ 0)
    (hp2 : p2 ∈ unitSphere3) (hn2 : (mat m2 T).M T r p2.1 p2.2 + lam * (p2.1 ⬝ᵥ p2.2) = 0)
    (hd2 : 0 ≤ p2.1 ⬝ᵥ p2.2) :
    Nonempty (BestStates mat T r lam) := by
  obtain ⟨j1, e1, t1, ht1, he1, hnull1, hje1⟩ := normalize_null_state h hT hp1 hn1
  obtain ⟨j2, e2, t2, ht2, he2, hnull2, hje2⟩ := normalize_null_state h hT hp2 hn2
  have h1_le : j1 ⬝ᵥ e1 ≤ 0 := by rw [hje1]; exact mul_nonpos_of_nonneg_of_nonpos ht1.le hd1
  have h2_ge : 0 ≤ j2 ⬝ᵥ e2 := by rw [hje2]; exact mul_nonneg ht2.le hd2
  by_cases h1z : j1 ⬝ᵥ e1 = 0
  · exact ⟨{
      n := 1
      one_or_two := Or.inl rfl
      m := fun _ => m1
      j := fun _ => j1
      e := fun _ => e1
      A := fun _ => 1
      A_pos := fun _ => zero_lt_one
      A_sum := by simp
      unit := fun _ => he1
      null := fun _ => hnull1
      current := by simp [h1z]
    }⟩
  · by_cases h2z : j2 ⬝ᵥ e2 = 0
    · exact ⟨{
        n := 1
        one_or_two := Or.inl rfl
        m := fun _ => m2
        j := fun _ => j2
        e := fun _ => e2
        A := fun _ => 1
        A_pos := fun _ => zero_lt_one
        A_sum := by simp
        unit := fun _ => he2
        null := fun _ => hnull2
        current := by simp [h2z]
      }⟩
    · have h1_lt : j1 ⬝ᵥ e1 < 0 := lt_of_le_of_ne h1_le h1z
      have h2_gt : 0 < j2 ⬝ᵥ e2 := lt_of_le_of_ne h2_ge (Ne.symm h2z)
      let q1 : ℝ := -(j1 ⬝ᵥ e1)
      let q2 : ℝ := j2 ⬝ᵥ e2
      have hq1 : 0 < q1 := neg_pos.mpr h1_lt
      have hq2 : 0 < q2 := h2_gt
      have hq12 : 0 < q1 + q2 := add_pos hq1 hq2
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      exact ⟨{
        n := 2
        one_or_two := Or.inr rfl
        m := fun i => if i = 0 then m1 else m2
        j := fun i => if i = 0 then j1 else j2
        e := fun i => if i = 0 then e1 else e2
        A := fun i => if i = 0 then q2 / (q1 + q2) else q1 / (q1 + q2)
        A_pos := fun i => by
          by_cases hi : i = 0
          · rw [if_pos hi]; exact div_pos hq2 hq12
          · rw [if_neg hi]; exact div_pos hq1 hq12
        A_sum := by
          rw [Fin.sum_univ_two, if_pos rfl, if_neg h10, ← add_div, add_comm, div_self hq12.ne']
        unit := fun i => by
          by_cases hi : i = 0
          · simp only [if_pos hi]; exact he1
          · simp only [if_neg hi]; exact he2
        null := fun i => by
          by_cases hi : i = 0
          · simp only [if_pos hi]; exact hnull1
          · simp only [if_neg hi]; exact hnull2
        current := by
          have h00 : (0 : Fin 2) = 0 := rfl
          rw [Fin.sum_univ_two, if_pos h00, if_pos h00, if_pos h00,
            if_neg h10, if_neg h10, if_neg h10]
          dsimp only [q1, q2]
          ring
      }⟩

/-- At the lower end `r = a(T)` there are best states. -/
theorem best_states_low (h : LipschitzList mat Tmin Tmax c0) {T lam : ℝ} (hT : T ∈ Icc Tmin Tmax) (hlam : Admissible mat T (aLow mat T) lam) :
    Nonempty (BestStates mat T (aLow mat T) lam) := by
  have ha_nonneg : 0 ≤ aLow mat T := Real.sInf_nonneg fun r hr => hr.1
  rcases eq_or_lt_of_le ha_nonneg with ha0 | ha_pos
  · have ha : aLow mat T = 0 := ha0.symm
    let m0 : ι := Classical.arbitrary ι
    exact ⟨{
      n := 1
      one_or_two := Or.inl rfl
      m := fun _ => m0
      j := fun _ => 0
      e := fun _ => e0
      A := fun _ => 1
      A_pos := fun _ => zero_lt_one
      A_sum := by simp
      unit := fun _ => e0_dot
      null := fun _ => by
        rw [ha]
        simp only [Coeffs.M, zero_mul, zero_dotProduct, zero_add, add_zero, mul_zero]
      current := by simp
    }⟩
  · have hex1 : ∃ m : ι, ∃ p ∈ unitSphere3,
        (mat m T).M T (aLow mat T) p.1 p.2 + lam * (p.1 ⬝ᵥ p.2) = 0 ∧ p.1 ⬝ᵥ p.2 ≤ 0 := by
      by_contra hno
      push_neg at hno
      have hpos : ∀ m : ι, ∀ p ∈ unitSphere3,
          (mat m T).M T (aLow mat T) p.1 p.2 + lam * (p.1 ⬝ᵥ p.2) = 0 → 0 < 1 * (p.1 ⬝ᵥ p.2) := by
        intro m p hp hn
        rw [one_mul]
        exact hno m p hp hn
      obtain ⟨ε₀, hε₀_pos, hε₀⟩ :=
        admissible_perturb h (-1) 1 hT hlam (by norm_num) (by norm_num) hpos
      let ε := min ε₀ (min (aLow mat T) 1)
      have hε_pos : 0 < ε := lt_min hε₀_pos (lt_min ha_pos zero_lt_one)
      have hadm := hε₀ ε hε_pos (min_le_left _ _)
      have hε_le_a : ε ≤ aLow mat T := le_trans (min_le_right _ _) (min_le_left _ _)
      have hε_le_one : ε ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hεsq_le : ε ^ 2 ≤ aLow mat T := by nlinarith
      have hratio : AdmissibleRatio mat T (aLow mat T + (-1) * ε ^ 2) :=
        ⟨by linarith, lam + 1 * ε, hadm⟩
      have hle : aLow mat T ≤ aLow mat T + (-1) * ε ^ 2 :=
        csInf_le ⟨0, fun r hr => hr.1⟩ hratio
      nlinarith [sq_pos_of_pos hε_pos]
    have hex2 : ∃ m : ι, ∃ p ∈ unitSphere3,
        (mat m T).M T (aLow mat T) p.1 p.2 + lam * (p.1 ⬝ᵥ p.2) = 0 ∧ 0 ≤ p.1 ⬝ᵥ p.2 := by
      by_contra hno
      push_neg at hno
      have hpos : ∀ m : ι, ∀ p ∈ unitSphere3,
          (mat m T).M T (aLow mat T) p.1 p.2 + lam * (p.1 ⬝ᵥ p.2) = 0 → 0 < (-1) * (p.1 ⬝ᵥ p.2) := by
        intro m p hp hn
        have := hno m p hp hn
        linarith
      obtain ⟨ε₀, hε₀_pos, hε₀⟩ :=
        admissible_perturb h (-1) (-1) hT hlam (by norm_num) (by norm_num) hpos
      let ε := min ε₀ (min (aLow mat T) 1)
      have hε_pos : 0 < ε := lt_min hε₀_pos (lt_min ha_pos zero_lt_one)
      have hadm := hε₀ ε hε_pos (min_le_left _ _)
      have hε_le_a : ε ≤ aLow mat T := le_trans (min_le_right _ _) (min_le_left _ _)
      have hε_le_one : ε ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hεsq_le : ε ^ 2 ≤ aLow mat T := by nlinarith
      have hratio : AdmissibleRatio mat T (aLow mat T + (-1) * ε ^ 2) :=
        ⟨by linarith, lam + (-1) * ε, hadm⟩
      have hle : aLow mat T ≤ aLow mat T + (-1) * ε ^ 2 :=
        csInf_le ⟨0, fun r hr => hr.1⟩ hratio
      nlinarith [sq_pos_of_pos hε_pos]
    obtain ⟨m1, p1, hp1, hn1, hd1⟩ := hex1
    obtain ⟨m2, p2, hp2, hn2, hd2⟩ := hex2
    exact best_states_of_pair h hT hp1 hn1 hd1 hp2 hn2 hd2

/-- At the upper end `r = b(T)`, if it is finite, there are best states. -/
theorem best_states_high (h : LipschitzList mat Tmin Tmax c0) {T lam : ℝ} (hT : T ∈ Icc Tmin Tmax) (hb : bHigh mat T ≠ ⊤)
    (hlam : Admissible mat T (bHigh mat T).toReal lam) : Nonempty (BestStates mat T (bHigh mat T).toReal lam) := by
  let b := (bHigh mat T).toReal
  have hb_nonneg : 0 ≤ b := ENNReal.toReal_nonneg
  have hex1 : ∃ m : ι, ∃ p ∈ unitSphere3,
      (mat m T).M T b p.1 p.2 + lam * (p.1 ⬝ᵥ p.2) = 0 ∧ p.1 ⬝ᵥ p.2 ≤ 0 := by
    by_contra hno
    push_neg at hno
    have hpos : ∀ m : ι, ∀ p ∈ unitSphere3,
        (mat m T).M T b p.1 p.2 + lam * (p.1 ⬝ᵥ p.2) = 0 → 0 < 1 * (p.1 ⬝ᵥ p.2) := by
      intro m p hp hn
      rw [one_mul]
      exact hno m p hp hn
    obtain ⟨ε₀, hε₀_pos, hε₀⟩ :=
      admissible_perturb h 1 1 hT hlam (by norm_num) (by norm_num) hpos
    have hadm := hε₀ ε₀ hε₀_pos le_rfl
    have hratio : AdmissibleRatio mat T (b + 1 * ε₀ ^ 2) :=
      ⟨by nlinarith, lam + 1 * ε₀, hadm⟩
    have hle : ENNReal.ofReal (b + 1 * ε₀ ^ 2) ≤ bHigh mat T :=
      calc ENNReal.ofReal (b + 1 * ε₀ ^ 2)
          ≤ ⨆ (_ : AdmissibleRatio mat T (b + 1 * ε₀ ^ 2)), ENNReal.ofReal (b + 1 * ε₀ ^ 2) :=
            le_iSup (fun _ : AdmissibleRatio mat T (b + 1 * ε₀ ^ 2) => ENNReal.ofReal (b + 1 * ε₀ ^ 2)) hratio
        _ ≤ bHigh mat T :=
            le_iSup (fun r : ℝ => ⨆ (_ : AdmissibleRatio mat T r), ENNReal.ofReal r) (b + 1 * ε₀ ^ 2)
    rw [← ENNReal.ofReal_toReal hb, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hle
    change b + 1 * ε₀ ^ 2 ≤ b at hle
    nlinarith [sq_pos_of_pos hε₀_pos]
  have hex2 : ∃ m : ι, ∃ p ∈ unitSphere3,
      (mat m T).M T b p.1 p.2 + lam * (p.1 ⬝ᵥ p.2) = 0 ∧ 0 ≤ p.1 ⬝ᵥ p.2 := by
    by_contra hno
    push_neg at hno
    have hpos : ∀ m : ι, ∀ p ∈ unitSphere3,
        (mat m T).M T b p.1 p.2 + lam * (p.1 ⬝ᵥ p.2) = 0 → 0 < (-1) * (p.1 ⬝ᵥ p.2) := by
      intro m p hp hn
      have := hno m p hp hn
      linarith
    obtain ⟨ε₀, hε₀_pos, hε₀⟩ :=
      admissible_perturb h 1 (-1) hT hlam (by norm_num) (by norm_num) hpos
    have hadm := hε₀ ε₀ hε₀_pos le_rfl
    have hratio : AdmissibleRatio mat T (b + 1 * ε₀ ^ 2) :=
      ⟨by nlinarith, lam + (-1) * ε₀, hadm⟩
    have hle : ENNReal.ofReal (b + 1 * ε₀ ^ 2) ≤ bHigh mat T :=
      calc ENNReal.ofReal (b + 1 * ε₀ ^ 2)
          ≤ ⨆ (_ : AdmissibleRatio mat T (b + 1 * ε₀ ^ 2)), ENNReal.ofReal (b + 1 * ε₀ ^ 2) :=
            le_iSup (fun _ : AdmissibleRatio mat T (b + 1 * ε₀ ^ 2) => ENNReal.ofReal (b + 1 * ε₀ ^ 2)) hratio
        _ ≤ bHigh mat T :=
            le_iSup (fun r : ℝ => ⨆ (_ : AdmissibleRatio mat T r), ENNReal.ofReal r) (b + 1 * ε₀ ^ 2)
    rw [← ENNReal.ofReal_toReal hb, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hle
    change b + 1 * ε₀ ^ 2 ≤ b at hle
    nlinarith [sq_pos_of_pos hε₀_pos]
  obtain ⟨m1, p1, hp1, hn1, hd1⟩ := hex1
  obtain ⟨m2, p2, hp2, hn2, hd2⟩ := hex2
  exact best_states_of_pair h hT hp1 hn1 hd1 hp2 hn2 hd2

/-- States in which an admissible form vanishes have a bounded current density. -/
theorem state_bound (h : LipschitzList mat Tmin Tmax c0) (B : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ T ∈ Icc Tmin Tmax, ∀ p ∈ admissiblePairs mat T, p.1 ≤ B → ∀ (m : ι) (j e : Fin 3 → ℝ), e ⬝ᵥ e = 1 →
      (mat m T).M T p.1 j e + p.2 * (j ⬝ᵥ e) = 0 → j ⬝ᵥ j ≤ R := by
  obtain ⟨M, hM_pos, hM⟩ := entry_bound h
  obtain ⟨Clam, hClam_pos, hClam⟩ := prove_regular_bound h
  let B' := max B 0
  have hB'_nonneg : 0 ≤ B' := le_max_right B 0
  let L := Clam * (1 + B')
  have hL_pos : 0 < L := mul_pos hClam_pos (by linarith)
  have hc0 : 0 < c0 := h.c0_pos
  have hTmin : 0 < Tmin := h.pos
  let C1 := 3 * M + 3 * B' * M / Tmin + L
  let C2 := 9 * B' * M / Tmin
  have hC1_nonneg : 0 ≤ C1 := by dsimp only [C1]; positivity
  have hC2_nonneg : 0 ≤ C2 := by dsimp only [C2]; positivity
  refine ⟨(9 * C1 ^ 2 + 6 * c0 * C2) / (3 * c0 ^ 2) + 1, by positivity, ?_⟩
  intro T hT p hp hpB m j e he hnull
  have hp1_nonneg : 0 ≤ p.1 := hp.1
  have hp1_le : p.1 ≤ B' := le_trans hpB (le_max_left B 0)
  have hT_pos : 0 < T := lt_of_lt_of_le hTmin hT.1
  have hp2 : |p.2| ≤ L := by
    have h1 := hClam T hT p hp
    have h2 : 1 + p.1 ≤ 1 + B' := by linarith
    calc |p.2| ≤ Clam * (1 + p.1) := h1
      _ ≤ Clam * (1 + B') := mul_le_mul_of_nonneg_left h2 hClam_pos.le
  have hstrict : c0 * (j ⬝ᵥ j) ≤ j ⬝ᵥ ((mat m T).rho *ᵥ j) := by
    have hs := h.strict m T hT j 0
    rw [M_zero_right, zero_dotProduct, add_zero] at hs
    exact hs
  have heq : j ⬝ᵥ ((mat m T).rho *ᵥ j) =
      j ⬝ᵥ ((mat m T).S *ᵥ e) - p.1 * (((mat m T).Pi *ᵥ j) ⬝ᵥ e / T) -
        p.1 * (((mat m T).kappa *ᵥ e) ⬝ᵥ e / T) - p.2 * (j ⬝ᵥ e) := by
    have h1 : p.1 * (((mat m T).Pi *ᵥ j) ⬝ᵥ e / T) + p.1 * (((mat m T).kappa *ᵥ e) ⬝ᵥ e / T) +
        (j ⬝ᵥ ((mat m T).rho *ᵥ j) - j ⬝ᵥ ((mat m T).S *ᵥ e)) + p.2 * (j ⬝ᵥ e) = 0 := by
      simpa only [Coeffs.M, Coeffs.E, Coeffs.q, add_dotProduct, dotProduct_sub, add_div, mul_add] using hnull
    linarith
  let t := ∑ i : Fin 3, |j i|
  have ht_nonneg : 0 ≤ t := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he_sum : (∑ i : Fin 3, |e i|) ≤ 3 := sum_abs_le_three he.le
  have hS_bd : |j ⬝ᵥ ((mat m T).S *ᵥ e)| ≤ 3 * M * t := by
    have h1 := abs_dotProduct_mulVec_le (fun i k => (hM m T hT i k).2.1) j e
    calc |j ⬝ᵥ ((mat m T).S *ᵥ e)|
        ≤ M * t * (∑ k : Fin 3, |e k|) := h1
      _ ≤ M * t * 3 := mul_le_mul_of_nonneg_left he_sum (mul_nonneg hM_pos.le ht_nonneg)
      _ = 3 * M * t := by ring
  have hPi_bd : |((mat m T).Pi *ᵥ j) ⬝ᵥ e| ≤ 3 * M * t := by
    rw [dotProduct_comm]
    have h1 := abs_dotProduct_mulVec_le (fun i k => (hM m T hT i k).2.2.1) e j
    calc |e ⬝ᵥ ((mat m T).Pi *ᵥ j)|
        ≤ M * (∑ i : Fin 3, |e i|) * t := h1
      _ ≤ M * 3 * t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he_sum hM_pos.le) ht_nonneg
      _ = 3 * M * t := by ring
  have hkappa_bd : |((mat m T).kappa *ᵥ e) ⬝ᵥ e| ≤ 9 * M := by
    rw [dotProduct_comm]
    have h1 := abs_dotProduct_mulVec_le (fun i k => (hM m T hT i k).2.2.2) e e
    have he_sum_nonneg : 0 ≤ ∑ i : Fin 3, |e i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc |e ⬝ᵥ ((mat m T).kappa *ᵥ e)|
        ≤ M * (∑ i : Fin 3, |e i|) * (∑ k : Fin 3, |e k|) := h1
      _ ≤ M * 3 * 3 := mul_le_mul (mul_le_mul_of_nonneg_left he_sum hM_pos.le) he_sum he_sum_nonneg (by positivity)
      _ = 9 * M := by ring
  have hPi_term : |p.1 * (((mat m T).Pi *ᵥ j) ⬝ᵥ e / T)| ≤ 3 * B' * M / Tmin * t := by
    rw [abs_mul, abs_div, abs_of_nonneg hp1_nonneg, abs_of_pos hT_pos]
    have hd : |((mat m T).Pi *ᵥ j) ⬝ᵥ e| / T ≤ 3 * M * t / Tmin := by
      calc |((mat m T).Pi *ᵥ j) ⬝ᵥ e| / T
          ≤ (3 * M * t) / T := div_le_div_of_nonneg_right hPi_bd hT_pos.le
        _ ≤ (3 * M * t) / Tmin := div_le_div_of_nonneg_left (by positivity) hTmin hT.1
    calc p.1 * (|((mat m T).Pi *ᵥ j) ⬝ᵥ e| / T)
        ≤ B' * (3 * M * t / Tmin) := mul_le_mul hp1_le hd (by positivity) hB'_nonneg
      _ = 3 * B' * M / Tmin * t := by ring
  have hkappa_term : |p.1 * (((mat m T).kappa *ᵥ e) ⬝ᵥ e / T)| ≤ C2 := by
    rw [abs_mul, abs_div, abs_of_nonneg hp1_nonneg, abs_of_pos hT_pos]
    have hd : |((mat m T).kappa *ᵥ e) ⬝ᵥ e| / T ≤ 9 * M / Tmin := by
      calc |((mat m T).kappa *ᵥ e) ⬝ᵥ e| / T
          ≤ (9 * M) / T := div_le_div_of_nonneg_right hkappa_bd hT_pos.le
        _ ≤ (9 * M) / Tmin := div_le_div_of_nonneg_left (by positivity) hTmin hT.1
    calc p.1 * (|((mat m T).kappa *ᵥ e) ⬝ᵥ e| / T)
        ≤ B' * (9 * M / Tmin) := mul_le_mul hp1_le hd (by positivity) hB'_nonneg
      _ = C2 := by simp only [C2]; ring
  have hlam_term : |p.2 * (j ⬝ᵥ e)| ≤ L * t := by
    rw [abs_mul]
    exact mul_le_mul hp2 (abs_dot_le_sum_abs he) (abs_nonneg _) hL_pos.le
  have hquad : c0 * (j ⬝ᵥ j) ≤ C1 * t + C2 := by
    have h1 := (abs_le.mp hS_bd).2
    have h2 := (abs_le.mp hPi_term).1
    have h3 := (abs_le.mp hkappa_term).1
    have h4 := (abs_le.mp hlam_term).1
    have hC1_def : C1 = 3 * M + 3 * B' * M / Tmin + L := rfl
    linarith
  have ht2 : t ^ 2 ≤ 3 * (j ⬝ᵥ j) := sum_abs_sq_le j
  have hmain : 3 * c0 ^ 2 * (j ⬝ᵥ j) ≤ 9 * C1 ^ 2 + 6 * c0 * C2 := by
    nlinarith [sq_nonneg (c0 * t - 3 * C1)]
  have hdiv : j ⬝ᵥ j ≤ (9 * C1 ^ 2 + 6 * c0 * C2) / (3 * c0 ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith

/-- Together the best states carry the heat `T ∑ A_i c_i` with `(1 - r) ∑ A_i c_i ≥ c₀`: from hot to cold for `r < 1`, upward for `r > 1`. -/
theorem best_states_heat (h : LipschitzList mat Tmin Tmax c0) {T r lam : ℝ} (hT : T ∈ Icc Tmin Tmax) (s : BestStates mat T r lam) :
    c0 ≤ (1 - r) * ∑ i, s.A i * ((mat (s.m i) T).q (s.j i) (s.e i) ⬝ᵥ s.e i / T) := by
  have hterm : ∀ i : Fin s.n,
      s.A i * c0 ≤ (1 - r) * (s.A i * ((mat (s.m i) T).q (s.j i) (s.e i) ⬝ᵥ s.e i / T)) -
        lam * (s.A i * (s.j i ⬝ᵥ s.e i)) := by
    intro i
    have hstrict := h.strict (s.m i) T hT (s.j i) (s.e i)
    rw [s.unit i] at hstrict
    have hc0_le : c0 ≤ (mat (s.m i) T).M T 1 (s.j i) (s.e i) := by
      have hjj := dot_self_nonneg (s.j i)
      nlinarith [h.c0_pos]
    have hdiff : (mat (s.m i) T).M T 1 (s.j i) (s.e i) =
        (1 - r) * ((mat (s.m i) T).q (s.j i) (s.e i) ⬝ᵥ s.e i / T) - lam * (s.j i ⬝ᵥ s.e i) := by
      have hnull := s.null i
      simp only [Coeffs.M] at hnull ⊢
      linarith
    have hA : 0 ≤ s.A i := (s.A_pos i).le
    rw [hdiff] at hc0_le
    nlinarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [← Finset.sum_mul, s.A_sum, one_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, s.current, mul_zero, sub_zero] at hsum
  exact hsum

/-- For an isotropic material an admissible form vanishes only where the current density is parallel to the gradient. -/
theorem state_parallel {T r lam rho S kappa : ℝ} {m : ι} (hrho : 0 < rho) (hm : mat m T = Coeffs.isotropic 3 T rho S kappa) (hT : 0 < T)
    (hadm : Admissible mat T r lam) {j e : Fin 3 → ℝ} (he : e ⬝ᵥ e = 1) (hnull : (mat m T).M T r j e + lam * (j ⬝ᵥ e) = 0) :
    j = (j ⬝ᵥ e) • e := by
  let p : ℝ := j ⬝ᵥ e
  let w : Fin 3 → ℝ := j - p • e
  have hwe : w ⬝ᵥ e = 0 := by
    simp only [w, p, sub_dotProduct, smul_dotProduct, smul_eq_mul, he, mul_one, sub_self]
  have hew : e ⬝ᵥ w = 0 := by rw [dotProduct_comm, hwe]
  have hj : j = p • e + w := (add_sub_cancel (p • e) j).symm
  have hjj : j ⬝ᵥ j = (p • e) ⬝ᵥ (p • e) + w ⬝ᵥ w := by
    conv_lhs => rw [hj]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hwe, hew, mul_zero, add_zero, zero_add]
  have hpe : (p • e) ⬝ᵥ e = j ⬝ᵥ e := by
    simp only [p, smul_dotProduct, smul_eq_mul, he, mul_one]
  have hsplit : (mat m T).M T r j e + lam * (j ⬝ᵥ e) =
      rho * (w ⬝ᵥ w) + ((mat m T).M T r (p • e) e + lam * ((p • e) ⬝ᵥ e)) := by
    rw [hm, isotropic_form T r lam rho S kappa hT.ne' j e,
      isotropic_form T r lam rho S kappa hT.ne' (p • e) e, hjj, hpe]
    ring
  have hpe_nonneg : 0 ≤ (mat m T).M T r (p • e) e + lam * ((p • e) ⬝ᵥ e) := hadm m (p • e) e
  have hw_nonneg : 0 ≤ w ⬝ᵥ w := dot_self_nonneg w
  have hww : w ⬝ᵥ w = 0 := by nlinarith
  have hw0 : w = 0 := dotProduct_self_eq_zero.mp hww
  exact sub_eq_zero.mp hw0

end MaterialSecondLaw
