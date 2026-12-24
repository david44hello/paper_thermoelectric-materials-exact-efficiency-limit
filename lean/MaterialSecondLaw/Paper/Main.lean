/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Proofs.Assemble
public import MaterialSecondLaw.Proofs.CascadeLaw
public import MaterialSecondLaw.Proofs.Isotropic
public import MaterialSecondLaw.Proofs.Reversal
public import MaterialSecondLaw.Proofs.Nernst
public import MaterialSecondLaw.Proofs.Law
public import MaterialSecondLaw.Proofs.Joined
public import MaterialSecondLaw.Proofs.Limits
public import MaterialSecondLaw.Proofs.Rate
public import MaterialSecondLaw.Proofs.Sharp
public import MaterialSecondLaw.Proofs.MovingDevice

/-! # The numbered theorems of the paper, as printed

Each theorem has the number that it has in the paper. -/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory Filter Topology

namespace MaterialSecondLaw

/-! ### Section 3: the materials -/

section Materials

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι] {d : ℕ}

/-- **Lemma 1.** For a compact list that is not empty, whose coefficients are continuous in the entry and the temperature together and obey the second law with positive definite symmetric parts of `ρ` and `κ`, at the temperatures of a compact interval of positive numbers: the admissible ratios are exactly the numbers from `a(T)` to
`b(T)`, with `0 ≤ a ≤ 1 ≤ b ≤ ∞`, the functions `a` and `b` are measurable, and for every bounded measurable `r` between them the number `λ` can be chosen as a bounded measurable function of the temperature. -/
theorem lemma_1 {mat : ι → ℝ → Coeffs d} {Tmin Tmax : ℝ} (h : CompactList mat Tmin Tmax) :
    (∀ T ∈ Icc Tmin Tmax, (∀ r : ℝ, AdmissibleRatio mat T r ↔ aLow mat T ≤ r ∧ ENNReal.ofReal r ≤ bHigh mat T) ∧ 0 ≤ aLow mat T ∧ aLow mat T ≤ 1 ∧ 1 ≤ bHigh mat T) ∧
      (Measurable ((Icc Tmin Tmax).restrict (aLow mat)) ∧ Measurable ((Icc Tmin Tmax).restrict (bHigh mat))) ∧
      ∀ r : ℝ → ℝ, RatioFunction mat Tmin Tmax r →
        ∃ lam : ℝ → ℝ, Measurable lam ∧ (∃ C : ℝ, ∀ T, |lam T| ≤ C) ∧ ∀ T ∈ Icc Tmin Tmax, Admissible mat T (r T) (lam T) :=
  ⟨fun _ hT => prove_interval h hT, prove_measurable_ab h, fun _ hr => prove_measurable_lambda h hr⟩

/-- **Lemma 2** (no magnetic field), for a list as in Lemma 1 with 3 × 3 matrices. If `ρ` and `κ` are symmetric and `Π = T Sᵀ` for all entries, the minimum in the definition of `zT` is attained, `a = (√(1+zT) - 1) / (√(1+zT) + 1)` and `b = 1/a`, with `1/0 = ∞`.
If all entries are isotropic, `z` is the figure of merit of the best couple. -/
theorem lemma_2 {mat : ι → ℝ → Coeffs 3} {Tmin Tmax T : ℝ} (h : CompactList mat Tmin Tmax) (hT : T ∈ Icc Tmin Tmax) :
    ((∀ m, (mat m T).NoField T) → (∃ sigma : ℝ, IsLeast (range (meritAt mat T)) (meritAt mat T sigma) ∧ meritAt mat T sigma = zT mat T) ∧ 0 ≤ zT mat T ∧
      aLow mat T = (√(1 + zT mat T) - 1) / (√(1 + zT mat T) + 1) ∧ bHigh mat T = (ENNReal.ofReal (aLow mat T))⁻¹) ∧
    ∀ rho S kappa : ι → ℝ, (∀ m, mat m T = Coeffs.isotropic 3 T (rho m) (S m) (kappa m)) →
      IsGreatest (range fun p : ι × ι => T * ((S p.1 - S p.2) ^ 2 / (√(rho p.1 * kappa p.1) + √(rho p.2 * kappa p.2)) ^ 2)) (zT mat T) :=
  ⟨prove_zT h hT, prove_zT_couple h hT⟩

/-- **Lemma 3** (reversal of the field), for lists as in Lemma 1 with 3 × 3 matrices, in the fields `B` and `-B`. If the Onsager-Casimir relations hold for all entries in both fields, then `b(B) = 1 / a(-B)`, with `1/0 = ∞`. -/
theorem lemma_3 {mat : (Fin 3 → ℝ) → ι → ℝ → Coeffs 3} {Tmin Tmax T : ℝ} (B : Fin 3 → ℝ) (h : CompactList (mat B) Tmin Tmax) (h' : CompactList (mat (-B)) Tmin Tmax) (hT : T ∈ Icc Tmin Tmax)
    (hrho : ∀ m, (mat (-B) m T).rho = (mat B m T).rhoᵀ) (hkappa : ∀ m, (mat (-B) m T).kappa = (mat B m T).kappaᵀ)
    (hPi : ∀ m, (mat B m T).Pi = T • (mat (-B) m T).Sᵀ) (hPi' : ∀ m, (mat (-B) m T).Pi = T • (mat B m T).Sᵀ) :
    bHigh (mat B) T = (ENNReal.ofReal (aLow (mat (-B)) T))⁻¹ :=
  prove_reversal B h h' hT hrho hkappa hPi hPi'

end Materials

/-- **Lemma 4** (Seebeck and Nernst effect together), for planar entries that obey the second law, with `ρ, κ > 0`, and `T > 0`. With `x = (S - σ)² T / (ρ κ)` and `y = N² T / (ρ κ)`, the second law requires `y ≤ 1`. A ratio `r ≥ 0` is admissible if and only if there is a `σ` with `(r-1)² x + (r+1)² y ≤ 4 r` for all
entries. For one entry and a fixed `σ`, that is for given numbers `x, y ≥ 0`, `y ≤ 1` and `x + y > 0`, the smallest and the largest `r` with this inequality are `(√(1+x) - √(1-y)) / (√(1+x) + √(1-y))` and its reciprocal. They bound the ratios that this `σ` allows, in general not all admissible ratios. -/
theorem lemma_4 {ι : Type*} {T : ℝ} (hT : 0 < T) (rho hall S N kappa leduc : ι → ℝ) (h : ∀ m, (planar T (rho m) (hall m) (S m) (N m) (kappa m) (leduc m)).IsPhysical T) :
    (∀ m, N m ^ 2 * T / (rho m * kappa m) ≤ 1) ∧
    (∀ r : ℝ, 0 ≤ r → (AdmissibleRatio (fun m _ => planar T (rho m) (hall m) (S m) (N m) (kappa m) (leduc m)) T r ↔
      ∃ sigma : ℝ, ∀ m, (r - 1) ^ 2 * ((S m - sigma) ^ 2 * T / (rho m * kappa m)) + (r + 1) ^ 2 * (N m ^ 2 * T / (rho m * kappa m)) ≤ 4 * r)) ∧
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → y ≤ 1 → 0 < x + y →
      IsLeast {r : ℝ | (r - 1) ^ 2 * x + (r + 1) ^ 2 * y ≤ 4 * r} ((√(1 + x) - √(1 - y)) / (√(1 + x) + √(1 - y))) ∧
        IsGreatest {r : ℝ | (r - 1) ^ 2 * x + (r + 1) ^ 2 * y ≤ 4 * r} ((√(1 + x) - √(1 - y)) / (√(1 + x) + √(1 - y)))⁻¹ :=
  ⟨fun m => prove_nernst_second_law hT (h m), fun _ hr => prove_nernst hT rho hall S N kappa leduc h hr, fun _ _ hx hy hy1 hxy => prove_nernst_roots hx hy hy1 hxy⟩

/-! ### Sections 4 and 5: the law and the limits -/

section Law

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι] {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ}

/-- **Theorem 1** (the law), for a list as in Lemma 1 and every smooth device with side connections and a period `τ > 0`: `∫ w_r dμ ≤ 0` for every bounded measurable `r` that is between `a` and `b` at every temperature that occurs in the device, and the loss formula
holds with every bounded measurable choice of the numbers `λ(T)` that are admissible with `r(T)` at these temperatures. Such a choice exists by Lemma 1. The formula of Gauss and Green for each piece is a condition (`IsOutwardNormal`). -/
theorem theorem_1_side_connected (h : CompactList mat Tmin Tmax) (hτ : 0 < τ) (s : SmoothDevice mat Tmin Tmax τ) {Q : HeatExchange} (hQ : s.Exchanges Q) {r : ℝ → ℝ} (hr : Measurable r)
    (hrb : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |r T| ≤ C) (hab : ∀ T ∈ s.temperatures, aLow mat T ≤ r T ∧ ENNReal.ofReal (r T) ≤ bHigh mat T) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) :
    Q.weighted (wr r T0) ≤ 0 ∧ ∀ lam : ℝ → ℝ, Measurable lam → (∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |lam T| ≤ C) → (∀ T ∈ s.temperatures, Admissible mat T (r T) (lam T)) →
      Q.weighted (wr r T0) = -∫ t in (0 : ℝ)..τ, ∑ k, ∫ x in s.Ω k, s.loss r lam T0 k x t := by
  have formula := fun (lam : ℝ → ℝ) hm hb => smooth_loss_formula h.pos hτ s Q hQ (r := r) ⟨hr, hrb⟩ (lam := lam) hm hb hT0
  refine ⟨?_, fun lam hm hb _ => formula lam hm hb⟩
  obtain ⟨lam, hm, ⟨C, hC⟩, hadm⟩ := exists_lambda_on h hr hrb (S := s.temperatures) (fun T ⟨k, x, hx, t, e⟩ => e ▸ s.T_mem k x hx t) hab
  rw [formula lam hm ⟨C, fun T _ => hC T⟩, neg_nonpos]
  refine intervalIntegral.integral_nonneg hτ.le fun t _ => Finset.sum_nonneg fun k _ => setIntegral_nonneg (s.isOpen k).measurableSet fun x hx => ?_
  exact mul_nonneg (wr_pos _ _ _).le (hadm _ ⟨k, x, subset_closure hx, t, rfl⟩ _ _ _)

/-- **Theorem 1** (the law), for a list as in Lemma 1 and every smooth device whose pieces touch, with a period `τ > 0`: `∫ w_r dμ ≤ 0` for every bounded measurable `r` that is between `a` and `b` at every temperature that occurs in the device, and the loss formula
holds with every bounded measurable choice of the numbers `λ(T)` that are admissible with `r(T)` at these temperatures. The formula of Gauss and Green for each piece is a condition (`IsOutwardNormal`). -/
theorem theorem_1 (h : CompactList mat Tmin Tmax) (hτ : 0 < τ) (D : JoinedDevice mat Tmin Tmax τ) {Q : HeatExchange} (hQ : D.IsExchange Q) {r : ℝ → ℝ} (hr : Measurable r)
    (hrb : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |r T| ≤ C) (hab : ∀ T ∈ D.temperatures, aLow mat T ≤ r T ∧ ENNReal.ofReal (r T) ≤ bHigh mat T) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) :
    Q.weighted (wr r T0) ≤ 0 ∧ ∀ lam : ℝ → ℝ, Measurable lam → (∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |lam T| ≤ C) → (∀ T ∈ D.temperatures, Admissible mat T (r T) (lam T)) →
      Q.weighted (wr r T0) = -∫ t in (0 : ℝ)..τ, ∑ k, ∫ x in D.Ω k, D.loss r lam T0 k x t :=
  theorem_1_side_connected h hτ D.toSmoothDevice (D.exchanges hτ hQ) hr hrb hab hT0

/-- **The law** holds for a list as in Lemma 1 and the heat that any device of the paper exchanges: those of Theorems 1 and 3, Lemma 9 and Proposition 2, and the cascades of Theorem 2. `DeviceExchange` names them with their conditions, for smooth devices also the formula of Gauss and Green for each piece. -/
theorem law_for_devices (h : CompactList mat Tmin Tmax) {Q : HeatExchange} (hQ : DeviceExchange mat Tmin Tmax Q) : Q.ObeysLaw mat Tmin Tmax := by
  induction hQ with
  | joined hτ D Q hQ =>
    exact ⟨(D.exchanges hτ hQ).1, (D.exchanges hτ hQ).2.1, fun r hr T0 hT0 =>
      (theorem_1 h hτ D hQ hr.measurable hr.bounded (fun T ⟨k, x, hx, t, e⟩ => have hT := e ▸ D.T_mem k x hx t; ⟨hr.low T hT, hr.high T hT⟩) hT0).1⟩
  | sideConnected hτ s Q hQ =>
    exact ⟨hQ.1, hQ.2.1, fun r hr T0 hT0 =>
      (theorem_1_side_connected h hτ s hQ hr.measurable hr.bounded (fun T ⟨k, x, hx, t, e⟩ => have hT := e ▸ s.T_mem k x hx t; ⟨hr.low T hT, hr.high T hT⟩) hT0).1⟩
  | cascade hl c hc => exact (c.obeysLaw hl hc).1
  | net _ Q' hrange hnet ih => exact ih.of_net h hrange hnet
  | weak s =>
    have range := ofDensity_range s.measurable_Tb (fun y => s.Tb_mem y.1 y.2) s.integrable_j
    refine ⟨range.1, range.2, fun r hr T0 hT0 => ?_⟩
    obtain ⟨lam, hm, ⟨C, hC⟩, hadm⟩ := prove_measurable_lambda h hr
    exact (prove_weak s h.pos hr.measurable hr.bounded (hr.good h).nonneg hm ⟨C, fun T _ => hC T⟩ hadm hT0).2
  | composite D hcase =>
    refine ⟨(D.weighted_exchangeHeat continuousOn_const (w := fun _ => 0) h.le).2.1, (D.weighted_exchangeHeat continuousOn_const (w := fun _ => 0) h.le).2.2, fun r hr T0 hT0 => ?_⟩
    obtain ⟨lam, hm, ⟨C, hC⟩, hadm⟩ := prove_measurable_lambda h hr
    obtain ⟨K, hK⟩ := (hr.good h).wr_lipschitz h.pos hT0
    rw [(D.weighted_exchangeHeat hK.continuousOn h.le).1]
    exact prove_composite_law D h.pos (hr.good h) hm ⟨C, fun T _ => hC T⟩ hadm hT0 hcase
  | moving D hcase =>
    refine ⟨(D.weighted_exchangeHeat continuousOn_const (w := fun _ => 0) h.le).2.1, (D.weighted_exchangeHeat continuousOn_const (w := fun _ => 0) h.le).2.2, fun r hr T0 hT0 => ?_⟩
    obtain ⟨lam, hm, ⟨C, hC⟩, hadm⟩ := prove_measurable_lambda h hr
    exact prove_moving_law D h.pos (hr.good h) hm ⟨C, fun T _ => hC T⟩ hadm hT0 hcase

/-- **Corollary 1** (generator), for a list as in Lemma 1, every device of the paper and `Tc ≤ Th` in the interval. If heat enters only where the surface is at most at `Th` and leaves only where it is at least at `Tc`,
the work is at most `1 - exp(-∫ a dT / T)`, from `Tc` to `Th`, times all the heat that enters. -/
theorem corollary_1 (h : CompactList mat Tmin Tmax) {Q : HeatExchange} (hQ : DeviceExchange mat Tmin Tmax Q) {Tc Th : ℝ} (hTc : Tc ∈ Icc Tmin Tmax) (hTh : Th ∈ Icc Tmin Tmax)
    (hle : Tc ≤ Th) (hin : Q.heatIn (Ioi Th) = 0) (hout : Q.heatOut (Iio Tc) = 0) : Q.work ≤ (1 - Real.exp (-intLow mat Tc Th)) * Q.totalIn :=
  prove_generator h (law_for_devices h hQ) hTc hTh hle hin hout

/-- **Corollary 2** (refrigerator and heat pump), for a list as in Lemma 1, every device of the paper, `Tc ≤ Th` in the interval, and `b` bounded on `[Tc, Th]`. If heat enters only at temperatures of at most `Tc` and leaves only at temperatures of at least `Th`,
the work supplied, `-Q.work`, is at least `exp(B) - 1` times all the heat that enters, and at least `1 - exp(-B)` times all the heat that leaves, `B = ∫ b dT / T` from `Tc` to `Th`. -/
theorem corollary_2 (h : CompactList mat Tmin Tmax) {Q : HeatExchange} (hQ : DeviceExchange mat Tmin Tmax Q) {Tc Th : ℝ} (hTc : Tc ∈ Icc Tmin Tmax) (hTh : Th ∈ Icc Tmin Tmax)
    (hle : Tc ≤ Th) (hb : HighBounded mat (Icc Tc Th)) (hin : Q.heatIn (Ioi Tc) = 0) (hout : Q.heatOut (Iio Th) = 0) :
    Q.totalIn * (Real.exp (intHigh mat Tc Th) - 1) ≤ -Q.work ∧ Q.totalOut * (1 - Real.exp (-intHigh mat Tc Th)) ≤ -Q.work :=
  prove_refrigerator h (law_for_devices h hQ) hTc hTh hle hb hin hout

/-- **Corollary 3** (cooling with heat alone), for a list as in Lemma 1, every device of the paper and `Tc < T0 < Th`. The device takes `Qh > 0` from a reservoir at `Th` and `Qc` from one at `Tc` and gives all of it to the surroundings at `T0`.
Then `Qc / Qh ≤ (1 - exp(-A)) / (exp(B) - 1)`, `A = ∫ a dT / T` from `T0` to `Th` and `B = ∫ b dT / T` from `Tc` to `T0`. If `B` is infinite, no cooling is possible. -/
theorem corollary_3 (h : CompactList mat Tmin Tmax) {Tc T0 Th Qc Qh : ℝ} (hTc : Tc ∈ Icc Tmin Tmax) (hTh : Th ∈ Icc Tmin Tmax) (h1 : Tc < T0) (h2 : T0 < Th) (hQh : 0 < Qh)
    (hQ : DeviceExchange mat Tmin Tmax (HeatExchange.ofReservoirs ![Th, Tc, T0] ![Qh, Qc, -(Qh + Qc)])) :
    (∫⁻ s in Icc Tc T0, bHigh mat s / ENNReal.ofReal s ≠ ⊤ →
      Qc / Qh ≤ (1 - Real.exp (-intLow mat T0 Th)) / (Real.exp (∫⁻ s in Icc Tc T0, bHigh mat s / ENNReal.ofReal s).toReal - 1)) ∧
    (∫⁻ s in Icc Tc T0, bHigh mat s / ENNReal.ofReal s = ⊤ → Qc ≤ 0) :=
  prove_heat_driven h hTc hTh h1 h2 hQh (law_for_devices h hQ)

/-- **Corollary 4** (work from a cooling stream), for a list as in Lemma 1, every device of the paper, `T0 ≤ Th` and an integrable heat capacity `C ≥ 0`. `π` says how the heat of the stream enters the device: `π (A ×ˢ B)` is the heat that the stream gives off at its own
temperatures in `A` through surfaces with temperatures in `B`. Its first marginal is `C(ϑ) dϑ` on `[T0, Th]`, its second one is all the heat that the device takes in, and the surface is nowhere hotter than the stream. The device gives off heat only at temperatures of at least `T0`. Then the work is at most `∫ C(ϑ) (1 - exp(-∫ a dT / T)) dϑ`, the inner integral from `T0` to `ϑ`. -/
theorem corollary_4 (h : CompactList mat Tmin Tmax) {Q : HeatExchange} (hQ : DeviceExchange mat Tmin Tmax Q) {T0 Th : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) (hTh : Th ∈ Icc Tmin Tmax) (hle : T0 ≤ Th) {C : ℝ → ℝ}
    (hC : IntegrableOn C (Icc T0 Th)) (hC0 : ∀ ϑ ∈ Icc T0 Th, 0 ≤ C ϑ) (π : Measure (ℝ × ℝ)) (hπ1 : π.map Prod.fst = (volume.restrict (Icc T0 Th)).withDensity fun ϑ => ENNReal.ofReal (C ϑ))
    (hπ2 : π.map Prod.snd = Q.heatIn) (hcold : ∀ᵐ p ∂π, p.2 ≤ p.1) (hout : Q.heatOut (Iio T0) = 0) : Q.work ≤ ∫ ϑ in T0..Th, C ϑ * (1 - Real.exp (-intLow mat T0 ϑ)) :=
  prove_stream h (law_for_devices h hQ) hT0 hTh hle hC hC0 π hπ1 hπ2 hcold hout

end Law

/-! ### Section 6: the converse -/

section Regular

variable {ι : Type*} [Finite ι] [Nonempty ι] {d : ℕ} [NeZero d] {mat : ι → ℝ → Coeffs d} {Tmin Tmax c0 : ℝ}

/-- **Lemma 5**, for a finite list that is not empty, with matrices of a size `d ≥ 1`, Lipschitz coefficients and the second law in the strict form. Part (i), for bounded `b`: `a < 1 < b`, `|λ| ≤ C (1 + r)`, and `a` and `b` are Lipschitz. Part (ii), for bounded `b`: if an admissible pair at `T` is moved
towards `(1, 0)` by a share `s` with `L |T - T'| / c₀ ≤ s ≤ 1`, it is admissible at `T'`. If `b` is not bounded, `a < 1 < b`, the bound for `λ`, the Lipschitz property of `a`, and (ii) for all pairs with `r ≤ 1` remain true. -/
theorem lemma_5 (h : LipschitzList mat Tmin Tmax c0) :
    (HighBounded mat (Icc Tmin Tmax) →
      ((∀ T ∈ Icc Tmin Tmax, aLow mat T < 1 ∧ 1 < bHigh mat T) ∧ (∃ C : ℝ, 0 < C ∧ ∀ T ∈ Icc Tmin Tmax, ∀ p ∈ admissiblePairs mat T, |p.2| ≤ C * (1 + p.1)) ∧
        ∃ K : ℝ, ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax, |aLow mat T - aLow mat T'| ≤ K * |T - T'| ∧ |(bHigh mat T).toReal - (bHigh mat T').toReal| ≤ K * |T - T'|) ∧
      ∃ L : ℝ, 0 < L ∧ ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax, ∀ p ∈ admissiblePairs mat T,
        ∀ s : ℝ, L * |T - T'| / c0 ≤ s → s ≤ 1 → ((1 - s) * p.1 + s * 1, (1 - s) * p.2 + s * 0) ∈ admissiblePairs mat T') ∧
    (∀ T ∈ Icc Tmin Tmax, aLow mat T < 1 ∧ 1 < bHigh mat T) ∧ (∃ C : ℝ, 0 < C ∧ ∀ T ∈ Icc Tmin Tmax, ∀ p ∈ admissiblePairs mat T, |p.2| ≤ C * (1 + p.1)) ∧
      (∃ K : ℝ, ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax, |aLow mat T - aLow mat T'| ≤ K * |T - T'|) ∧
      ∃ L : ℝ, 0 < L ∧ ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax, ∀ p ∈ admissiblePairs mat T, p.1 ≤ 1 →
        ∀ s : ℝ, L * |T - T'| / c0 ≤ s → s ≤ 1 → ((1 - s) * p.1 + s * 1, (1 - s) * p.2 + s * 0) ∈ admissiblePairs mat T' := by
  obtain ⟨low, K1, hK1⟩ := prove_regular_low h
  obtain ⟨high, lip⟩ := prove_regular_high h
  refine ⟨fun hb => ⟨⟨fun T hT => ⟨low T hT, high T hT⟩, prove_regular_bound h, ?_⟩, ?_⟩, fun T hT => ⟨low T hT, high T hT⟩, prove_regular_bound h, ⟨K1, hK1⟩, prove_regular_shift h 1⟩
  · obtain ⟨K2, hK2⟩ := lip hb
    exact ⟨max K1 K2, fun T hT T' hT' => ⟨(hK1 T hT T' hT').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)),
      (hK2 T hT T' hT').trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩⟩
  · obtain ⟨B, hB⟩ := hb
    obtain ⟨L, hL, shift⟩ := prove_regular_shift h (max B 0)
    refine ⟨L, hL, fun T hT T' hT' p hp => shift T hT T' hT' p hp ?_⟩
    have h1 : ENNReal.ofReal p.1 ≤ ENNReal.ofReal B := (le_iSup₂_of_le p.1 ⟨hp.1, p.2, hp.2⟩ le_rfl : ENNReal.ofReal p.1 ≤ bHigh mat T).trans (hB T hT)
    rcases le_total 0 B with h0 | h0
    · exact ((ENNReal.ofReal_le_ofReal_iff h0).1 h1).trans (le_max_left _ _)
    · rw [ENNReal.ofReal_of_nonpos h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
      exact h1.trans (le_max_right _ _)

end Regular

section Flow

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι] {d : ℕ}

/-- **Lemma 6**, for a list as in Lemma 1, bounded `b` and increasing temperatures `T_i`. Let all the work be taken out that the law allows. Then the flow `G_1` at the coldest reservoir, with its own heat added, is the largest value of `∑ w_r(T_i) / w_r(T_1) Q_i` over all bounded measurable `r` between `a` and `b`. (The
reservoirs `1, …, N` of the paper are `0, …, n` here, so `T_1` is `T 0` and `G_1` is `flowG mat T Q n 0`.) -/
theorem lemma_6 {mat : ι → ℝ → Coeffs d} {Tmin Tmax : ℝ} (h : CompactList mat Tmin Tmax) (hb : HighBounded mat (Icc Tmin Tmax)) (n : ℕ) (T Q : ℕ → ℝ) (hT : ∀ i ≤ n, T i ∈ Icc Tmin Tmax)
    (hmono : ∀ i < n, T i < T (i + 1)) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) :
    IsGreatest {x : ℝ | ∃ r : ℝ → ℝ, RatioFunction mat Tmin Tmax r ∧ x = ∑ i ∈ Finset.range (n + 1), wr r T0 (T i) / wr r T0 (T 0) * Q i} (flowG mat T Q n 0) :=
  prove_flow h hb n T Q hT hmono hT0

end Flow

section Converse

variable {ι : Type*} [Finite ι] [Nonempty ι] {mat : ι → ℝ → Coeffs 3} {Tmin Tmax c0 : ℝ}

/-- **Lemma 7** (one stage), for a list as in Lemma 5, bounded `b`, every small enough difference `δ > 0` of temperature and every `F ≠ 0`: a stage takes the heat `F` from the hot plate, gives a heat `F' ≤ Φ(F) + C δ² |F|` with `|F'| ≤ (1 + C δ²) |F|` to the cold plate, and nothing flows out through the sides
in sum at any height. For isotropic materials the stage is a couple of two straight legs with insulated sides. -/
theorem lemma_7 (h : LipschitzList mat Tmin Tmax c0) (hb : HighBounded mat (Icc Tmin Tmax)) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax, 0 < T - T' → T - T' ≤ δ0 → ∀ F : ℝ, F ≠ 0 →
      ∃ s : Stage mat T T', s.heatTop = F ∧ s.heatBottom ≤ Phi mat T T' F + C * (T - T') ^ 2 * |F| ∧ |s.heatBottom| ≤ (1 + C * (T - T') ^ 2) * |F| ∧
        (∀ i z, (s.block i).sideFlux (s.block i).q z = 0 ∧ (s.block i).sideFlux (s.block i).J z = 0) ∧ (IsotropicOn mat (Icc Tmin Tmax) → s.IsCouple) := by
  obtain ⟨C1, hC1, δ1, hδ1, down⟩ := stage_down h
  obtain ⟨C2, hC2, δ2, hδ2, up⟩ := stage_up h hb
  refine ⟨max C1 C2, lt_max_of_lt_left hC1, min δ1 δ2, lt_min hδ1 hδ2, fun T hT T' hT' hpos hle F hF => ?_⟩
  have grow : ∀ {C : ℝ}, C ≤ max C1 C2 → C * (T - T') ^ 2 * |F| ≤ max C1 C2 * (T - T') ^ 2 * |F| := fun hC => by gcongr
  rcases lt_or_gt_of_ne hF with hneg | hpos'
  · obtain ⟨s, h1, h2, h3, h4⟩ := up T hT T' hT' hpos (hle.trans (min_le_right _ _)) F hneg
    refine ⟨s, h1, h2.trans (by linarith [grow (le_max_right C1 C2)]), h3.trans ?_, fun i z => ⟨Block.sideFlux_eq_zero _ _ _, Block.sideFlux_eq_zero _ _ _⟩, h4⟩
    nlinarith [grow (le_max_right C1 C2)]
  · obtain ⟨s, h1, h2, h3, -, h4⟩ := down T hT T' hT' hpos (hle.trans (min_le_left _ _)) F hpos'
    refine ⟨s, h1, h2.trans (by linarith [grow (le_max_left C1 C2)]), h3.trans ?_, fun i z => ⟨Block.sideFlux_eq_zero _ _ _, Block.sideFlux_eq_zero _ _ _⟩, h4⟩
    nlinarith [grow (le_max_left C1 C2)]

/-- **Theorem 2** (the converse), for a finite list with Lipschitz coefficients and the second law in the strict form, bounded `b`, and increasing temperatures `T i`. If the heats `Q i` satisfy all inequalities of the law strictly, a cascade of finitely many stages with a
resistor at the coldest reservoir takes exactly the heat `Q i` from the reservoir at `T i`, for every `i`, and gives out the work `∑ Q i`. For isotropic materials without a magnetic field every stage is a couple of two straight legs with insulated sides. -/
theorem theorem_2 (h : LipschitzList mat Tmin Tmax c0) (hb : HighBounded mat (Icc Tmin Tmax)) (n : ℕ) (T Q : ℕ → ℝ) (hT : ∀ i ≤ n, T i ∈ Icc Tmin Tmax) (hmono : ∀ i < n, T i < T (i + 1))
    {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) (hlaw : ∀ r : ℝ → ℝ, RatioFunction mat Tmin Tmax r → ∑ i ∈ Finset.range (n + 1), wr r T0 (T i) * Q i < 0) :
    ∃ c : Cascade mat, c.Takes n T Q ∧ c.work = ∑ i ∈ Finset.range (n + 1), Q i ∧ (IsotropicOn mat (Icc Tmin Tmax) → c.IsCouples) := by
  letI : TopologicalSpace ι := ⊥
  haveI : DiscreteTopology ι := ⟨rfl⟩
  refine converse_core h n T Q hT hmono (fun i hi => Or.inr ?_) ?_
  · obtain ⟨B, hB⟩ := hb
    exact ⟨B, fun s hs => hB s ⟨(hT i hi.le).1.trans hs.1, hs.2.trans (hT (i + 1) hi).2⟩⟩
  · obtain ⟨⟨r, hr, e⟩, -⟩ := prove_flow h.compactList hb n T Q hT hmono hT0
    rw [e]
    have : ∑ i ∈ Finset.range (n + 1), wr r T0 (T i) / wr r T0 (T 0) * Q i = (wr r T0 (T 0))⁻¹ * ∑ i ∈ Finset.range (n + 1), wr r T0 (T i) * Q i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    exact mul_neg_of_pos_of_neg (inv_pos.2 (wr_pos _ _ _)) (hlaw r hr)

/-- **The law for cascades**, for a list as in Lemma 5. Every cascade with temperatures in the interval obeys the law, and its work is the sum of the heats that it takes. So the law holds for the devices of the converse too. -/
theorem law_for_cascades (h : LipschitzList mat Tmin Tmax c0) (c : Cascade mat) (hc : ∀ p, c.t p ∈ Icc Tmin Tmax) :
    (HeatExchange.ofReservoirs c.t c.R).ObeysLaw mat Tmin Tmax ∧ (HeatExchange.ofReservoirs c.t c.R).work = c.work :=
  c.obeysLaw h hc

/-- **Theorem 2 for isotropic materials without a magnetic field**, with the conditions of the abstract: the list is finite, `ρ > 0`, `S` and `κ > 0` are Lipschitz functions of the temperature, and at no temperature are all Seebeck coefficients equal. All temperatures lie in
`[Tmin, Tmax]` with `Tmin > 0`, and those of the reservoirs increase. If the heats satisfy all inequalities of the law strictly, a cascade of couples with straight legs and insulated sides takes exactly these heats. -/
theorem theorem_2_isotropic (hpos : 0 < Tmin) (hle : Tmin ≤ Tmax) {rho S kappa : ι → ℝ → ℝ} (hiso : ∀ m, ∀ T ∈ Icc Tmin Tmax, mat m T = Coeffs.isotropic 3 T (rho m T) (S m T) (kappa m T))
    (hp : ∀ m, ∀ T ∈ Icc Tmin Tmax, 0 < rho m T ∧ 0 < kappa m T) {K : ℝ} (hK : ∀ m, ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax,
      |rho m T - rho m T'| ≤ K * |T - T'| ∧ |S m T - S m T'| ≤ K * |T - T'| ∧ |kappa m T - kappa m T'| ≤ K * |T - T'|) (hS : ∀ T ∈ Icc Tmin Tmax, ∃ m n, S m T ≠ S n T)
    (n : ℕ) (T Q : ℕ → ℝ) (hT : ∀ i ≤ n, T i ∈ Icc Tmin Tmax) (hmono : ∀ i < n, T i < T (i + 1)) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax)
    (hlaw : ∀ r : ℝ → ℝ, RatioFunction mat Tmin Tmax r → ∑ i ∈ Finset.range (n + 1), wr r T0 (T i) * Q i < 0) :
    ∃ c : Cascade mat, c.Takes n T Q ∧ c.work = ∑ i ∈ Finset.range (n + 1), Q i ∧ c.IsCouples := by
  obtain ⟨c0, h, hb⟩ := isotropic_list hpos hle hiso hp hK hS
  obtain ⟨c, h1, h2, h3⟩ := theorem_2 h hb n T Q hT hmono hT0 hlaw
  exact ⟨c, h1, h2, h3 fun m T hT => ⟨_, _, _, hiso m T hT⟩⟩

/-- **Corollary 5** (the limits are exact), generators, for a list as in Lemma 5: with the heat `1` from `Th` the work comes as close to the limit of Corollary 1 as one likes. No bound for `b` is needed. -/
theorem corollary_5_generator {Tc Th : ℝ} (h : LipschitzList mat Tc Th c0) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Cascade mat, c.Takes 1 (fun i => if i = 0 then Tc else Th) (fun i => if i = 0 then -(Real.exp (-intLow mat Tc Th) + ε) else 1) ∧
      c.work = 1 - Real.exp (-intLow mat Tc Th) - ε ∧ (IsotropicOn mat (Icc Tc Th) → c.IsCouples) := by
  rcases h.le.lt_or_eq with hlt | rfl
  · exact sharp_generator hlt h hε
  · obtain ⟨h1, h2, h3⟩ := plateWithResistor_spec (mat := mat) Tc ε hε.le 1 (fun i => if i = 0 then Tc else Tc) (fun i => if i = 0 then -(Real.exp (-intLow mat Tc Tc) + ε) else 1)
      (fun i _ => by simp) (by simp [Finset.sum_range_succ, intLow])
    exact ⟨_, h1, by rw [h2]; simp [intLow], fun _ => h3⟩

/-- **Corollary 5**, refrigerators, for a list as in Lemma 5 and `b` bounded on `[Tc, Th]`: to take the heat `1` from `Tc` the work supplied comes as close to the limit of Corollary 2 as one likes. -/
theorem corollary_5_refrigerator {Tc Th : ℝ} (h : LipschitzList mat Tc Th c0) (hb : HighBounded mat (Icc Tc Th)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Cascade mat, c.Takes 1 (fun i => if i = 0 then Tc else Th) (fun i => if i = 0 then 1 else -(Real.exp (intHigh mat Tc Th) + ε)) ∧
      -c.work = Real.exp (intHigh mat Tc Th) - 1 + ε ∧ (IsotropicOn mat (Icc Tc Th) → c.IsCouples) := by
  rcases h.le.lt_or_eq with hlt | rfl
  · exact sharp_refrigerator hlt h hb hε
  · obtain ⟨h1, h2, h3⟩ := plateWithResistor_spec (mat := mat) Tc ε hε.le 1 (fun i => if i = 0 then Tc else Tc) (fun i => if i = 0 then 1 else -(Real.exp (intHigh mat Tc Tc) + ε))
      (fun i _ => by simp) (by simp [Finset.sum_range_succ, intHigh])
    exact ⟨_, h1, by rw [h2]; simp [intHigh], fun _ => h3⟩

/-- **Corollary 5**, heat pumps, for a list as in Lemma 5 and `b` bounded on `[Tc, Th]`: to give the heat `1` to `Th` the work supplied comes as close to the limit of Corollary 2 as one likes. -/
theorem corollary_5_heat_pump {Tc Th : ℝ} (h : LipschitzList mat Tc Th c0) (hb : HighBounded mat (Icc Tc Th)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : Cascade mat) (Qc : ℝ), 0 < Qc ∧ c.Takes 1 (fun i => if i = 0 then Tc else Th) (fun i => if i = 0 then Qc else -1) ∧
      -c.work < 1 - Real.exp (-intHigh mat Tc Th) + ε ∧ (IsotropicOn mat (Icc Tc Th) → c.IsCouples) := by
  rcases h.le.lt_or_eq with hlt | rfl
  · exact sharp_heat_pump hlt h hb hε
  · have hs : 0 < min ε 1 / 2 := by positivity
    have hs1 : min ε 1 / 2 < 1 := by linarith [min_le_right ε 1]
    obtain ⟨h1, h2, h3⟩ := plateWithResistor_spec (mat := mat) Tc (min ε 1 / 2) hs.le 1 (fun i => if i = 0 then Tc else Tc) (fun i => if i = 0 then 1 - min ε 1 / 2 else -1)
      (fun i _ => by simp) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, if_true, one_ne_zero, if_false]; ring)
    refine ⟨_, 1 - min ε 1 / 2, by linarith, h1, ?_, fun _ => h3⟩
    rw [h2]
    simp only [intHigh, intervalIntegral.integral_same, neg_zero, Real.exp_zero, neg_neg]
    linarith [min_le_left ε 1]

/-- **Corollary 5**, coolers driven by heat, for a list as in Lemma 5, `Tc < T0 < Th` and `b` bounded on `[Tc, T0]`: for `Qh > 0`, every `Qc > 0` with a ratio `Qc / Qh` below the limit of Corollary 3 is reached without net work, and if the limit is zero, a cascade without net work and without a
resistor attains it with `Qc = 0`. -/
theorem corollary_5_heat_driven {Tc T0 Th : ℝ} (h1 : Tc < T0) (h2 : T0 < Th) (h : LipschitzList mat Tc Th c0) (hb : HighBounded mat (Icc Tc T0)) {Qh : ℝ} (hQh : 0 < Qh) :
    (∀ Qc : ℝ, 0 < Qc → Qc / Qh < (1 - Real.exp (-intLow mat T0 Th)) / (Real.exp (intHigh mat Tc T0) - 1) →
      ∃ c : Cascade mat, c.Takes 2 (fun i => if i = 0 then Tc else if i = 1 then T0 else Th) (fun i => if i = 0 then Qc else if i = 1 then -(Qh + Qc) else Qh) ∧
        c.work = 0 ∧ (IsotropicOn mat (Icc Tc Th) → c.IsCouples)) ∧
    (intLow mat T0 Th = 0 → ∃ c : Cascade mat, c.Takes 1 (fun i => if i = 0 then T0 else Th) (fun i => if i = 0 then -Qh else Qh) ∧ c.work = 0 ∧ c.resistor = 0 ∧
      (IsotropicOn mat (Icc T0 Th) → c.IsCouples)) := by
  refine ⟨fun Qc hQc hQ => sharp_heat_driven h1 h2 h hb hQh hQc hQ, fun hA => sharp_heat_driven_zero h2 ⟨h.pos.trans h1, h2.le, h.c0_pos, ?_, ?_⟩ hA hQh⟩
  · obtain ⟨K, hK⟩ := h.lip
    exact ⟨K, fun m T hT T' hT' => hK m T ⟨h1.le.trans hT.1, hT.2⟩ T' ⟨h1.le.trans hT'.1, hT'.2⟩⟩
  · exact fun m T hT => h.strict m T ⟨h1.le.trans hT.1, hT.2⟩

/-- **Corollary 5**, streams, for a list as in Lemma 5 and an integrable heat capacity `C ≥ 0`: the stream gives the heat of each step of its cooling, from `ϑ (j+1)` to `ϑ j`, to a plate at `ϑ j`, and the device gives the heat `out` to the surroundings at `T0`. The work
comes as close to the limit of Corollary 4 as one likes. No bound for `b` is needed. -/
theorem corollary_5_stream {T0 Th : ℝ} (h : LipschitzList mat T0 Th c0) {C : ℝ → ℝ} (hC : IntervalIntegrable C volume T0 Th) (hC0 : ∀ T ∈ Icc T0 Th, 0 ≤ C T) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (ϑ : ℕ → ℝ) (out : ℝ) (c : Cascade mat), ϑ 0 = T0 ∧ ϑ n = Th ∧ (∀ i < n, ϑ i < ϑ (i + 1)) ∧ 0 ≤ out ∧
      c.Takes n ϑ (fun j => (if j < n then ∫ T in ϑ j..ϑ (j + 1), C T else 0) - if j = 0 then out else 0) ∧
      (∫ T in T0..Th, C T * (1 - Real.exp (-intLow mat T0 T))) - ε < c.work ∧ (IsotropicOn mat (Icc T0 Th) → c.IsCouples) := by
  rcases h.le.lt_or_eq with hlt | rfl
  · exact sharp_stream hlt h hC hC0 hε
  · obtain ⟨h1, h2, h3⟩ := plateWithResistor_spec (mat := mat) T0 (ε / 2) (by positivity) 0 (fun _ => T0) (fun j => (if j < 0 then ∫ T in T0..T0, C T else 0) - if j = 0 then ε / 2 else 0)
      (fun i _ => rfl) (by simp)
    exact ⟨0, fun _ => T0, ε / 2, _, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), by positivity, h1, by rw [h2, intervalIntegral.integral_same]; linarith, fun _ => h3⟩

end Converse

/-- **Proposition 1**, for a list as in Lemma 5, bounded `b` and `Tc < Th`. If the entries are isotropic and the same two entries with different Seebeck coefficients attain the figure of merit of the best couple at all temperatures, cascades of `k` couples of them, with
equal steps of `T` or of `ln T` and `k` large enough, reach the upper bound of Corollary 1 for the work of generators with the heat `1` from `Th`, and the lower bound of Corollary 2 for the work of coolers that take the heat `1` from `Tc`, up to
`C / k²`, and do not pass them. -/
theorem proposition_1 {ι : Type*} [Finite ι] [Nonempty ι] {mat : ι → ℝ → Coeffs 3} {Tc Th c0 : ℝ} (hlt : Tc < Th) (h : LipschitzList mat Tc Th c0) (hb : HighBounded mat (Icc Tc Th)) {m0 n0 : ι}
    (hc : BestCouple mat Tc Th m0 n0) :
    ∃ (C : ℝ) (k0 : ℕ), ∀ k ≥ k0, ∀ t : ℕ → ℝ, (t = equalSteps Tc Th k ∨ t = equalLogSteps Tc Th k) →
      (∃ c : Cascade mat, c.IsCoupleCascade k t m0 n0 ∧ c.R (Fin.last c.N) = 1 ∧ 1 - Real.exp (-intLow mat Tc Th) - C / k ^ 2 ≤ c.work ∧ c.work ≤ 1 - Real.exp (-intLow mat Tc Th)) ∧
      ∃ c : Cascade mat, c.IsCoupleCascade k t m0 n0 ∧ c.R 0 = 1 ∧ Real.exp (intHigh mat Tc Th) - 1 ≤ -c.work ∧ -c.work ≤ Real.exp (intHigh mat Tc Th) - 1 + C / k ^ 2 := by
  obtain ⟨C1, k1, h1⟩ := prove_rate_generator hlt h hb hc
  obtain ⟨C2, k2, h2⟩ := prove_rate_cooler hlt h hb hc
  refine ⟨max C1 C2, max (max k1 k2) 1, fun k hk t ht => ?_⟩
  obtain ⟨e0, ek⟩ := steps_ends h.pos hlt (Nat.lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hk)) ht
  have ends : ∀ c : Cascade mat, c.IsCoupleCascade k t m0 n0 → c.t 0 = Tc ∧ c.t (Fin.last c.N) = Th := fun c hc => by
    refine ⟨(hc.plates 0).trans e0, (hc.plates _).trans ?_⟩
    rw [Fin.val_last, hc.steps, ek]
  have hk' := (le_max_left _ _).trans hk
  constructor
  · obtain ⟨c, e1, e2, e3⟩ := h1 k ((le_max_left _ _).trans hk') t ht
    refine ⟨c, e1, e2, le_trans ?_ e3, c.work_le h (ends c e1).1 (ends c e1).2 e1.reservoirs hlt e2⟩
    gcongr
    exact le_max_left _ _
  · obtain ⟨c, e1, e2, e3⟩ := h2 k ((le_max_right _ _).trans hk') t ht
    refine ⟨c, e1, e2, c.le_work h hb (ends c e1).1 (ends c e1).2 e1.reservoirs hlt e2, e3.trans ?_⟩
    gcongr
    exact le_max_right _ _

/-! ### Appendix A: weak states, interfaces and extensions -/

section Weak

variable {ι : Type*} {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ}

/-- **Theorem 3.** If `r ≥ 0` and `λ` are bounded measurable functions such that `(r(T), λ(T))` is admissible at every temperature of a compact interval of positive numbers, every weak periodic state with temperatures in this interval satisfies the loss formula, and
therefore the law, for every reference temperature `T0` in the interval. -/
theorem theorem_3 {Ω : Set Space} (s : WeakPeriodicState mat Tmin Tmax τ Ω) (hpos : 0 < Tmin) {r lam : ℝ → ℝ} (hr : Measurable r) (hrb : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |r T| ≤ C)
    (hr0 : ∀ T ∈ Icc Tmin Tmax, 0 ≤ r T) (hlam : Measurable lam) (hlamb : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |lam T| ≤ C) (hadm : ∀ T ∈ Icc Tmin Tmax, Admissible mat T (r T) (lam T)) {T0 : ℝ}
    (hT0 : T0 ∈ Icc Tmin Tmax) :
    s.exchange.weighted (wr r T0) = -∫ p, s.loss r lam T0 p.1 p.2 ∂bodyMeasure Ω τ ∧ s.exchange.weighted (wr r T0) ≤ 0 :=
  prove_weak s hpos hr hrb hr0 hlam hlamb hadm hT0

end Weak

/-- **Lemma 8** (chain rule), in a bounded open set `Ω`, for `T` in `H¹(Ω)` with values in `[Tmin, Tmax]`, `Tmin ≤ Tmax`. If `Ψ` is Lipschitz on `[Tmin, Tmax]`, and `ψ` is a bounded measurable function with `Ψ' = ψ` almost everywhere there, then `Ψ(T)` is in `H¹` with the gradient
`ψ(T) ∇T`. The gradient of `T` vanishes almost everywhere where the values of `T` lie in a null set. -/
theorem lemma_8 {Ω : Set Space} {Tmin Tmax : ℝ} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hle : Tmin ≤ Tmax) {T : Space → ℝ} {G : Space → Vec} (h : MemH1 Ω T G)
    (hT : ∀ᵐ x ∂volume.restrict Ω, T x ∈ Icc Tmin Tmax) :
    (∀ (Ψ ψ : ℝ → ℝ) (K : NNReal) (C : ℝ), LipschitzOnWith K Ψ (Icc Tmin Tmax) → Measurable ψ → (∀ s ∈ Icc Tmin Tmax, |ψ s| ≤ C) →
      (∀ᵐ s ∂volume.restrict (Icc Tmin Tmax), HasDerivAt Ψ (ψ s) s) → MemH1 Ω (fun x => Ψ (T x)) (fun x => ψ (T x) • G x)) ∧
    ∀ N : Set ℝ, volume N = 0 → ∀ᵐ x ∂volume.restrict Ω, T x ∈ N → G x = 0 :=
  ⟨fun _ _ _ _ h1 h2 h3 h4 => prove_chain hΩ hb hle h hT h1 h2 h3 h4, fun _ hN => grad_eq_zero_on_null hΩ hb h hT hN⟩

section Interfaces

variable {ι : Type*} {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ}

/-- **Lemma 9** (interfaces), for bounded measurable functions `r ≥ 0` and `λ` that are admissible at every temperature of a compact interval of positive numbers, in which all temperatures lie, also `T0` and those at the interfaces. The loss formula of a device of several bodies has an additional term for the interfaces (and, for the devices
of Proposition 2, one for friction and one for the exchange of heat at a distance), and the bracket of the interface term is not negative in each of the cases (a), (b) and (c). -/
theorem lemma_9 (hpos : 0 < Tmin) {r lam : ℝ → ℝ} (hr : Measurable r) (hrb : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |r T| ≤ C) (hr0 : ∀ T ∈ Icc Tmin Tmax, 0 ≤ r T) (hlam : Measurable lam)
    (hlamb : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |lam T| ≤ C) (hadm : ∀ T ∈ Icc Tmin Tmax, Admissible mat T (r T) (lam T)) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) :
    (∀ D : CompositeDevice mat Tmin Tmax τ, D.exchangeHeat.weighted (wr r T0) = -(∑ k, ∫ y, (D.body k).loss r lam T0 y.1 y.2 ∂bodyMeasure (D.Ω k) τ) -
      (∑ p, ∫ y, (D.interfaceState p y.1 y.2).bracket r lam T0 ∂(area.restrict (D.Γ p)).prod (volume.restrict (Ioc 0 τ))) -
      (∑ k, ∫ y, wr r T0 ((D.body k).T y.1 y.2) * D.friction k y.1 y.2 ∂bodyMeasure (D.Ω k) τ) -
      ∫ y, (wr r T0 (D.temperature y.2) - wr r T0 (D.temperature y.1)) ∂D.exchange) ∧
    ∀ s : InterfaceState, s.T1 ∈ Icc Tmin Tmax → s.T2 ∈ Icc Tmin Tmax → InterfaceCase mat Tmin Tmax s → 0 ≤ s.bracket r lam T0 := by
  have good : GoodRatio Tmin Tmax r := ⟨hr, hrb, hr0⟩
  obtain ⟨K, hK⟩ := good.wr_lipschitz hpos hT0
  refine ⟨fun D => ?_, fun s h1 h2 hs => prove_interface_bracket hpos good hlam hlamb hadm hT0 s h1 h2 hs⟩
  rw [(D.weighted_exchangeHeat hK.continuousOn (hT0.1.trans hT0.2)).1]
  exact prove_composite_formula D hpos good hlam hlamb hT0

end Interfaces

section Extensions

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι] {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ}

/-- **Proposition 2, parts (a), (b), (c) and (e)**, for bodies at rest, a list as in Lemma 1, every bounded measurable `r` between `a` and `b`, and interfaces at which one of the cases of Lemma 9 holds at almost every place and time: the law remains true if the materials change with
time (`entry` depends on the time), if heat is supplied inside (it counts at the temperature of its place), if heat is exchanged at a distance from hotter to colder places, and if work is turned into heat by friction, inside or at the interfaces. -/
theorem proposition_2 (h : CompactList mat Tmin Tmax) (D : CompositeDevice mat Tmin Tmax τ)
    (hcase : ∀ p, ∀ᵐ y ∂(area.restrict (D.Γ p)).prod (volume.restrict (Ioc 0 τ)), InterfaceCase mat Tmin Tmax (D.interfaceState p y.1 y.2)) {r : ℝ → ℝ} (hr : RatioFunction mat Tmin Tmax r) {T0 : ℝ}
    (hT0 : T0 ∈ Icc Tmin Tmax) : D.exchangeHeat.weighted (wr r T0) ≤ 0 :=
  (law_for_devices h (DeviceExchange.composite D hcase)).law r hr T0 hT0

/-- **Proposition 2 with all its parts (a) to (e) together**, under the same conditions: the bodies also move without a change of volume, each with a bounded velocity that is Lipschitz in space, turn, slide on each other, touch and separate. The law remains true, and the loss formula holds for every bounded measurable `λ`, with one
term for the contacts, one for friction, and one for the exchange of heat at a distance. -/
theorem proposition_2_motion (h : CompactList mat Tmin Tmax) (D : MovingDevice mat Tmin Tmax τ)
    (hcase : ∀ p, ∀ᵐ y ∂(surfaceMeasure ((D.body (D.side1 p)).Ω 0) τ).restrict (D.Γ p), InterfaceCase mat Tmin Tmax (D.contactState p y.1 y.2)) {r : ℝ → ℝ} (hr : RatioFunction mat Tmin Tmax r) {T0 : ℝ}
    (hT0 : T0 ∈ Icc Tmin Tmax) :
    D.exchangeHeat.weighted (wr r T0) ≤ 0 ∧ ∀ lam : ℝ → ℝ, Measurable lam → (∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |lam T| ≤ C) →
      D.exchangeHeat.weighted (wr r T0) = -(∑ k, ∫ y, D.loss r lam T0 k y.1 y.2 ∂bodyMeasure ((D.body k).Ω 0) τ) -
        (∑ p, ∫ y in D.Γ p, (D.contactState p y.1 y.2).bracket r lam T0 ∂surfaceMeasure ((D.body (D.side1 p)).Ω 0) τ) -
        (∑ k, ∫ y, wr r T0 ((D.body k).pull (D.body k).T y.1 y.2) * D.friction k y.1 y.2 ∂bodyMeasure ((D.body k).Ω 0) τ) -
        ∫ y, (wr r T0 (D.temperature y.2) - wr r T0 (D.temperature y.1)) ∂D.exchange :=
  ⟨(law_for_devices h (DeviceExchange.moving D hcase)).law r hr T0 hT0, fun _ hm hb => prove_moving_formula D h.pos (hr.good h) hm hb hT0⟩

end Extensions

end MaterialSecondLaw
