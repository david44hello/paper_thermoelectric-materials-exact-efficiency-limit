-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# An exact second law for thermoelectric devices made of given materials

The definitions and the compared theorems. This file imports Mathlib only and has open proofs. The library in `MaterialSecondLaw/` proves the theorems, in `MaterialSecondLaw/Paper/Main.lean`. The number `λ` of the paper is written `lam`. If nothing else is said, all temperatures, also the reference temperature `T0` of the weight `w_r`, lie in the interval of the list.
An integral of a function that is not integrable has the value 0 in Lean, so the structures below ask for integrability where it matters. Vectors of the current density and of `g = -∇T` are functions `Fin d → ℝ` with the dot product `⬝ᵥ`;
`d = 3` for devices, and `d = 2` for planar devices perpendicular to a magnetic field.
-/

@[expose] public section

open Matrix Set MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace MaterialSecondLaw


/-! ### Materials at one temperature (Sections 2 and 3) -/
section Materials
/-- The transport coefficients of one entry of the list at one temperature: resistivity `ρ`, Seebeck matrix `S`, Peltier matrix `Π` and thermal conductivity `κ`. They are real matrices, not necessarily symmetric. -/
structure Coeffs (d : ℕ) where
  /-- resistivity `ρ` -/ rho : Matrix (Fin d) (Fin d) ℝ
  /-- Seebeck matrix `S` -/ S : Matrix (Fin d) (Fin d) ℝ
  /-- Peltier matrix `Π` -/ Pi : Matrix (Fin d) (Fin d) ℝ
  /-- thermal conductivity `κ` -/ kappa : Matrix (Fin d) (Fin d) ℝ
variable {d : ℕ} {ι : Type*}
namespace Coeffs
/-- The electromotive field `E = ρ J - S g`. -/
def E (c : Coeffs d) (J g : Fin d → ℝ) : Fin d → ℝ := c.rho *ᵥ J - c.S *ᵥ g
/-- The heat flux `q = Π J + κ g`. -/
def q (c : Coeffs d) (J g : Fin d → ℝ) : Fin d → ℝ := c.Pi *ᵥ J + c.kappa *ᵥ g
/-- The quadratic form `M_r(J, g) = r (q · g) / T + J · E` at the temperature `T`. -/
def M (c : Coeffs d) (T r : ℝ) (J g : Fin d → ℝ) : ℝ := r * (c.q J g ⬝ᵥ g / T) + J ⬝ᵥ c.E J g
/-- The symmetric parts of `ρ` and `κ` are positive definite, and the entropy production `J · E + q · g / T` is never negative. -/
structure IsPhysical (c : Coeffs d) (T : ℝ) : Prop where
  rho_pos : ∀ J : Fin d → ℝ, J ≠ 0 → 0 < J ⬝ᵥ c.rho *ᵥ J
  kappa_pos : ∀ g : Fin d → ℝ, g ≠ 0 → 0 < g ⬝ᵥ c.kappa *ᵥ g
  second_law : ∀ J g : Fin d → ℝ, 0 ≤ J ⬝ᵥ c.E J g + c.q J g ⬝ᵥ g / T
/-- A material without a magnetic field: `ρ` and `κ` are symmetric and `Π = T Sᵀ` (Onsager's relations). -/
structure NoField (c : Coeffs d) (T : ℝ) : Prop where
  rho_symm : c.rho.IsSymm
  kappa_symm : c.kappa.IsSymm
  kelvin : c.Pi = T • c.Sᵀ
/-- An isotropic material without a magnetic field, with the numbers `ρ`, `S`, `κ` and Kelvin's relation `Π = T S`. -/
def isotropic (d : ℕ) (T rho S kappa : ℝ) : Coeffs d where
  rho := rho • (1 : Matrix (Fin d) (Fin d) ℝ)
  S := S • (1 : Matrix (Fin d) (Fin d) ℝ)
  Pi := (T * S) • (1 : Matrix (Fin d) (Fin d) ℝ)
  kappa := kappa • (1 : Matrix (Fin d) (Fin d) ℝ)
end Coeffs
/-- The pair `(r, λ)` is admissible at the temperature `T`: `M_r(J, g) + λ J · g ≥ 0` for all `J`, `g` and all entries of the list `mat`. -/
def Admissible (mat : ι → ℝ → Coeffs d) (T r lam : ℝ) : Prop :=
  ∀ (m : ι) (J g : Fin d → ℝ), 0 ≤ (mat m T).M T r J g + lam * (J ⬝ᵥ g)
/-- The ratio `r ≥ 0` is admissible at the temperature `T`: there is one number `λ` for all entries of the list. -/
def AdmissibleRatio (mat : ι → ℝ → Coeffs d) (T r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ lam : ℝ, Admissible mat T r lam
/-- The set `R(T)` of all pairs `(r, λ)` with `r ≥ 0` that are admissible at the temperature `T`. -/
def admissiblePairs (mat : ι → ℝ → Coeffs d) (T : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ Admissible mat T p.1 p.2}
/-- The infimum `a(T)` of the admissible ratios. For a list as in Lemma 1 it is the smallest one. -/
def aLow (mat : ι → ℝ → Coeffs d) (T : ℝ) : ℝ := sInf {r : ℝ | AdmissibleRatio mat T r}
/-- The supremum `b(T)` of the admissible ratios, which may be infinite. For a list as in Lemma 1 it is the largest one, if it is finite. -/
def bHigh (mat : ι → ℝ → Coeffs d) (T : ℝ) : ENNReal := ⨆ (r : ℝ) (_ : AdmissibleRatio mat T r), ENNReal.ofReal r
/-- The assumptions on a list of materials: all temperatures lie in the compact interval `[Tmin, Tmax]` of positive numbers, the coefficients depend continuously on the entry and the temperature together, and every entry obeys the second law, with positive definite
symmetric parts of `ρ` and `κ`. (That the list is compact and not empty is asked by `[CompactSpace ι] [Nonempty ι]`. A finite list has the discrete topology.) -/
structure CompactList [TopologicalSpace ι] (mat : ι → ℝ → Coeffs d) (Tmin Tmax : ℝ) : Prop where
  pos : 0 < Tmin
  le : Tmin ≤ Tmax
  cont_rho : ContinuousOn (fun p : ι × ℝ => (mat p.1 p.2).rho) (univ ×ˢ Icc Tmin Tmax)
  cont_S : ContinuousOn (fun p : ι × ℝ => (mat p.1 p.2).S) (univ ×ˢ Icc Tmin Tmax)
  cont_Pi : ContinuousOn (fun p : ι × ℝ => (mat p.1 p.2).Pi) (univ ×ˢ Icc Tmin Tmax)
  cont_kappa : ContinuousOn (fun p : ι × ℝ => (mat p.1 p.2).kappa) (univ ×ˢ Icc Tmin Tmax)
  physical : ∀ m : ι, ∀ T ∈ Icc Tmin Tmax, (mat m T).IsPhysical T
/-- The weight `w_r(T) = exp(-∫_{T₀}^T r(s) ds / s)`, with a temperature `T₀` of the interval `[Tmin, Tmax]`. -/
def wr (r : ℝ → ℝ) (T0 T : ℝ) : ℝ := Real.exp (-∫ s in T0..T, r s / s)
/-- `r` is a bounded measurable function with `a(T) ≤ r(T) ≤ b(T)` at every temperature of `[Tmin, Tmax]`. -/
structure RatioFunction (mat : ι → ℝ → Coeffs d) (Tmin Tmax : ℝ) (r : ℝ → ℝ) : Prop where
  measurable : Measurable r
  bounded : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |r T| ≤ C
  low : ∀ T ∈ Icc Tmin Tmax, aLow mat T ≤ r T
  high : ∀ T ∈ Icc Tmin Tmax, ENNReal.ofReal (r T) ≤ bHigh mat T
/-- The largest eigenvalue, for a symmetric matrix `A` with `d > 0`. -/
def lambdaMax (A : Matrix (Fin d) (Fin d) ℝ) : ℝ := sSup (spectrum ℝ A)
/-- The matrix `κ^{-1/2}`, for a symmetric positive definite matrix `κ`. -/
def invSqrt (K : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  open scoped MatrixOrder Matrix.Norms.L2Operator in CFC.sqrt K⁻¹
/-- The function of `σ` in the definition of the figure of merit: `sup_m T λ_max(κ^{-1/2} (S - σ)ᵀ ρ⁻¹ (S - σ) κ^{-1/2})`, with a number `σ`. -/
def meritAt (mat : ι → ℝ → Coeffs d) (T sigma : ℝ) : ℝ :=
  ⨆ m : ι, T * lambdaMax (invSqrt (mat m T).kappa * ((mat m T).S - sigma • 1)ᵀ * (mat m T).rho⁻¹ *
    ((mat m T).S - sigma • 1) * invSqrt (mat m T).kappa)
/-- The figure of merit `zT` of the list: the infimum of `meritAt` over all numbers `σ`. Under the assumptions of Lemma 2 it is a minimum. -/
def zT (mat : ι → ℝ → Coeffs d) (T : ℝ) : ℝ := ⨅ sigma : ℝ, meritAt mat T sigma
/-- The rotation by a right angle in the plane. -/
def rot : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
/-- An entry that is isotropic in the plane perpendicular to a magnetic field: `S(B) = S + N ε`, `Π = T S(B)`, with a Hall part `hall` of the resistivity and a Righi-Leduc part `leduc` of the thermal conductivity. -/
def planar (T rho hall S N kappa leduc : ℝ) : Coeffs 2 where
  rho := rho • 1 + hall • rot
  S := S • 1 + N • rot
  Pi := T • (S • 1 + N • rot)
  kappa := kappa • 1 + leduc • rot
end Materials

/-! ### Blocks, stages and cascades (Section 6) -/
section Cascades
variable {d : ℕ} {ι : Type*}
/-- The assumptions of the converse on the list (Theorem 2 also asks for a bounded `b`): the matrices are Lipschitz functions of the temperature on the interval `[Tmin, Tmax]` of positive numbers, and the second law holds in its strict form `M_1(J, g) ≥ c₀ (|J|² +
|g|²)`. (That the list is finite and not empty is asked by `[Finite ι] [Nonempty ι]`.) -/
structure LipschitzList (mat : ι → ℝ → Coeffs d) (Tmin Tmax c0 : ℝ) : Prop where
  pos : 0 < Tmin
  le : Tmin ≤ Tmax
  c0_pos : 0 < c0
  lip : ∃ K : ℝ, ∀ m : ι, ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax, ∀ i j : Fin d,
    |(mat m T).rho i j - (mat m T').rho i j| ≤ K * |T - T'| ∧ |(mat m T).S i j - (mat m T').S i j| ≤ K * |T - T'| ∧
      |(mat m T).Pi i j - (mat m T').Pi i j| ≤ K * |T - T'| ∧ |(mat m T).kappa i j - (mat m T').kappa i j| ≤ K * |T - T'|
  strict : ∀ m : ι, ∀ T ∈ Icc Tmin Tmax, ∀ J g : Fin d → ℝ, c0 * (J ⬝ᵥ J + g ⬝ᵥ g) ≤ (mat m T).M T 1 J g
/-- `b` is bounded on the set `s` of temperatures. (In the words of the paper: the materials can pump heat there.) -/
def HighBounded (mat : ι → ℝ → Coeffs d) (s : Set ℝ) : Prop := ∃ B : ℝ, ∀ T ∈ s, bHigh mat T ≤ ENNReal.ofReal B
/-- All entries are isotropic, without a magnetic field, at the temperatures of `s`. -/
def IsotropicOn (mat : ι → ℝ → Coeffs 3) (s : Set ℝ) : Prop :=
  ∀ m : ι, ∀ T ∈ s, ∃ rho S kappa : ℝ, mat m T = Coeffs.isotropic 3 T rho S kappa
/-- `∫_{T'}^{T} a(s) ds / s` -/
def intLow (mat : ι → ℝ → Coeffs d) (T' T : ℝ) : ℝ := ∫ s in T'..T, aLow mat s / s
/-- `∫_{T'}^{T} b(s) ds / s`, for bounded `b` -/
def intHigh (mat : ι → ℝ → Coeffs d) (T' T : ℝ) : ℝ := ∫ s in T'..T, (bHigh mat s).toReal / s
/-- The lower bound `Φ_{T,T'}(F)` for the heat that a flow `F` from `T` down to `T'` has to leave at `T'`. For `F < 0` heat is pumped upward, and `b` has to be bounded between `T'` and `T`. -/
def Phi (mat : ι → ℝ → Coeffs d) (T T' F : ℝ) : ℝ :=
  if 0 ≤ F then F * Real.exp (-intLow mat T' T) else F * Real.exp (-intHigh mat T' T)
/-- The flows of heat between reservoirs `T 0 < T 1 < ... < T n` that supply the heat `Q i`: `flowG mat T Q k i` starts with `Q (i + k)` at the reservoir `i + k` and goes `k` steps down to the reservoir `i`. So `G_i = flowG mat T Q (n - i) i`, and the flow that arrives
at the bottom, with `Q 0` added, is `flowG mat T Q n 0`. -/
def flowG (mat : ι → ℝ → Coeffs d) (T Q : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => Q i
  | k + 1, i => Phi mat (T (i + 1)) (T i) (flowG mat T Q k (i + 1)) + Q i
/-- A block `D × (0,1)` of one material of the list between a plate of the temperature `Thot` (height `z = 0`) and a plate of the temperature `Tcold` (height `z = 1`), in a steady state in which all fields depend on the height `z` only. The temperature has a continuous
derivative that is negative everywhere, also at the ends, and the current density is continuous. The axis is the unit vector `e`, and the cross-section `D` is a square with the area `area` and sides along the unit vectors `u` and `v`. Since the fields depend on `z`
only, `div J = 0` says that `J · e` is constant, and the energy law `div q = J · E` says `(q · e)' = J · E`. That `E` is a gradient says that its components along the plates are constant. -/
structure Block (mat : ι → ℝ → Coeffs 3) (Thot Tcold : ℝ) where
  /-- the material -/ m : ι
  /-- the axis -/ e : Fin 3 → ℝ
  /-- first direction of the sides of the cross-section -/ u : Fin 3 → ℝ
  /-- second direction of the sides of the cross-section -/ v : Fin 3 → ℝ
  frame : e ⬝ᵥ e = 1 ∧ u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ e ⬝ᵥ u = 0 ∧ e ⬝ᵥ v = 0 ∧ u ⬝ᵥ v = 0
  /-- area of the cross-section -/ area : ℝ
  area_pos : 0 < area
  /-- temperature at the height `z` -/ T : ℝ → ℝ
  /-- its derivative -/ dT : ℝ → ℝ
  /-- current density at the height `z` -/ J : ℝ → Fin 3 → ℝ
  /-- electromotive field at the height `z` -/ E : ℝ → Fin 3 → ℝ
  /-- heat flux at the height `z` -/ q : ℝ → Fin 3 → ℝ
  T_top : T 0 = Thot
  T_bottom : T 1 = Tcold
  T_deriv : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivWithinAt T (dT z) (Icc 0 1) z
  dT_neg : ∀ z ∈ Icc (0 : ℝ) 1, dT z < 0
  dT_cont : ContinuousOn dT (Icc 0 1)
  J_cont : ContinuousOn J (Icc 0 1)
  transport_E : ∀ z ∈ Icc (0 : ℝ) 1, E z = (mat m (T z)).E (J z) (-dT z • e)
  transport_q : ∀ z ∈ Icc (0 : ℝ) 1, q z = (mat m (T z)).q (J z) (-dT z • e)
  charge : ∀ z ∈ Icc (0 : ℝ) 1, J z ⬝ᵥ e = J 0 ⬝ᵥ e
  energy : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => q s ⬝ᵥ e) (J z ⬝ᵥ E z) (Icc 0 1) z
  potential : ∀ z ∈ Icc (0 : ℝ) 1, E z ⬝ᵥ u = E 0 ⬝ᵥ u ∧ E z ⬝ᵥ v = E 0 ⬝ᵥ v
namespace Block
variable {mat : ι → ℝ → Coeffs 3} {Thot Tcold : ℝ}
/-- What a flux `F` that depends on the height only carries out through the four sides, per height, at the height `z`. The four parts cancel in the sum, and the side connections close this flow at each temperature separately. -/
def sideFlux (b : Block mat Thot Tcold) (F : ℝ → Fin 3 → ℝ) (z : ℝ) : ℝ :=
  √b.area * (F z ⬝ᵥ b.u) + √b.area * (F z ⬝ᵥ -b.u) + √b.area * (F z ⬝ᵥ b.v) + √b.area * (F z ⬝ᵥ -b.v)
/-- The block is a straight leg with insulated sides and ends of uniform potential: no current, heat or field along the plates. -/
def IsLeg (b : Block mat Thot Tcold) : Prop :=
  ∀ z ∈ Icc (0 : ℝ) 1, (b.J z ⬝ᵥ b.u = 0 ∧ b.J z ⬝ᵥ b.v = 0) ∧ (b.q z ⬝ᵥ b.u = 0 ∧ b.q z ⬝ᵥ b.v = 0) ∧ (b.E z ⬝ᵥ b.u = 0 ∧ b.E z ⬝ᵥ b.v = 0)
end Block
/-- One stage: one or two blocks between the same two plates. The net current through each plate is zero (`J · e` does not depend on the height). -/
structure Stage (mat : ι → ℝ → Coeffs 3) (Thot Tcold : ℝ) where
  /-- number of blocks -/ n : ℕ
  one_or_two : n = 1 ∨ n = 2
  /-- the blocks -/ block : Fin n → Block mat Thot Tcold
  current : ∑ i, (block i).area * ((block i).J 0 ⬝ᵥ (block i).e) = 0
namespace Stage
variable {mat : ι → ℝ → Coeffs 3} {Thot Tcold : ℝ}
/-- The heat that the stage takes from the hot plate. -/
def heatTop (s : Stage mat Thot Tcold) : ℝ := ∑ i, (s.block i).area * ((s.block i).q 0 ⬝ᵥ (s.block i).e)
/-- The heat that the stage gives to the cold plate. -/
def heatBottom (s : Stage mat Thot Tcold) : ℝ := ∑ i, (s.block i).area * ((s.block i).q 1 ⬝ᵥ (s.block i).e)
/-- The electric power that the stage gives out: the integral of `-J · E` over the blocks. (The contacts, wires and loads that take it are not objects of their own here.) -/
def power (s : Stage mat Thot Tcold) : ℝ := ∑ i, (s.block i).area * ∫ z in (0 : ℝ)..1, -((s.block i).J z ⬝ᵥ (s.block i).E z)
/-- The stage is a thermocouple: two straight legs with insulated sides, so no side connections are used. (If the stage only conducts heat, both legs may be of the same material.) -/
def IsCouple (s : Stage mat Thot Tcold) : Prop := s.n = 2 ∧ ∀ i, (s.block i).IsLeg
end Stage
/-- A cascade: plates of the temperatures `t 0 < t 1 < ... < t N`, between neighbouring plates a stage or nothing, a reservoir at each plate that supplies the heat `R p` (it takes heat if `R p < 0`, and `R p = 0` means that there is none), and an ideal resistor at the
coldest plate that turns the electric power `resistor ≥ 0` into heat. In the steady state the heat at each plate is in balance. -/
structure Cascade (mat : ι → ℝ → Coeffs 3) where
  /-- number of steps -/ N : ℕ
  /-- temperatures of the plates -/ t : Fin (N + 1) → ℝ
  mono : StrictMono t
  /-- the stage between the plates `i` and `i + 1`, or nothing -/ stage : (i : Fin N) → Option (Stage mat (t i.succ) (t i.castSucc))
  /-- heat from the reservoir at each plate -/ R : Fin (N + 1) → ℝ
  /-- electric power that the resistor at the plate `0` uses up -/ resistor : ℝ
  resistor_nonneg : 0 ≤ resistor
  /-- balance of heat: what the reservoir, the stage above and the resistor supply is what the stage below takes -/ balance : ∀ p : Fin (N + 1),
    R p + (∑ i : Fin N, if i.castSucc = p then (stage i).elim 0 Stage.heatBottom else 0) + (if p = 0 then resistor else 0) =
      ∑ i : Fin N, if i.succ = p then (stage i).elim 0 Stage.heatTop else 0
namespace Cascade
variable {mat : ι → ℝ → Coeffs 3}
/-- The net work of the cascade per unit of time: the electric power of all stages minus that of the resistor. -/
def work (c : Cascade mat) : ℝ := (∑ i, (c.stage i).elim 0 Stage.power) - c.resistor
/-- All stages are thermocouples with straight legs and insulated sides. -/
def IsCouples (c : Cascade mat) : Prop := ∀ i, ∀ s ∈ c.stage i, Stage.IsCouple s
/-- The cascade takes exactly the heat `Q i` from the reservoir of the temperature `T i`, for `i = 0, ..., n`, and no other heat. The coldest plate has the temperature `T 0` and the hottest one `T n`. (Heats at equal temperatures are added.) -/
def Takes (c : Cascade mat) (n : ℕ) (T Q : ℕ → ℝ) : Prop :=
  c.t 0 = T 0 ∧ c.t (Fin.last c.N) = T n ∧ (∀ i ≤ n, ∃ p, c.t p = T i) ∧
    ∀ p, c.R p = ∑ i ∈ Finset.range (n + 1), if T i = c.t p then Q i else 0
end Cascade
end Cascades

/-! ### Devices, the heat that they exchange, and weak periodic states (Sections 2 and 4, Appendix A.1) -/
section Devices
/-- Three-dimensional space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)
/-- Vectors at a point: current densities, heat fluxes, gradients. -/
abbrev Vec : Type := Fin 3 → ℝ
/-- The area of surfaces in space: the two-dimensional Hausdorff measure, normalized so that a unit square has the area `1`. -/
def area : Measure Space := Measure.euclideanHausdorffMeasure 2

/-! ### The heat that a device exchanges -/
/-- The heat that a device exchanges in a period, sorted by the temperature of the surface, as two finite measures: `heatIn A` is the heat that enters where and when the surface temperature lies in `A`, and `heatOut A` the heat that leaves there. The signed measure `μ`
of the paper is `heatIn - heatOut`. -/
structure HeatExchange where
  heatIn : Measure ℝ
  heatOut : Measure ℝ
  finite_in : IsFiniteMeasure heatIn
  finite_out : IsFiniteMeasure heatOut
namespace HeatExchange
/-- `∫ w dμ`, the heat taken in, weighted with the function `w` of the temperature. -/
def weighted (Q : HeatExchange) (w : ℝ → ℝ) : ℝ := ∫ T, w T ∂Q.heatIn - ∫ T, w T ∂Q.heatOut
/-- All the heat that enters. -/
def totalIn (Q : HeatExchange) : ℝ := Q.heatIn.real univ
/-- All the heat that leaves. -/
def totalOut (Q : HeatExchange) : ℝ := Q.heatOut.real univ
/-- The net work `W = μ((0,∞))`: all the heat that enters minus all the heat that leaves. -/
def work (Q : HeatExchange) : ℝ := Q.totalIn - Q.totalOut
/-- The law: `∫ w_r dμ ≤ 0` for every bounded measurable `r` between `a` and `b`, and all heat is exchanged at temperatures of `[Tmin, Tmax]`. -/
structure ObeysLaw {ι : Type*} (mat : ι → ℝ → Coeffs 3) (Tmin Tmax : ℝ) (Q : HeatExchange) : Prop where
  in_range : Q.heatIn (Icc Tmin Tmax)ᶜ = 0
  out_range : Q.heatOut (Icc Tmin Tmax)ᶜ = 0
  law : ∀ r : ℝ → ℝ, RatioFunction mat Tmin Tmax r → ∀ T0 ∈ Icc Tmin Tmax, Q.weighted (wr r T0) ≤ 0
end HeatExchange
/-- The heat exchange that belongs to a density `j` of the heat taken in and a temperature `T`, with respect to a measure `μ` on places and times: `heatIn` counts the places and times at which `j` is positive, `heatOut` those at which it is negative. This is meant for a
temperature that is measurable almost everywhere, and the temperature is so wherever this definition is used below: `Tb` and `T` are measurable by assumption, and for moving bodies the flow is continuous. -/
def HeatExchange.ofDensity {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : X → ℝ) (j : X → ℝ) (hj : Integrable j μ) : HeatExchange where
  heatIn := (μ.withDensity fun x => ENNReal.ofReal (j x)).map T
  heatOut := (μ.withDensity fun x => ENNReal.ofReal (-j x)).map T
  finite_in := have := isFiniteMeasure_withDensity_ofReal hj.2; inferInstance
  finite_out := have := isFiniteMeasure_withDensity_ofReal hj.neg.2; inferInstanceAs (IsFiniteMeasure (Measure.map T (μ.withDensity fun x => ENNReal.ofReal ((-j) x))))
/-- The heat exchange with finitely many reservoirs: the heat `Q i` is taken from the reservoir of the temperature `T i` (it is given to it if `Q i < 0`). -/
def HeatExchange.ofReservoirs {n : ℕ} (T Q : Fin n → ℝ) : HeatExchange where
  heatIn := ∑ i, ENNReal.ofReal (Q i) • Measure.dirac (T i)
  heatOut := ∑ i, ENNReal.ofReal (-Q i) • Measure.dirac (T i)
  finite_in := have := fun i => (Measure.dirac (T i)).smul_finite (ENNReal.ofReal_ne_top (r := Q i)); inferInstance
  finite_out := have := fun i => (Measure.dirac (T i)).smul_finite (ENNReal.ofReal_ne_top (r := -Q i)); inferInstance

/-! ### Smooth devices -/
/-- `n` is the outward unit normal of the bounded open set `Ω`, whose boundary has a finite area, in the sense of the theorem of Gauss and Green: `∫_Ω div F = ∫_{∂Ω} F · n dA` for all `F` that are `C¹` near the closure of `Ω`. For bounded Lipschitz domains the classical
theorem says that there is exactly one such field, up to sets of area zero. Here it is a condition on `Ω` and `n`, not proved for any domain. -/
structure IsOutwardNormal (Ω : Set Space) (n : Space → Vec) : Prop where
  measurable : Measurable n
  unit : ∀ᵐ x ∂area.restrict (frontier Ω), n x ⬝ᵥ n x = 1
  gauss_green : ∀ (U : Set Space) (F : Space → Vec), IsOpen U → closure Ω ⊆ U → ContDiffOn ℝ 1 F U →
    ∫ x in Ω, ∑ i, fderiv ℝ F x (EuclideanSpace.single i 1) i = ∫ x in frontier Ω, F x ⬝ᵥ n x ∂area
/-- The divergence of a vector field. -/
def divergence (F : Space → Vec) (x : Space) : ℝ := ∑ i, fderiv ℝ F x (EuclideanSpace.single i 1) i
/-- The gradient of a function, as a vector of partial derivatives. -/
def grad (f : Space → ℝ) (x : Space) : Vec := fun i => fderiv ℝ f x (EuclideanSpace.single i 1)
/-- Finitely many bounded pieces of material, with surfaces of finite area, in a periodic state with the period `τ`. (A steady state is a state that does not depend on time.) Inside each piece `Ω k` all fields are smooth up to the boundary and obey the energy law and
the transport law. The materials may change with place and time (`entry`). The stored energy per volume `h k x T` depends on place and temperature only. The field `E` need not be a gradient, so induced fields are included. How the pieces are joined and what flows
through their surfaces is said in `SmoothDevice` and `JoinedDevice`. -/
structure SmoothPieces {ι : Type*} (mat : ι → ℝ → Coeffs 3) (Tmin Tmax τ : ℝ) where
  /-- number of pieces -/ N : ℕ
  /-- the pieces -/ Ω : Fin N → Set Space
  isOpen : ∀ k, IsOpen (Ω k)
  isBounded : ∀ k, Bornology.IsBounded (Ω k)
  disjoint : Pairwise fun k l => Disjoint (Ω k) (Ω l)
  finite_area : ∀ k, area (frontier (Ω k)) < ⊤
  /-- outward unit normals -/ n : Fin N → Space → Vec
  normal : ∀ k, IsOutwardNormal (Ω k) (n k)
  /-- open sets around the closed pieces, in which the fields are defined -/ U : Fin N → Set Space
  isOpen_U : ∀ k, IsOpen (U k)
  closure_subset : ∀ k, closure (Ω k) ⊆ U k
  /-- temperature -/ T : Fin N → Space → ℝ → ℝ
  /-- current density -/ J : Fin N → Space → ℝ → Vec
  /-- heat flux -/ q : Fin N → Space → ℝ → Vec
  /-- electromotive field -/ E : Fin N → Space → ℝ → Vec
  /-- stored energy per volume at the place `x` and the temperature `T` -/ h : Fin N → Space → ℝ → ℝ
  /-- the material at the place `x` and the time `t` -/ entry : Fin N → Space → ℝ → ι
  smooth_T : ∀ k, ContDiffOn ℝ 1 (fun p : Space × ℝ => T k p.1 p.2) (U k ×ˢ univ)
  smooth_J : ∀ k, ContDiffOn ℝ 1 (fun p : Space × ℝ => J k p.1 p.2) (U k ×ˢ univ)
  smooth_q : ∀ k, ContDiffOn ℝ 1 (fun p : Space × ℝ => q k p.1 p.2) (U k ×ˢ univ)
  smooth_h : ∀ k, ContDiffOn ℝ 1 (fun p : Space × ℝ => h k p.1 p.2) (U k ×ˢ Ioi 0)
  cont_E : ∀ k, ContinuousOn (fun p : Space × ℝ => E k p.1 p.2) (U k ×ˢ univ)
  periodic : ∀ k x t, T k x (t + τ) = T k x t ∧ J k x (t + τ) = J k x t ∧ q k x (t + τ) = q k x t ∧ E k x (t + τ) = E k x t
  T_mem : ∀ k, ∀ x ∈ closure (Ω k), ∀ t, T k x t ∈ Icc Tmin Tmax
  /-- no charge is stored -/ charge : ∀ k, ∀ x ∈ Ω k, ∀ t, divergence (fun y => J k y t) x = 0
  /-- conservation of energy: `∂_t h(x, T) + div q = J · E` -/ energy : ∀ k, ∀ x ∈ Ω k, ∀ t, deriv (fun s => h k x (T k x s)) t + divergence (fun y => q k y t) x = J k x t ⬝ᵥ E k x t
  /-- transport: `E = ρ J - S g` and `q = Π J + κ g` with `g = -∇T` -/ transport : ∀ k, ∀ x ∈ Ω k, ∀ t, E k x t = (mat (entry k x t) (T k x t)).E (J k x t) (-grad (fun y => T k y t) x) ∧
    q k x t = (mat (entry k x t) (T k x t)).q (J k x t) (-grad (fun y => T k y t) x)
/-- A smooth device, in the general sense that the proof of Theorem 1 uses: at each time, for every set `A` of temperatures, the currents through those parts of the surfaces of all pieces whose temperature lies in `A` add up to zero. So no net current flows from hot to
cold. This includes devices with side connections, in which places of the same temperature are joined by conductors of heat and by wires with loads. The devices of the paper without side connections are the `JoinedDevice`s below. -/
structure SmoothDevice {ι : Type*} (mat : ι → ℝ → Coeffs 3) (Tmin Tmax τ : ℝ) extends SmoothPieces mat Tmin Tmax τ where
  no_net_current : ∀ t, ∀ A : Set ℝ, MeasurableSet A →
    ∑ k, ∫ x in frontier (Ω k) ∩ {x | T k x t ∈ A}, J k x t ⬝ᵥ n k x ∂area = 0
/-- A smooth device whose pieces touch: the surface of each piece consists of an outer part `outer k` and of places at which it touches exactly one other piece. There the temperature and the normal components of `J` and `q` are continuous (the outward normals of the two
pieces are opposite, so the outward fluxes add up to zero). The currents through the outer surface add up to zero for every set of temperatures. This holds if the terminals of each circuit have one common temperature and their currents add up to zero. -/
structure JoinedDevice {ι : Type*} (mat : ι → ℝ → Coeffs 3) (Tmin Tmax τ : ℝ) extends SmoothPieces mat Tmin Tmax τ where
  /-- the outer surface of each piece -/ outer : Fin N → Set Space
  outer_measurable : ∀ k, MeasurableSet (outer k)
  /-- the inner surface at which the pieces `k` and `l` touch -/ inner : Fin N → Fin N → Set Space
  inner_measurable : ∀ k l, MeasurableSet (inner k l)
  inner_symm : ∀ k l, inner k l = inner l k
  inner_self : ∀ k, inner k k = ∅
  /-- up to a set of area zero the surface of a piece is the disjoint union of its outer surface and its inner surfaces -/ surface : ∀ k, frontier (Ω k) =ᵐ[area] (outer k ∪ ⋃ l, inner k l : Set Space)
  outer_inner : ∀ k l, Disjoint (outer k) (inner k l)
  inner_inner : ∀ k, Pairwise fun l l' => Disjoint (inner k l) (inner k l')
  matching : ∀ t, ∀ k l, ∀ᵐ x ∂area.restrict (inner k l), T k x t = T l x t ∧ J k x t ⬝ᵥ n k x + J l x t ⬝ᵥ n l x = 0 ∧ q k x t ⬝ᵥ n k x + q l x t ⬝ᵥ n l x = 0
  no_net_current_outer : ∀ t, ∀ A : Set ℝ, MeasurableSet A →
    ∑ k, ∫ x in outer k ∩ {x | T k x t ∈ A}, J k x t ⬝ᵥ n k x ∂area = 0
namespace SmoothPieces
variable {ι : Type*} {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ}
/-- The temperatures that occur in the device, in its pieces and on their surfaces. -/
def temperatures (s : SmoothPieces mat Tmin Tmax τ) : Set ℝ := {T | ∃ k, ∃ x ∈ closure (s.Ω k), ∃ t, s.T k x t = T}
/-- `Q` accounts for the net heat that the pieces exchange in a period: for every set `A` of temperatures `Q.heatIn A - Q.heatOut A` is the net heat that enters where the surface temperature lies in `A`. The heat taken in per area is `-q · n`. Heat is exchanged at
temperatures of `[Tmin, Tmax]` only, and apart from this only the difference of `heatIn` and `heatOut` is fixed here. For devices with side connections the paper counts the heat at each temperature by its net amount, too. Where two pieces touch and `T` and the normal
component of `q` are continuous, the two sides cancel. -/
def Exchanges (s : SmoothPieces mat Tmin Tmax τ) (Q : HeatExchange) : Prop :=
  Q.heatIn (Icc Tmin Tmax)ᶜ = 0 ∧ Q.heatOut (Icc Tmin Tmax)ᶜ = 0 ∧ ∀ A : Set ℝ, MeasurableSet A →
    Q.heatIn.real A - Q.heatOut.real A =
      ∫ t in (0 : ℝ)..τ, ∑ k, ∫ x in frontier (s.Ω k) ∩ {x | s.T k x t ∈ A}, -(s.q k x t ⬝ᵥ s.n k x) ∂area
/-- The loss at a place and time: `w_r(T) [M_r(J, g) + λ(T) J · g]`. -/
def loss (s : SmoothPieces mat Tmin Tmax τ) (r lam : ℝ → ℝ) (T0 : ℝ) (k : Fin s.N) (x : Space) (t : ℝ) : ℝ :=
  wr r T0 (s.T k x t) * ((mat (s.entry k x t) (s.T k x t)).M (s.T k x t) (r (s.T k x t)) (s.J k x t) (-grad (fun y => s.T k y t) x) +
    lam (s.T k x t) * (s.J k x t ⬝ᵥ -grad (fun y => s.T k y t) x))
end SmoothPieces

/-! ### Weak derivatives, traces and Lipschitz domains -/
/-- `G` is the weak gradient of `u` in the open set `Ω`. -/
def HasWeakGrad (Ω : Set Space) (u : Space → ℝ) (G : Space → Vec) : Prop :=
  ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ i : Fin 3, ∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) = -∫ x in Ω, G x i * φ x
/-- `u` belongs to `H¹(Ω)` with the weak gradient `G`. -/
structure MemH1 (Ω : Set Space) (u : Space → ℝ) (G : Space → Vec) : Prop where
  mem : MemLp u 2 (volume.restrict Ω)
  mem_grad : MemLp G 2 (volume.restrict Ω)
  weak : HasWeakGrad Ω u G
/-- A bounded Lipschitz domain: a bounded open set that near each point of its boundary is, after a rigid motion, the part above the graph of a Lipschitz function. -/
structure IsBoundedLipschitzDomain (Ω : Set Space) : Prop where
  isOpen : IsOpen Ω
  isBounded : Bornology.IsBounded Ω
  chart : ∀ x ∈ frontier Ω, ∃ (R : Space ≃ᵃⁱ[ℝ] Space) (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (K : NNReal) (U : Set Space),
    IsOpen U ∧ x ∈ U ∧ LipschitzWith K φ ∧ ∀ y ∈ U, (y ∈ Ω ↔ φ !₂[R y 0, R y 1] < R y 2)
/-- Volume times time over one period: the measure on `Ω × (0, τ)`. -/
def bodyMeasure (Ω : Set Space) (τ : ℝ) : Measure (Space × ℝ) := (volume.restrict Ω).prod (volume.restrict (Ioc 0 τ))
/-- Area times time over one period: the measure on `∂Ω × (0, τ)`. -/
def surfaceMeasure (Ω : Set Space) (τ : ℝ) : Measure (Space × ℝ) := (area.restrict (frontier Ω)).prod (volume.restrict (Ioc 0 τ))
/-- `γ` is the trace on `∂Ω × (0, τ)` of the periodic function `v ∈ L²(0, τ; H¹(Ω))` with the weak gradient `G`: there are functions `φ k`, periodic in time and `C¹` in the whole space, that converge to `v` in `L²(0, τ; H¹(Ω))` and whose restrictions to the boundary
converge to `γ` in `L²(∂Ω × (0, τ))`. (On a bounded Lipschitz domain every such `v` has exactly one trace in this sense, up to sets of measure zero, by the trace theorem.) -/
def IsTrace (Ω : Set Space) (τ : ℝ) (v : Space → ℝ → ℝ) (G : Space → ℝ → Vec) (γ : Space → ℝ → ℝ) : Prop :=
  ∃ φ : ℕ → Space → ℝ → ℝ, (∀ k, Continuous (fun p : Space × ℝ => φ k p.1 p.2) ∧ (∀ t, ContDiff ℝ 1 fun x => φ k x t) ∧
      Continuous (fun p : Space × ℝ => fderiv ℝ (fun x => φ k x p.2) p.1) ∧ ∀ x t, φ k x (t + τ) = φ k x t) ∧
    Tendsto (fun k => eLpNorm (fun p : Space × ℝ => φ k p.1 p.2 - v p.1 p.2) 2 (bodyMeasure Ω τ)) atTop (𝓝 0) ∧
    Tendsto (fun k => eLpNorm (fun p : Space × ℝ => grad (fun x => φ k x p.2) p.1 - G p.1 p.2) 2 (bodyMeasure Ω τ)) atTop (𝓝 0) ∧
    Tendsto (fun k => eLpNorm (fun p : Space × ℝ => φ k p.1 p.2 - γ p.1 p.2) 2 (surfaceMeasure Ω τ)) atTop (𝓝 0)

/-! ### Weak periodic states -/
/-- The functions `v` that are allowed in the weak form of the energy law: periodic, bounded, in `L²(0, τ; H¹(Ω))` with the gradient `G` and the bounded trace `γ`, and with a time derivative `vt` in `L²(Ω × (0, τ))`. -/
structure IsTestFunction (Ω : Set Space) (τ : ℝ) (v : Space → ℝ → ℝ) (G : Space → ℝ → Vec) (vt : Space → ℝ → ℝ) (γ : Space → ℝ → ℝ) : Prop where
  periodic : ∀ x t, v x (t + τ) = v x t ∧ G x (t + τ) = G x t ∧ vt x (t + τ) = vt x t ∧ γ x (t + τ) = γ x t
  measurable : Measurable (fun p : Space × ℝ => v p.1 p.2) ∧ Measurable (fun p : Space × ℝ => G p.1 p.2) ∧
    Measurable (fun p : Space × ℝ => vt p.1 p.2) ∧ Measurable (fun p : Space × ℝ => γ p.1 p.2)
  bounded : ∃ C : ℝ, ∀ x t, |v x t| ≤ C ∧ |γ x t| ≤ C
  mem_grad : MemLp (fun p : Space × ℝ => G p.1 p.2) 2 (bodyMeasure Ω τ)
  mem_dt : MemLp (fun p : Space × ℝ => vt p.1 p.2) 2 (bodyMeasure Ω τ)
  weak_grad : ∀ᵐ t ∂(volume : Measure ℝ), HasWeakGrad Ω (fun x => v x t) (fun x => G x t)
  time_deriv : ∀ᵐ x ∂volume.restrict Ω, ∀ s t : ℝ, v x t - v x s = ∫ u in s..t, vt x u
  trace : IsTrace Ω τ v G γ
/-- One body in a periodic state in the weak sense, conditions (S1) to (S4): the temperature is in `L²(0, τ; H¹(Ω))` with values in `[Tmin, Tmax]`, the fields are square integrable and obey the transport law, the stored energy `h` and the temperature are related by `T =
θ(x, h)` with `θ` continuous and nondecreasing in `h`, and the energy law holds in its weak form with an integrable supply `j` of heat per area and time at the surface, and a supply `f` of heat per volume and time inside. (For the states of Theorem 3 there is no supply
inside, `f = 0`.) -/
structure WeakBody {ι : Type*} (mat : ι → ℝ → Coeffs 3) (Tmin Tmax τ : ℝ) (Ω : Set Space) where
  /-- temperature -/ T : Space → ℝ → ℝ
  /-- `g = -∇T` -/ g : Space → ℝ → Vec
  /-- current density -/ J : Space → ℝ → Vec
  /-- electromotive field -/ E : Space → ℝ → Vec
  /-- heat flux -/ q : Space → ℝ → Vec
  /-- stored energy per volume -/ h : Space → ℝ → ℝ
  /-- the temperature as a function of the stored energy -/ θ : Space → ℝ → ℝ
  /-- the material at the place `x` and the time `t` -/ entry : Space → ℝ → ι
  /-- temperature of the surface, the trace of `T` -/ Tb : Space → ℝ → ℝ
  /-- heat taken in at the surface per area and time -/ j : Space → ℝ → ℝ
  /-- heat supplied inside per volume and time -/ f : Space → ℝ → ℝ
  domain : IsBoundedLipschitzDomain Ω
  τ_pos : 0 < τ
  periodic : ∀ x t, T x (t + τ) = T x t ∧ g x (t + τ) = g x t ∧ J x (t + τ) = J x t ∧ E x (t + τ) = E x t ∧ q x (t + τ) = q x t ∧
    h x (t + τ) = h x t ∧ Tb x (t + τ) = Tb x t ∧ j x (t + τ) = j x t ∧ f x (t + τ) = f x t
  measurable_T : Measurable fun p : Space × ℝ => T p.1 p.2
  measurable_g : Measurable fun p : Space × ℝ => g p.1 p.2
  measurable_h : Measurable fun p : Space × ℝ => h p.1 p.2
  measurable_Tb : Measurable fun p : Space × ℝ => Tb p.1 p.2
  T_mem : ∀ x t, T x t ∈ Icc Tmin Tmax
  /-- the trace has values in the same interval (the trace theorem says so almost everywhere, and the other values may be changed) -/ Tb_mem : ∀ x t, Tb x t ∈ Icc Tmin Tmax
  mem_g : MemLp (fun p : Space × ℝ => g p.1 p.2) 2 (bodyMeasure Ω τ)
  weak_grad : ∀ᵐ t ∂(volume : Measure ℝ), HasWeakGrad Ω (fun x => T x t) (fun x => -g x t)
  trace : IsTrace Ω τ T (fun x t => -g x t) Tb
  mem_J : MemLp (fun p : Space × ℝ => J p.1 p.2) 2 (bodyMeasure Ω τ)
  mem_E : MemLp (fun p : Space × ℝ => E p.1 p.2) 2 (bodyMeasure Ω τ)
  mem_q : MemLp (fun p : Space × ℝ => q p.1 p.2) 2 (bodyMeasure Ω τ)
  mem_h : MemLp (fun p : Space × ℝ => h p.1 p.2) 2 (bodyMeasure Ω τ)
  transport : ∀ᵐ p ∂bodyMeasure Ω τ, E p.1 p.2 = (mat (entry p.1 p.2) (T p.1 p.2)).E (J p.1 p.2) (g p.1 p.2) ∧
    q p.1 p.2 = (mat (entry p.1 p.2) (T p.1 p.2)).q (J p.1 p.2) (g p.1 p.2)
  θ_measurable : ∀ η, Measurable fun x => θ x η
  θ_continuous : ∀ x, Continuous (θ x)
  θ_monotone : ∀ x, Monotone (θ x)
  storage : ∀ x ∈ Ω, ∀ t, T x t = θ x (h x t)
  integrable_j : Integrable (fun p : Space × ℝ => j p.1 p.2) (surfaceMeasure Ω τ)
  integrable_f : Integrable (fun p : Space × ℝ => f p.1 p.2) (bodyMeasure Ω τ)
  energy : ∀ v G vt γ, IsTestFunction Ω τ v G vt γ →
    -∫ p, (h p.1 p.2 * vt p.1 p.2 + q p.1 p.2 ⬝ᵥ G p.1 p.2 + (J p.1 p.2 ⬝ᵥ E p.1 p.2) * v p.1 p.2) ∂bodyMeasure Ω τ =
      ∫ p, γ p.1 p.2 * j p.1 p.2 ∂surfaceMeasure Ω τ + ∫ p, v p.1 p.2 * f p.1 p.2 ∂bodyMeasure Ω τ
namespace WeakBody
variable {ι : Type*} {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ} {Ω : Set Space}
/-- The local loss with the weight: `w_r(T) [M_r(J, g) + λ(T) J · g]`. -/
def loss (s : WeakBody mat Tmin Tmax τ Ω) (r lam : ℝ → ℝ) (T0 : ℝ) (x : Space) (t : ℝ) : ℝ :=
  wr r T0 (s.T x t) * ((mat (s.entry x t) (s.T x t)).M (s.T x t) (r (s.T x t)) (s.J x t) (s.g x t) + lam (s.T x t) * (s.J x t ⬝ᵥ s.g x t))
end WeakBody
/-- A weak periodic state, conditions (S1) to (S5): one body without a supply of heat inside, and no net current flows from hot to cold: `∫∫ J · ∇Λ(T) = 0` for every Lipschitz function `Λ`. Where `T` is constant this says nothing about `J`. -/
structure WeakPeriodicState {ι : Type*} (mat : ι → ℝ → Coeffs 3) (Tmin Tmax τ : ℝ) (Ω : Set Space) extends WeakBody mat Tmin Tmax τ Ω where
  no_supply : ∀ x t, f x t = 0
  no_net_current : ∀ (K : NNReal) (Λ : ℝ → ℝ), LipschitzOnWith K Λ (Icc Tmin Tmax) → ∀ G : Space → ℝ → Vec, Measurable (fun p : Space × ℝ => G p.1 p.2) →
    MemLp (fun p : Space × ℝ => G p.1 p.2) 2 (bodyMeasure Ω τ) → (∀ᵐ t ∂volume.restrict (Ioc 0 τ), HasWeakGrad Ω (fun x => Λ (T x t)) (fun x => G x t)) →
      ∫ p, J p.1 p.2 ⬝ᵥ G p.1 p.2 ∂bodyMeasure Ω τ = 0
/-- The heat that a weak periodic state exchanges through its surface. -/
def WeakPeriodicState.exchange {ι : Type*} {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ} {Ω : Set Space} (s : WeakPeriodicState mat Tmin Tmax τ Ω) : HeatExchange :=
  HeatExchange.ofDensity (surfaceMeasure Ω τ) (fun p => s.Tb p.1 p.2) (fun p => s.j p.1 p.2) s.integrable_j
/-- The heat that a joined smooth device exchanges through its outer surface: `heatIn` is the heat that enters, `heatOut` the heat that leaves. -/
def JoinedDevice.IsExchange {ι : Type*} {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ} (D : JoinedDevice mat Tmin Tmax τ) (Q : HeatExchange) : Prop :=
  (∀ A : Set ℝ, MeasurableSet A → Q.heatIn A = ∫⁻ t in Ioc 0 τ, ∑ k, ∫⁻ x in D.outer k ∩ {x | D.T k x t ∈ A}, ENNReal.ofReal (-(D.q k x t ⬝ᵥ D.n k x)) ∂area) ∧
    ∀ A : Set ℝ, MeasurableSet A → Q.heatOut A = ∫⁻ t in Ioc 0 τ, ∑ k, ∫⁻ x in D.outer k ∩ {x | D.T k x t ∈ A}, ENNReal.ofReal (D.q k x t ⬝ᵥ D.n k x) ∂area
end Devices

/-! ### Devices of several bodies with interfaces (Lemma 9 and Proposition 2) -/
section Bodies
variable {ι : Type*}
/-- The state at a place of an interface. `T1`, `T2` are the temperatures on its two sides, `jn` is the current per area from side 1 to side 2, `q1` the heat that leaves side 1, and `q2` the heat that enters side 2. The power that the interface uses up is `q2 - q1`. -/
structure InterfaceState where
  T1 : ℝ
  T2 : ℝ
  jn : ℝ
  q1 : ℝ
  q2 : ℝ
/-- A thin layer of materials of the list, case (c): across the layer, `0 ≤ ζ ≤ l`, the temperature and the heat flux are absolutely continuous (they are the integrals of `dT` and `dq`), the current density is `jn n`, the transport law holds with `g = -T' n`, no energy
is stored, so `q' = J · E`, and all temperatures lie in `[Tmin, Tmax]`. The heat flux `q` is the component along the normal `n`. -/
structure ThinLayer (mat : ι → ℝ → Coeffs 3) (Tmin Tmax : ℝ) (s : InterfaceState) where
  /-- unit normal, from side 1 to side 2 -/ n : Vec
  unit : n ⬝ᵥ n = 1
  /-- thickness -/ l : ℝ
  l_pos : 0 < l
  /-- the material at the coordinate `ζ` -/ entry : ℝ → ι
  T : ℝ → ℝ
  dT : ℝ → ℝ
  q : ℝ → ℝ
  dq : ℝ → ℝ
  integrable_dT : IntervalIntegrable dT volume 0 l
  integrable_dq : IntervalIntegrable dq volume 0 l
  T_eq : ∀ ζ ∈ Icc 0 l, T ζ = s.T1 + ∫ x in 0..ζ, dT x
  q_eq : ∀ ζ ∈ Icc 0 l, q ζ = s.q1 + ∫ x in 0..ζ, dq x
  T_end : T l = s.T2
  q_end : q l = s.q2
  T_mem : ∀ ζ ∈ Icc 0 l, T ζ ∈ Icc Tmin Tmax
  transport : ∀ᵐ ζ ∂volume.restrict (Icc 0 l), q ζ = (mat (entry ζ) (T ζ)).q (s.jn • n) (-dT ζ • n) ⬝ᵥ n
  energy : ∀ᵐ ζ ∂volume.restrict (Icc 0 l), dq ζ = (s.jn • n) ⬝ᵥ (mat (entry ζ) (T ζ)).E (s.jn • n) (-dT ζ • n)
/-- The three cases of Lemma 9: (a) no jump of the temperature, electrical resistance or friction; (b) no current, the interface gives out no power, and the colder side gives off no heat; (c) a thin layer of materials of the list. -/
inductive InterfaceCase (mat : ι → ℝ → Coeffs 3) (Tmin Tmax : ℝ) (s : InterfaceState) : Prop
  | resistance (hT : s.T1 = s.T2) (hP : 0 ≤ s.q2 - s.q1) : InterfaceCase mat Tmin Tmax s
  | thermal (hj : s.jn = 0) (hP : 0 ≤ s.q2 - s.q1) (h12 : s.T2 < s.T1 → 0 ≤ s.q2) (h21 : s.T1 < s.T2 → s.q1 ≤ 0) : InterfaceCase mat Tmin Tmax s
  | layer (l : ThinLayer mat Tmin Tmax s) : InterfaceCase mat Tmin Tmax s
/-- A primitive of `w_r λ`: `Λ(T) = ∫_{T0}^T w_r(s) λ(s) ds`. -/
def primitiveLam (r lam : ℝ → ℝ) (T0 T : ℝ) : ℝ := ∫ s in T0..T, wr r T0 s * lam s
/-- The bracket of the interface term: `w(T2) q2 - w(T1) q1 - jn (Λ(T2) - Λ(T1))`. -/
def InterfaceState.bracket (s : InterfaceState) (r lam : ℝ → ℝ) (T0 : ℝ) : ℝ :=
  wr r T0 s.T2 * s.q2 - wr r T0 s.T1 * s.q1 - s.jn * (primitiveLam r lam T0 s.T2 - primitiveLam r lam T0 s.T1)
/-- Places inside the bodies and on their surfaces, with the time: `inl (k, x, t)` is a place `x` inside the body `k`, `inr (k, x, t)` a place on its surface. -/
abbrev Place (N : ℕ) : Type := (Fin N × Space × ℝ) ⊕ (Fin N × Space × ℝ)
/-- A device of finitely many bodies in a periodic state. The materials may change with time in each body (switches, part (a) of Proposition 2: `entry` depends on the time, and the stored energy does not depend on the state of the switch). Bodies meet at interfaces, at
which the temperature may jump. Heat may be supplied inside (`supply`, part (b)), exchanged at a distance from hotter to colder places (`exchange`, part (c)), and work may be turned into heat inside at the rate `friction ≥ 0` (part (e)). The law needs less than the
paper describes. So it is not asked here that different bodies do not overlap, that `jn` is the normal component of `J`, or that heat arrives at a distance at the time at which it is given off. -/
structure CompositeDevice (mat : ι → ℝ → Coeffs 3) (Tmin Tmax τ : ℝ) where
  /-- number of bodies -/ N : ℕ
  Ω : Fin N → Set Space
  /-- the bodies. The heat `j` and `f` that they take in is the sum of all contributions below. -/ body : (k : Fin N) → WeakBody mat Tmin Tmax τ (Ω k)
  /-- number of interfaces -/ P : ℕ
  /-- the interfaces -/ Γ : Fin P → Set Space
  side1 : Fin P → Fin N
  side2 : Fin P → Fin N
  Γ_measurable : ∀ p, MeasurableSet (Γ p)
  Γ_subset : ∀ p, Γ p ⊆ frontier (Ω (side1 p)) ∩ frontier (Ω (side2 p))
  /-- current per area from side 1 to side 2 -/ jn : Fin P → Space → ℝ → ℝ
  /-- heat that leaves side 1 per area -/ q1 : Fin P → Space → ℝ → ℝ
  /-- heat that enters side 2 per area -/ q2 : Fin P → Space → ℝ → ℝ
  integrable_interface : ∀ p, Integrable (fun y : Space × ℝ => jn p y.1 y.2) ((area.restrict (Γ p)).prod (volume.restrict (Ioc 0 τ))) ∧
    Integrable (fun y : Space × ℝ => q1 p y.1 y.2) ((area.restrict (Γ p)).prod (volume.restrict (Ioc 0 τ))) ∧
    Integrable (fun y : Space × ℝ => q2 p y.1 y.2) ((area.restrict (Γ p)).prod (volume.restrict (Ioc 0 τ)))
  /-- heat taken in from outside at the surface, per area -/ outer : Fin N → Space → ℝ → ℝ
  integrable_outer : ∀ k, Integrable (fun y : Space × ℝ => outer k y.1 y.2) (surfaceMeasure (Ω k) τ)
  /-- heat supplied inside the body, per volume -/ supply : Fin N → Space → ℝ → ℝ
  integrable_supply : ∀ k, Integrable (fun y : Space × ℝ => supply k y.1 y.2) (bodyMeasure (Ω k) τ)
  /-- work turned into heat inside the body, per volume -/ friction : Fin N → Space → ℝ → ℝ
  integrable_friction : ∀ k, Integrable (fun y : Space × ℝ => friction k y.1 y.2) (bodyMeasure (Ω k) τ)
  friction_nonneg : ∀ k x t, 0 ≤ friction k x t
  /-- the heat that goes from one place to another one at a distance -/ exchange : Measure (Place N × Place N)
  finite_exchange : IsFiniteMeasure exchange
  /-- densities of the heat given off and taken in at a distance, per volume and per area -/ giveIn : Fin N → Space → ℝ → ℝ
  takeIn : Fin N → Space → ℝ → ℝ
  giveOn : Fin N → Space → ℝ → ℝ
  takeOn : Fin N → Space → ℝ → ℝ
  integrable_exchange : ∀ k, Integrable (fun y : Space × ℝ => giveIn k y.1 y.2) (bodyMeasure (Ω k) τ) ∧ Integrable (fun y : Space × ℝ => takeIn k y.1 y.2) (bodyMeasure (Ω k) τ) ∧
    Integrable (fun y : Space × ℝ => giveOn k y.1 y.2) (surfaceMeasure (Ω k) τ) ∧ Integrable (fun y : Space × ℝ => takeOn k y.1 y.2) (surfaceMeasure (Ω k) τ)
  exchange_nonneg : ∀ k x t, 0 ≤ giveIn k x t ∧ 0 ≤ takeIn k x t ∧ 0 ≤ giveOn k x t ∧ 0 ≤ takeOn k x t
  give_density : exchange.map Prod.fst =
    (Measure.sum fun k => ((bodyMeasure (Ω k) τ).withDensity fun y => ENNReal.ofReal (giveIn k y.1 y.2)).map fun y => Sum.inl (k, y.1, y.2)) +
      Measure.sum fun k => ((surfaceMeasure (Ω k) τ).withDensity fun y => ENNReal.ofReal (giveOn k y.1 y.2)).map fun y => Sum.inr (k, y.1, y.2)
  take_density : exchange.map Prod.snd =
    (Measure.sum fun k => ((bodyMeasure (Ω k) τ).withDensity fun y => ENNReal.ofReal (takeIn k y.1 y.2)).map fun y => Sum.inl (k, y.1, y.2)) +
      Measure.sum fun k => ((surfaceMeasure (Ω k) τ).withDensity fun y => ENNReal.ofReal (takeOn k y.1 y.2)).map fun y => Sum.inr (k, y.1, y.2)
  /-- heat goes at a distance only from hotter to colder places -/ downhill : ∀ᵐ y ∂exchange, Sum.elim (fun z => (body z.1).T z.2.1 z.2.2) (fun z => (body z.1).Tb z.2.1 z.2.2) y.2 ≤
    Sum.elim (fun z => (body z.1).T z.2.1 z.2.2) (fun z => (body z.1).Tb z.2.1 z.2.2) y.1
  /-- the heat that a body takes in at its surface: from outside, through the interfaces, and at a distance -/
  surface_heat : ∀ k, ∀ᵐ y ∂surfaceMeasure (Ω k) τ, (body k).j y.1 y.2 = outer k y.1 y.2 + takeOn k y.1 y.2 - giveOn k y.1 y.2 +
    ∑ p, ((if side2 p = k then (Γ p).indicator (fun x => q2 p x y.2) y.1 else 0) - if side1 p = k then (Γ p).indicator (fun x => q1 p x y.2) y.1 else 0)
  /-- the heat that a body takes in inside: supply, friction, and exchange at a distance -/
  inner_heat : ∀ k, ∀ᵐ y ∂bodyMeasure (Ω k) τ, (body k).f y.1 y.2 = supply k y.1 y.2 + friction k y.1 y.2 + takeIn k y.1 y.2 - giveIn k y.1 y.2
  /-- no net current flows from hot to cold, with the currents through the interfaces -/ no_net_current : ∀ (K : NNReal) (Λ : ℝ → ℝ), LipschitzOnWith K Λ (Icc Tmin Tmax) → ∀ G : Fin N → Space → ℝ → Vec,
    (∀ k, Measurable (fun y : Space × ℝ => G k y.1 y.2) ∧ MemLp (fun y : Space × ℝ => G k y.1 y.2) 2 (bodyMeasure (Ω k) τ) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 τ), HasWeakGrad (Ω k) (fun x => Λ ((body k).T x t)) (fun x => G k x t)) →
    ∑ k, ∫ y, (body k).J y.1 y.2 ⬝ᵥ G k y.1 y.2 ∂bodyMeasure (Ω k) τ +
      ∑ p, ∫ y, jn p y.1 y.2 * (Λ ((body (side2 p)).Tb y.1 y.2) - Λ ((body (side1 p)).Tb y.1 y.2)) ∂(area.restrict (Γ p)).prod (volume.restrict (Ioc 0 τ)) = 0
namespace CompositeDevice
variable {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ}
/-- The state at a place of the interface `p`. -/
def interfaceState (D : CompositeDevice mat Tmin Tmax τ) (p : Fin D.P) (x : Space) (t : ℝ) : InterfaceState where
  T1 := (D.body (D.side1 p)).Tb x t
  T2 := (D.body (D.side2 p)).Tb x t
  jn := D.jn p x t
  q1 := D.q1 p x t
  q2 := D.q2 p x t
/-- The temperature at a place inside a body or on its surface. -/
def temperature (D : CompositeDevice mat Tmin Tmax τ) (y : Place D.N) : ℝ :=
  Sum.elim (fun z => (D.body z.1).T z.2.1 z.2.2) (fun z => (D.body z.1).Tb z.2.1 z.2.2) y
end CompositeDevice

/-! ### Moving bodies (Proposition 2, part (d)) -/
/-- The motion of a body with the period `τ`. At the time `t` it fills the region `Ω t`. The velocity `u` is bounded and measurable, and on the closed region Lipschitz in space with one constant `K` for all times. `X t s x` is the place at the time `t` of the particle
that is at `x` at the time `s`: its path follows the velocity. The motion keeps the volume of every part. -/
structure Motion (τ : ℝ) where
  /-- region at each time -/ Ω : ℝ → Set Space
  /-- velocity -/ u : Space → ℝ → Space
  /-- paths of the particles -/ X : ℝ → ℝ → Space → Space
  domain : IsBoundedLipschitzDomain (Ω 0)
  isOpen : ∀ t, IsOpen (Ω t)
  periodic_Ω : ∀ t, Ω (t + τ) = Ω t
  periodic_u : ∀ x t, u x (t + τ) = u x t
  /-- the paths repeat with the motion (on the body this follows from the uniqueness of the paths, and elsewhere `X` has no meaning) -/ periodic_X : ∀ t s x, X (t + τ) (s + τ) x = X t s x
  measurable_u : Measurable fun p : Space × ℝ => u p.1 p.2
  bounded_u : ∃ C : ℝ, ∀ x t, ‖u x t‖ ≤ C
  lipschitz_u : ∃ K : NNReal, ∀ t, LipschitzOnWith K (fun x => u x t) (closure (Ω t))
  start : ∀ t, ∀ x ∈ closure (Ω t), X t t x = x
  mapsTo : ∀ t s, MapsTo (X t s) (Ω s) (Ω t) ∧ MapsTo (X t s) (closure (Ω s)) (closure (Ω t)) ∧ MapsTo (X t s) (frontier (Ω s)) (frontier (Ω t))
  comp : ∀ r t s, ∀ x ∈ closure (Ω s), X r t (X t s x) = X r s x
  path : ∀ t s, ∀ x ∈ closure (Ω s), X t s x = x + ∫ σ in s..t, u (X σ s x) σ
  keeps_volume : ∀ t s, ∀ A ⊆ Ω s, MeasurableSet A → volume (X t s '' A) = volume A
namespace Motion
variable {τ : ℝ}
/-- A field on the moving body, seen by the particle that is at `y` at the time `0`. -/
def pull {F : Type*} (M : Motion τ) (f : Space → ℝ → F) (y : Space) (t : ℝ) : F := f (M.X t 0 y) t
/-- `γ` is the trace of `v`, a function on the moving body with the gradient `G`: there are functions `φ k`, periodic in time, continuous, and Lipschitz in space, with the gradients `H k`, that converge to `v` in `L²(0, τ; H¹)` and whose values at the surface converge
to `γ` in `L²`. The integrals are taken over the particles. (For Lipschitz functions on a bounded Lipschitz domain the trace is the restriction, so this is the usual trace.) -/
def IsTrace (M : Motion τ) (v : Space → ℝ → ℝ) (G : Space → ℝ → Vec) (γ : Space → ℝ → ℝ) : Prop :=
  ∃ (φ : ℕ → Space → ℝ → ℝ) (H : ℕ → Space → ℝ → Vec),
    (∀ k, Continuous (fun p : Space × ℝ => φ k p.1 p.2) ∧ (∃ L : NNReal, ∀ t, LipschitzWith L fun x => φ k x t) ∧ Measurable (fun p : Space × ℝ => H k p.1 p.2) ∧
      (∀ t, ∀ᵐ x ∂volume.restrict (M.Ω t), DifferentiableAt ℝ (fun y => φ k y t) x ∧ H k x t = grad (fun y => φ k y t) x) ∧
      (∀ x t, φ k x (t + τ) = φ k x t ∧ H k x (t + τ) = H k x t)) ∧
    Tendsto (fun k => eLpNorm (fun p : Space × ℝ => M.pull (φ k) p.1 p.2 - M.pull v p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ)) atTop (𝓝 0) ∧
    Tendsto (fun k => eLpNorm (fun p : Space × ℝ => M.pull (H k) p.1 p.2 - M.pull G p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ)) atTop (𝓝 0) ∧
    Tendsto (fun k => eLpNorm (fun p : Space × ℝ => M.pull (φ k) p.1 p.2 - M.pull γ p.1 p.2) 2 (surfaceMeasure (M.Ω 0) τ)) atTop (𝓝 0)
/-- The functions that are allowed in the weak form of the energy law of a moving body: periodic, bounded, in `L²(0, τ; H¹)` with the gradient `G` and the trace `γ`, and with the time derivative `vt = (∂_t + u · ∇) v` along the paths of the particles in `L²`. -/
structure IsTestFunction (M : Motion τ) (v : Space → ℝ → ℝ) (G : Space → ℝ → Vec) (vt : Space → ℝ → ℝ) (γ : Space → ℝ → ℝ) : Prop where
  periodic : ∀ x t, v x (t + τ) = v x t ∧ G x (t + τ) = G x t ∧ vt x (t + τ) = vt x t ∧ γ x (t + τ) = γ x t
  measurable : Measurable (fun p : Space × ℝ => v p.1 p.2) ∧ Measurable (fun p : Space × ℝ => G p.1 p.2) ∧
    Measurable (fun p : Space × ℝ => vt p.1 p.2) ∧ Measurable (fun p : Space × ℝ => γ p.1 p.2)
  bounded : ∃ C : ℝ, ∀ x t, |v x t| ≤ C ∧ |γ x t| ≤ C
  mem_grad : MemLp (fun p : Space × ℝ => M.pull G p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ)
  mem_dt : MemLp (fun p : Space × ℝ => M.pull vt p.1 p.2) 2 (bodyMeasure (M.Ω 0) τ)
  weak_grad : ∀ᵐ t ∂(volume : Measure ℝ), HasWeakGrad (M.Ω t) (fun x => v x t) (fun x => G x t)
  time_deriv : ∀ᵐ y ∂volume.restrict (M.Ω 0), ∀ s t : ℝ, M.pull v y t - M.pull v y s = ∫ σ in s..t, M.pull vt y σ
  trace : M.IsTrace v G γ
end Motion
/-- A moving body in a periodic state in the weak sense, as `WeakBody`, with the energy law `∂_t h + div (h u) + div q = J · E + f`. The storage law `T = θ(x, t, h)` moves with the material. The heat `j` that enters through the surface is given for each particle `y` of
the surface at the time `0`, per area at the time `0` and per time. The heat `f` is supplied inside per volume and time; it contains the heat of internal friction. -/
structure MovingBody {ι : Type*} (mat : ι → ℝ → Coeffs 3) (Tmin Tmax τ : ℝ) extends Motion τ where
  T : Space → ℝ → ℝ
  g : Space → ℝ → Vec
  J : Space → ℝ → Vec
  E : Space → ℝ → Vec
  q : Space → ℝ → Vec
  h : Space → ℝ → ℝ
  /-- the temperature as a function of the stored energy at the place `x` and the time `t` -/ θ : Space → ℝ → ℝ → ℝ
  entry : Space → ℝ → ι
  /-- temperature of the surface -/ Tb : Space → ℝ → ℝ
  /-- heat taken in at the surface, for each particle of the surface -/ j : Space → ℝ → ℝ
  /-- heat supplied inside -/ f : Space → ℝ → ℝ
  τ_pos : 0 < τ
  periodic : ∀ x t, T x (t + τ) = T x t ∧ g x (t + τ) = g x t ∧ J x (t + τ) = J x t ∧ E x (t + τ) = E x t ∧ q x (t + τ) = q x t ∧
    h x (t + τ) = h x t ∧ Tb x (t + τ) = Tb x t ∧ f x (t + τ) = f x t
  measurable : Measurable (fun p : Space × ℝ => T p.1 p.2) ∧ Measurable (fun p : Space × ℝ => g p.1 p.2) ∧ Measurable (fun p : Space × ℝ => h p.1 p.2) ∧
    Measurable fun p : Space × ℝ => Tb p.1 p.2
  T_mem : ∀ x t, T x t ∈ Icc Tmin Tmax
  Tb_mem : ∀ x t, Tb x t ∈ Icc Tmin Tmax
  weak_grad : ∀ᵐ t ∂(volume : Measure ℝ), HasWeakGrad (Ω t) (fun x => T x t) (fun x => -g x t)
  trace : toMotion.IsTrace T (fun x t => -g x t) Tb
  mem : MemLp (fun p : Space × ℝ => toMotion.pull g p.1 p.2) 2 (bodyMeasure (Ω 0) τ) ∧ MemLp (fun p : Space × ℝ => toMotion.pull J p.1 p.2) 2 (bodyMeasure (Ω 0) τ) ∧
    MemLp (fun p : Space × ℝ => toMotion.pull E p.1 p.2) 2 (bodyMeasure (Ω 0) τ) ∧ MemLp (fun p : Space × ℝ => toMotion.pull q p.1 p.2) 2 (bodyMeasure (Ω 0) τ) ∧
    MemLp (fun p : Space × ℝ => toMotion.pull h p.1 p.2) 2 (bodyMeasure (Ω 0) τ)
  transport : ∀ᵐ p ∂bodyMeasure (Ω 0) τ, toMotion.pull E p.1 p.2 = (mat (toMotion.pull entry p.1 p.2) (toMotion.pull T p.1 p.2)).E (toMotion.pull J p.1 p.2) (toMotion.pull g p.1 p.2) ∧
    toMotion.pull q p.1 p.2 = (mat (toMotion.pull entry p.1 p.2) (toMotion.pull T p.1 p.2)).q (toMotion.pull J p.1 p.2) (toMotion.pull g p.1 p.2)
  θ_measurable : ∀ η, Measurable fun p : Space × ℝ => θ p.1 p.2 η
  θ_continuous : ∀ x t, Continuous (θ x t)
  θ_monotone : ∀ x t, Monotone (θ x t)
  θ_periodic : ∀ x t, θ x (t + τ) = θ x t
  /-- the storage law moves with the material, `(∂_t + u · ∇) θ = 0`, written along the paths -/ θ_moves : ∀ t s, ∀ x ∈ Ω s, θ (X t s x) t = θ x s
  storage : ∀ t, ∀ x ∈ Ω t, T x t = θ x t (h x t)
  integrable_j : Integrable (fun p : Space × ℝ => j p.1 p.2) (surfaceMeasure (Ω 0) τ)
  integrable_f : Integrable (fun p : Space × ℝ => toMotion.pull f p.1 p.2) (bodyMeasure (Ω 0) τ)
  energy : ∀ v G vt γ, toMotion.IsTestFunction v G vt γ →
    -∫ p, (toMotion.pull h p.1 p.2 * toMotion.pull vt p.1 p.2 + toMotion.pull q p.1 p.2 ⬝ᵥ toMotion.pull G p.1 p.2 +
        (toMotion.pull J p.1 p.2 ⬝ᵥ toMotion.pull E p.1 p.2) * toMotion.pull v p.1 p.2) ∂bodyMeasure (Ω 0) τ =
      ∫ p, toMotion.pull γ p.1 p.2 * j p.1 p.2 ∂surfaceMeasure (Ω 0) τ + ∫ p, toMotion.pull v p.1 p.2 * toMotion.pull f p.1 p.2 ∂bodyMeasure (Ω 0) τ

/-! ### Devices of moving bodies -/
/-- A device of finitely many moving bodies in a periodic state. The materials may change with time in each body (switches, part (a)), heat may be supplied inside (`supply`, part (b)) and exchanged at a distance from hotter to colder places (`exchange`, part (c)), the
bodies move and touch each other (part (d)), and work may be turned into heat inside at the rate `friction ≥ 0` (part (e)). As for `CompositeDevice`, the law needs less than the paper describes, and only that is asked. -/
structure MovingDevice (mat : ι → ℝ → Coeffs 3) (Tmin Tmax τ : ℝ) where
  /-- number of bodies -/ N : ℕ
  /-- the bodies. The heat `j` and `f` that they take in is the sum of all contributions below. -/ body : Fin N → MovingBody mat Tmin Tmax τ
  /-- number of contacts between two bodies -/ P : ℕ
  side1 : Fin P → Fin N
  side2 : Fin P → Fin N
  /-- the particles of the surface of side 1, with the time, that touch side 2 -/ Γ : Fin P → Set (Space × ℝ)
  Γ_measurable : ∀ p, MeasurableSet (Γ p)
  Γ_touch : ∀ p, ∀ y ∈ Γ p, y.1 ∈ frontier ((body (side1 p)).Ω 0) ∧ (body (side1 p)).X y.2 0 y.1 ∈ frontier ((body (side2 p)).Ω y.2)
  /-- current from side 1 to side 2, per time and per area of side 1 at the time `0` (as `q1` and `q2`) -/ jn : Fin P → Space → ℝ → ℝ
  /-- heat that leaves side 1 -/ q1 : Fin P → Space → ℝ → ℝ
  /-- heat that enters side 2 -/ q2 : Fin P → Space → ℝ → ℝ
  integrable_contact : ∀ p, IntegrableOn (fun y : Space × ℝ => jn p y.1 y.2) (Γ p) (surfaceMeasure ((body (side1 p)).Ω 0) τ) ∧
    IntegrableOn (fun y : Space × ℝ => q1 p y.1 y.2) (Γ p) (surfaceMeasure ((body (side1 p)).Ω 0) τ) ∧
    IntegrableOn (fun y : Space × ℝ => q2 p y.1 y.2) (Γ p) (surfaceMeasure ((body (side1 p)).Ω 0) τ)
  /-- heat taken in from outside at the surface, for each particle -/ outer : Fin N → Space → ℝ → ℝ
  integrable_outer : ∀ k, Integrable (fun y : Space × ℝ => outer k y.1 y.2) (surfaceMeasure ((body k).Ω 0) τ)
  /-- heat supplied inside the body, for each particle -/ supply : Fin N → Space → ℝ → ℝ
  integrable_supply : ∀ k, Integrable (fun y : Space × ℝ => supply k y.1 y.2) (bodyMeasure ((body k).Ω 0) τ)
  /-- work turned into heat inside the body, for each particle -/ friction : Fin N → Space → ℝ → ℝ
  integrable_friction : ∀ k, Integrable (fun y : Space × ℝ => friction k y.1 y.2) (bodyMeasure ((body k).Ω 0) τ)
  friction_nonneg : ∀ k y t, 0 ≤ friction k y t
  /-- the heat that goes from one particle to another one at a distance -/ exchange : Measure (Place N × Place N)
  finite_exchange : IsFiniteMeasure exchange
  /-- densities of the heat given off and taken in at a distance, per volume and per area -/ giveIn : Fin N → Space → ℝ → ℝ
  takeIn : Fin N → Space → ℝ → ℝ
  giveOn : Fin N → Space → ℝ → ℝ
  takeOn : Fin N → Space → ℝ → ℝ
  integrable_exchange : ∀ k, Integrable (fun y : Space × ℝ => giveIn k y.1 y.2) (bodyMeasure ((body k).Ω 0) τ) ∧ Integrable (fun y : Space × ℝ => takeIn k y.1 y.2) (bodyMeasure ((body k).Ω 0) τ) ∧
    Integrable (fun y : Space × ℝ => giveOn k y.1 y.2) (surfaceMeasure ((body k).Ω 0) τ) ∧ Integrable (fun y : Space × ℝ => takeOn k y.1 y.2) (surfaceMeasure ((body k).Ω 0) τ)
  exchange_nonneg : ∀ k y t, 0 ≤ giveIn k y t ∧ 0 ≤ takeIn k y t ∧ 0 ≤ giveOn k y t ∧ 0 ≤ takeOn k y t
  give_density : exchange.map Prod.fst =
    (Measure.sum fun k => ((bodyMeasure ((body k).Ω 0) τ).withDensity fun y => ENNReal.ofReal (giveIn k y.1 y.2)).map fun y => Sum.inl (k, y.1, y.2)) +
      Measure.sum fun k => ((surfaceMeasure ((body k).Ω 0) τ).withDensity fun y => ENNReal.ofReal (giveOn k y.1 y.2)).map fun y => Sum.inr (k, y.1, y.2)
  take_density : exchange.map Prod.snd =
    (Measure.sum fun k => ((bodyMeasure ((body k).Ω 0) τ).withDensity fun y => ENNReal.ofReal (takeIn k y.1 y.2)).map fun y => Sum.inl (k, y.1, y.2)) +
      Measure.sum fun k => ((surfaceMeasure ((body k).Ω 0) τ).withDensity fun y => ENNReal.ofReal (takeOn k y.1 y.2)).map fun y => Sum.inr (k, y.1, y.2)
  /-- heat goes at a distance only from hotter to colder places -/ downhill : ∀ᵐ y ∂exchange, Sum.elim (fun z => (body z.1).pull (body z.1).T z.2.1 z.2.2) (fun z => (body z.1).pull (body z.1).Tb z.2.1 z.2.2) y.2 ≤
    Sum.elim (fun z => (body z.1).pull (body z.1).T z.2.1 z.2.2) (fun z => (body z.1).pull (body z.1).Tb z.2.1 z.2.2) y.1
  /-- the heat that a body takes in at its surface: from outside, at a distance, and through the contacts. The two sides are compared as measures on the surface in space and time, that is, by the integrals of all bounded
  measurable functions `F` of the place and the time, because the two bodies at a contact have different particles there. -/
  surface_heat : ∀ k, ∀ F : Space × ℝ → ℝ, Measurable F → (∃ C : ℝ, ∀ x, |F x| ≤ C) →
    ∫ y, F ((body k).X y.2 0 y.1, y.2) * (body k).j y.1 y.2 ∂surfaceMeasure ((body k).Ω 0) τ =
      ∫ y, F ((body k).X y.2 0 y.1, y.2) * (outer k y.1 y.2 + takeOn k y.1 y.2 - giveOn k y.1 y.2) ∂surfaceMeasure ((body k).Ω 0) τ +
        ∑ p, ((if side2 p = k then ∫ y in Γ p, F ((body (side1 p)).X y.2 0 y.1, y.2) * q2 p y.1 y.2 ∂surfaceMeasure ((body (side1 p)).Ω 0) τ else 0) -
          if side1 p = k then ∫ y in Γ p, F ((body (side1 p)).X y.2 0 y.1, y.2) * q1 p y.1 y.2 ∂surfaceMeasure ((body (side1 p)).Ω 0) τ else 0)
  /-- the heat that a body takes in inside: supply, friction, and exchange at a distance -/
  inner_heat : ∀ k, ∀ᵐ y ∂bodyMeasure ((body k).Ω 0) τ, (body k).pull (body k).f y.1 y.2 = supply k y.1 y.2 + friction k y.1 y.2 + takeIn k y.1 y.2 - giveIn k y.1 y.2
  /-- no net current flows from hot to cold, with the currents through the contacts -/ no_net_current : ∀ (K : NNReal) (Λ : ℝ → ℝ), LipschitzOnWith K Λ (Icc Tmin Tmax) → ∀ G : Fin N → Space → ℝ → Vec,
    (∀ k, Measurable (fun y : Space × ℝ => G k y.1 y.2) ∧ MemLp (fun y : Space × ℝ => (body k).pull (G k) y.1 y.2) 2 (bodyMeasure ((body k).Ω 0) τ) ∧
      ∀ᵐ t ∂(volume : Measure ℝ), HasWeakGrad ((body k).Ω t) (fun x => Λ ((body k).T x t)) (fun x => G k x t)) →
    ∑ k, ∫ y, (body k).pull (body k).J y.1 y.2 ⬝ᵥ (body k).pull (G k) y.1 y.2 ∂bodyMeasure ((body k).Ω 0) τ +
      ∑ p, ∫ y in Γ p, jn p y.1 y.2 * (Λ ((body (side2 p)).Tb ((body (side1 p)).X y.2 0 y.1) y.2) - Λ ((body (side1 p)).Tb ((body (side1 p)).X y.2 0 y.1) y.2))
        ∂surfaceMeasure ((body (side1 p)).Ω 0) τ = 0
namespace MovingDevice
variable {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ}
/-- The state at the contact `p`, at the particle `y` of side 1. -/
def contactState (D : MovingDevice mat Tmin Tmax τ) (p : Fin D.P) (y : Space) (t : ℝ) : InterfaceState where
  T1 := (D.body (D.side1 p)).Tb ((D.body (D.side1 p)).X t 0 y) t
  T2 := (D.body (D.side2 p)).Tb ((D.body (D.side1 p)).X t 0 y) t
  jn := D.jn p y t
  q1 := D.q1 p y t
  q2 := D.q2 p y t
/-- The local loss with the weight at the particle `y` of the body `k`: `w_r(T) [M_r(J, g) + λ(T) J · g]`. -/
def loss (D : MovingDevice mat Tmin Tmax τ) (r lam : ℝ → ℝ) (T0 : ℝ) (k : Fin D.N) (y : Space) (t : ℝ) : ℝ :=
  let s := D.body k
  wr r T0 (s.pull s.T y t) * ((mat (s.pull s.entry y t) (s.pull s.T y t)).M (s.pull s.T y t) (r (s.pull s.T y t)) (s.pull s.J y t) (s.pull s.g y t) +
    lam (s.pull s.T y t) * (s.pull s.J y t ⬝ᵥ s.pull s.g y t))
/-- The temperature of a particle inside a body or on its surface. -/
def temperature (D : MovingDevice mat Tmin Tmax τ) (y : Place D.N) : ℝ :=
  Sum.elim (fun z => (D.body z.1).pull (D.body z.1).T z.2.1 z.2.2) (fun z => (D.body z.1).pull (D.body z.1).Tb z.2.1 z.2.2) y
end MovingDevice

/-! ### All devices of the paper -/
variable {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ}
/-- The heat that several parts exchange together. -/
def HeatExchange.sum {n : ℕ} (Q : Fin n → HeatExchange) : HeatExchange where
  heatIn := ∑ k, (Q k).heatIn
  heatOut := ∑ k, (Q k).heatOut
  finite_in := have := fun k => (Q k).finite_in; inferInstance
  finite_out := have := fun k => (Q k).finite_out; inferInstance
/-- The heat that a device of several bodies takes in from outside: through the outer surfaces, at the temperature of the surface, and through the supply inside, at the temperature of the place where it is supplied. -/
def CompositeDevice.exchangeHeat (D : CompositeDevice mat Tmin Tmax τ) : HeatExchange :=
  HeatExchange.sum fun i : Fin 2 => HeatExchange.sum fun k : Fin D.N =>
    if i = 0 then HeatExchange.ofDensity (surfaceMeasure (D.Ω k) τ) (fun y => (D.body k).Tb y.1 y.2) (fun y => D.outer k y.1 y.2) (D.integrable_outer k)
    else HeatExchange.ofDensity (bodyMeasure (D.Ω k) τ) (fun y => (D.body k).T y.1 y.2) (fun y => D.supply k y.1 y.2) (D.integrable_supply k)
/-- The heat that a device of moving bodies takes in from outside: through the outer surfaces and through the supply inside. -/
def MovingDevice.exchangeHeat (D : MovingDevice mat Tmin Tmax τ) : HeatExchange :=
  HeatExchange.sum fun i : Fin 2 => HeatExchange.sum fun k : Fin D.N =>
    if i = 0 then HeatExchange.ofDensity (surfaceMeasure ((D.body k).Ω 0) τ) (fun y => (D.body k).pull (D.body k).Tb y.1 y.2) (fun y => D.outer k y.1 y.2) (D.integrable_outer k)
    else HeatExchange.ofDensity (bodyMeasure ((D.body k).Ω 0) τ) (fun y => (D.body k).pull (D.body k).T y.1 y.2) (fun y => D.supply k y.1 y.2) (D.integrable_supply k)
/-- The heat that a device can exchange. "Every device of the paper" in the comments below means these. `Q` is the heat that enters and leaves
* a smooth device whose pieces touch (with the formula of Gauss and Green for each piece, `IsOutwardNormal`), or
* a weak periodic state, or
* a device of several bodies with interfaces, heat supplied inside, friction and exchange of heat at a distance, if one of the cases (a), (b), (c) of Lemma 9 holds at almost every place and time of the interfaces, or
* a device of moving bodies with the same additions, under the same condition for the contacts, or
* a cascade of the converse, with its side connections and its resistor, for a list as in Lemma 5,
or `Q` accounts for the net heat of a smooth device with side connections. The paper counts the net heat at each temperature. So `net` says: if `Q` is the heat of a device, every `Q'` with the same difference of `heatIn` and `heatOut` at the
temperatures of `[Tmin, Tmax]` accounts for this device too. All materials are entries of the list. -/
inductive DeviceExchange (mat : ι → ℝ → Coeffs 3) (Tmin Tmax : ℝ) : HeatExchange → Prop
  | joined {τ : ℝ} (hτ : 0 < τ) (D : JoinedDevice mat Tmin Tmax τ) (Q : HeatExchange) (hQ : D.IsExchange Q) : DeviceExchange mat Tmin Tmax Q
  | sideConnected {τ : ℝ} (hτ : 0 < τ) (s : SmoothDevice mat Tmin Tmax τ) (Q : HeatExchange) (hQ : s.Exchanges Q) : DeviceExchange mat Tmin Tmax Q
  | weak {τ : ℝ} {Ω : Set Space} (s : WeakPeriodicState mat Tmin Tmax τ Ω) : DeviceExchange mat Tmin Tmax s.exchange
  | composite {τ : ℝ} (D : CompositeDevice mat Tmin Tmax τ)
      (hcase : ∀ p, ∀ᵐ y ∂(area.restrict (D.Γ p)).prod (volume.restrict (Ioc 0 τ)), InterfaceCase mat Tmin Tmax (D.interfaceState p y.1 y.2)) :
      DeviceExchange mat Tmin Tmax D.exchangeHeat
  | moving {τ : ℝ} (D : MovingDevice mat Tmin Tmax τ)
      (hcase : ∀ p, ∀ᵐ y ∂(surfaceMeasure ((D.body (D.side1 p)).Ω 0) τ).restrict (D.Γ p), InterfaceCase mat Tmin Tmax (D.contactState p y.1 y.2)) :
      DeviceExchange mat Tmin Tmax D.exchangeHeat
  | cascade [Finite ι] {c0 : ℝ} (h : LipschitzList mat Tmin Tmax c0) (c : Cascade mat) (hc : ∀ p, c.t p ∈ Icc Tmin Tmax) : DeviceExchange mat Tmin Tmax (HeatExchange.ofReservoirs c.t c.R)
  | net {Q : HeatExchange} (hQ : DeviceExchange mat Tmin Tmax Q) (Q' : HeatExchange) (hrange : Q'.heatIn (Icc Tmin Tmax)ᶜ = 0 ∧ Q'.heatOut (Icc Tmin Tmax)ᶜ = 0)
      (hnet : ∀ A : Set ℝ, MeasurableSet A → Q'.heatIn.real A - Q'.heatOut.real A = Q.heatIn.real A - Q.heatOut.real A) : DeviceExchange mat Tmin Tmax Q'
end Bodies

/-! ### Cascades of one couple (Proposition 1) -/
section Couples
variable {ι : Type*} {mat : ι → ℝ → Coeffs 3}
/-- A list of isotropic materials with the numbers `ρ`, `S`, `κ` as functions of the temperature, for which the same two entries `m0` and `n0` with different Seebeck coefficients attain the figure of merit of the best couple at all temperatures of `[Tc, Th]`. -/
structure BestCouple (mat : ι → ℝ → Coeffs 3) (Tc Th : ℝ) (m0 n0 : ι) where
  rho : ι → ℝ → ℝ
  S : ι → ℝ → ℝ
  kappa : ι → ℝ → ℝ
  isotropic : ∀ m, ∀ T ∈ Icc Tc Th, mat m T = Coeffs.isotropic 3 T (rho m T) (S m T) (kappa m T)
  ne : ∀ T ∈ Icc Tc Th, S m0 T ≠ S n0 T
  best : ∀ T ∈ Icc Tc Th, ∀ m n, (S m T - S n T) ^ 2 / (√(rho m T * kappa m T) + √(rho n T * kappa n T)) ^ 2 ≤
    (S m0 T - S n0 T) ^ 2 / (√(rho m0 T * kappa m0 T) + √(rho n0 T * kappa n0 T)) ^ 2
/-- The cascade consists of `k` stages with the plates `t`, each stage is a couple of straight legs of the materials `m0` and `n0`, there is no resistor, and only the hottest and the coldest plate have reservoirs. -/
structure Cascade.IsCoupleCascade (c : Cascade mat) (k : ℕ) (t : ℕ → ℝ) (m0 n0 : ι) : Prop where
  steps : c.N = k
  plates : ∀ p, c.t p = t p
  couples : ∀ i, ∃ s ∈ c.stage i, s.IsCouple ∧ ∃ h : s.n = 2, (s.block (Fin.cast h.symm 0)).m = m0 ∧ (s.block (Fin.cast h.symm 1)).m = n0
  no_resistor : c.resistor = 0
  reservoirs : ∀ p, p ≠ 0 → p ≠ Fin.last c.N → c.R p = 0
/-- Equal steps of the temperature. -/
def equalSteps (Tc Th : ℝ) (k : ℕ) (p : ℕ) : ℝ := Tc + p * ((Th - Tc) / k)
/-- Equal steps of the logarithm of the temperature. -/
def equalLogSteps (Tc Th : ℝ) (k : ℕ) (p : ℕ) : ℝ := Tc * Real.exp (p * (Real.log (Th / Tc) / k))
end Couples

/-! ### Section 3: the materials -/
section Materials
variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι] {d : ℕ}
/-- **Lemma 1.** For a compact list that is not empty, whose coefficients are continuous in the entry and the temperature together and obey the second law with positive definite symmetric parts of `ρ` and `κ`, at the temperatures of a compact interval of positive
numbers: the admissible ratios are exactly the numbers from `a(T)` to `b(T)`, with `0 ≤ a ≤ 1 ≤ b ≤ ∞`, the functions `a` and `b` are measurable, and for every bounded measurable `r` between them the number `λ` can be chosen as a bounded measurable function of the
temperature. -/
theorem lemma_1 {mat : ι → ℝ → Coeffs d} {Tmin Tmax : ℝ} (h : CompactList mat Tmin Tmax) :
    (∀ T ∈ Icc Tmin Tmax, (∀ r : ℝ, AdmissibleRatio mat T r ↔ aLow mat T ≤ r ∧ ENNReal.ofReal r ≤ bHigh mat T) ∧ 0 ≤ aLow mat T ∧ aLow mat T ≤ 1 ∧ 1 ≤ bHigh mat T) ∧
      (Measurable ((Icc Tmin Tmax).restrict (aLow mat)) ∧ Measurable ((Icc Tmin Tmax).restrict (bHigh mat))) ∧
      ∀ r : ℝ → ℝ, RatioFunction mat Tmin Tmax r →
        ∃ lam : ℝ → ℝ, Measurable lam ∧ (∃ C : ℝ, ∀ T, |lam T| ≤ C) ∧ ∀ T ∈ Icc Tmin Tmax, Admissible mat T (r T) (lam T) := by sorry
/-- **Lemma 2** (no magnetic field), for a list as in Lemma 1 with 3 × 3 matrices. If `ρ` and `κ` are symmetric and `Π = T Sᵀ` for all entries, the minimum in the definition of `zT` is attained, `a = (√(1+zT) - 1) / (√(1+zT) + 1)` and `b = 1/a`, with `1/0 = ∞`. If all
entries are isotropic, `z` is the figure of merit of the best couple. -/
theorem lemma_2 {mat : ι → ℝ → Coeffs 3} {Tmin Tmax T : ℝ} (h : CompactList mat Tmin Tmax) (hT : T ∈ Icc Tmin Tmax) :
    ((∀ m, (mat m T).NoField T) → (∃ sigma : ℝ, IsLeast (range (meritAt mat T)) (meritAt mat T sigma) ∧ meritAt mat T sigma = zT mat T) ∧ 0 ≤ zT mat T ∧
      aLow mat T = (√(1 + zT mat T) - 1) / (√(1 + zT mat T) + 1) ∧ bHigh mat T = (ENNReal.ofReal (aLow mat T))⁻¹) ∧
    ∀ rho S kappa : ι → ℝ, (∀ m, mat m T = Coeffs.isotropic 3 T (rho m) (S m) (kappa m)) →
      IsGreatest (range fun p : ι × ι => T * ((S p.1 - S p.2) ^ 2 / (√(rho p.1 * kappa p.1) + √(rho p.2 * kappa p.2)) ^ 2)) (zT mat T) := by sorry
/-- **Lemma 3** (reversal of the field), for lists as in Lemma 1 with 3 × 3 matrices, in the fields `B` and `-B`. If the Onsager-Casimir relations hold for all entries in both fields, then `b(B) = 1 / a(-B)`, with `1/0 = ∞`. -/
theorem lemma_3 {mat : (Fin 3 → ℝ) → ι → ℝ → Coeffs 3} {Tmin Tmax T : ℝ} (B : Fin 3 → ℝ) (h : CompactList (mat B) Tmin Tmax) (h' : CompactList (mat (-B)) Tmin Tmax) (hT : T ∈ Icc Tmin Tmax)
    (hrho : ∀ m, (mat (-B) m T).rho = (mat B m T).rhoᵀ) (hkappa : ∀ m, (mat (-B) m T).kappa = (mat B m T).kappaᵀ)
    (hPi : ∀ m, (mat B m T).Pi = T • (mat (-B) m T).Sᵀ) (hPi' : ∀ m, (mat (-B) m T).Pi = T • (mat B m T).Sᵀ) :
    bHigh (mat B) T = (ENNReal.ofReal (aLow (mat (-B)) T))⁻¹ := by sorry
end Materials
/-- **Lemma 4** (Seebeck and Nernst effect together), for planar entries that obey the second law, with `ρ, κ > 0`, and `T > 0`. With `x = (S - σ)² T / (ρ κ)` and `y = N² T / (ρ κ)`, the second law requires `y ≤ 1`. A ratio `r ≥ 0` is admissible if and only if there is
a `σ` with `(r-1)² x + (r+1)² y ≤ 4 r` for all entries. For one entry and a fixed `σ`, that is for given numbers `x, y ≥ 0`, `y ≤ 1` and `x + y > 0`, the smallest and the largest `r` with this inequality are `(√(1+x) - √(1-y)) / (√(1+x) + √(1-y))` and its reciprocal.
They bound the ratios that this `σ` allows, in general not all admissible ratios. -/
theorem lemma_4 {ι : Type*} {T : ℝ} (hT : 0 < T) (rho hall S N kappa leduc : ι → ℝ) (h : ∀ m, (planar T (rho m) (hall m) (S m) (N m) (kappa m) (leduc m)).IsPhysical T) :
    (∀ m, N m ^ 2 * T / (rho m * kappa m) ≤ 1) ∧
    (∀ r : ℝ, 0 ≤ r → (AdmissibleRatio (fun m _ => planar T (rho m) (hall m) (S m) (N m) (kappa m) (leduc m)) T r ↔
      ∃ sigma : ℝ, ∀ m, (r - 1) ^ 2 * ((S m - sigma) ^ 2 * T / (rho m * kappa m)) + (r + 1) ^ 2 * (N m ^ 2 * T / (rho m * kappa m)) ≤ 4 * r)) ∧
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → y ≤ 1 → 0 < x + y →
      IsLeast {r : ℝ | (r - 1) ^ 2 * x + (r + 1) ^ 2 * y ≤ 4 * r} ((√(1 + x) - √(1 - y)) / (√(1 + x) + √(1 - y))) ∧
        IsGreatest {r : ℝ | (r - 1) ^ 2 * x + (r + 1) ^ 2 * y ≤ 4 * r} ((√(1 + x) - √(1 - y)) / (√(1 + x) + √(1 - y)))⁻¹ := by sorry

/-! ### Sections 4 and 5: the law and the limits -/
section Law
variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι] {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ}
/-- **Theorem 1** (the law), for a list as in Lemma 1 and every smooth device with side connections and a period `τ > 0`: `∫ w_r dμ ≤ 0` for every bounded measurable `r` that is between `a` and `b` at every temperature that occurs in the device, and the loss formula
holds with every bounded measurable choice of the numbers `λ(T)` that are admissible with `r(T)` at these temperatures. Such a choice exists by Lemma 1. The formula of Gauss and Green for each piece is a condition (`IsOutwardNormal`). -/
theorem theorem_1_side_connected (h : CompactList mat Tmin Tmax) (hτ : 0 < τ) (s : SmoothDevice mat Tmin Tmax τ) {Q : HeatExchange} (hQ : s.Exchanges Q) {r : ℝ → ℝ} (hr : Measurable r)
    (hrb : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |r T| ≤ C) (hab : ∀ T ∈ s.temperatures, aLow mat T ≤ r T ∧ ENNReal.ofReal (r T) ≤ bHigh mat T) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) :
    Q.weighted (wr r T0) ≤ 0 ∧ ∀ lam : ℝ → ℝ, Measurable lam → (∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |lam T| ≤ C) → (∀ T ∈ s.temperatures, Admissible mat T (r T) (lam T)) →
      Q.weighted (wr r T0) = -∫ t in (0 : ℝ)..τ, ∑ k, ∫ x in s.Ω k, s.loss r lam T0 k x t := by sorry
/-- **Theorem 1** (the law), for a list as in Lemma 1 and every smooth device whose pieces touch, with a period `τ > 0`: `∫ w_r dμ ≤ 0` for every bounded measurable `r` that is between `a` and `b` at every temperature that occurs in the device, and the loss formula
holds with every bounded measurable choice of the numbers `λ(T)` that are admissible with `r(T)` at these temperatures. The formula of Gauss and Green for each piece is a condition (`IsOutwardNormal`). -/
theorem theorem_1 (h : CompactList mat Tmin Tmax) (hτ : 0 < τ) (D : JoinedDevice mat Tmin Tmax τ) {Q : HeatExchange} (hQ : D.IsExchange Q) {r : ℝ → ℝ} (hr : Measurable r)
    (hrb : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |r T| ≤ C) (hab : ∀ T ∈ D.temperatures, aLow mat T ≤ r T ∧ ENNReal.ofReal (r T) ≤ bHigh mat T) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) :
    Q.weighted (wr r T0) ≤ 0 ∧ ∀ lam : ℝ → ℝ, Measurable lam → (∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |lam T| ≤ C) → (∀ T ∈ D.temperatures, Admissible mat T (r T) (lam T)) →
      Q.weighted (wr r T0) = -∫ t in (0 : ℝ)..τ, ∑ k, ∫ x in D.Ω k, D.loss r lam T0 k x t := by sorry
/-- **The law** holds for a list as in Lemma 1 and the heat that any device of the paper exchanges: those of Theorems 1 and 3, Lemma 9 and Proposition 2, and the cascades of Theorem 2. `DeviceExchange` names them with their conditions, for smooth devices also the formula of Gauss and Green for each piece. -/
theorem law_for_devices (h : CompactList mat Tmin Tmax) {Q : HeatExchange} (hQ : DeviceExchange mat Tmin Tmax Q) : Q.ObeysLaw mat Tmin Tmax := by sorry
/-- **Corollary 1** (generator), for a list as in Lemma 1, every device of the paper and `Tc ≤ Th` in the interval. If heat enters only where the surface is at most at `Th` and leaves only where it is at least at `Tc`, the work is at most `1 - exp(-∫ a dT / T)`, from
`Tc` to `Th`, times all the heat that enters. -/
theorem corollary_1 (h : CompactList mat Tmin Tmax) {Q : HeatExchange} (hQ : DeviceExchange mat Tmin Tmax Q) {Tc Th : ℝ} (hTc : Tc ∈ Icc Tmin Tmax) (hTh : Th ∈ Icc Tmin Tmax)
    (hle : Tc ≤ Th) (hin : Q.heatIn (Ioi Th) = 0) (hout : Q.heatOut (Iio Tc) = 0) : Q.work ≤ (1 - Real.exp (-intLow mat Tc Th)) * Q.totalIn := by sorry
/-- **Corollary 2** (refrigerator and heat pump), for a list as in Lemma 1, every device of the paper, `Tc ≤ Th` in the interval, and `b` bounded on `[Tc, Th]`. If heat enters only at temperatures of at most `Tc` and leaves only at temperatures of at least `Th`, the
work supplied, `-Q.work`, is at least `exp(B) - 1` times all the heat that enters, and at least `1 - exp(-B)` times all the heat that leaves, `B = ∫ b dT / T` from `Tc` to `Th`. -/
theorem corollary_2 (h : CompactList mat Tmin Tmax) {Q : HeatExchange} (hQ : DeviceExchange mat Tmin Tmax Q) {Tc Th : ℝ} (hTc : Tc ∈ Icc Tmin Tmax) (hTh : Th ∈ Icc Tmin Tmax)
    (hle : Tc ≤ Th) (hb : HighBounded mat (Icc Tc Th)) (hin : Q.heatIn (Ioi Tc) = 0) (hout : Q.heatOut (Iio Th) = 0) :
    Q.totalIn * (Real.exp (intHigh mat Tc Th) - 1) ≤ -Q.work ∧ Q.totalOut * (1 - Real.exp (-intHigh mat Tc Th)) ≤ -Q.work := by sorry
/-- **Corollary 3** (cooling with heat alone), for a list as in Lemma 1, every device of the paper and `Tc < T0 < Th`. The device takes `Qh > 0` from a reservoir at `Th` and `Qc` from one at `Tc` and gives all of it to the surroundings at `T0`. Then `Qc / Qh ≤ (1 -
exp(-A)) / (exp(B) - 1)`, `A = ∫ a dT / T` from `T0` to `Th` and `B = ∫ b dT / T` from `Tc` to `T0`. If `B` is infinite, no cooling is possible. -/
theorem corollary_3 (h : CompactList mat Tmin Tmax) {Tc T0 Th Qc Qh : ℝ} (hTc : Tc ∈ Icc Tmin Tmax) (hTh : Th ∈ Icc Tmin Tmax) (h1 : Tc < T0) (h2 : T0 < Th) (hQh : 0 < Qh)
    (hQ : DeviceExchange mat Tmin Tmax (HeatExchange.ofReservoirs ![Th, Tc, T0] ![Qh, Qc, -(Qh + Qc)])) :
    (∫⁻ s in Icc Tc T0, bHigh mat s / ENNReal.ofReal s ≠ ⊤ →
      Qc / Qh ≤ (1 - Real.exp (-intLow mat T0 Th)) / (Real.exp (∫⁻ s in Icc Tc T0, bHigh mat s / ENNReal.ofReal s).toReal - 1)) ∧
    (∫⁻ s in Icc Tc T0, bHigh mat s / ENNReal.ofReal s = ⊤ → Qc ≤ 0) := by sorry
/-- **Corollary 4** (work from a cooling stream), for a list as in Lemma 1, every device of the paper, `T0 ≤ Th` and an integrable heat capacity `C ≥ 0`. `π` says how the heat of the stream enters the device: `π (A ×ˢ B)` is the heat that the stream gives off at its own
temperatures in `A` through surfaces with temperatures in `B`. Its first marginal is `C(ϑ) dϑ` on `[T0, Th]`, its second one is all the heat that the device takes in, and the surface is nowhere hotter than the stream. The device gives off heat only at temperatures of at
least `T0`. Then the work is at most `∫ C(ϑ) (1 - exp(-∫ a dT / T)) dϑ`, the inner integral from `T0` to `ϑ`. -/
theorem corollary_4 (h : CompactList mat Tmin Tmax) {Q : HeatExchange} (hQ : DeviceExchange mat Tmin Tmax Q) {T0 Th : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) (hTh : Th ∈ Icc Tmin Tmax) (hle : T0 ≤ Th) {C : ℝ → ℝ}
    (hC : IntegrableOn C (Icc T0 Th)) (hC0 : ∀ ϑ ∈ Icc T0 Th, 0 ≤ C ϑ) (π : Measure (ℝ × ℝ)) (hπ1 : π.map Prod.fst = (volume.restrict (Icc T0 Th)).withDensity fun ϑ => ENNReal.ofReal (C ϑ))
    (hπ2 : π.map Prod.snd = Q.heatIn) (hcold : ∀ᵐ p ∂π, p.2 ≤ p.1) (hout : Q.heatOut (Iio T0) = 0) : Q.work ≤ ∫ ϑ in T0..Th, C ϑ * (1 - Real.exp (-intLow mat T0 ϑ)) := by sorry
end Law

/-! ### Section 6: the converse -/
section Regular
variable {ι : Type*} [Finite ι] [Nonempty ι] {d : ℕ} [NeZero d] {mat : ι → ℝ → Coeffs d} {Tmin Tmax c0 : ℝ}
/-- **Lemma 5**, for a finite list that is not empty, with matrices of a size `d ≥ 1`, Lipschitz coefficients and the second law in the strict form. Part (i), for bounded `b`: `a < 1 < b`, `|λ| ≤ C (1 + r)`, and `a` and `b` are Lipschitz. Part (ii), for bounded `b`: if
an admissible pair at `T` is moved towards `(1, 0)` by a share `s` with `L |T - T'| / c₀ ≤ s ≤ 1`, it is admissible at `T'`. If `b` is not bounded, `a < 1 < b`, the bound for `λ`, the Lipschitz property of `a`, and (ii) for all pairs with `r ≤ 1` remain true. -/
theorem lemma_5 (h : LipschitzList mat Tmin Tmax c0) :
    (HighBounded mat (Icc Tmin Tmax) →
      ((∀ T ∈ Icc Tmin Tmax, aLow mat T < 1 ∧ 1 < bHigh mat T) ∧ (∃ C : ℝ, 0 < C ∧ ∀ T ∈ Icc Tmin Tmax, ∀ p ∈ admissiblePairs mat T, |p.2| ≤ C * (1 + p.1)) ∧
        ∃ K : ℝ, ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax, |aLow mat T - aLow mat T'| ≤ K * |T - T'| ∧ |(bHigh mat T).toReal - (bHigh mat T').toReal| ≤ K * |T - T'|) ∧
      ∃ L : ℝ, 0 < L ∧ ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax, ∀ p ∈ admissiblePairs mat T,
        ∀ s : ℝ, L * |T - T'| / c0 ≤ s → s ≤ 1 → ((1 - s) * p.1 + s * 1, (1 - s) * p.2 + s * 0) ∈ admissiblePairs mat T') ∧
    (∀ T ∈ Icc Tmin Tmax, aLow mat T < 1 ∧ 1 < bHigh mat T) ∧ (∃ C : ℝ, 0 < C ∧ ∀ T ∈ Icc Tmin Tmax, ∀ p ∈ admissiblePairs mat T, |p.2| ≤ C * (1 + p.1)) ∧
      (∃ K : ℝ, ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax, |aLow mat T - aLow mat T'| ≤ K * |T - T'|) ∧
      ∃ L : ℝ, 0 < L ∧ ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax, ∀ p ∈ admissiblePairs mat T, p.1 ≤ 1 →
        ∀ s : ℝ, L * |T - T'| / c0 ≤ s → s ≤ 1 → ((1 - s) * p.1 + s * 1, (1 - s) * p.2 + s * 0) ∈ admissiblePairs mat T' := by sorry
end Regular
section Flow
variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι] {d : ℕ}
/-- **Lemma 6**, for a list as in Lemma 1, bounded `b` and increasing temperatures `T_i`. Let all the work be taken out that the law allows. Then the flow `G_1` at the coldest reservoir, with its own heat added, is the largest value of `∑ w_r(T_i) / w_r(T_1) Q_i` over
all bounded measurable `r` between `a` and `b`. (The reservoirs `1, …, N` of the paper are `0, …, n` here, so `T_1` is `T 0` and `G_1` is `flowG mat T Q n 0`.) -/
theorem lemma_6 {mat : ι → ℝ → Coeffs d} {Tmin Tmax : ℝ} (h : CompactList mat Tmin Tmax) (hb : HighBounded mat (Icc Tmin Tmax)) (n : ℕ) (T Q : ℕ → ℝ) (hT : ∀ i ≤ n, T i ∈ Icc Tmin Tmax)
    (hmono : ∀ i < n, T i < T (i + 1)) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) :
    IsGreatest {x : ℝ | ∃ r : ℝ → ℝ, RatioFunction mat Tmin Tmax r ∧ x = ∑ i ∈ Finset.range (n + 1), wr r T0 (T i) / wr r T0 (T 0) * Q i} (flowG mat T Q n 0) := by sorry
end Flow
section Converse
variable {ι : Type*} [Finite ι] [Nonempty ι] {mat : ι → ℝ → Coeffs 3} {Tmin Tmax c0 : ℝ}
/-- **Lemma 7** (one stage), for a list as in Lemma 5, bounded `b`, every small enough difference `δ > 0` of temperature and every `F ≠ 0`: a stage takes the heat `F` from the hot plate, gives a heat `F' ≤ Φ(F) + C δ² |F|` with `|F'| ≤ (1 + C δ²) |F|` to the cold plate,
and nothing flows out through the sides in sum at any height. For isotropic materials the stage is a couple of two straight legs with insulated sides. -/
theorem lemma_7 (h : LipschitzList mat Tmin Tmax c0) (hb : HighBounded mat (Icc Tmin Tmax)) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax, 0 < T - T' → T - T' ≤ δ0 → ∀ F : ℝ, F ≠ 0 →
      ∃ s : Stage mat T T', s.heatTop = F ∧ s.heatBottom ≤ Phi mat T T' F + C * (T - T') ^ 2 * |F| ∧ |s.heatBottom| ≤ (1 + C * (T - T') ^ 2) * |F| ∧
        (∀ i z, (s.block i).sideFlux (s.block i).q z = 0 ∧ (s.block i).sideFlux (s.block i).J z = 0) ∧ (IsotropicOn mat (Icc Tmin Tmax) → s.IsCouple) := by sorry
/-- **Theorem 2** (the converse), for a finite list with Lipschitz coefficients and the second law in the strict form, bounded `b`, and increasing temperatures `T i`. If the heats `Q i` satisfy all inequalities of the law strictly, a cascade of finitely many stages with
a resistor at the coldest reservoir takes exactly the heat `Q i` from the reservoir at `T i`, for every `i`, and gives out the work `∑ Q i`. For isotropic materials without a magnetic field every stage is a couple of two straight legs with insulated sides. -/
theorem theorem_2 (h : LipschitzList mat Tmin Tmax c0) (hb : HighBounded mat (Icc Tmin Tmax)) (n : ℕ) (T Q : ℕ → ℝ) (hT : ∀ i ≤ n, T i ∈ Icc Tmin Tmax) (hmono : ∀ i < n, T i < T (i + 1))
    {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) (hlaw : ∀ r : ℝ → ℝ, RatioFunction mat Tmin Tmax r → ∑ i ∈ Finset.range (n + 1), wr r T0 (T i) * Q i < 0) :
    ∃ c : Cascade mat, c.Takes n T Q ∧ c.work = ∑ i ∈ Finset.range (n + 1), Q i ∧ (IsotropicOn mat (Icc Tmin Tmax) → c.IsCouples) := by sorry
/-- **The law for cascades**, for a list as in Lemma 5. Every cascade with temperatures in the interval obeys the law, and its work is the sum of the heats that it takes. So the law holds for the devices of the converse too. -/
theorem law_for_cascades (h : LipschitzList mat Tmin Tmax c0) (c : Cascade mat) (hc : ∀ p, c.t p ∈ Icc Tmin Tmax) :
    (HeatExchange.ofReservoirs c.t c.R).ObeysLaw mat Tmin Tmax ∧ (HeatExchange.ofReservoirs c.t c.R).work = c.work := by sorry
/-- **Theorem 2 for isotropic materials without a magnetic field**, with the conditions of the abstract: the list is finite, `ρ > 0`, `S` and `κ > 0` are Lipschitz functions of the temperature, and at no temperature are all Seebeck coefficients equal. All temperatures
lie in `[Tmin, Tmax]` with `Tmin > 0`, and those of the reservoirs increase. If the heats satisfy all inequalities of the law strictly, a cascade of couples with straight legs and insulated sides takes exactly these heats. -/
theorem theorem_2_isotropic (hpos : 0 < Tmin) (hle : Tmin ≤ Tmax) {rho S kappa : ι → ℝ → ℝ} (hiso : ∀ m, ∀ T ∈ Icc Tmin Tmax, mat m T = Coeffs.isotropic 3 T (rho m T) (S m T) (kappa m T))
    (hp : ∀ m, ∀ T ∈ Icc Tmin Tmax, 0 < rho m T ∧ 0 < kappa m T) {K : ℝ} (hK : ∀ m, ∀ T ∈ Icc Tmin Tmax, ∀ T' ∈ Icc Tmin Tmax,
      |rho m T - rho m T'| ≤ K * |T - T'| ∧ |S m T - S m T'| ≤ K * |T - T'| ∧ |kappa m T - kappa m T'| ≤ K * |T - T'|) (hS : ∀ T ∈ Icc Tmin Tmax, ∃ m n, S m T ≠ S n T)
    (n : ℕ) (T Q : ℕ → ℝ) (hT : ∀ i ≤ n, T i ∈ Icc Tmin Tmax) (hmono : ∀ i < n, T i < T (i + 1)) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax)
    (hlaw : ∀ r : ℝ → ℝ, RatioFunction mat Tmin Tmax r → ∑ i ∈ Finset.range (n + 1), wr r T0 (T i) * Q i < 0) :
    ∃ c : Cascade mat, c.Takes n T Q ∧ c.work = ∑ i ∈ Finset.range (n + 1), Q i ∧ c.IsCouples := by sorry
/-- **Corollary 5** (the limits are exact), generators, for a list as in Lemma 5: with the heat `1` from `Th` the work comes as close to the limit of Corollary 1 as one likes. No bound for `b` is needed. -/
theorem corollary_5_generator {Tc Th : ℝ} (h : LipschitzList mat Tc Th c0) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Cascade mat, c.Takes 1 (fun i => if i = 0 then Tc else Th) (fun i => if i = 0 then -(Real.exp (-intLow mat Tc Th) + ε) else 1) ∧
      c.work = 1 - Real.exp (-intLow mat Tc Th) - ε ∧ (IsotropicOn mat (Icc Tc Th) → c.IsCouples) := by sorry
/-- **Corollary 5**, refrigerators, for a list as in Lemma 5 and `b` bounded on `[Tc, Th]`: to take the heat `1` from `Tc` the work supplied comes as close to the limit of Corollary 2 as one likes. -/
theorem corollary_5_refrigerator {Tc Th : ℝ} (h : LipschitzList mat Tc Th c0) (hb : HighBounded mat (Icc Tc Th)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Cascade mat, c.Takes 1 (fun i => if i = 0 then Tc else Th) (fun i => if i = 0 then 1 else -(Real.exp (intHigh mat Tc Th) + ε)) ∧
      -c.work = Real.exp (intHigh mat Tc Th) - 1 + ε ∧ (IsotropicOn mat (Icc Tc Th) → c.IsCouples) := by sorry
/-- **Corollary 5**, heat pumps, for a list as in Lemma 5 and `b` bounded on `[Tc, Th]`: to give the heat `1` to `Th` the work supplied comes as close to the limit of Corollary 2 as one likes. -/
theorem corollary_5_heat_pump {Tc Th : ℝ} (h : LipschitzList mat Tc Th c0) (hb : HighBounded mat (Icc Tc Th)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : Cascade mat) (Qc : ℝ), 0 < Qc ∧ c.Takes 1 (fun i => if i = 0 then Tc else Th) (fun i => if i = 0 then Qc else -1) ∧
      -c.work < 1 - Real.exp (-intHigh mat Tc Th) + ε ∧ (IsotropicOn mat (Icc Tc Th) → c.IsCouples) := by sorry
/-- **Corollary 5**, coolers driven by heat, for a list as in Lemma 5, `Tc < T0 < Th` and `b` bounded on `[Tc, T0]`: for `Qh > 0`, every `Qc > 0` with a ratio `Qc / Qh` below the limit of Corollary 3 is reached without net work, and if the limit is zero, a cascade
without net work and without a resistor attains it with `Qc = 0`. -/
theorem corollary_5_heat_driven {Tc T0 Th : ℝ} (h1 : Tc < T0) (h2 : T0 < Th) (h : LipschitzList mat Tc Th c0) (hb : HighBounded mat (Icc Tc T0)) {Qh : ℝ} (hQh : 0 < Qh) :
    (∀ Qc : ℝ, 0 < Qc → Qc / Qh < (1 - Real.exp (-intLow mat T0 Th)) / (Real.exp (intHigh mat Tc T0) - 1) →
      ∃ c : Cascade mat, c.Takes 2 (fun i => if i = 0 then Tc else if i = 1 then T0 else Th) (fun i => if i = 0 then Qc else if i = 1 then -(Qh + Qc) else Qh) ∧
        c.work = 0 ∧ (IsotropicOn mat (Icc Tc Th) → c.IsCouples)) ∧
    (intLow mat T0 Th = 0 → ∃ c : Cascade mat, c.Takes 1 (fun i => if i = 0 then T0 else Th) (fun i => if i = 0 then -Qh else Qh) ∧ c.work = 0 ∧ c.resistor = 0 ∧
      (IsotropicOn mat (Icc T0 Th) → c.IsCouples)) := by sorry
/-- **Corollary 5**, streams, for a list as in Lemma 5 and an integrable heat capacity `C ≥ 0`: the stream gives the heat of each step of its cooling, from `ϑ (j+1)` to `ϑ j`, to a plate at `ϑ j`, and the device gives the heat `out` to the surroundings at `T0`. The work
comes as close to the limit of Corollary 4 as one likes. No bound for `b` is needed. -/
theorem corollary_5_stream {T0 Th : ℝ} (h : LipschitzList mat T0 Th c0) {C : ℝ → ℝ} (hC : IntervalIntegrable C volume T0 Th) (hC0 : ∀ T ∈ Icc T0 Th, 0 ≤ C T) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (ϑ : ℕ → ℝ) (out : ℝ) (c : Cascade mat), ϑ 0 = T0 ∧ ϑ n = Th ∧ (∀ i < n, ϑ i < ϑ (i + 1)) ∧ 0 ≤ out ∧
      c.Takes n ϑ (fun j => (if j < n then ∫ T in ϑ j..ϑ (j + 1), C T else 0) - if j = 0 then out else 0) ∧
      (∫ T in T0..Th, C T * (1 - Real.exp (-intLow mat T0 T))) - ε < c.work ∧ (IsotropicOn mat (Icc T0 Th) → c.IsCouples) := by sorry
end Converse
/-- **Proposition 1**, for a list as in Lemma 5, bounded `b` and `Tc < Th`. If the entries are isotropic and the same two entries with different Seebeck coefficients attain the figure of merit of the best couple at all temperatures, cascades of `k` couples of them, with
equal steps of `T` or of `ln T` and `k` large enough, reach the upper bound of Corollary 1 for the work of generators with the heat `1` from `Th`, and the lower bound of Corollary 2 for the work of coolers that take the heat `1` from `Tc`, up to `C / k²`, and do not
pass them. -/
theorem proposition_1 {ι : Type*} [Finite ι] [Nonempty ι] {mat : ι → ℝ → Coeffs 3} {Tc Th c0 : ℝ} (hlt : Tc < Th) (h : LipschitzList mat Tc Th c0) (hb : HighBounded mat (Icc Tc Th)) {m0 n0 : ι}
    (hc : BestCouple mat Tc Th m0 n0) :
    ∃ (C : ℝ) (k0 : ℕ), ∀ k ≥ k0, ∀ t : ℕ → ℝ, (t = equalSteps Tc Th k ∨ t = equalLogSteps Tc Th k) →
      (∃ c : Cascade mat, c.IsCoupleCascade k t m0 n0 ∧ c.R (Fin.last c.N) = 1 ∧ 1 - Real.exp (-intLow mat Tc Th) - C / k ^ 2 ≤ c.work ∧ c.work ≤ 1 - Real.exp (-intLow mat Tc Th)) ∧
      ∃ c : Cascade mat, c.IsCoupleCascade k t m0 n0 ∧ c.R 0 = 1 ∧ Real.exp (intHigh mat Tc Th) - 1 ≤ -c.work ∧ -c.work ≤ Real.exp (intHigh mat Tc Th) - 1 + C / k ^ 2 := by sorry

/-! ### Appendix A: weak states, interfaces and extensions -/
section Weak
variable {ι : Type*} {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ}
/-- **Theorem 3.** If `r ≥ 0` and `λ` are bounded measurable functions such that `(r(T), λ(T))` is admissible at every temperature of a compact interval of positive numbers, every weak periodic state with temperatures in this interval satisfies the loss formula, and
therefore the law, for every reference temperature `T0` in the interval. -/
theorem theorem_3 {Ω : Set Space} (s : WeakPeriodicState mat Tmin Tmax τ Ω) (hpos : 0 < Tmin) {r lam : ℝ → ℝ} (hr : Measurable r) (hrb : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |r T| ≤ C)
    (hr0 : ∀ T ∈ Icc Tmin Tmax, 0 ≤ r T) (hlam : Measurable lam) (hlamb : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |lam T| ≤ C) (hadm : ∀ T ∈ Icc Tmin Tmax, Admissible mat T (r T) (lam T)) {T0 : ℝ}
    (hT0 : T0 ∈ Icc Tmin Tmax) :
    s.exchange.weighted (wr r T0) = -∫ p, s.loss r lam T0 p.1 p.2 ∂bodyMeasure Ω τ ∧ s.exchange.weighted (wr r T0) ≤ 0 := by sorry
end Weak
/-- **Lemma 8** (chain rule), in a bounded open set `Ω`, for `T` in `H¹(Ω)` with values in `[Tmin, Tmax]`, `Tmin ≤ Tmax`. If `Ψ` is Lipschitz on `[Tmin, Tmax]`, and `ψ` is a bounded measurable function with `Ψ' = ψ` almost everywhere there, then `Ψ(T)` is in `H¹` with
the gradient `ψ(T) ∇T`. The gradient of `T` vanishes almost everywhere where the values of `T` lie in a null set. -/
theorem lemma_8 {Ω : Set Space} {Tmin Tmax : ℝ} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hle : Tmin ≤ Tmax) {T : Space → ℝ} {G : Space → Vec} (h : MemH1 Ω T G)
    (hT : ∀ᵐ x ∂volume.restrict Ω, T x ∈ Icc Tmin Tmax) :
    (∀ (Ψ ψ : ℝ → ℝ) (K : NNReal) (C : ℝ), LipschitzOnWith K Ψ (Icc Tmin Tmax) → Measurable ψ → (∀ s ∈ Icc Tmin Tmax, |ψ s| ≤ C) →
      (∀ᵐ s ∂volume.restrict (Icc Tmin Tmax), HasDerivAt Ψ (ψ s) s) → MemH1 Ω (fun x => Ψ (T x)) (fun x => ψ (T x) • G x)) ∧
    ∀ N : Set ℝ, volume N = 0 → ∀ᵐ x ∂volume.restrict Ω, T x ∈ N → G x = 0 := by sorry
section Interfaces
variable {ι : Type*} {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ}
/-- **Lemma 9** (interfaces), for bounded measurable functions `r ≥ 0` and `λ` that are admissible at every temperature of a compact interval of positive numbers, in which all temperatures lie, also `T0` and those at the interfaces. The loss formula of a device of
several bodies has an additional term for the interfaces (and, for the devices of Proposition 2, one for friction and one for the exchange of heat at a distance), and the bracket of the interface term is not negative in each of the cases (a), (b) and (c). -/
theorem lemma_9 (hpos : 0 < Tmin) {r lam : ℝ → ℝ} (hr : Measurable r) (hrb : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |r T| ≤ C) (hr0 : ∀ T ∈ Icc Tmin Tmax, 0 ≤ r T) (hlam : Measurable lam)
    (hlamb : ∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |lam T| ≤ C) (hadm : ∀ T ∈ Icc Tmin Tmax, Admissible mat T (r T) (lam T)) {T0 : ℝ} (hT0 : T0 ∈ Icc Tmin Tmax) :
    (∀ D : CompositeDevice mat Tmin Tmax τ, D.exchangeHeat.weighted (wr r T0) = -(∑ k, ∫ y, (D.body k).loss r lam T0 y.1 y.2 ∂bodyMeasure (D.Ω k) τ) -
      (∑ p, ∫ y, (D.interfaceState p y.1 y.2).bracket r lam T0 ∂(area.restrict (D.Γ p)).prod (volume.restrict (Ioc 0 τ))) -
      (∑ k, ∫ y, wr r T0 ((D.body k).T y.1 y.2) * D.friction k y.1 y.2 ∂bodyMeasure (D.Ω k) τ) -
      ∫ y, (wr r T0 (D.temperature y.2) - wr r T0 (D.temperature y.1)) ∂D.exchange) ∧
    ∀ s : InterfaceState, s.T1 ∈ Icc Tmin Tmax → s.T2 ∈ Icc Tmin Tmax → InterfaceCase mat Tmin Tmax s → 0 ≤ s.bracket r lam T0 := by sorry
end Interfaces
section Extensions
variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι] {mat : ι → ℝ → Coeffs 3} {Tmin Tmax τ : ℝ}
/-- **Proposition 2, parts (a), (b), (c) and (e)**, for bodies at rest, a list as in Lemma 1, every bounded measurable `r` between `a` and `b`, and interfaces at which one of the cases of Lemma 9 holds at almost every place and time: the law remains true if the
materials change with time (`entry` depends on the time), if heat is supplied inside (it counts at the temperature of its place), if heat is exchanged at a distance from hotter to colder places, and if work is turned into heat by friction, inside or at the interfaces.
-/
theorem proposition_2 (h : CompactList mat Tmin Tmax) (D : CompositeDevice mat Tmin Tmax τ)
    (hcase : ∀ p, ∀ᵐ y ∂(area.restrict (D.Γ p)).prod (volume.restrict (Ioc 0 τ)), InterfaceCase mat Tmin Tmax (D.interfaceState p y.1 y.2)) {r : ℝ → ℝ} (hr : RatioFunction mat Tmin Tmax r) {T0 : ℝ}
    (hT0 : T0 ∈ Icc Tmin Tmax) : D.exchangeHeat.weighted (wr r T0) ≤ 0 := by sorry
/-- **Proposition 2 with all its parts (a) to (e) together**, under the same conditions: the bodies also move without a change of volume, each with a bounded velocity that is Lipschitz in space, turn, slide on each other, touch and separate. The law remains true, and
the loss formula holds for every bounded measurable `λ`, with one term for the contacts, one for friction, and one for the exchange of heat at a distance. -/
theorem proposition_2_motion (h : CompactList mat Tmin Tmax) (D : MovingDevice mat Tmin Tmax τ)
    (hcase : ∀ p, ∀ᵐ y ∂(surfaceMeasure ((D.body (D.side1 p)).Ω 0) τ).restrict (D.Γ p), InterfaceCase mat Tmin Tmax (D.contactState p y.1 y.2)) {r : ℝ → ℝ} (hr : RatioFunction mat Tmin Tmax r) {T0 : ℝ}
    (hT0 : T0 ∈ Icc Tmin Tmax) :
    D.exchangeHeat.weighted (wr r T0) ≤ 0 ∧ ∀ lam : ℝ → ℝ, Measurable lam → (∃ C : ℝ, ∀ T ∈ Icc Tmin Tmax, |lam T| ≤ C) →
      D.exchangeHeat.weighted (wr r T0) = -(∑ k, ∫ y, D.loss r lam T0 k y.1 y.2 ∂bodyMeasure ((D.body k).Ω 0) τ) -
        (∑ p, ∫ y in D.Γ p, (D.contactState p y.1 y.2).bracket r lam T0 ∂surfaceMeasure ((D.body (D.side1 p)).Ω 0) τ) -
        (∑ k, ∫ y, wr r T0 ((D.body k).pull (D.body k).T y.1 y.2) * D.friction k y.1 y.2 ∂bodyMeasure ((D.body k).Ω 0) τ) -
        ∫ y, (wr r T0 (D.temperature y.2) - wr r T0 (D.temperature y.1)) ∂D.exchange := by sorry
end Extensions
end MaterialSecondLaw
