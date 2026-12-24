/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Defs.Main
public import MaterialSecondLaw.Proofs.BlockExistsAlg

/-! # The coefficients of a thin block are bounded and Lipschitz, uniformly (helper for `exists_block`) -/

@[expose] public section

noncomputable section

open Matrix Set

namespace MaterialSecondLaw

variable {ι : Type*} [Finite ι] {mat : ι → ℝ → Coeffs 3} {Tmin Tmax c0 : ℝ}

namespace BlockExists

/-- The data of a block: material, upper temperature, current density and frame. -/
structure Par (ι : Type*) (Tmin Tmax R : ℝ) where
  m : ι
  T : ℝ
  j : Fin 3 → ℝ
  e : Fin 3 → ℝ
  u : Fin 3 → ℝ
  v : Fin 3 → ℝ
  hT : T ∈ Icc Tmin Tmax
  frame : Frame e u v
  hj : j ⬝ᵥ j ≤ R

/-- Exchange of `u` and `v`. -/
def Par.swap {R : ℝ} (p : Par ι Tmin Tmax R) : Par ι Tmin Tmax R := { p with u := p.v, v := p.u, frame := p.frame.swap }

/-- The constant component of the field along `u`. -/
def Par.eps {R : ℝ} (mat : ι → ℝ → Coeffs 3) (p : Par ι Tmin Tmax R) : ℝ :=
  fm (mat p.m (cl Tmin Tmax p.T)).rho p.u p.j - fm (mat p.m (cl Tmin Tmax p.T)).S p.u p.e

/-- The coefficients of the material of `p`. -/
def Par.co {R : ℝ} (mat : ι → ℝ → Coeffs 3) (p : Par ι Tmin Tmax R) (x : ℝ) : Coeffs 3 := mat p.m (cl Tmin Tmax x)

/-- A family of vectors with uniformly bounded components. -/
def VB {R : ℝ} (a : Par ι Tmin Tmax R → Fin 3 → ℝ) : Prop := ∀ p i, |a p i| ≤ |R| + 2

omit [Finite ι] in
lemma vb_e {R : ℝ} : VB (fun p : Par ι Tmin Tmax R => p.e) := fun p i =>
  (abs_comp_le p.frame.1.le i).trans (by linarith [abs_nonneg R])

omit [Finite ι] in
lemma vb_u {R : ℝ} : VB (fun p : Par ι Tmin Tmax R => p.u) := fun p i =>
  (abs_comp_le p.frame.2.1.le i).trans (by linarith [abs_nonneg R])

omit [Finite ι] in
lemma vb_v {R : ℝ} : VB (fun p : Par ι Tmin Tmax R => p.v) := fun p i =>
  (abs_comp_le p.frame.2.2.1.le i).trans (by linarith [abs_nonneg R])

omit [Finite ι] in
lemma vb_j {R : ℝ} : VB (fun p : Par ι Tmin Tmax R => p.j) := fun p i =>
  (abs_comp_le p.hj i).trans (by linarith [le_abs_self R])

lemma ub_rho (h : LipschitzList mat Tmin Tmax c0) {R : ℝ} {a b : Par ι Tmin Tmax R → Fin 3 → ℝ} (ha : VB a) (hb : VB b) :
    UB (fun p x => fm (p.co mat x).rho (a p) (b p)) := by
  obtain ⟨K, hK⟩ := h.lip
  exact UB.fm (A := fun m x => (mat m x).rho) h.le (fun m T hT T' hT' i j => (hK m T hT T' hT' i j).1) (fun p : Par ι Tmin Tmax R => p.m) ha hb

lemma ub_S (h : LipschitzList mat Tmin Tmax c0) {R : ℝ} {a b : Par ι Tmin Tmax R → Fin 3 → ℝ} (ha : VB a) (hb : VB b) :
    UB (fun p x => fm (p.co mat x).S (a p) (b p)) := by
  obtain ⟨K, hK⟩ := h.lip
  exact UB.fm (A := fun m x => (mat m x).S) h.le (fun m T hT T' hT' i j => (hK m T hT T' hT' i j).2.1) (fun p : Par ι Tmin Tmax R => p.m) ha hb

lemma ub_Pi (h : LipschitzList mat Tmin Tmax c0) {R : ℝ} {a b : Par ι Tmin Tmax R → Fin 3 → ℝ} (ha : VB a) (hb : VB b) :
    UB (fun p x => fm (p.co mat x).Pi (a p) (b p)) := by
  obtain ⟨K, hK⟩ := h.lip
  exact UB.fm (A := fun m x => (mat m x).Pi) h.le (fun m T hT T' hT' i j => (hK m T hT T' hT' i j).2.2.1) (fun p : Par ι Tmin Tmax R => p.m) ha hb

lemma ub_kappa (h : LipschitzList mat Tmin Tmax c0) {R : ℝ} {a b : Par ι Tmin Tmax R → Fin 3 → ℝ} (ha : VB a) (hb : VB b) :
    UB (fun p x => fm (p.co mat x).kappa (a p) (b p)) := by
  obtain ⟨K, hK⟩ := h.lip
  exact UB.fm (A := fun m x => (mat m x).kappa) h.le (fun m T hT T' hT' i j => (hK m T hT T' hT' i j).2.2.2) (fun p : Par ι Tmin Tmax R => p.m) ha hb

omit [Finite ι] in
lemma ub_c (R : ℝ) : UB (fun (p : Par ι Tmin Tmax R) (_ : ℝ) => p.j ⬝ᵥ p.e) := by
  have e : (fun (p : Par ι Tmin Tmax R) (_ : ℝ) => p.j ⬝ᵥ p.e) = fun p _ => ∑ i, p.j i * p.e i := rfl
  rw [e]
  exact UB.sum _ fun i => (UB.const fun p => vb_j p i).mul (UB.const fun p => vb_e p i)

lemma ub_eps (h : LipschitzList mat Tmin Tmax c0) (R : ℝ) : UB (fun (p : Par ι Tmin Tmax R) (_ : ℝ) => p.eps mat) :=
  ((ub_rho h vb_u vb_j).eval fun p => p.T).sub ((ub_S h vb_u vb_e).eval fun p => p.T)

lemma ub_eps' (h : LipschitzList mat Tmin Tmax c0) (R : ℝ) : UB (fun (p : Par ι Tmin Tmax R) (_ : ℝ) => p.swap.eps mat) :=
  (ub_eps h R).reindex Par.swap

lemma ub_det (h : LipschitzList mat Tmin Tmax c0) (R : ℝ) : UB (fun (p : Par ι Tmin Tmax R) x => (det2 (p.co mat x) p.u p.v)⁻¹) := by
  have h1 : UB (fun (p : Par ι Tmin Tmax R) x => det2 (p.co mat x) p.u p.v) := by
    unfold det2
    exact ((ub_rho h vb_u vb_u).mul (ub_rho h vb_v vb_v)).sub ((ub_rho h vb_u vb_v).mul (ub_rho h vb_v vb_u))
  exact h1.inv (pow_pos h.c0_pos 2) fun p x => det2_ge h.c0_pos (h.strict p.m _ (cl_mem h.le x)) p.frame

lemma ub_k0 (h : LipschitzList mat Tmin Tmax c0) (R : ℝ) :
    UB (fun (p : Par ι Tmin Tmax R) x => k0 (p.co mat x) p.e p.u p.v (p.j ⬝ᵥ p.e) (p.eps mat) (p.swap.eps mat)) := by
  have h1 := ((ub_eps h R).sub ((ub_rho h vb_u vb_e).mul (ub_c R)))
  have h2 := ((ub_eps' h R).sub ((ub_rho h vb_v vb_e).mul (ub_c R)))
  have h3 := ((ub_rho h vb_v vb_v).mul h1).sub ((ub_rho h vb_u vb_v).mul h2)
  exact (ub_det h R).mul h3

lemma ub_k1 (h : LipschitzList mat Tmin Tmax c0) (R : ℝ) :
    UB (fun (p : Par ι Tmin Tmax R) x => k1 (p.co mat x) p.e p.u p.v) := by
  have h3 := ((ub_rho h vb_v vb_v).mul (ub_S h (R := R) vb_u vb_e)).sub ((ub_rho h vb_u vb_v).mul (ub_S h vb_v vb_e))
  exact (ub_det h R).mul h3

lemma ub_k0' (h : LipschitzList mat Tmin Tmax c0) (R : ℝ) :
    UB (fun (p : Par ι Tmin Tmax R) x => k0 (p.co mat x) p.e p.v p.u (p.j ⬝ᵥ p.e) (p.swap.eps mat) (p.eps mat)) :=
  (ub_k0 h R).reindex Par.swap

lemma ub_k1' (h : LipschitzList mat Tmin Tmax c0) (R : ℝ) :
    UB (fun (p : Par ι Tmin Tmax R) x => k1 (p.co mat x) p.e p.v p.u) := (ub_k1 h R).reindex Par.swap

lemma ub_alp (h : LipschitzList mat Tmin Tmax c0) (R : ℝ) :
    UB (fun (p : Par ι Tmin Tmax R) x => alp (p.co mat x) p.e p.u p.v (p.j ⬝ᵥ p.e) (p.eps mat) (p.swap.eps mat)) := by
  have h1 := (ub_c R).mul (ub_Pi h (R := R) vb_e vb_e)
  have h2 := (ub_k0 h R).mul (ub_Pi h vb_e vb_u)
  have h3 := (ub_k0' h R).mul (ub_Pi h vb_e vb_v)
  exact (h1.add h2).add h3

lemma ub_bet (h : LipschitzList mat Tmin Tmax c0) (R : ℝ) :
    UB (fun (p : Par ι Tmin Tmax R) x => bet (p.co mat x) p.e p.u p.v) := by
  have h2 := (ub_k1 h R).mul (ub_Pi h vb_e vb_u)
  have h3 := (ub_k1' h R).mul (ub_Pi h vb_e vb_v)
  exact ((ub_kappa h vb_e vb_e).add h2).add h3

lemma ub_ga0 (h : LipschitzList mat Tmin Tmax c0) (R : ℝ) :
    UB (fun (p : Par ι Tmin Tmax R) x => ga0 (p.co mat x) p.e p.u p.v (p.j ⬝ᵥ p.e) (p.eps mat) (p.swap.eps mat)) := by
  have h1 := (ub_c R).mul (ub_rho h (R := R) vb_e vb_e)
  have h2 := (ub_k0 h R).mul (ub_rho h vb_e vb_u)
  have h3 := (ub_k0' h R).mul (ub_rho h vb_e vb_v)
  have h4 := (ub_c R).mul ((h1.add h2).add h3)
  exact (h4.add ((ub_k0 h R).mul (ub_eps h R))).add ((ub_k0' h R).mul (ub_eps' h R))

lemma ub_ga1 (h : LipschitzList mat Tmin Tmax c0) (R : ℝ) :
    UB (fun (p : Par ι Tmin Tmax R) x => ga1 (p.co mat x) p.e p.u p.v (p.j ⬝ᵥ p.e) (p.eps mat) (p.swap.eps mat)) := by
  have h2 := (ub_k1 h R).mul (ub_rho h vb_e vb_u)
  have h3 := (ub_k1' h R).mul (ub_rho h vb_e vb_v)
  have h4 := (ub_c R).mul ((h2.add h3).sub (ub_S h vb_e vb_e))
  exact (h4.add ((ub_k1 h R).mul (ub_eps h R))).add ((ub_k1' h R).mul (ub_eps' h R))

omit [Finite ι] in
/-- At the upper temperature and the gradient `1` the current density is `j`. -/
lemma start_u (h : LipschitzList mat Tmin Tmax c0) {R : ℝ} (p : Par ι Tmin Tmax R) :
    k0 (p.co mat p.T) p.e p.u p.v (p.j ⬝ᵥ p.e) (p.eps mat) (p.swap.eps mat) + 1 * k1 (p.co mat p.T) p.e p.u p.v = p.j ⬝ᵥ p.u := by
  have hd : det2 (p.co mat p.T) p.u p.v ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (pow_pos h.c0_pos 2) (det2_ge h.c0_pos (h.strict p.m _ (cl_mem h.le p.T)) p.frame))
  have hj : ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) a, fm A a p.j = (p.j ⬝ᵥ p.e) * fm A a p.e + (p.j ⬝ᵥ p.u) * fm A a p.u + (p.j ⬝ᵥ p.v) * fm A a p.v := by
    intro A a
    rw [← fm_vec, ← p.frame.expand]
  refine unique_u hd _ (p.j ⬝ᵥ p.u) (p.j ⬝ᵥ p.v) 1 _ _ ?_ ?_
  · unfold Par.eps
    rw [hj]
    unfold Par.co
    ring
  · unfold Par.eps
    change fm (mat p.m (cl Tmin Tmax p.T)).rho p.v p.j - fm (mat p.m (cl Tmin Tmax p.T)).S p.v p.e = _
    rw [hj]
    unfold Par.co
    ring

end BlockExists

end MaterialSecondLaw
