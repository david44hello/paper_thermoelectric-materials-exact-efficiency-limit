/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti.git at 040e460d13a5, module TauCeti.MeasureTheory.Function.Lp.ExtendByZero. Shortened: declarations that are not needed here are left out.
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Extension by zero between restricted `Lᵖ` spaces

An `Lᵖ` function on a measurable set `s` extends by zero to any larger set `t ⊇ s`, and the
extension has the *same* `Lᵖ` norm, because the added region contributes nothing.  This file
bundles that extension as a linear isometry

`TauCeti.extendByZeroLpₗᵢ 𝕜 μ hs hst : Lp F p (μ.restrict s) →ₗᵢ[𝕜] Lp F p (μ.restrict t)`,

together with the almost-everywhere description of its values, `TauCeti.coeFn_extendByZeroLpₗᵢ`.

The one point that needs care is that `Lᵖ` elements are equivalence classes: `s.indicator ⇑f`
depends on the chosen representative `⇑f`, which is only pinned down `μ.restrict s`-almost
everywhere, whereas the answer must be pinned down `μ.restrict t`-almost everywhere.  Mathlib's
`MeasureTheory.ae_eq_restrict_iff_indicator_ae_eq` reconciles the two: an identity holding
`μ.restrict s`-almost everywhere survives multiplication by the indicator of `s` as an identity
against `μ`, hence against every restriction of `μ`.

## Main declarations

* `TauCeti.extendByZeroLpₗᵢ`: extension by zero as a linear isometry.
* `TauCeti.coeFn_extendByZeroLpₗᵢ` and `TauCeti.coeFn_extendByZeroLpₗᵢ_restrict`: the values of
  the extension, on `t` and back on `s`.
* `TauCeti.ae_extendByZeroLpₗᵢ_eq_of_mem` and `TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem`:
  the same values, split pointwise into the cases `x ∈ s` and `x ∉ s`.
* `TauCeti.extendByZeroLpₗᵢ_self` and `TauCeti.extendByZeroLpₗᵢ_extendByZeroLpₗᵢ`: extending
  along `s ⊆ s` is the identity, and extending twice is extending once.
* `TauCeti.extendByZeroLpₗᵢ_eq_of_ae_eq` and `TauCeti.coeFn_extendByZeroLpₗᵢ_comp`: the two ways
  an extension is recognised in practice — from a representative that already vanishes off `s`,
  and through pointwise postcomposition by a map fixing `0`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set

open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {F : Type*} [NormedAddCommGroup F] (𝕜 : Type*)
  [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F] {p : ℝ≥0∞} {μ : Measure α} {s t : Set α}

variable (μ) in
/-- Extension by zero as a linear map; `TauCeti.extendByZeroLpₗᵢ` upgrades it to an isometry. -/
private def extendByZeroLpₗ (hs : MeasurableSet s) :
    Lp F p (μ.restrict s) →ₗ[𝕜] Lp F p (μ.restrict t) where
  toFun f := (((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp f)).mono_measure
    Measure.restrict_le_self).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _
      (ae_restrict_of_ae (((ae_eq_restrict_iff_indicator_ae_eq hs).mp
        (Lp.coeFn_add f g)).trans (.of_eq (indicator_add' s _ _))))
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _
      (ae_restrict_of_ae (((ae_eq_restrict_iff_indicator_ae_eq hs).mp
        (Lp.coeFn_smul c f)).trans (.of_eq (indicator_const_smul s c _))))

variable (μ) in
/-- **Extension by zero as a linear isometry** `Lᵖ(s) → Lᵖ(t)` for a measurable `s ⊆ t`: a
function on `s` is regarded as a function on the larger set `t` by declaring it zero on `t \ s`.

It is an isometry, not merely a bounded map, because the enlarged region contributes nothing to
the `Lᵖ` norm; in particular the extension is injective, so `Lᵖ(s)` really does sit inside
`Lᵖ(t)`. -/
def extendByZeroLpₗᵢ [Fact (1 ≤ p)] (hs : MeasurableSet s) (hst : s ⊆ t) :
    Lp F p (μ.restrict s) →ₗᵢ[𝕜] Lp F p (μ.restrict t) where
  toLinearMap := extendByZeroLpₗ 𝕜 μ hs
  norm_map' f := by
    -- `Lp.norm_toLp` is stated for the unbundled `MemLp.toLp`; expose that implementation of
    -- `extendByZeroLpₗ`, which the bundled `toLinearMap` field hides.
    change ‖(extendByZeroLpₗ 𝕜 μ hs f)‖ = ‖f‖
    dsimp [extendByZeroLpₗ]
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
      Measure.restrict_restrict_of_subset hst, ← Lp.norm_def]

/-- **The extension by zero is the indicator of the original representative.** -/
theorem coeFn_extendByZeroLpₗᵢ [Fact (1 ≤ p)] (hs : MeasurableSet s) (hst : s ⊆ t)
    (f : Lp F p (μ.restrict s)) :
    (extendByZeroLpₗᵢ 𝕜 μ hs hst f : α → F) =ᵐ[μ.restrict t] s.indicator (f : α → F) :=
  MemLp.coeFn_toLp
    (((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp f)).mono_measure
      Measure.restrict_le_self)

end TauCeti
