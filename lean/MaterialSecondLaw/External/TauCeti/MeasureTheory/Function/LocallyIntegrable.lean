/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti.git at 040e460d13a5, module TauCeti.MeasureTheory.Function.LocallyIntegrable. Shortened: declarations that are not needed here are left out. One word of the comment below is changed.
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Separation.Regular

/-!
# Local integrability

Local integrability on an open set is equivalent to local integrability on every open subdomain
whose closure is compact and contained in the original set. This form is useful when a proof can be
localized to relatively compact subdomains.

For a right-translation-invariant measure on an additive group with continuous addition,
local integrability is preserved by translating a function onto any set whose translate stays
inside the original domain.

A function locally integrable on a null-measurable set `s`, vanishing almost everywhere on `s` off
a null-measurable compact `K ⊆ s`, is integrable on the whole space after extension by zero. This
is the step that turns a local hypothesis plus compact support into a global one. Both sets are
asked to be null-measurable explicitly because nothing here ties the topology on `X` to its
measurable space -- there is no `OpensMeasurableSpace` or `BorelSpace` assumption, so neither
compactness nor closedness of `K` carries any measurability with it. (Absent a separation property
`K` need not even be closed, but that is the lesser obstacle.)

Pairing a locally integrable function with a fixed vector in an inner product space gives a
locally integrable scalar function, as Mathlib records for `Integrable` and `MemLp`.

A function continuous on a compact set is bounded there, so for a measure finite on compact sets
it lies in every `Lᵖ` on each measurable subset of that compact set.

## Main declarations

* `MeasureTheory.LocallyIntegrableOn.comp_add_right_of_mapsTo`: translation onto a smaller set
  preserves local integrability.
* `TauCeti.locallyIntegrableOn_iff_forall_isCompact_closure`: characterization by relatively
  compact open subdomains.
* `MeasureTheory.LocallyIntegrableOn.indicator_of_isClosed`: local integrability of relative
  zero extension when the support avoids the added boundary.
* `MeasureTheory.LocallyIntegrableOn.integrable_indicator_of_isCompact`: integrability of the
  extension by zero of a locally integrable function supported in a null-measurable compact subset.
* `MeasureTheory.LocallyIntegrable.inner_const`: pairing with a fixed vector preserves local
  integrability.
* `ContinuousOn.memLp_restrict_of_subset_isCompact`: a function continuous on a compact set is in
  every `Lᵖ` on its measurable subsets.

## Attribution

The characterization uses Mathlib's `exists_open_between_and_isCompact_closure`
to find relatively compact open neighborhoods of individual points. Extension by zero rests on
Mathlib's `LocallyIntegrableOn.integrableOn_compact_subset`, which gives integrability on the
compact support.
-/

public section

open MeasureTheory Set TopologicalSpace

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}

section RelativelyCompactSubdomains

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
  [LocallyCompactSpace X] [RegularSpace X] {f : X → ε} {Ω : Opens X}

/-- A function is locally integrable on an open set exactly when it is locally integrable on every
open subdomain with compact closure contained in that set. -/
theorem locallyIntegrableOn_iff_forall_isCompact_closure :
    LocallyIntegrableOn f Ω μ ↔
      ∀ V : Opens X, IsCompact (closure (V : Set X)) → closure (V : Set X) ⊆ Ω →
        LocallyIntegrableOn f V μ := by
  constructor
  · intro hf V _ hV
    exact hf.mono_set (subset_closure.trans hV)
  · intro h x hx
    obtain ⟨V, hVo, hxV, hVΩ, hVc⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton Ω.isOpen
        (singleton_subset_iff.mpr hx)
    have hf := h ⟨V, hVo⟩ hVc hVΩ x (hxV (mem_singleton x))
    simp only [Opens.coe_mk, hVo.nhdsWithin_eq (hxV (mem_singleton x))] at hf
    exact hf.filter_mono nhdsWithin_le_nhds

end RelativelyCompactSubdomains

end TauCeti


