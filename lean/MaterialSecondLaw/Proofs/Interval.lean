/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Authors: Dave Goel
-/
module

public import MaterialSecondLaw.Defs.Main

/-! # Lemma 1: the admissible ratios form an interval -/

@[expose] public section

noncomputable section

open Matrix Set

namespace MaterialSecondLaw

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι] {d : ℕ} {mat : ι → ℝ → Coeffs d} {Tmin Tmax : ℝ}

private lemma closed_forall {X I : Type*} [TopologicalSpace X] {B : Set X} (hB : IsClosed B)
    (f : I → X → ℝ) (hf : ∀ i, ContinuousOn (f i) B) : IsClosed {x | x ∈ B ∧ ∀ i, 0 ≤ f i x} := by
  have e : {x | x ∈ B ∧ ∀ i, 0 ≤ f i x} = B ∩ ⋂ i, (B ∩ f i ⁻¹' Ici 0) := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, mem_iInter.2 fun i => ⟨hx, h i⟩⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, fun i => (mem_iInter.1 h i).2⟩
  rw [e]
  exact hB.inter (isClosed_iInter fun i => (hf i).preimage_isClosed_of_isClosed hB isClosed_Ici)

private lemma cont_form (u v : Fin d → ℝ) :
    Continuous fun A : Matrix (Fin d) (Fin d) ℝ => (A *ᵥ u) ⬝ᵥ v :=
  (continuous_id.matrix_mulVec continuous_const).dotProduct continuous_const

private lemma cont_form' (u v : Fin d → ℝ) :
    Continuous fun A : Matrix (Fin d) (Fin d) ℝ => u ⬝ᵥ (A *ᵥ v) :=
  continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)

private lemma cont_qg (h : CompactList mat Tmin Tmax) (J g : Fin d → ℝ) :
    ContinuousOn (fun p : ι × ℝ => (mat p.1 p.2).q J g ⬝ᵥ g / p.2) (univ ×ˢ Icc Tmin Tmax) := by
  have h1 := (cont_form J g).comp_continuousOn h.cont_Pi
  have h2 := (cont_form g g).comp_continuousOn h.cont_kappa
  have h3 : ContinuousOn (fun p : ι × ℝ => (mat p.1 p.2).q J g ⬝ᵥ g) (univ ×ˢ Icc Tmin Tmax) := by
    refine (h1.add h2).congr fun p _ => ?_
    exact add_dotProduct _ _ _
  exact h3.div continuousOn_snd fun p hp => ne_of_gt (lt_of_lt_of_le h.pos hp.2.1)

private lemma cont_JE (h : CompactList mat Tmin Tmax) (J g : Fin d → ℝ) :
    ContinuousOn (fun p : ι × ℝ => J ⬝ᵥ (mat p.1 p.2).E J g) (univ ×ˢ Icc Tmin Tmax) := by
  have h1 := (cont_form' J J).comp_continuousOn h.cont_rho
  have h2 := (cont_form' J g).comp_continuousOn h.cont_S
  refine (h1.sub h2).congr fun p _ => ?_
  exact dotProduct_sub _ _ _

private lemma cont_slice (m : ι) :
    ContinuousOn (fun T : ℝ => (m, T)) (Icc Tmin Tmax) :=
  (Continuous.prodMk continuous_const continuous_id).continuousOn

private lemma cont_qg_T (h : CompactList mat Tmin Tmax) (m : ι) (J g : Fin d → ℝ) :
    ContinuousOn (fun T : ℝ => (mat m T).q J g ⬝ᵥ g / T) (Icc Tmin Tmax) := by
  have hs : MapsTo (fun T : ℝ => (m, T)) (Icc Tmin Tmax) ((univ : Set ι) ×ˢ Icc Tmin Tmax) :=
    fun T hT => ⟨mem_univ m, hT⟩
  have hc := (cont_qg h J g).comp (cont_slice (Tmin := Tmin) (Tmax := Tmax) m) hs
  simp only [Function.comp_def] at hc
  exact hc

private lemma cont_JE_T (h : CompactList mat Tmin Tmax) (m : ι) (J g : Fin d → ℝ) :
    ContinuousOn (fun T : ℝ => J ⬝ᵥ (mat m T).E J g) (Icc Tmin Tmax) := by
  have hs : MapsTo (fun T : ℝ => (m, T)) (Icc Tmin Tmax) ((univ : Set ι) ×ˢ Icc Tmin Tmax) :=
    fun T hT => ⟨mem_univ m, hT⟩
  have hc := (cont_JE h J g).comp (cont_slice (Tmin := Tmin) (Tmax := Tmax) m) hs
  simp only [Function.comp_def] at hc
  exact hc

private lemma bound_M (h : CompactList mat Tmin Tmax) (J g : Fin d → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ι, ∀ T ∈ Icc Tmin Tmax, ∀ r : ℝ, 0 ≤ r →
      (mat m T).M T r J g ≤ C * (1 + r) := by
  have hK : IsCompact ((univ : Set ι) ×ˢ Icc Tmin Tmax) := isCompact_univ.prod isCompact_Icc
  obtain ⟨C1, h1⟩ := hK.exists_bound_of_continuousOn (cont_qg h J g)
  obtain ⟨C2, h2⟩ := hK.exists_bound_of_continuousOn (cont_JE h J g)
  refine ⟨|C1| + |C2|, add_nonneg (abs_nonneg _) (abs_nonneg _), fun m T hT r hr => ?_⟩
  have a1 : (mat m T).q J g ⬝ᵥ g / T ≤ |C1| :=
    (le_abs_self _).trans ((h1 (m, T) ⟨mem_univ _, hT⟩).trans (le_abs_self _))
  have a2 : J ⬝ᵥ (mat m T).E J g ≤ |C2| :=
    (le_abs_self _).trans ((h2 (m, T) ⟨mem_univ _, hT⟩).trans (le_abs_self _))
  have a3 := mul_le_mul_of_nonneg_left a1 hr
  have a4 := mul_nonneg hr (abs_nonneg C2)
  have a5 := abs_nonneg C1
  unfold Coeffs.M
  have e : (|C1| + |C2|) * (1 + r) = |C1| + |C2| + r * |C1| + r * |C2| := by ring
  rw [e]
  linarith

/-- An admissible `r` has a number `λ` of size at most `C (1 + r)`. -/
private lemma bound_lam (h : CompactList mat Tmin Tmax) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ Icc Tmin Tmax, ∀ r l : ℝ, 0 ≤ r → Admissible mat T r l →
      ∃ l' : ℝ, |l'| ≤ C * (1 + r) ∧ Admissible mat T r l' := by
  rcases isEmpty_or_nonempty (Fin d) with hd | hne
  · refine ⟨0, le_refl 0, fun T _ r l _ hl => ⟨0, by simp, fun m J g => ?_⟩⟩
    have e : J ⬝ᵥ g = 0 := by simp [dotProduct]
    have := hl m J g
    rw [e, mul_zero] at this ⊢
    exact this
  · obtain ⟨i⟩ := hne
    obtain ⟨e, he⟩ : ∃ e : Fin d → ℝ, e ⬝ᵥ e = 1 := ⟨Pi.single i 1, by simp⟩
    have he' : (-e) ⬝ᵥ e = -1 := by rw [neg_dotProduct, he]
    obtain ⟨C1, h1, H1⟩ := bound_M h e e
    obtain ⟨C2, h2, H2⟩ := bound_M h (-e) e
    refine ⟨C1 + C2, add_nonneg h1 h2, fun T hT r l hr hl => ⟨l, ?_, hl⟩⟩
    have m : ι := Classical.arbitrary ι
    have b1 := H1 m T hT r hr
    have b2 := H2 m T hT r hr
    have c1 := hl m e e
    have c2 := hl m (-e) e
    rw [he] at c1
    rw [he'] at c2
    have d1 : 0 ≤ C1 * (1 + r) := mul_nonneg h1 (by linarith)
    have d2 : 0 ≤ C2 * (1 + r) := mul_nonneg h2 (by linarith)
    rw [add_mul]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The admissible triples `(T, r, λ)` in a box form a compact set. -/
private lemma compact_box (h : CompactList mat Tmin Tmax) (k L : ℝ) :
    IsCompact {p : ℝ × ℝ × ℝ | p ∈ Icc Tmin Tmax ×ˢ (Icc 0 k ×ˢ Icc (-L) L) ∧
      Admissible mat p.1 p.2.1 p.2.2} := by
  have hB : IsCompact (Icc Tmin Tmax ×ˢ (Icc (0 : ℝ) k ×ˢ Icc (-L) L)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hc := closed_forall hB.isClosed
    (fun (i : ι × (Fin d → ℝ) × (Fin d → ℝ)) (p : ℝ × ℝ × ℝ) =>
      p.2.1 * ((mat i.1 p.1).q i.2.1 i.2.2 ⬝ᵥ i.2.2 / p.1) + i.2.1 ⬝ᵥ (mat i.1 p.1).E i.2.1 i.2.2
        + p.2.2 * (i.2.1 ⬝ᵥ i.2.2)) (by
      rintro ⟨m, J, g⟩
      have c1 : ContinuousOn (fun p : ℝ × ℝ × ℝ => (mat m p.1).q J g ⬝ᵥ g / p.1)
          (Icc Tmin Tmax ×ˢ (Icc (0 : ℝ) k ×ˢ Icc (-L) L)) :=
        (cont_qg_T h m J g).comp continuousOn_fst (fun p hp => hp.1)
      have c2 : ContinuousOn (fun p : ℝ × ℝ × ℝ => J ⬝ᵥ (mat m p.1).E J g)
          (Icc Tmin Tmax ×ˢ (Icc (0 : ℝ) k ×ˢ Icc (-L) L)) :=
        (cont_JE_T h m J g).comp continuousOn_fst (fun p hp => hp.1)
      have c3 : Continuous fun p : ℝ × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
      have c4 : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 := continuous_snd.comp continuous_snd
      exact ((c3.continuousOn.mul c1).add c2).add (c4.continuousOn.mul continuousOn_const))
  refine hB.of_isClosed_subset ?_ (fun p hp => hp.1)
  convert hc using 1
  ext p
  constructor
  · rintro ⟨hp, H⟩
    exact ⟨hp, fun i => H i.1 i.2.1 i.2.2⟩
  · rintro ⟨hp, H⟩
    exact ⟨hp, fun m J g => H (m, J, g)⟩

/-- The pairs `(T, r)` with `r` admissible at `T` and `r ≤ k` form a compact set. -/
private lemma compact_pairs (h : CompactList mat Tmin Tmax) (k : ℝ) :
    IsCompact {q : ℝ × ℝ | q.1 ∈ Icc Tmin Tmax ∧ q.2 ≤ k ∧ AdmissibleRatio mat q.1 q.2} := by
  obtain ⟨C, hC, H⟩ := bound_lam h
  have hi := (compact_box h k (C * (1 + k))).image
    (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1))
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  convert hi using 1
  ext ⟨T, r⟩
  constructor
  · rintro ⟨hT, hr, h0, l, hl⟩
    obtain ⟨l', hl', ha⟩ := H T hT r l h0 hl
    have hle : C * (1 + r) ≤ C * (1 + k) :=
      mul_le_mul_of_nonneg_left (by simpa using hr) hC
    exact ⟨(T, r, l'), ⟨⟨hT, ⟨h0, hr⟩, abs_le.1 (hl'.trans hle)⟩, ha⟩, rfl⟩
  · rintro ⟨⟨T', r', l⟩, ⟨⟨hT, hr, _⟩, ha⟩, e⟩
    have e1 : T' = T := congrArg Prod.fst e
    have e2 : r' = r := congrArg Prod.snd e
    subst e1 e2
    exact ⟨hT, hr.2, hr.1, l, ha⟩

private lemma compact_ratios (h : CompactList mat Tmin Tmax) {T : ℝ} (hT : T ∈ Icc Tmin Tmax) (k : ℝ) :
    IsCompact {r : ℝ | r ≤ k ∧ AdmissibleRatio mat T r} := by
  have hc : IsClosed {q : ℝ × ℝ | q.1 = T} := isClosed_eq continuous_fst continuous_const
  have hi := ((compact_pairs h k).inter_right hc).image continuous_snd
  convert hi using 1
  ext r
  constructor
  · rintro ⟨hr, ha⟩
    exact ⟨(T, r), ⟨⟨hT, hr, ha⟩, rfl⟩, rfl⟩
  · rintro ⟨⟨T', r'⟩, ⟨⟨_, hr, ha⟩, e1⟩, e2⟩
    have e1' : T' = T := e1
    have e2' : r' = r := e2
    subst e1' e2'
    exact ⟨hr, ha⟩

private lemma ratio_between {T r1 r2 r : ℝ} (h1 : AdmissibleRatio mat T r1)
    (h2 : AdmissibleRatio mat T r2) (h1r : r1 ≤ r) (hr2 : r ≤ r2) : AdmissibleRatio mat T r := by
  refine ⟨h1.1.trans h1r, ?_⟩
  obtain ⟨_, l1, H1⟩ := h1
  obtain ⟨_, l2, H2⟩ := h2
  rcases eq_or_lt_of_le (h1r.trans hr2) with e | hlt
  · have : r = r1 := le_antisymm (by rw [e]; exact hr2) h1r
    exact ⟨l1, by rw [this]; exact H1⟩
  · have hpos : 0 < r2 - r1 := sub_pos.2 hlt
    obtain ⟨t, ht⟩ : ∃ t, t = (r - r1) / (r2 - r1) := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (sub_nonneg.2 h1r) hpos.le
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hpos]; linarith
    have hrt : r = r1 + t * (r2 - r1) := by
      rw [ht, div_mul_cancel₀ _ hpos.ne']; ring
    refine ⟨l1 + t * (l2 - l1), fun m J g => ?_⟩
    have a := add_nonneg (mul_nonneg (sub_nonneg.2 ht1) (H1 m J g)) (mul_nonneg ht0 (H2 m J g))
    unfold Coeffs.M at a ⊢
    rw [hrt]
    refine a.trans_eq ?_
    ring

private lemma one_admissible (h : CompactList mat Tmin Tmax) {T : ℝ} (hT : T ∈ Icc Tmin Tmax) :
    AdmissibleRatio mat T 1 := by
  refine ⟨zero_le_one, 0, fun m J g => ?_⟩
  have := (h.physical m T hT).second_law J g
  unfold Coeffs.M
  linarith

private lemma aLow_least (h : CompactList mat Tmin Tmax) {T : ℝ} (hT : T ∈ Icc Tmin Tmax) :
    IsLeast {r : ℝ | AdmissibleRatio mat T r} (aLow mat T) := by
  obtain ⟨a, ha, hmin⟩ := (compact_ratios h hT 1).exists_isLeast
    ⟨1, le_refl 1, one_admissible h hT⟩
  have hl : IsLeast {r : ℝ | AdmissibleRatio mat T r} a := by
    refine ⟨ha.2, fun r hr => ?_⟩
    rcases le_total r 1 with h1 | h1
    · exact hmin ⟨h1, hr⟩
    · exact ha.1.trans h1
  have e : aLow mat T = a := hl.csInf_eq
  rw [e]
  exact hl

private lemma le_bHigh {T r : ℝ} (hr : AdmissibleRatio mat T r) :
    ENNReal.ofReal r ≤ bHigh mat T :=
  le_iSup₂ (f := fun (r : ℝ) (_ : AdmissibleRatio mat T r) => ENNReal.ofReal r) r hr

private lemma admissible_of_le_bHigh (h : CompactList mat Tmin Tmax) {T : ℝ}
    (hT : T ∈ Icc Tmin Tmax) {r : ℝ} (h1 : 1 ≤ r) (hr : ENNReal.ofReal r ≤ bHigh mat T) :
    AdmissibleRatio mat T r := by
  by_contra hno
  have hlt : ∀ s, AdmissibleRatio mat T s → s < r := fun s hs => by
    by_contra hge
    exact hno (ratio_between (one_admissible h hT) hs h1 (not_lt.1 hge))
  obtain ⟨b, hb, hmax⟩ := (compact_ratios h hT r).exists_isGreatest
    ⟨1, h1, one_admissible h hT⟩
  have hle : bHigh mat T ≤ ENNReal.ofReal b := by
    unfold bHigh
    exact iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal (hmax ⟨(hlt s hs).le, hs⟩)
  have hbr : ENNReal.ofReal b < ENNReal.ofReal r :=
    (ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le zero_lt_one h1)).2 (hlt b hb.2)
  exact absurd (hr.trans hle) (not_le.2 hbr)

/-- The admissible ratios at one temperature are exactly the numbers between `a(T)` and `b(T)`, and `0 ≤ a(T) ≤ 1 ≤ b(T)`. -/
theorem prove_interval (h : CompactList mat Tmin Tmax) {T : ℝ} (hT : T ∈ Icc Tmin Tmax) :
    (∀ r : ℝ, AdmissibleRatio mat T r ↔ aLow mat T ≤ r ∧ ENNReal.ofReal r ≤ bHigh mat T) ∧
      0 ≤ aLow mat T ∧ aLow mat T ≤ 1 ∧ 1 ≤ bHigh mat T := by
  have ha := aLow_least h hT
  have ha1 : AdmissibleRatio mat T (aLow mat T) := ha.1
  have h1 := one_admissible h hT
  refine ⟨fun r => ⟨fun hr => ⟨ha.2 hr, le_bHigh hr⟩, fun hr => ?_⟩, ha1.1, ha.2 h1, ?_⟩
  · rcases le_total r 1 with hr1 | hr1
    · exact ratio_between ha1 h1 hr.1 hr1
    · exact admissible_of_le_bHigh h hT hr1 hr.2
  · have := le_bHigh h1
    rwa [ENNReal.ofReal_one] at this

private lemma meas_ge_bHigh (h : CompactList mat Tmin Tmax) (c : ℝ) :
    MeasurableSet {T : Icc Tmin Tmax | ENNReal.ofReal c ≤ bHigh mat T} := by
  rcases le_total c 1 with hc | hc
  · have e : {T : Icc Tmin Tmax | ENNReal.ofReal c ≤ bHigh mat T} = univ := by
      refine eq_univ_of_forall fun T => ?_
      have h1 := le_bHigh (one_admissible h T.2)
      exact (ENNReal.ofReal_le_ofReal hc).trans h1
    rw [e]
    exact MeasurableSet.univ
  · have hq : IsClosed {q : ℝ × ℝ | q.2 = c} := isClosed_eq continuous_snd continuous_const
    have hi := ((compact_pairs h c).inter_right hq).image continuous_fst
    have hm := (measurable_subtype_coe : Measurable (fun T : Icc Tmin Tmax => (T : ℝ)))
      hi.isClosed.measurableSet
    convert hm using 1
    ext T
    constructor
    · intro hT
      exact ⟨((T : ℝ), c), ⟨⟨T.2, le_refl c, admissible_of_le_bHigh h T.2 hc hT⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨T', r'⟩, ⟨⟨_, _, ha⟩, e1⟩, e2⟩
      have e1' : r' = c := e1
      have e2' : T' = (T : ℝ) := e2
      subst e1' e2'
      exact le_bHigh ha

/-- `a` and `b` are measurable functions of the temperature. -/
theorem prove_measurable_ab (h : CompactList mat Tmin Tmax) :
    Measurable (fun T : Icc Tmin Tmax => aLow mat T) ∧ Measurable (fun T : Icc Tmin Tmax => bHigh mat T) := by
  constructor
  · refine measurable_of_Iic fun c => ?_
    have hq : IsClosed {q : ℝ × ℝ | q.2 ≤ c} := isClosed_le continuous_snd continuous_const
    have hi := ((compact_pairs h 1).inter_right hq).image continuous_fst
    have hm := (measurable_subtype_coe : Measurable (fun T : Icc Tmin Tmax => (T : ℝ)))
      hi.isClosed.measurableSet
    convert hm using 1
    ext T
    have ha := aLow_least h T.2
    constructor
    · intro hT
      exact ⟨((T : ℝ), aLow mat T), ⟨⟨T.2, ha.2 (one_admissible h T.2), ha.1⟩, hT⟩, rfl⟩
    · rintro ⟨⟨T', r'⟩, ⟨⟨_, _, hr⟩, e1⟩, e2⟩
      have e1' : r' ≤ c := e1
      have e2' : T' = (T : ℝ) := e2
      rw [e2'] at hr
      exact (ha.2 hr).trans e1'
  · refine measurable_of_Ici fun x => ?_
    by_cases hx : x = ⊤
    · have e : (fun T : Icc Tmin Tmax => bHigh mat T) ⁻¹' Ici x =
          ⋂ n : ℕ, {T : Icc Tmin Tmax | ENNReal.ofReal (n : ℝ) ≤ bHigh mat T} := by
        ext T
        constructor
        · intro hT
          have hT' : x ≤ bHigh mat T := hT
          rw [hx] at hT'
          exact mem_iInter.2 fun n => le_top.trans hT'
        · intro hT
          change x ≤ bHigh mat T
          rw [hx]
          by_contra hne
          have hne' : bHigh mat T ≠ ⊤ := fun e0 => hne (le_of_eq e0.symm)
          obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne'
          have hle : ENNReal.ofReal (n : ℝ) ≤ bHigh mat T := mem_iInter.1 hT n
          rw [ENNReal.ofReal_natCast] at hle
          exact absurd hle (not_le.2 hn)
      rw [e]
      exact MeasurableSet.iInter fun n => meas_ge_bHigh h n
    · have e : (fun T : Icc Tmin Tmax => bHigh mat T) ⁻¹' Ici x =
          {T : Icc Tmin Tmax | ENNReal.ofReal x.toReal ≤ bHigh mat T} := by
        rw [ENNReal.ofReal_toReal hx]
        rfl
      rw [e]
      exact meas_ge_bHigh h _

/-- For a bounded measurable `r` between `a` and `b` the number `λ` can be chosen as a bounded measurable function. -/
theorem prove_measurable_lambda (h : CompactList mat Tmin Tmax) {r : ℝ → ℝ} (hr : RatioFunction mat Tmin Tmax r) :
    ∃ lam : ℝ → ℝ, Measurable lam ∧ (∃ C : ℝ, ∀ T, |lam T| ≤ C) ∧ ∀ T ∈ Icc Tmin Tmax, Admissible mat T (r T) (lam T) := by
  obtain ⟨C, hC, H⟩ := bound_lam h
  obtain ⟨C0, h0⟩ := hr.bounded
  obtain ⟨k, hk⟩ : ∃ k, k = |C0| := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; exact abs_nonneg _
  obtain ⟨L, hL⟩ : ∃ L, L = C * (1 + k) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; exact mul_nonneg hC (by linarith)
  obtain ⟨K, hKdef⟩ : ∃ K : Set (ℝ × ℝ × ℝ), K = {p : ℝ × ℝ × ℝ |
      p ∈ Icc Tmin Tmax ×ˢ (Icc 0 k ×ˢ Icc (-L) L) ∧ Admissible mat p.1 p.2.1 p.2.2} := ⟨_, rfl⟩
  have hK : IsCompact K := by
    rw [hKdef]
    exact compact_box h k L
  have hKT : ∀ T s l, (T, s, l) ∈ K →
      T ∈ Icc Tmin Tmax ∧ l ∈ Icc (-L) L ∧ Admissible mat T s l := by
    intro T s l hp
    rw [hKdef] at hp
    exact ⟨hp.1.1, hp.1.2.2, hp.2⟩
  have hne : ∀ T ∈ Icc Tmin Tmax, {l : ℝ | (T, r T, l) ∈ K}.Nonempty := by
    intro T hT
    have hrT := ((prove_interval h hT).1 (r T)).2 ⟨hr.low T hT, hr.high T hT⟩
    have hrk : r T ≤ k := by
      rw [hk]
      exact (le_abs_self _).trans ((h0 T hT).trans (le_abs_self _))
    obtain ⟨hr0, l, hl⟩ := hrT
    obtain ⟨l', hl', ha⟩ := H T hT (r T) l hr0 hl
    have hle : C * (1 + r T) ≤ L := by
      rw [hL]
      exact mul_le_mul_of_nonneg_left (by simpa using hrk) hC
    refine ⟨l', ?_⟩
    change (T, r T, l') ∈ K
    rw [hKdef]
    exact ⟨⟨hT, ⟨hr0, hrk⟩, abs_le.1 (hl'.trans hle)⟩, ha⟩
  have hF : ∀ T, IsCompact {l : ℝ | (T, r T, l) ∈ K} := by
    intro T
    have hc : Continuous fun l : ℝ => (T, r T, l) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    exact isCompact_Icc.of_isClosed_subset (hK.isClosed.preimage hc)
      (fun l hl => (hKT T (r T) l hl).2.1)
  have hmem : ∀ T ∈ Icc Tmin Tmax, (T, r T, sInf {l : ℝ | (T, r T, l) ∈ K}) ∈ K :=
    fun T hT => (hF T).sInf_mem (hne T hT)
  have hout : ∀ T, T ∉ Icc Tmin Tmax → sInf {l : ℝ | (T, r T, l) ∈ K} = 0 := by
    intro T hT
    have e : {l : ℝ | (T, r T, l) ∈ K} = ∅ :=
      eq_empty_of_forall_notMem fun l hl => hT (hKT T (r T) l hl).1
    rw [e, Real.sInf_empty]
  refine ⟨fun T => sInf {l : ℝ | (T, r T, l) ∈ K}, ?_, ⟨L, fun T => ?_⟩, fun T hT => ?_⟩
  · refine measurable_of_Iic fun c => ?_
    have hq : IsClosed {p : ℝ × ℝ × ℝ | p.2.2 ≤ c} :=
      isClosed_le (continuous_snd.comp continuous_snd) continuous_const
    have hi := (hK.inter_right hq).image (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1))
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have hg : Measurable fun T : ℝ => (T, r T) := measurable_id.prodMk hr.measurable
    have hm := (hg hi.isClosed.measurableSet).union
      ((measurableSet_Icc (a := Tmin) (b := Tmax)).compl.inter
        (MeasurableSet.const (α := ℝ) (0 ≤ c)))
    convert hm using 1
    ext T
    constructor
    · intro hT
      have hT' : sInf {l : ℝ | (T, r T, l) ∈ K} ≤ c := hT
      by_cases hI : T ∈ Icc Tmin Tmax
      · exact Or.inl ⟨(T, r T, sInf {l : ℝ | (T, r T, l) ∈ K}), ⟨hmem T hI, hT'⟩, rfl⟩
      · rw [hout T hI] at hT'
        exact Or.inr ⟨hI, hT'⟩
    · rintro (⟨⟨T', s, l⟩, ⟨hp, hl⟩, e⟩ | ⟨hI, hc⟩)
      · have e1' : T' = T := congrArg Prod.fst e
        have e2' : s = r T := congrArg Prod.snd e
        rw [e1', e2'] at hp
        have hl' : l ≤ c := hl
        exact (csInf_le (hF T).bddBelow hp).trans hl'
      · change sInf {l : ℝ | (T, r T, l) ∈ K} ≤ c
        rw [hout T hI]
        exact hc
  · by_cases hI : T ∈ Icc Tmin Tmax
    · exact abs_le.2 (hKT T (r T) _ (hmem T hI)).2.1
    · change |sInf {l : ℝ | (T, r T, l) ∈ K}| ≤ L
      rw [hout T hI, abs_zero]
      exact hL0
  · exact (hKT T (r T) _ (hmem T hT)).2.2

end MaterialSecondLaw
