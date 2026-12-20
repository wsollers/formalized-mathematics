import Hunter.AnIntroductionToRealAnalysis.Chapter02.Bounds
import Hunter.AnIntroductionToRealAnalysis.Chapter02.Directions
import Mathlib.Topology.Order.LeftRight

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter03

open Set Filter Topology Chapter01 Chapter02

variable {A B : Set ℝ} {a b c : ℝ} {f : ℝ → ℝ}

theorem definition_3_1 (_hc : c ∈ A) (f : ℝ → ℝ) :
    ContinuousWithinAt f A c ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, |x - c| < δ → |f x - f c| < ε := by
  simp only [Metric.continuousWithinAt_iff, Real.dist_eq]

abbrev PointwiseErrorTest := @definition_3_1

abbrev p025_l10 (f : ℝ → ℝ) (A B : Set ℝ) :=
  B ⊆ A ∧ ∀ c ∈ B, ContinuousWithinAt f A c

abbrev ContinuousAtPointsOf := p025_l10

theorem p025_l11 (A : Set ℝ) (f : ℝ → ℝ) :
    ContinuousAtPointsOf f A A ↔ ContinuousOn f A :=
  and_iff_right Subset.rfl

abbrev ContinuityOnWholeDomain := p025_l11

theorem definition_3_2 (_hc : c ∈ A) (f : ℝ → ℝ) :
    ContinuousWithinAt f A c ↔
      ∀ V ∈ 𝓝 (f c), ∃ U ∈ 𝓝 c, MapsTo f (A ∩ U) V := by
  constructor
  · intro h V hV
    obtain ⟨U, hu, hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (h.preimage_mem_nhdsWithin hV)
    exact ⟨U, hu, fun _ hx => hs ⟨hx.2, hx.1⟩⟩
  · intro h V hV
    obtain ⟨U, hu, hs⟩ := h V hV
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨U, hu, fun _ hx => hs ⟨hx.2, hx.1⟩⟩

abbrev PointwiseNeighborhoodTest := @definition_3_2

theorem p025_l17 (hc : c ∈ A) (f : ℝ → ℝ) :
    (∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, |x - c| < δ → |f x - f c| < ε) ↔
      ∀ V ∈ 𝓝 (f c), ∃ U ∈ 𝓝 c, MapsTo f (A ∩ U) V :=
  (definition_3_1 hc f).symm.trans (definition_3_2 hc f)

abbrev EquivalentContinuityTests := @p025_l17

theorem p025_l20 (_hc : c ∈ A) (hi : c ∉ derivedSet A) (f : ℝ → ℝ) :
    ContinuousWithinAt f A c :=
  continuousWithinAt_sdiff_self.mp (p020_l39 hi f (f c))

abbrev IsolatedPointContinuity := @p025_l20

theorem p026_l03 (A : Set ℝ) (c : ℝ) (f : ℝ → ℝ) :
    ContinuousWithinAt f A c ↔ Tendsto f (approach A c) (𝓝 (f c)) :=
  continuousWithinAt_sdiff_self.symm

abbrev DeletedContinuityTest := p026_l03

lemma puncturedAt (c : ℝ) (f : ℝ → ℝ) :
    ContinuousAt f c ↔ Tendsto f (𝓝[≠] c) (𝓝 (f c)) := by
  simpa only [approach, continuousWithinAt_univ, ← compl_eq_univ_sdiff] using p026_l03 univ c f

theorem example_3_3 (a b : ℝ) (f : ℝ → ℝ) :
    Ioo a b ⊆ derivedSet (Ioo a b) ∧
      (ContinuousOn f (Ioo a b) ↔ ∀ c ∈ Ioo a b, Tendsto f (𝓝[≠] c) (𝓝 (f c))) := by
  refine ⟨fun _ hx => (example_1_32 (hx.1.trans hx.2)).2.2.1 hx, ?_⟩
  exact forall₂_congr fun c hc =>
    (continuousWithinAt_iff_continuousAt (isOpen_Ioo.mem_nhds hc)).trans (puncturedAt c f)

abbrev OpenIntervalContinuity := example_3_3

theorem example_3_4 (hab : a < b) (f : ℝ → ℝ) :
    ContinuousOn f (Icc a b) ↔
      (∀ c ∈ Ioo a b, Tendsto f (𝓝[≠] c) (𝓝 (f c))) ∧
      Tendsto f (𝓝[>] a) (𝓝 (f a)) ∧ Tendsto f (𝓝[<] b) (𝓝 (f b)) := by
  have left : ContinuousWithinAt f (Icc a b) a ↔ ContinuousWithinAt f (Ioi a) a := by
    rw [continuousWithinAt_Ioi_iff_Ici]
    simp only [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE hab]
  have right : ContinuousWithinAt f (Icc a b) b ↔ ContinuousWithinAt f (Iio b) b := by
    rw [continuousWithinAt_Iio_iff_Iic]
    simp only [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsLE hab]
  rw [← (example_3_3 a b f).2]
  constructor
  · intro h
    exact ⟨h.mono Ioo_subset_Icc_self, left.mp (h a ⟨le_rfl, hab.le⟩),
      right.mp (h b ⟨hab.le, le_rfl⟩)⟩
  · rintro ⟨h, hl, hr⟩ x ⟨ha, hb⟩
    rcases ha.eq_or_lt with rfl | ha
    · exact left.mpr hl
    rcases hb.eq_or_lt with rfl | hb
    · exact right.mpr hr
    exact ((h x ⟨ha, hb⟩).continuousAt (Ioo_mem_nhds ha hb)).continuousWithinAt

abbrev ClosedIntervalEndpointTests := @example_3_4

abbrev convergentDomain : Set ℝ := insert 0 reciprocalSet

theorem example_3_5 (f : ℝ → ℝ) :
    (∀ n, reciprocal n ∉ derivedSet convergentDomain ∧
      ContinuousWithinAt f convergentDomain (reciprocal n)) ∧
    (0 : ℝ) ∈ derivedSet convergentDomain ∧
    (ContinuousWithinAt f convergentDomain 0 ↔
      Tendsto (f ∘ reciprocal) atTop (𝓝 (f 0))) := by
  have ha : approachesIn convergentDomain 0 reciprocal :=
    reciprocal_approach fun i => mem_insert_of_mem _ (mem_range_self i)
  have hd : derivedSet convergentDomain = {0} := by
    have he : closure reciprocalSet = convergentDomain := by
      rw [closure_eq_self_union_derivedSet, example_1_31.2.2.1, union_singleton]
    rw [← he, derivedSet_closure, example_1_31.2.2.1]
  refine ⟨fun n => ?_, accumulation_of_sequence ha, ?_⟩
  · have hn : reciprocal n ∉ derivedSet convergentDomain := by
      rw [hd, mem_singleton_iff]
      exact (reciprocal_pos n).ne'
    exact ⟨hn, p025_l20 (mem_insert_of_mem _ (mem_range_self n)) hn f⟩
  · constructor
    · intro h
      exact h.tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨reciprocal_tendsto, Eventually.of_forall fun n => (ha.1 n).1⟩)
    · intro h V hV
      obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_mem hV)
      have hc := ((finite_lt_nat N).image reciprocal).isClosed
      have hout : (0 : ℝ) ∉ reciprocal '' Iio N := by
        rintro ⟨n, _, hn⟩
        exact (reciprocal_pos n).ne' hn
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨_, hc.isOpen_compl.mem_nhds hout, ?_⟩
      rintro x ⟨hx, rfl | ⟨n, rfl⟩⟩
      · exact show f 0 ∈ V from mem_of_mem_nhds hV
      · exact hN n (le_of_not_gt fun hlt => hx ⟨n, hlt, rfl⟩)

abbrev ContinuityOnConvergentSequence := example_3_5

theorem theorem_3_6 (_hc : c ∈ A) (f : ℝ → ℝ) :
    ContinuousWithinAt f A c ↔ ∀ u : ℕ → ℝ, (∀ i, u i ∈ A) →
      Tendsto u atTop (𝓝 c) → Tendsto (f ∘ u) atTop (𝓝 (f c)) :=
  p018_l19 (𝓝 c) (𝓝 (f c)) A f

abbrev SequentialContinuityWithin := @theorem_3_6

theorem p026_l50 (hc : c ∈ A) (f : ℝ → ℝ) :
    ¬ ContinuousWithinAt f A c ↔ ∃ u : ℕ → ℝ, (∀ i, u i ∈ A) ∧
      Tendsto u atTop (𝓝 c) ∧ ¬ Tendsto (f ∘ u) atTop (𝓝 (f c)) := by
  rw [theorem_3_6 hc]
  push Not
  rfl

abbrev SequentialDiscontinuityWitness := @p026_l50

end Hunter.AnIntroductionToRealAnalysis.Chapter03
