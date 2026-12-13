import Bruckner.ElementaryRealAnalysis.Chapter04.ChallengeRelative
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitSequences
import Mathlib.Data.List.TFAE

/-! §5.4.3. The values of the ambient function off the stated domain play no role.
The punctured limit is a book limit only at an accumulation point. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

theorem p335_l20 {a b x : ℝ} (hx : x ∈ Ioo a b) (f : ℝ → ℝ) :
    ContinuousWithinAt f (Icc a b) x ↔ Tendsto f (𝓝[≠] x) (𝓝 (f x)) := by
  rw [continuousWithinAt_iff_continuousAt (Icc_mem_nhds hx.1 hx.2),
    continuousAt_iff_punctured_nhds]

abbrev ClosedIntervalInteriorContinuityByLimit := @p335_l20

theorem p335_l25 {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    ((𝓝[Icc a b ∩ Ioi a] a).NeBot ∧
      (ContinuousWithinAt f (Icc a b) a ↔ Tendsto f (𝓝[Icc a b ∩ Ioi a] a) (𝓝 (f a)))) ∧
    ((𝓝[Icc a b ∩ Iio b] b).NeBot ∧
      (ContinuousWithinAt f (Icc a b) b ↔ Tendsto f (𝓝[Icc a b ∩ Iio b] b) (𝓝 (f b)))) := by
  have ha : Icc a b ∩ Ioi a = Ioc a b := by
    ext y
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩⟩
  have hb : Icc a b ∩ Iio b = Ico a b := by
    ext y
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩
  rw [ha, hb]
  refine ⟨⟨left_nhdsWithin_Ioc_neBot hab, ?_⟩, ⟨right_nhdsWithin_Ico_neBot hab, ?_⟩⟩
  · simpa only [Icc_sdiff_left, ContinuousWithinAt] using
      (continuousWithinAt_sdiff_self (s := Icc a b) (x := a) (f := f)).symm
  · simpa only [Icc_sdiff_right, ContinuousWithinAt] using
      (continuousWithinAt_sdiff_self (s := Icc a b) (x := b) (f := f)).symm

abbrev EndpointContinuityByInwardLimits := @p335_l25

theorem p335_l30 {a b x : ℝ} (hx : x ∈ Icc a b) (f : ℝ → ℝ) :
    ContinuousWithinAt f (Icc a b) x ↔
      ∀ V ∈ 𝓝 (f x), ∃ U ∈ 𝓝 x, f '' (U ∩ Icc a b) ⊆ V := by
  simp only [ContinuousWithinAt, tendsto_def, mem_nhdsWithin_iff_exists_mem_nhds_inter,
    image_subset_iff]

abbrev NeighborhoodsClippedToClosedInterval := @p335_l30

theorem definition_5_32 {A : Set ℝ} {x : ℝ} (hx : x ∈ A) (f : ℝ → ℝ) :
    ContinuousWithinAt f A x ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ A, |y - x| < δ → |f y - f x| < ε := by
  rw [Metric.continuousWithinAt_iff]
  simp only [Real.dist_eq]

abbrev RelativeContinuityByEpsilonDelta := @definition_5_32

theorem p336_l04 {a b x : ℝ} (hx : x ∈ Icc a b) (f : ℝ → ℝ) :
    ContinuousWithinAt f (Icc a b) x ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ y ∈ Icc a b, |y - x| < δ → |f y - f x| < ε := by
  exact definition_5_32 hx f

abbrev ClosedIntervalContinuityByEpsilonDelta := @p336_l04

theorem definition_5_33 {A : Set ℝ} {x : ℝ} (hx : x ∈ A) (f : ℝ → ℝ) :
    ContinuousWithinAt f A x ↔ x ∈ A \ derivedSet A ∨
      (x ∈ derivedSet A ∧ Tendsto f (𝓝[A \ {x}] x) (𝓝 (f x))) := by
  constructor
  · intro hf
    by_cases ha : x ∈ derivedSet A
    · exact Or.inr ⟨ha, continuousWithinAt_sdiff_self.mpr hf⟩
    · exact Or.inl ⟨hx, ha⟩
  · rintro (hi | ⟨_, h⟩)
    · exact continuousWithinAt_of_not_accPt hi.2
    · exact continuousWithinAt_sdiff_self.mp h

abbrev RelativeContinuityByIsolationOrLimit := @definition_5_33

theorem definition_5_34 {A : Set ℝ} {x : ℝ} (hx : x ∈ A) (f : ℝ → ℝ) :
    ContinuousWithinAt f A x ↔ ∀ V : Set ℝ, IsOpen V → f x ∈ V →
      ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ f '' (U ∩ A) ⊆ V := by
  simp only [ContinuousWithinAt, tendsto_nhds, mem_nhdsWithin, image_subset_iff]

abbrev RelativeContinuityByOpenNeighborhoods := @definition_5_34

theorem p337_l04 {A : Set ℝ} {x : ℝ} (hx : x ∈ A) (f : ℝ → ℝ) :
    ContinuousWithinAt f A x ↔ ∀ V : Set ℝ, IsOpen V → f x ∈ V →
      ∃ B : Set ℝ, B ⊆ A ∧ IsOpen ((Subtype.val : A → ℝ) ⁻¹' B) ∧ x ∈ B ∧ f '' B ⊆ V := by
  rw [definition_5_34 hx]
  constructor
  · intro h V hV hv
    obtain ⟨U, hU, hu, hsub⟩ := h V hV hv
    refine ⟨U ∩ A, inter_subset_right, ?_, ⟨hu, hx⟩, hsub⟩
    exact (Chapter04.exercise_4_7_4_definition (inter_subset_right (s := U) (t := A))).1.mpr
      ⟨U, hU, inter_comm _ _⟩
  · intro h V hV hv
    obtain ⟨B, hBA, hB, hb, hsub⟩ := h V hV hv
    obtain ⟨U, hU, rfl⟩ := (Chapter04.exercise_4_7_4_definition hBA).1.mp hB
    exact ⟨U, hU, hb.2, by rwa [inter_comm U A]⟩

abbrev RelativeContinuityBySubtypeOpenSets := @p337_l04

theorem definition_5_35 {A : Set ℝ} {x : ℝ} (hx : x ∈ A) (f : ℝ → ℝ) :
    ContinuousWithinAt f A x ↔ ∀ u : ℕ → ℝ, (∀ n, u n ∈ A) → Tendsto u atTop (𝓝 x) →
      Tendsto (fun n => f (u n)) atTop (𝓝 (f x)) := by
  constructor
  · intro hf u hA hu
    exact hf.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall hA⟩)
  · intro h
    apply (definition_5_33 hx f).mpr
    by_cases ha : x ∈ derivedSet A
    · exact Or.inr ⟨ha, (definition_5_4 ha f (f x)).mpr fun u hA _ hu => h u hA hu⟩
    · exact Or.inl ⟨hx, ha⟩

abbrev RelativeContinuityByAllDomainSequences := @definition_5_35

theorem exercise_5_4_14 {A : Set ℝ} {x : ℝ} (hx : x ∈ A) (f : ℝ → ℝ) :
    List.TFAE [
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ A, |y - x| < δ → |f y - f x| < ε,
      x ∈ A \ derivedSet A ∨ (x ∈ derivedSet A ∧ Tendsto f (𝓝[A \ {x}] x) (𝓝 (f x))),
      ∀ V : Set ℝ, IsOpen V → f x ∈ V →
        ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ f '' (U ∩ A) ⊆ V,
      ∀ u : ℕ → ℝ, (∀ n, u n ∈ A) → Tendsto u atTop (𝓝 x) →
        Tendsto (fun n => f (u n)) atTop (𝓝 (f x))] := by
  rw [List.tfae_cons_cons, List.tfae_cons_cons, List.tfae_cons_cons]
  exact ⟨(definition_5_32 hx f).symm.trans (definition_5_33 hx f),
    (definition_5_33 hx f).symm.trans (definition_5_34 hx f),
    (definition_5_34 hx f).symm.trans (definition_5_35 hx f), List.tfae_singleton _⟩

abbrev FourEquivalentRelativeContinuityTests := @exercise_5_4_14

end Bruckner.ElementaryRealAnalysis.Chapter05
