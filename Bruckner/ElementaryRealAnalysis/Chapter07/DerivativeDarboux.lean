import Bruckner.ElementaryRealAnalysis.Chapter05.ClassifyExamplesExercises
import Bruckner.ElementaryRealAnalysis.Chapter05.IntermediateValues
import Bruckner.ElementaryRealAnalysis.Chapter07.Derivative
import Bruckner.ElementaryRealAnalysis.Chapter07.InversePower
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! §7.9. The intermediate values of a derivative and the derivative of an inverse.
The derivative data are relative to the interval, including its endpoints. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter Function
open scoped Topology

variable {I : Set ℝ} {f D : ℝ → ℝ} {a b : ℝ}

theorem p466_l23 (hab : a < b) (h : ∀ x ∈ Icc a b, HasDerivWithinAt f (D x) (Icc a b) x)
    (he : f a = f b) : ∃ c ∈ Ioo a b, IsExtrOn f (Icc a b) c ∧ D c = 0 := by
  obtain ⟨c, hc, hm⟩ := exists_Ioo_extr_on_Icc hab
    (fun x hx => (h x hx).continuousWithinAt) he
  have hn := Icc_mem_nhds hc.1 hc.2
  exact ⟨c, hc, hm, (hm.isLocalExtr hn).hasDerivAt_eq_zero
    ((h c (Ioo_subset_Icc_self hc)).hasDerivAt hn)⟩

abbrev RolleExtremumWithZeroSlope := @p466_l23

private theorem interiorMinimum (hab : a < b)
    (h : ∀ x ∈ Icc a b, HasDerivWithinAt f (D x) (Icc a b) x)
    (ha : D a < 0) (hb : 0 < D b) :
    ∃ c ∈ Ioo a b, IsMinOn f (Icc a b) c ∧ D c = 0 := by
  obtain ⟨c, hc, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le)
    (show ContinuousOn f (Icc a b) from fun x hx => (h x hx).continuousWithinAt)
  have hac : a < c := by
    refine hc.1.lt_of_ne ?_
    intro e
    subst c
    have ht := (hasDerivWithinAt_iff_tendsto_slope' (show a ∉ Ioo a b by simp)).mp
      ((h a (left_mem_Icc.mpr hab.le)).mono Ioo_subset_Icc_self)
    rw [nhdsWithin_Ioo_eq_nhdsGT hab] at ht
    apply ha.not_ge
    apply ge_of_tendsto ht
    filter_upwards [Ioc_mem_nhdsGT hab] with y hy
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (isMinOn_iff.mp hm y (Ioc_subset_Icc_self hy)))
      (sub_nonneg.mpr hy.1.le)
  have hcb : c < b := by
    refine hc.2.lt_of_ne ?_
    intro e
    subst c
    have ht := (hasDerivWithinAt_iff_tendsto_slope' (show b ∉ Ioo a b by simp)).mp
      ((h b (right_mem_Icc.mpr hab.le)).mono Ioo_subset_Icc_self)
    rw [nhdsWithin_Ioo_eq_nhdsLT hab] at ht
    apply hb.not_ge
    apply le_of_tendsto ht
    filter_upwards [Ico_mem_nhdsLT hab] with y hy
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (isMinOn_iff.mp hm y (Ico_subset_Icc_self hy))) (sub_nonpos.mpr hy.2.le)
  have hn := Icc_mem_nhds hac hcb
  exact ⟨c, ⟨hac, hcb⟩, hm, (hm.isLocalMin hn).hasDerivAt_eq_zero ((h c hc).hasDerivAt hn)⟩

theorem p466_l26 (hab : a < b) (h : ∀ x ∈ Icc a b, HasDerivWithinAt f (D x) (Icc a b) x)
    (hs : (D a < 0 ∧ 0 < D b) ∨ (D b < 0 ∧ 0 < D a)) :
    ∃ c ∈ Ioo a b, IsExtrOn f (Icc a b) c ∧ D c = 0 := by
  rcases hs with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · obtain ⟨c, hc, hm, hd⟩ := interiorMinimum hab h ha hb
    exact ⟨c, hc, Or.inl hm, hd⟩
  · obtain ⟨c, hc, hm, hd⟩ := interiorMinimum (f := -f) (D := fun x => -D x) hab
      (fun x hx => (h x hx).neg) (neg_neg_of_pos ha) (neg_pos.mpr hb)
    have hmax : IsMaxOn f (Icc a b) c :=
      isMaxOn_iff.mpr fun y hy => neg_le_neg_iff.mp (isMinOn_iff.mp hm y hy)
    exact ⟨c, hc, Or.inr hmax, neg_eq_zero.mp hd⟩

abbrev OppositeEndpointSlopesForceStationaryExtremum := @p466_l26

/-- The extremum argument in the proof also locates a supporting line of the given slope. -/
theorem p467_l05 (hI : I.OrdConnected) (h : ∀ x ∈ I, HasDerivWithinAt f (D x) I x)
    (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) {γ : ℝ} (hγ : γ ∈ uIoo (D a) (D b)) :
    ∃ c ∈ Ioo a b, IsExtrOn (fun x => f x - γ * x) (Icc a b) c ∧ D c = γ := by
  have hs := hI.out ha hb
  have hg : ∀ x ∈ Icc a b, HasDerivWithinAt (fun t => f t - γ * t) (D x - γ) (Icc a b) x := by
    intro x hx
    simpa using! ((h x (hs hx)).mono hs).sub ((hasDerivWithinAt_id x _).const_mul γ)
  have hop : (D a - γ < 0 ∧ 0 < D b - γ) ∨ (D b - γ < 0 ∧ 0 < D a - γ) := by
    rcases le_total (D a) (D b) with ho | ho
    · rw [uIoo_of_le ho] at hγ
      exact .inl ⟨sub_lt_zero.mpr hγ.1, sub_pos.mpr hγ.2⟩
    · rw [uIoo_of_ge ho] at hγ
      exact .inr ⟨sub_lt_zero.mpr hγ.1, sub_pos.mpr hγ.2⟩
  obtain ⟨c, hc, hm, hd⟩ := p466_l26 (D := fun x => D x - γ) hab hg hop
  exact ⟨c, hc, hm, sub_eq_zero.mp hd⟩

abbrev SubtractSlopeToObtainInteriorExtremum := @p467_l05

theorem theorem_7_31 (hI : I.OrdConnected) (h : ∀ x ∈ I, HasDerivWithinAt f (D x) I x)
    (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) {γ : ℝ} (hγ : γ ∈ uIoo (D a) (D b)) :
    ∃ c ∈ Ioo a b, D c = γ := by
  obtain ⟨c, hc, _, hd⟩ := p467_l05 hI h ha hb hab hγ
  exact ⟨c, hc, hd⟩

abbrev DarbouxTheoremForDerivatives := @theorem_7_31

theorem p467_l12 (hI : I.OrdConnected) (h : ∀ x ∈ I, HasDerivWithinAt f (D x) I x) :
    Chapter05.IntermediateValueOn D I ∧
      ∀ x, ¬ Chapter05.RemovableAt D I x ∧ ¬ Chapter05.JumpAt D I x := by
  have hd := Chapter05.p328_l11 hI h
  exact ⟨hd, Chapter05.exercise_5_9_1 hI hd⟩

abbrev DerivativesHaveNeitherJumpsNorRemovablePoints := @p467_l12

theorem p467_l17 (hI : I.OrdConnected) (h : ∀ x ∈ I, HasDerivWithinAt f (D x) I x) :
    (D '' I).OrdConnected ∧ ∀ a ∈ I, ∀ b ∈ I, a < b → slope f a b ∈ D '' I := by
  refine ⟨hI.image_hasDerivWithinAt h, ?_⟩
  intro a ha b hb hab
  have hs := hI.out ha hb
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f D hab
    (fun x hx => ((h x (hs hx)).mono hs).continuousWithinAt)
    (fun x hx => ((h x (hs (Ioo_subset_Icc_self hx))).mono hs).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2))
  exact ⟨c, hs (Ioo_subset_Icc_self hc), he.trans (slope_def_field f a b).symm⟩

abbrev DerivativeRangeIsAnIntervalContainingChordSlopes := @p467_l17

theorem p468_l05 (hI : I.OrdConnected) (h : ∀ x ∈ I, HasDerivWithinAt f (D x) I x)
    (hn : ∀ x ∈ I, D x ≠ 0) :
    ((∀ x ∈ I, 0 < D x) ∧ StrictMonoOn f I) ∨
      ((∀ x ∈ I, D x < 0) ∧ StrictAntiOn f I) := by
  have hc : ContinuousOn f I := fun x hx => (h x hx).continuousWithinAt
  have hd : ∀ x ∈ interior I, deriv f x = D x :=
    fun x hx => ((h x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.mp hx)).deriv
  by_cases hp : ∀ x ∈ I, 0 < D x
  · refine .inl ⟨hp, strictMonoOn_of_deriv_pos hI.convex hc ?_⟩
    intro x hx
    rw [hd x hx]
    exact hp x (interior_subset hx)
  push Not at hp
  obtain ⟨x, hx, hle⟩ := hp
  have hm : ∀ y ∈ I, D y < 0 := by
    intro y hy
    by_contra! hy'
    obtain ⟨z, hz, he⟩ := (p467_l17 hI h).1.out (mem_image_of_mem D hx)
      (mem_image_of_mem D hy) (show (0 : ℝ) ∈ Icc (D x) (D y) from ⟨hle, hy'⟩)
    exact hn z hz he
  refine .inr ⟨hm, strictAntiOn_of_deriv_neg hI.convex hc ?_⟩
  intro y hy
  rw [hd y hy]
  exact hm y (interior_subset hy)

abbrev NonvanishingDerivativeHasFixedSignAndStrictOrder := @p468_l05

theorem theorem_7_32_i (hI : I.OrdConnected) (h : ∀ x ∈ I, HasDerivWithinAt f (D x) I x)
    (hn : ∀ x ∈ I, D x ≠ 0) : InjOn f I := by
  rcases p468_l05 hI h hn with ⟨_, hm⟩ | ⟨_, hm⟩ <;> exact hm.injOn

abbrev NonvanishingDerivativeImpliesInjectivity := @theorem_7_32_i

theorem p468_l07 (hI : I.OrdConnected) (h : ∀ x ∈ I, HasDerivWithinAt f (D x) I x)
    (hn : ∀ x ∈ I, D x ≠ 0) : ContinuousOn (invFunOn f I) (f '' I) := by
  let J := f '' I
  let g := invFunOn f I
  have hl : LeftInvOn g f I := (theorem_7_32_i hI h hn).leftInvOn_invFunOn
  have hs : SurjOn f I J := Subset.rfl
  have hr : RightInvOn g f J := hs.rightInvOn_invFunOn
  have hm : MapsTo g J I := hl.mapsTo hs
  have hc : ContinuousOn f I := fun x hx => (h x hx).continuousWithinAt
  letI : I.OrdConnected := hI
  letI : J.OrdConnected := (hI.isPreconnected.image f hc).ordConnected
  let G : J → I := fun y => ⟨g y, hm y.property⟩
  have hg : Surjective G := fun x => ⟨⟨f x, mem_image_of_mem f x.property⟩,
    Subtype.ext (hl x.property)⟩
  have hG : Continuous G := by
    rcases p468_l05 hI h hn with ⟨_, hp⟩ | ⟨_, hp⟩
    · have hmono : Monotone G := by
        intro y z hyz
        apply (hp.le_iff_le (hm y.property) (hm z.property)).mp
        rw [hr y.property, hr z.property]
        exact hyz
      exact hmono.continuous_of_surjective hg
    · have hanti : Antitone G := by
        intro y z hyz
        apply (hp.le_iff_ge (hm y.property) (hm z.property)).mp
        rw [hr y.property, hr z.property]
        exact hyz
      exact hanti.dual_left.continuous_of_surjective hg
  exact continuousOn_iff_continuous_restrict.mpr (continuous_subtype_val.comp hG)

abbrev ContinuousInverseOfNonstationaryIntervalMap := @p468_l07

theorem p468_l10 (hi : InjOn f I) (ha : a ∈ I) (hb : b ∈ I) (hne : a ≠ b) :
    f a ≠ f b ∧ slope (invFunOn f I) (f a) (f b) = 1 / slope f a b := by
  refine ⟨fun e => hne (hi ha hb e), ?_⟩
  rw [slope_def_field, hi.leftInvOn_invFunOn hb, hi.leftInvOn_invFunOn ha,
    slope_def_field, one_div, inv_div]

abbrev InverseSecantsHaveReciprocalSlopes := @p468_l10

theorem theorem_7_32_iii (hI : I.OrdConnected) (h : ∀ x ∈ I, HasDerivWithinAt f (D x) I x)
    (hn : ∀ x ∈ I, D x ≠ 0) (x : ℝ) (hx : x ∈ I) :
    HasDerivWithinAt (invFunOn f I) (1 / D x) (f '' I) (f x) := by
  have hl := (theorem_7_32_i hI h hn).leftInvOn_invFunOn
  have hs : SurjOn f I (f '' I) := Subset.rfl
  have hy := mem_image_of_mem f hx
  refine p438_l54_corrected hy (hl.mapsTo hs) hs.rightInvOn_invFunOn
    (p468_l07 hI h hn _ hy) ?_ (hn x hx)
  rw [hl hx]
  exact h x hx

abbrev InverseHasReciprocalRelativeDerivative := @theorem_7_32_iii

theorem theorem_7_32_ii (hI : I.OrdConnected) (h : ∀ x ∈ I, HasDerivWithinAt f (D x) I x)
    (hn : ∀ x ∈ I, D x ≠ 0) : DifferentiableOn ℝ (invFunOn f I) (f '' I) := by
  rintro _ ⟨x, hx, rfl⟩
  exact (theorem_7_32_iii hI h hn x hx).differentiableWithinAt

abbrev DifferentiableInverseOnImageInterval := @theorem_7_32_ii

theorem theorem_7_32 (hI : I.OrdConnected) (h : ∀ x ∈ I, HasDerivWithinAt f (D x) I x)
    (hn : ∀ x ∈ I, D x ≠ 0) :
    InjOn f I ∧ DifferentiableOn ℝ (invFunOn f I) (f '' I) ∧
      ∀ x ∈ I, HasDerivWithinAt (invFunOn f I) (1 / D x) (f '' I) (f x) :=
  ⟨theorem_7_32_i hI h hn, theorem_7_32_ii hI h hn, theorem_7_32_iii hI h hn⟩

abbrev NonstationaryIntervalInverseTheorem := @theorem_7_32

end Bruckner.ElementaryRealAnalysis.Chapter07
