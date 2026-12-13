import Bruckner.ElementaryRealAnalysis.Chapter04.CantorGaps
import Bruckner.ElementaryRealAnalysis.Chapter04.CompactCover
import Bruckner.ElementaryRealAnalysis.Chapter04.ComponentsComplements
import Bruckner.ElementaryRealAnalysis.Chapter06.Borel
import Bruckner.ElementaryRealAnalysis.Chapter06.CantorGeometryMidpoints
import Bruckner.ElementaryRealAnalysis.Chapter06.Density
import Mathlib.Logic.Equiv.List

/-! §6.6, Exercises 1–6. Intervals are order-connected sets, including rays.
The components used for midpoints are precisely the bounded Cantor gaps. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Chapter04

noncomputable section

theorem exercise_6_6_1_a : IsGδ CountingPoints :=
  theorem_6_16 _ (Or.inr example_4_10_4)

abbrev PositiveIntegersAreGDelta := exercise_6_6_1_a

theorem exercise_6_6_1_b : IsGδ ReciprocalCountingPoints := by
  have hc : IsClosed (insert 0 ReciprocalCountingPoints) := exercise_4_3_20.1
  have he : ReciprocalCountingPoints = insert 0 ReciprocalCountingPoints ∩ Ioi 0 := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨mem_insert_of_mem _ ⟨n, rfl⟩, show 0 < 1 / ((n : ℝ) + 1) by positivity⟩
    · rintro ⟨h, hx⟩
      exact (mem_insert_iff.mp h).resolve_left (ne_of_gt hx)
  rw [he]
  exact hc.isGδ.inter isOpen_Ioi.isGδ

abbrev PositiveIntegerReciprocalsAreGDelta := exercise_6_6_1_b

private def gapCenter (J : Set ℝ) : ℝ := (sInf J + sSup J) / 2

private theorem centerInGap {J : Set ℝ} (hJ : J ∈ ComponentIntervals CantorGapOpenSet) :
    gapCenter J ∈ J := by
  have hne : J.Nonempty := by
    obtain ⟨x, hx, rfl⟩ := hJ
    exact ⟨x, mem_connectedComponentIn hx⟩
  unfold ComponentIntervals p253_l23 at hJ
  rw [exercise_4_3_23_a.2] at hJ
  obtain ⟨w, rfl⟩ := hJ
  have hlt := nonempty_Ioo.mp hne
  unfold gapCenter CantorGapInterval cantorGapInterval
  rw [csInf_Ioo hlt, csSup_Ioo hlt, mem_Ioo]
  constructor <;> linarith only [hlt]

theorem exercise_6_6_1_c : IsGδ CantorMidpointSet := by
  let G := CantorGapOpenSet
  have ho : IsOpen G := (p257_l15 0).1
  -- Puncture each component at its own midpoint, not at all the gap endpoints.
  let U := ⋃ J ∈ ComponentIntervals G, J \ {gapCenter J}
  have hu : IsOpen U := by
    apply isOpen_biUnion
    rintro _ ⟨x, hx, rfl⟩
    exact (p253_l12 ho hx).1.2.1.sdiff isClosed_singleton
  have he : CantorMidpointSet = G ∩ Uᶜ := by
    rw [p388_l22]
    change gapCenter '' ComponentIntervals G = G ∩ Uᶜ
    ext x
    constructor
    · rintro ⟨J, hJ, rfl⟩
      have hx := centerInGap hJ
      obtain ⟨y, _, rfl⟩ := hJ
      refine ⟨connectedComponentIn_subset G y hx, ?_⟩
      intro hm
      obtain ⟨K, hK, hk, hne⟩ := mem_iUnion₂.mp hm
      obtain ⟨z, _, rfl⟩ := hK
      have heq := (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hk).symm
      exact hne (mem_singleton_iff.mpr (congrArg gapCenter heq))
    · rintro ⟨hx, hnot⟩
      have hJ : connectedComponentIn G x ∈ ComponentIntervals G := ⟨x, hx, rfl⟩
      refine ⟨_, hJ, ?_⟩
      by_contra hne
      exact hnot (mem_iUnion₂.mpr ⟨_, hJ, mem_connectedComponentIn hx,
        fun h => hne (mem_singleton_iff.mp h).symm⟩)
  rw [he]
  exact ho.isGδ.inter hu.isClosed_compl.isGδ

abbrev CantorGapMidpointsAreGDelta := exercise_6_6_1_c

private theorem intervalBothClasses {J : Set ℝ} (hJ : J.OrdConnected) :
    IsFσ J ∧ IsGδ J := by
  have h := hJ.isPreconnected.mem_intervals
  simp only [mem_insert_iff, mem_singleton_iff] at h
  rcases h with h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact theorem_6_22 _ (Or.inr isClosed_Icc)
  · rw [← Ici_inter_Iio]
    exact ⟨IsFσ.inter (IsFσ.of_isClosed isClosed_Ici) (p395_l32 isOpen_Iio),
      isClosed_Ici.isGδ.inter isOpen_Iio.isGδ⟩
  · rw [← Ioi_inter_Iic]
    exact ⟨IsFσ.inter (p395_l32 isOpen_Ioi) (IsFσ.of_isClosed isClosed_Iic),
      isOpen_Ioi.isGδ.inter isClosed_Iic.isGδ⟩
  · exact theorem_6_22 _ (Or.inl isOpen_Ioo)
  · exact theorem_6_22 _ (Or.inr isClosed_Ici)
  · exact theorem_6_22 _ (Or.inl isOpen_Ioi)
  · exact theorem_6_22 _ (Or.inr isClosed_Iic)
  · exact theorem_6_22 _ (Or.inl isOpen_Iio)
  · exact theorem_6_22 _ (Or.inl isOpen_univ)
  · exact theorem_6_22 _ (Or.inl isOpen_empty)

theorem exercise_6_6_1_d (C : Set (Set ℝ)) (hc : C.Finite)
    (hi : ∀ J ∈ C, J.OrdConnected) : IsGδ (⋃₀ C) :=
  IsGδ.sUnion hc fun J hJ => (intervalBothClasses (hi J hJ)).2

abbrev FiniteIntervalUnionsAreGDelta := exercise_6_6_1_d

theorem exercise_6_6_2 {a b : ℝ} {H : Set (Icc a b)} (hg : IsGδ H) (hd : Dense H) :
    H ∈ residual (Icc a b) :=
  residual_of_dense_Gδ hg hd

abbrev DenseRelativeGDeltaIsResidualInClosedInterval := @exercise_6_6_2

theorem exercise_6_6_2_ambient {a b : ℝ} {H : Set ℝ} (hs : H ⊆ Icc a b)
    (hg : IsGδ H) (hd : DenseIn H (Icc a b)) : IsMeagre (Icc a b \ H) := by
  let S := (Subtype.val : Icc a b → ℝ) ⁻¹' H
  have hd' : Dense S := by
    unfold S
    rw [Subtype.dense_iff, Subtype.image_preimage_val, inter_eq_right.mpr hs]
    exact hd
  have hg' : IsGδ S := IsGδ.preimage continuous_subtype_val hg
  have hm : IsMeagre Sᶜ := by
    rw [IsMeagre, compl_compl]
    exact exercise_6_6_2 hg' hd'
  have hi : IsMeagre ((Subtype.val : Icc a b → ℝ) '' Sᶜ) := hm.image_val
  unfold S at hi
  rw [← preimage_compl, Subtype.image_preimage_val] at hi
  exact hi

abbrev RelativeResidualGivesMeagreIntervalRemainder := @exercise_6_6_2_ambient

theorem exercise_6_6_3 {E : Set ℝ} (hg : IsGδ E) :
    E ∈ residual ℝ ∨ ∃ a b : ℝ, a < b ∧ Disjoint (Ioo a b) E := by
  by_cases hd : Dense E
  · exact Or.inl (theorem_6_17 hg hd)
  have hn : (closure E)ᶜ.Nonempty := not_forall.mp hd
  obtain ⟨a, b, hab, hsub⟩ := isClosed_closure.isOpen_compl.exists_Ioo_subset hn
  exact Or.inr ⟨a, b, hab, Set.disjoint_left.mpr fun _ hx he => hsub hx (subset_closure he)⟩

abbrev GDeltaResidualOrMissesAnInterval := @exercise_6_6_3

theorem exercise_6_6_4 (A : Set ℝ) :
    (IsFσ A ↔ IsGδ Aᶜ) ∧ (IsGδ A ↔ IsFσ Aᶜ) :=
  ⟨Iff.rfl, theorem_6_20 A⟩

abbrev ComplementDualityInBothDirections := exercise_6_6_4

theorem exercise_6_6_5_a : IsFσ CountingPoints :=
  IsFσ.of_isClosed example_4_10_4

abbrev PositiveIntegersAreFSigma := exercise_6_6_5_a

theorem exercise_6_6_5_b : IsFσ ReciprocalCountingPoints :=
  (show ReciprocalCountingPoints.Countable from countable_range _).isGδ_compl

abbrev PositiveIntegerReciprocalsAreFSigma := exercise_6_6_5_b

theorem exercise_6_6_5_c : IsFσ CantorMidpointSet :=
  (show CantorMidpointSet.Countable from countable_range CantorGapMidpoint).isGδ_compl

abbrev CantorGapMidpointsAreFSigma := exercise_6_6_5_c

theorem exercise_6_6_5_d (C : Set (Set ℝ)) (hc : C.Finite)
    (hi : ∀ J ∈ C, J.OrdConnected) : IsFσ (⋃₀ C) := by
  haveI : Countable C := hc.countable.to_subtype
  rw [sUnion_eq_iUnion]
  exact IsFσ.iUnion fun J : C => (intervalBothClasses (hi J J.property)).1

abbrev FiniteIntervalUnionsAreFSigma := exercise_6_6_5_d

theorem exercise_6_6_6 {E : Set ℝ} (hf : IsFσ E) :
    IsMeagre E ∨ ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ E := by
  rcases exercise_6_6_3 (E := Eᶜ) hf with h | ⟨a, b, hab, hd⟩
  · exact Or.inl h
  · refine Or.inr ⟨a, b, hab, ?_⟩
    intro x hx
    by_contra hn
    exact Set.disjoint_left.mp hd hx hn

abbrev FSigmaMeagreOrContainsAnOpenInterval := @exercise_6_6_6

end

end Bruckner.ElementaryRealAnalysis.Chapter06
