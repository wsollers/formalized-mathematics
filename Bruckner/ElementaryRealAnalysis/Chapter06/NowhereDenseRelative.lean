import Bruckner.ElementaryRealAnalysis.Chapter06.NowhereDense
import Mathlib.Topology.Instances.Int

/-! ## §6.3 — Relative nowhere density (PDF 378)

For arbitrary `A` and `B` use the trace of `A` in the subspace `B`. This
does not assume `A ⊆ B`. On a nondegenerate interval this says precisely
that `A` is dense in none of its nonempty open subintervals.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Chapter04

abbrev exercise_6_3_6_definition (A B : Set ℝ) : Prop :=
  IsNowhereDense ((Subtype.val : B → ℝ) ⁻¹' A)

abbrev NowhereDenseIn := exercise_6_3_6_definition

theorem exercise_6_3_6 (A B : Set ℝ) :
    NowhereDenseIn A B ↔ ∀ U : Set ℝ, IsOpen U → (U ∩ B).Nonempty →
      ¬ DenseIn (B ∩ A) (U ∩ B) := by
  change interior (closure ((Subtype.val : B → ℝ) ⁻¹' A)) = ∅ ↔ _
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    Subtype.image_preimage_coe]
  constructor
  · rintro he U hU ⟨x, hxU, hxB⟩ hd
    have hsub : (Subtype.val : B → ℝ) ⁻¹' U ⊆
        (Subtype.val : B → ℝ) ⁻¹' closure (B ∩ A) :=
      fun y hy => hd ⟨hy, y.property⟩
    have hi := interior_maximal hsub (hU.preimage continuous_subtype_val)
      (show (⟨x, hxB⟩ : B) ∈ (Subtype.val : B → ℝ) ⁻¹' U from hxU)
    rw [he] at hi
    exact hi
  · intro h
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨W, hsub, ho, hxW⟩ := mem_interior.mp hx
    obtain ⟨U, hU, hW⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp ho
    rw [← hW] at hsub hxW
    apply h U hU ⟨x.val, hxW, x.property⟩
    intro y hy
    exact hsub (show (⟨y, hy.2⟩ : B) ∈ (Subtype.val : B → ℝ) ⁻¹' U from hy.1)

abbrev RelativeNowhereDensityByRelativelyOpenSets := exercise_6_3_6

private theorem interval_subset_closure_interior {I : Set ℝ}
    (hI : I.OrdConnected) (hnt : I.Nontrivial) : I ⊆ closure (interior I) := by
  have hs : ∀ {a b : ℝ}, a ∈ I → b ∈ I → a < b → Icc a b ⊆ closure (interior I) := by
    intro a b ha hb hab
    rw [← closure_Ioo hab.ne]
    exact closure_mono (interior_maximal (Ioo_subset_Icc_self.trans (hI.out ha hb)) isOpen_Ioo)
  intro x hx
  obtain ⟨y, hy, hne⟩ := hnt.exists_ne x
  rcases lt_or_gt_of_ne hne with h | h
  · exact hs hy hx h ⟨h.le, le_rfl⟩
  · exact hs hx hy h ⟨le_rfl, h.le⟩

theorem exercise_6_3_5_iff (A I : Set ℝ) (hI : I.OrdConnected) (hnt : I.Nontrivial) :
    NowhereDenseIn A I ↔ ∀ a b : ℝ, a < b → Ioo a b ⊆ I → ¬ DenseIn A (Ioo a b) := by
  rw [exercise_6_3_6]
  constructor
  · intro h a b hab hsub hd
    obtain ⟨x, hx⟩ := nonempty_Ioo.mpr hab
    apply h (Ioo a b) isOpen_Ioo ⟨x, hx, hsub hx⟩
    intro y hy
    apply mem_closure_iff.mpr
    intro U hU hyU
    obtain ⟨z, ⟨hzU, hzI⟩, hzA⟩ := mem_closure_iff.mp (hd hy.1)
      (U ∩ Ioo a b) (hU.inter isOpen_Ioo) ⟨hyU, hy.1⟩
    exact ⟨z, hzU, hsub hzI, hzA⟩
  · rintro h U hU ⟨x, hxU, hxI⟩ hd
    have hne := mem_closure_iff.mp (interval_subset_closure_interior hI hnt hxI) U hU hxU
    obtain ⟨a, b, hab, hJ⟩ := (hU.inter isOpen_interior).exists_Ioo_subset hne
    apply h a b hab (fun _ hy => interior_subset (hJ hy).2)
    intro y hy
    exact closure_mono inter_subset_right (hd ⟨(hJ hy).1, interior_subset (hJ hy).2⟩)

abbrev NowhereDenseInAnIntervalByItsOpenSubintervals := exercise_6_3_5_iff

theorem exercise_6_3_5 :
    ∃ A : Set ℝ, NowhereDenseIn A (Icc 0 1) ∧ ¬ IsNowhereDense A := by
  refine ⟨Ioi 1, ?_, ?_⟩
  · have he : (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹' Ioi 1 = ∅ :=
      eq_empty_of_forall_notMem fun x hx => not_lt_of_ge x.property.2 hx
    change IsNowhereDense ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹' Ioi 1)
    rw [he]
    exact isNowhereDense_empty
  · intro h
    exact (p376_l15 _).mp h 1 2 (by norm_num) (fun _ hx => subset_closure hx.1)

abbrev NowhereDenseInUnitIntervalButNotGlobally := exercise_6_3_5

theorem exercise_6_3_6_a : NowhereDenseIn CountingPoints (Icc 0 10) := by
  have ht : (0 : ℝ) < 10 := by norm_num
  have hnt : (Icc (0 : ℝ) 10).Nontrivial :=
    ⟨0, ⟨le_rfl, ht.le⟩, 10, ⟨ht.le, le_rfl⟩, ht.ne⟩
  apply (exercise_6_3_5_iff _ _ ordConnected_Icc hnt).mpr
  exact fun a b hab _ => (p376_l15 _).mp example_6_4_2 a b hab

abbrev CountingPointsAreNowhereDenseInZeroToTen := exercise_6_3_6_a

private theorem not_nowhere_in_discrete {A B : Set ℝ} (hB : IsDiscrete B)
    (hne : (B ∩ A).Nonempty) : ¬ NowhereDenseIn A B := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨U, hU, hu⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hB x hx.1
  intro h
  have hd := (exercise_6_3_6 A B).mp h U hU
  rw [hu] at hd
  exact hd (singleton_nonempty x) (singleton_subset_iff.mpr (subset_closure hx))

private theorem integer_points_discrete : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
  Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range

theorem exercise_6_3_6_b : ¬ NowhereDenseIn CountingPoints (range ((↑) : ℤ → ℝ)) :=
  not_nowhere_in_discrete integer_points_discrete ⟨1, ⟨1, by simp⟩, ⟨0, by simp⟩⟩

abbrev CountingPointsAreNotNowhereDenseInTheIntegers := exercise_6_3_6_b

theorem exercise_6_3_6_c : ¬ NowhereDenseIn {4} CountingPoints := by
  have hsub : CountingPoints ⊆ range ((↑) : ℤ → ℝ) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨(n : ℤ) + 1, by simp⟩
  exact not_nowhere_in_discrete (integer_points_discrete.mono hsub)
    ⟨4, ⟨3, by norm_num⟩, mem_singleton _⟩

abbrev FourIsNotNowhereDenseInTheCountingPoints := exercise_6_3_6_c

end Bruckner.ElementaryRealAnalysis.Chapter06
