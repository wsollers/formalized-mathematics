import OSearcoid.MetricSpaces.Chapter12.CompactSets
import OSearcoid.MetricSpaces.Chapter02.PointDistance

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter12

open Set Metric Chapter02
open scoped ENNReal

theorem p223_l40_counterexample (x : unitInterval) :
    OpenCover univ ({univ} : Set (Set unitInterval)) ∧
      (⨆ U ∈ ({univ} : Set (Set unitInterval)), PointDistance x Uᶜ) = ∞ := by
  simp [OpenCover, definition_12_1_1, (example_2_2_2 x).2]
abbrev TheWholeSpaceCoverHasInfiniteComplementClearance := p223_l40_counterexample

variable {X : Type*} [MetricSpace X] [CompactSpace X]

-- `proper` added because of Errata OSearcoid-007.
theorem p223_l43 {family : Set (Set X)} (cover : OpenCover univ family)
    (proper : ∀ U ∈ family, U ≠ univ) :
    LipschitzWith 1 (fun x : X => ⨆ U : family, infDist x (U.val)ᶜ) := by
  have upper (x : X) : BddAbove (range (fun U : family => infDist x (U.val)ᶜ)) := by
    refine ⟨diam (univ : Set X), forall_mem_range.mpr fun U => ?_⟩
    obtain ⟨y, outside⟩ := Set.nonempty_compl.mpr (proper U U.property)
    exact (infDist_le_dist_of_mem outside).trans
      (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y))
  apply LipschitzWith.of_le_add
  intro x y
  obtain ⟨U, member, _⟩ := mem_sUnion.mp (cover.2 (mem_univ x))
  letI : Nonempty family := ⟨⟨U, member⟩⟩
  exact ciSup_le fun V =>
    (infDist_le_infDist_add_dist (x := x) (y := y) (s := V.valᶜ)).trans
      (add_le_add (le_ciSup (upper y) V) le_rfl)
abbrev ProperCoverClearanceIsOneLipschitzOnACompactSpace := @p223_l43

theorem p223_l44 [Nonempty X] {family : Set (Set X)} (cover : OpenCover univ family)
    (proper : ∀ U ∈ family, U ≠ univ) :
    ∃ w : X, 0 < (⨆ U : family, infDist w (U.val)ᶜ) ∧
      ∀ x : X, (⨆ U : family, infDist w (U.val)ᶜ) ≤ ⨆ U : family, infDist x (U.val)ᶜ := by
  obtain ⟨w, _, minimum⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (p223_l43 cover proper).continuous.continuousOn
  obtain ⟨U, member, inside⟩ := mem_sUnion.mp (cover.2 (mem_univ w))
  have bound : BddAbove (range (fun V : family => infDist w (V.val)ᶜ)) := by
    refine ⟨diam (univ : Set X), forall_mem_range.mpr fun V => ?_⟩
    obtain ⟨z, outside⟩ := Set.nonempty_compl.mpr (proper V.val V.property)
    exact (infDist_le_dist_of_mem outside).trans
      (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ w) (mem_univ z))
  have positive := ((cover.1 U member).isClosed_compl.notMem_iff_infDist_pos
    (Set.nonempty_compl.mpr (proper U member))).mp (show w ∉ Uᶜ from fun missed => missed inside)
  exact ⟨w, positive.trans_le (le_ciSup bound ⟨U, member⟩), fun x => minimum (mem_univ x)⟩
abbrev TheProperCoverClearanceHasAPositiveMinimum := @p223_l44

-- The radius is smaller than the minimum because of Errata OSearcoid-035.
theorem p223_l48_smaller {family : Set (Set X)} (cover : OpenCover univ family) :
    ∃ r > 0, ∀ x : X, ∃ U ∈ family, ball x r ⊆ U := by
  obtain ⟨r, positive, inside⟩ :=
    lebesgue_number_lemma_of_metric_sUnion isCompact_univ cover.1 cover.2
  exact ⟨r, positive, fun x => inside x (mem_univ x)⟩
abbrev APositiveUniformCoverRadiusExistsWithoutChoosingTheSharpSupremum := @p223_l48_smaller

private abbrev Inner := Ioo (0 : ℝ) 1
private def puncture (r : Inner) : unitInterval := ⟨r.val, r.property.1.le, r.property.2.le⟩
private def punctured (r : Inner) := ({puncture r} : Set unitInterval)ᶜ
private def gap (x : unitInterval) := ⨆ r : Inner, infDist x (punctured r)ᶜ

theorem p223_l48_counterexample :
    OpenCover univ (range punctured) ∧ IsLeast (range gap) (1/2) ∧
      ∃ x : unitInterval, ∀ U ∈ range punctured, ¬ ball x (1/2) ⊆ U := by
  let middle : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  letI : Nonempty Inner := ⟨⟨1/2, by constructor <;> norm_num⟩⟩
  have formula (x : unitInterval) (r : Inner) :
      infDist x (punctured r)ᶜ = |x.val - r.val| := by
    simp [punctured, puncture, infDist_singleton, Subtype.dist_eq, Real.dist_eq]
  have lower (x : unitInterval) : 1/2 ≤ gap x := by
    have bound : BddAbove (range (fun r : Inner => infDist x (punctured r)ᶜ)) := by
      refine ⟨1, forall_mem_range.mpr fun r => ?_⟩
      rw [formula, abs_le]
      constructor <;> linarith [x.property.1, x.property.2, r.property.1, r.property.2]
    have all : Icc (0 : ℝ) 1 ⊆ {r | |x.val-r| ≤ gap x} := by
      rw [← closure_Ioo zero_ne_one]
      apply closure_minimal _ (isClosed_le (by fun_prop) continuous_const)
      intro r member
      exact (formula x ⟨r, member⟩).symm.trans_le (le_ciSup bound ⟨r, member⟩)
    have first : |x.val-0| ≤ gap x := all (left_mem_Icc.mpr zero_le_one)
    have last : |x.val-1| ≤ gap x := all (right_mem_Icc.mpr zero_le_one)
    linarith [le_abs_self (x.val-0), neg_le_abs (x.val-1)]
  refine ⟨⟨?_, ?_⟩, ⟨⟨middle, le_antisymm ?_ (lower middle)⟩,
    forall_mem_range.mpr lower⟩, middle, ?_⟩
  · rintro _ ⟨r, rfl⟩; exact isClosed_singleton.isOpen_compl
  · intro x _
    let a : Inner := ⟨1/3, by constructor <;> norm_num⟩
    let b : Inner := ⟨2/3, by constructor <;> norm_num⟩
    by_cases first : x = puncture a
    · exact mem_sUnion.mpr ⟨_, mem_range_self b, by
        rw [first]; change puncture a ≠ puncture b
        intro equal; have := congrArg Subtype.val equal; norm_num [puncture, a, b] at this⟩
    exact mem_sUnion.mpr ⟨_, mem_range_self a, first⟩
  · apply ciSup_le
    intro r
    rw [formula, abs_le]
    change -(1/2 : ℝ) ≤ 1/2-r.val ∧ 1/2-r.val ≤ 1/2
    constructor <;> linarith [r.property.1, r.property.2]
  rintro _ ⟨r, rfl⟩ sub
  have inside : puncture r ∈ ball middle (1/2) := by
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    change -(1/2 : ℝ) < r.val-1/2 ∧ r.val-1/2 < 1/2
    constructor <;> linarith [r.property.1, r.property.2]
  exact sub inside rfl
abbrev TheMinimumOfSupremalClearancesNeedNotBeAnAdmissibleRadius := p223_l48_counterexample

theorem p227_l07_counterexample :
    (∀ S ∈ (∅ : Set (Set ℝ)), IsCompact S) ∧ ¬ IsCompact (⋂₀ (∅ : Set (Set ℝ))) := by
  simpa [isCompact_univ_iff] using example_12_1_4_line.2
abbrev TheEmptyIntersectionInTheRealLineIsNotCompact := p227_l07_counterexample

end OSearcoid.MetricSpaces.Chapter12
