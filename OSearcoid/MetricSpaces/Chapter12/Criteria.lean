import OSearcoid.MetricSpaces.Chapter10.Extensions
import OSearcoid.MetricSpaces.Chapter04.Completeness
import OSearcoid.MetricSpaces.Chapter06.Subsequences
import Mathlib.Data.Set.Finite.Range

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter12

open Set Filter Metric Bornology Function Chapter01 Chapter04 Chapter06 Chapter07
open scoped Topology
universe u

def definition_12_1_1 {X : Type*} [MetricSpace X] (S : Set X) (family : Set (Set X)) :=
  (∀ U ∈ family, IsOpen U) ∧ S ⊆ ⋃₀ family
abbrev OpenCover {X : Type*} [MetricSpace X] := @definition_12_1_1 X _

def definition_12_1_1_sub {X : Type*} [MetricSpace X] (S : Set X)
    (family selected : Set (Set X)) :=
  OpenCover S family ∧ selected ⊆ family ∧ S ⊆ ⋃₀ selected
abbrev OpenSubcover {X : Type*} [MetricSpace X] := @definition_12_1_1_sub X _

def definition_12_1_2 {X : Type*} (family : Set (Set X)) :=
  ∀ selected ⊆ family, selected.Finite → selected.Nonempty → (⋂₀ selected).Nonempty
abbrev FiniteIntersectionProperty {X : Type*} := @definition_12_1_2 X

theorem p221_l25_counterexample :
    FiniteIntersectionProperty (∅ : Set (Set Empty)) ∧
      (univ : Set Empty) ⊆ ⋃₀ (∅ : Set (Set Empty)) := by
  refine ⟨fun _ sub _ ⟨U, member⟩ => (sub member).elim, fun x => nomatch x⟩
abbrev EmptyFamilyOnEmptyCarrierHasAnEmptyComplementCover := p221_l25_counterexample

-- `[Nonempty X]` added because of Errata OSearcoid-034.
theorem p221_l25_inhabited {X : Type*} [Nonempty X] (family : Set (Set X)) :
    FiniteIntersectionProperty family ↔
      ¬ ∃ selected ⊆ family, selected.Finite ∧ (univ : Set X) ⊆ ⋃ U ∈ selected, Uᶜ := by
  constructor
  · rintro property ⟨selected, sub, finite, covers⟩
    obtain ⟨U, member, _⟩ := mem_iUnion₂.mp (covers (mem_univ (Classical.arbitrary X)))
    obtain ⟨x, common⟩ := property selected sub finite ⟨U, member⟩
    obtain ⟨V, chosen, missed⟩ := mem_iUnion₂.mp (covers (mem_univ x))
    exact missed (mem_sInter.mp common _ chosen)
  intro noCover selected sub finite _
  by_contra empty
  refine noCover ⟨selected, sub, finite, fun x _ => ?_⟩
  by_contra absent
  exact empty ⟨x, mem_sInter.mpr fun U member => by
    by_contra missed
    exact absent (mem_iUnion₂.mpr ⟨U, member, missed⟩)⟩
abbrev FiniteIntersectionDualityOnInhabitedCarriers := @p221_l25_inhabited

variable {X : Type u} [MetricSpace X]

theorem theorem_12_2_2 (S : Set X) :
    IsCompact S ↔ ∀ family, OpenCover S family →
      ∃ selected, selected.Finite ∧ OpenSubcover S family selected := by
  classical
  constructor
  · intro compact family cover
    obtain ⟨selected, sub, finite, covers⟩ := compact.elim_finite_subcover_image
      (b := family) (c := id) cover.1 (by simpa [sUnion_eq_biUnion] using cover.2)
    exact ⟨selected, finite, cover, sub, by simpa [sUnion_eq_biUnion] using covers⟩
  intro criterion
  apply isCompact_of_finite_subcover
  intro ι sets opened covers
  have cover : OpenCover S (range sets) :=
    ⟨by rintro _ ⟨i, rfl⟩; exact opened i, by simpa using covers⟩
  obtain ⟨selected, finite, _, sub, smaller⟩ := criterion _ cover
  have representatives (U : selected) : ∃ i, sets i = U.val := sub U.property
  choose index identifies using representatives
  letI := finite.fintype
  refine ⟨Finset.univ.image index, fun x member => ?_⟩
  obtain ⟨U, chosen, inside⟩ := mem_sUnion.mp (smaller member)
  exact mem_iUnion₂.mpr ⟨index ⟨U, chosen⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
    by rw [identifies]; exact inside⟩
abbrev AmbientOpenCoversTestSubsetCompactness := @theorem_12_2_2

theorem theorem_12_1_3_i :
    CompactSpace X ↔ ∀ family, OpenCover (univ : Set X) family →
      ∃ selected, selected.Finite ∧ OpenSubcover univ family selected :=
  isCompact_univ_iff.symm.trans (theorem_12_2_2 _)
abbrev CompactSpaceByFiniteOpenSubcovers := @theorem_12_1_3_i

theorem theorem_12_1_3_ii :
    CompactSpace X ↔ ∀ {ι : Type u} (center : ι → X) (radius : ι → ℝ),
      (∀ i, 0 < radius i) → univ ⊆ ⋃ i, ball (center i) (radius i) →
      ∃ indices : Finset ι, univ ⊆ ⋃ i ∈ indices, ball (center i) (radius i) := by
  classical
  constructor
  · intro compact ι center radius _ cover
    exact isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_ball) cover
  intro criterion
  apply isCompact_univ_iff.mp
  apply isCompact_of_finite_subcover
  intro ι sets opened covers
  choose index contains using fun x : X => mem_iUnion.mp (covers (mem_univ x))
  choose radius positive inside using fun x => Metric.isOpen_iff.mp (opened (index x)) x (contains x)
  obtain ⟨points, selected⟩ := criterion id radius positive
    (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (positive x)⟩)
  refine ⟨points.image index, fun x member => ?_⟩
  obtain ⟨y, chosen, nearby⟩ := mem_iUnion₂.mp (selected member)
  exact mem_iUnion₂.mpr ⟨index y, Finset.mem_image_of_mem _ chosen, inside y nearby⟩
abbrev CompactSpaceByFinitePositiveBallSubcovers := @theorem_12_1_3_ii

theorem p222_l40 {family : Set (Set X)} (closed : ∀ F ∈ family, IsClosed F)
    (empty : ⋂₀ family = ∅) :
    (univ : Set X) ⊆ ⋃ F ∈ family, ⋃ a ∈ Fᶜ, eball a (infEDist a F) := by
  intro x _
  obtain ⟨F, member, outside⟩ : ∃ F ∈ family, x ∉ F := by
    by_contra! all
    have impossible := mem_sInter.mpr all
    rw [empty] at impossible
    exact impossible
  exact mem_iUnion₂.mpr ⟨F, member, mem_iUnion₂.mpr ⟨x, outside,
    mem_eball_self (infEDist_pos_iff_notMem_closure.mpr
      (by rwa [(closed F member).closure_eq]))⟩⟩
abbrev ClearanceBallsCoverWhenTheClosedIntersectionIsEmpty := @p222_l40

theorem p223_l14 {family : Set (Set X)} {F : Set X} (member : F ∈ family) (a : X) :
    Disjoint (eball a (infEDist a F)) (⋂₀ family) := by
  refine Set.disjoint_left.mpr fun x near common => ?_
  have lower := infEDist_le_edist_of_mem (x := a) (mem_sInter.mp common F member)
  rw [edist_comm] at lower
  exact (mem_eball.mp near).not_ge lower
abbrev ClearanceBallMissesTheCommonIntersection := @p223_l14

theorem p223_l06 {family selected : Set (Set X)} (nest : Nest family)
    (finite : selected.Finite) (sub : selected ⊆ family) (someSet : selected.Nonempty) :
    ⋂₀ selected ∈ selected := by
  induction selected, finite using Set.Finite.induction_on with
  | empty => exact (not_nonempty_empty someSet).elim
  | @insert U rest _ _ previous =>
    rw [sInter_insert]
    rcases rest.eq_empty_or_nonempty with rfl | inhabited
    · simp
    have smallest := previous (fun _ member => sub (Or.inr member)) inhabited
    rcases nest.ordered U (sub (Or.inl rfl)) _ (sub (Or.inr smallest)) with left | right
    · rw [inter_eq_self_of_subset_left left]; exact Or.inl rfl
    · rw [inter_eq_self_of_subset_right right]; exact Or.inr smallest
abbrev FiniteNonemptySubnestHasALeastMember := @p223_l06

theorem p223_l08 {family : Set (Set X)} (nest : Nest family) :
    FiniteIntersectionProperty family :=
  fun _ sub finite inhabited => nest.inhabited _ (sub (p223_l06 nest finite sub inhabited))
abbrev NestsHaveTheFiniteIntersectionProperty := @p223_l08

def closedIntersectionTest (X : Type*) [MetricSpace X] :=
  ∀ family : Set (Set X), (∀ U ∈ family, IsClosed U) →
    FiniteIntersectionProperty family → (⋂₀ family).Nonempty

def descendingTest (X : Type*) [MetricSpace X] :=
  ∀ sets : ℕ → Set X, (∀ n, (sets n).Nonempty) → (∀ n, IsClosed (sets n)) →
    (∀ n, sets (n+1) ⊆ sets n) → (⋂ n, sets n).Nonempty

theorem theorem_12_1_3_vi :
    CompactSpace X ↔ ∀ sequence : ℕ → X, ∃ z, subsequenceLimit sequence z := by
  rw [← isCompact_univ_iff, isCompact_iff_isSeqCompact]
  constructor
  · intro compact sequence
    obtain ⟨z, _, converges⟩ := compact (fun n => mem_univ (sequence n))
    exact ⟨z, converges⟩
  intro extraction sequence _
  obtain ⟨z, limit⟩ := extraction sequence
  exact ⟨z, trivial, limit⟩
abbrev CompactSpaceByStrictSubsequenceExtraction := @theorem_12_1_3_vi

theorem p223_l17 (descending : descendingTest X) (sequence : ℕ → X) :
    ∃ z, subsequenceLimit sequence z := by
  obtain ⟨z, common⟩ := descending (fun n => closure (SequenceTail sequence n))
    (fun n => ⟨sequence n, subset_closure (mem_image_of_mem sequence (mem_Ici.mpr (le_refl n)))⟩)
    (fun _ => isClosed_closure)
    (fun n => closure_mono (image_mono (Ici_subset_Ici.mpr (Nat.le_succ n))))
  exact ⟨z, theorem_6_7_2_iii.mpr (mem_iInter.mp common)⟩
abbrev DescendingIntersectionAppliedToTailClosures := @p223_l17

theorem nestsToSequences (criterion : p085_l23 X) : descendingTest X := by
  intro sets inhabited closed step
  have decreasing : Antitone sets := antitone_nat_of_succ_le step
  have nest : Nest (range sets) := by
    refine ⟨range_nonempty _, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩; exact inhabited n
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact (le_total n m).imp (fun h => decreasing h) (fun h => decreasing h)
  rw [← sInter_range]
  exact criterion _ nest (by rintro _ ⟨n, rfl⟩; exact closed n)

theorem closedToNests (criterion : closedIntersectionTest X) : p085_l23 X :=
  fun _ nest closed => criterion _ closed (p223_l08 nest)

theorem theorem_12_1_3_iii [Nonempty X] : CompactSpace X ↔ closedIntersectionTest X := by
  refine ⟨fun compact family closed property => CompactSpace.nonempty_sInter closed ?_,
    fun criterion => theorem_12_1_3_vi.mpr (p223_l17 (nestsToSequences (closedToNests criterion)))⟩
  intro selected sub finite
  rcases selected.eq_empty_or_nonempty with rfl | inhabited
  · simp
  exact property _ sub finite inhabited
abbrev CompactSpaceByClosedFiniteIntersections := @theorem_12_1_3_iii

theorem theorem_12_1_3_iv [Nonempty X] : CompactSpace X ↔ p085_l23 X :=
  ⟨fun compact => closedToNests (theorem_12_1_3_iii.mp compact),
    fun nests => theorem_12_1_3_vi.mpr (p223_l17 (nestsToSequences nests))⟩
abbrev CompactSpaceByClosedNests := @theorem_12_1_3_iv

theorem theorem_12_1_3_v [Nonempty X] : CompactSpace X ↔ descendingTest X :=
  ⟨fun compact => nestsToSequences (theorem_12_1_3_iv.mp compact),
    fun descending => theorem_12_1_3_vi.mpr (p223_l17 descending)⟩
abbrev CompactSpaceByDescendingSequencesOfClosedSets := @theorem_12_1_3_v

theorem theorem_12_1_3_vii :
    CompactSpace X ↔ CompleteSpace X ∧ TotallyBounded (univ : Set X) := by
  rw [← isCompact_univ_iff, isCompact_iff_totallyBounded_isComplete,
    completeSpace_iff_isComplete_univ, and_comm]
abbrev CompactSpaceByCompletenessAndTotalBoundedness := @theorem_12_1_3_vii

theorem theorem_12_1_3_viii :
    CompactSpace X ↔ IsBounded (univ : Set X) ∧ definition_7_11_2 X :=
  Chapter09.definition_9_1_4 X
abbrev CompactSpaceByBoundednessAndNearestPoints := @theorem_12_1_3_viii

theorem theorem_12_1_3_ix [Nonempty X] :
    CompactSpace X ↔ ∃ f : cantorSet → X, Continuous f ∧ Surjective f := by
  constructor
  · intro compact
    obtain ⟨f, uniform, onto⟩ := Chapter10.example_10_9_7 X
    exact ⟨f, uniform.continuous, onto⟩
  rintro ⟨f, continuous, onto⟩
  letI : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  exact isCompact_univ_iff.mp (onto.range_eq ▸ isCompact_range continuous)
abbrev InhabitedCompactMetricSpacesAreExactlyCantorImages := @theorem_12_1_3_ix

def extremeValueTest (X : Type*) [MetricSpace X] :=
  ∀ f : X → ℝ, Continuous f → IsBounded (range f) ∧
    (∃ a, ∀ b, f a ≤ f b) ∧ (∃ a, ∀ b, f b ≤ f a)

theorem p223_l36 [Nonempty X] (extrema : extremeValueTest X) :
    IsBounded (univ : Set X) ∧ definition_7_11_2 X := by
  constructor
  · let origin := Classical.arbitrary X
    obtain ⟨_, _, point, maximum⟩ := extrema (fun x => dist x origin) (continuous_id.dist continuous_const)
    exact (isBounded_iff_subset_closedBall origin).mpr ⟨_, fun x _ => maximum x⟩
  apply theorem_7_11_1_ii.mpr
  intro _ profile valid
  have continuous : Continuous profile := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
    exact ⟨by linarith [(valid.2 y x).1, dist_comm x y], (valid.2 x y).1⟩
  exact (extrema profile continuous).2.1
abbrev RealExtremaControlDistancesAndPointlikeMinima := @p223_l36

theorem theorem_12_1_3_x [Nonempty X] : CompactSpace X ↔ extremeValueTest X := by
  refine ⟨?_, fun extrema => theorem_12_1_3_viii.mpr (p223_l36 extrema)⟩
  intro compact f continuous
  obtain ⟨a, _, minimum⟩ := isCompact_univ.exists_isMinOn univ_nonempty continuous.continuousOn
  obtain ⟨b, _, maximum⟩ := isCompact_univ.exists_isMaxOn univ_nonempty continuous.continuousOn
  exact ⟨(isCompact_range continuous).isBounded, ⟨a, fun _ => minimum trivial⟩,
    ⟨b, fun _ => maximum trivial⟩⟩
abbrev CompactSpaceByBoundedRealMapsAttainingBothBounds := @theorem_12_1_3_x

theorem p223_l51 {test : Prop} (criterion : Nonempty X → (CompactSpace X ↔ test)) :
    CompactSpace X ↔ IsEmpty X ∨ test := by
  cases isEmpty_or_nonempty X with
  | inl empty => exact ⟨fun _ => Or.inl empty, fun _ => inferInstance⟩
  | inr inhabited =>
    exact ⟨fun compact => Or.inr ((criterion inhabited).mp compact),
      fun either => (criterion inhabited).mpr (either.resolve_left (not_isEmpty_iff.mpr inhabited))⟩
abbrev EmptySpaceAlternativeForEveryInhabitedCriterion := @p223_l51

end OSearcoid.MetricSpaces.Chapter12
