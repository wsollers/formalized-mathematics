import OSearcoid.MetricSpaces.Chapter07.Total
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter07

open Set Filter Metric Bornology Chapter01 Chapter02 Chapter04 Chapter06
open scoped Topology

def totalFor {X : Type*} (space : MetricSpace X) (S : Set X) :=
  letI := space
  TotallyBounded S

def boundedToTotal (X : Type*) [MetricSpace X] :=
  ∀ S : Set X, IsBounded S → TotallyBounded S

theorem p134_l14 {i j : ℕ} (different : i ≠ j) :
    uniformGap coordinate (spike i) (spike j) = 1 := by
  refine le_antisymm (ciSup_le ?_) ?_
  · intro k
    unfold coordinate spike floorPoint
    split_ifs <;> norm_num
  have lower := p300_l62 (spike i) (spike j) i
  change dist (coordinate (spike i) i) (coordinate (spike j) i) ≤ _ at lower
  simpa [spike, coordinate, floorPoint, different, Real.dist_eq] using lower
abbrev DistinctCubeSpikesAreOneUnitApart := @p134_l14

theorem example_7_10_1 :
    boundedFor question_6_5_2_metric.toSpace (range spike) ∧
    ¬ totalFor question_6_5_2_metric.toSpace (range spike) := by
  letI := question_6_5_2_metric.toSpace
  constructor
  · exact isBounded_closedBall.subset (show range spike ⊆ closedBall (fun _ => floorPoint) 1 by
      rintro _ ⟨n, rfl⟩; exact (p107_l03 n).le)
  intro total
  obtain ⟨_, increasing, cauchy⟩ := example_7_8_4 (x := spike) total
  exact noCauchySelection (x := spike) zero_lt_one
    (fun _ _ less => (p134_l14 less.ne').ge) increasing cauchy
abbrev CountableCubeSpikesAreBoundedButNotTotallyBounded := example_7_10_1

variable {ι : Type*} [Fintype ι] [Nonempty ι] {E : ι → Type*} [∀ i, MetricSpace (E i)]
  {d : (∀ i, E i) → (∀ i, E i) → ℝ}

theorem p134_l38 (conserving : definition_1_6_2 d) (center u v : ∀ i, E i)
    {r : ℝ} (positive : 0 < r)
    (left : ∀ i, dist (u i) (center i) ≤ r / (2 * Fintype.card ι))
    (right : ∀ i, dist (v i) (center i) ≤ r / (2 * Fintype.card ι)) :
    d u v ≤ r := by
  have size : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  calc
    d u v ≤ sumDistance u v := (conserving.2 u v).2
    _ ≤ ∑ _i : ι, r / Fintype.card ι := by
      apply Finset.sum_le_sum
      intro i _
      have half : r / (2 * Fintype.card ι) = r / Fintype.card ι / 2 := by field_simp
      linarith [left i, right i, dist_triangle_right (u i) (v i) (center i)]
    _ = r := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ size.ne']
abbrev CoordinateHalfScaleBoxesHaveControlledDiameter := @p134_l38

theorem theorem_7_10_2 (conserving : definition_1_6_2 d) (S : Set (∀ i, E i)) :
    totalFor conserving.1.toSpace S ↔ ∀ i, TotallyBounded ((fun x => x i) '' S) := by
  have cover : totalFor conserving.1.toSpace S ↔ ∀ r > 0,
      ∃ C : Set (∀ i, E i), C.Finite ∧ ∀ x ∈ S, ∃ c ∈ C, d x c < r := by
    have criterion := @Metric.totallyBounded_iff _ conserving.1.toSpace.toPseudoMetricSpace S
    simp only [Set.subset_def, mem_iUnion₂, exists_prop, mem_ball] at criterion
    exact criterion
  rw [cover]
  constructor
  · intro total i
    apply Metric.totallyBounded_iff.mpr
    intro r positive
    obtain ⟨C, finite, covers⟩ := total r positive
    refine ⟨_, finite.image (fun x => x i), ?_⟩
    rintro _ ⟨x, member, rfl⟩
    obtain ⟨c, chosen, small⟩ := covers x member
    exact mem_iUnion₂.mpr ⟨c i, mem_image_of_mem _ chosen,
      ((dist_le_pi_dist x c i).trans (conserving.2 x c).1).trans_lt small⟩
  intro totals r positive
  have size : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  choose C finite covers using fun i => Metric.totallyBounded_iff.mp (totals i)
    _ (div_pos positive size)
  refine ⟨_, Set.Finite.pi finite, fun x member => ?_⟩
  choose c chosen small using fun i => mem_iUnion₂.mp (covers i ⟨x, member, rfl⟩)
  exact ⟨c, fun i _ => chosen i, p081_l29 conserving positive c x fun i => mem_ball.mp (small i)⟩
abbrev TotalBoundednessExactlyByConservingProjections := @theorem_7_10_2

variable [∀ i, Nonempty (E i)]

theorem corollary_7_10_3 (conserving : definition_1_6_2 d) :
    (∀ S, boundedFor conserving.1.toSpace S → totalFor conserving.1.toSpace S) ↔
      ∀ i, boundedToTotal (E i) := by
  classical
  constructor
  · intro product i A bound
    let base : ∀ j, E j := fun j => Classical.arbitrary _
    let line : E i → (∀ j, E j) := fun x => Function.update base i x
    have bounds : boundedFor conserving.1.toSpace (line '' A) := by
      apply (theorem_7_2_1 conserving _).mpr
      intro j
      by_cases same : j = i
      · subst j
        simpa [image_image, line] using bound
      apply (isBounded_singleton (x := base j)).subset
      rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩
      simp [line, same]
    have total := (theorem_7_10_2 conserving _).mp (product _ bounds) i
    simpa [image_image, line] using total
  intro coordinates S bound
  exact (theorem_7_10_2 conserving S).mpr fun i =>
    coordinates i _ ((theorem_7_2_1 conserving _).mp bound i)
abbrev BoundedImpliesTotallyBoundedFactorwise := @corollary_7_10_3

theorem example_7_10_4_real {n : ℕ} [NeZero n]
    {metric : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (conserving : definition_1_6_2 (X := fun _ : Fin n => ℝ) metric) :
    ∀ S, boundedFor conserving.1.toSpace S → totalFor conserving.1.toSpace S :=
  (corollary_7_10_3 conserving).mpr fun _ _ => theorem_7_8_5
abbrev BoundedRealTuplesAreTotallyBounded := @example_7_10_4_real

theorem example_7_10_4_complex {n : ℕ} [NeZero n]
    {metric : (Fin n → ℂ) → (Fin n → ℂ) → ℝ}
    (conserving : definition_1_6_2 (X := fun _ : Fin n => ℂ) metric) :
    ∀ S, boundedFor conserving.1.toSpace S → totalFor conserving.1.toSpace S :=
  (corollary_7_10_3 conserving).mpr fun _ _ bound =>
    bound.isCompact_closure.totallyBounded.subset subset_closure
abbrev BoundedComplexTuplesAreTotallyBounded := @example_7_10_4_complex

def completeFor {X : Type*} (space : MetricSpace X) :=
  letI := space
  CompleteSpace X

theorem p139_l10 (conserving : definition_1_6_2 d) :
    completeFor conserving.1.toSpace ↔ ∀ i, CompleteSpace (E i) := by
  classical
  have criterion : completeFor conserving.1.toSpace ↔
      ∀ x : ℕ → (∀ i, E i), cauchyFor conserving.1.toSpace x →
        ∃ z, convergesFor conserving.1.toSpace x z := by
    letI := conserving.1.toSpace
    exact universalIffComplete.symm.trans (theorem_6_11_3 _)
  rw [criterion]
  simp_rw [theorem_6_10_1 conserving, theorem_6_5_1 (theorem_4_5_1 conserving)]
  constructor
  · intro product i
    apply Metric.complete_of_cauchySeq_tendsto
    intro x cauchy
    let base : ∀ j, E j := fun j => Classical.arbitrary _
    let lift (n : ℕ) := Function.update base i (x n)
    have lifted (j : ι) : CauchySeq (fun n => lift n j) := by
      by_cases same : j = i
      · subst j; simpa [lift] using cauchy
      simpa [lift, same] using (tendsto_const_nhds (x := base j) (f := atTop (α := ℕ))).cauchySeq
    simpa [lift] using product lift lifted i
  intro complete x cauchy i
  letI := complete i
  exact cauchySeq_tendsto_of_complete (cauchy i)
abbrev CompletenessOfConservingProductsIsCoordinatewise := @p139_l10

end OSearcoid.MetricSpaces.Chapter07
