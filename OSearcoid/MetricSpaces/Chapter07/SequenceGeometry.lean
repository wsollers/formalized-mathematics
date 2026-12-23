import OSearcoid.MetricSpaces.Chapter07.FiniteSpan
import OSearcoid.MetricSpaces.Chapter07.Sequences
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter07

open Set Metric Filter Bornology Chapter02 Chapter06
open scoped Topology ENNReal

theorem example_7_12_3 {S : Set SquareSummableSequences} (present : S.Nonempty)
    (closed : IsClosed S) (convex : Convex ℝ S) (x : SquareSummableSequences) :
    ∃! y, Nearest x S y := by
  obtain ⟨y, member, minimizes⟩ :=
    exists_norm_eq_iInf_of_complete_convex present closed.isComplete convex x
  have nearest : Nearest x S y := by
    refine (p050_l10 _ _ _).mpr ⟨member, isMinOn_iff.mpr ?_⟩
    intro w inside
    change dist x y ≤ dist x w
    rw [dist_eq_norm, dist_eq_norm, minimizes]
    exact ciInf_le ⟨0, forall_mem_range.mpr fun _ => norm_nonneg _⟩ (⟨w, inside⟩ : S)
  refine ⟨y, nearest, fun w other => ?_⟩
  have less : dist x w ≤ dist x y :=
    (isMinOn_iff.mp ((p050_l10 _ _ _).mp other).2) y member
  have inner := (norm_eq_iInf_iff_real_inner_le_zero convex member).mp minimizes w other.1
  have square := pow_le_pow_left₀ dist_nonneg less 2
  rw [dist_eq_norm, dist_eq_norm, show x - w = (x - y) - (w - y) by abel,
    norm_sub_sq_real] at square
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (w - y)] : ‖w - y‖ = 0))
abbrev ClosedConvexSubsetsOfSquareSummableSequencesHaveUniqueProjections := @example_7_12_3

def unitVector (p : ℝ≥0∞) (i : ℕ) : lp (fun _ : ℕ => ℝ) p := lp.single p i 1

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem unitSeparation (i j : ℕ) (different : i ≠ j) :
    1 ≤ dist (unitVector p i) (unitVector p j) := by
  have positive : 0 < p := zero_lt_one.trans_le Fact.out
  rw [dist_eq_norm]
  refine le_trans ?_ (lp.norm_apply_le_norm positive.ne' (unitVector p i - unitVector p j) i)
  rw [lp.coeFn_sub, Pi.sub_apply, unitVector, unitVector, lp.single_apply_self,
    lp.single_apply_ne _ _ _ different]
  norm_num

theorem unitFamily : (range (unitVector p)).Infinite ∧ IsBounded (range (unitVector p)) ∧
    AccumulationPoints (range (unitVector p)) = ∅ := by
  have injective : Function.Injective (unitVector p) := by
    intro i j same
    by_contra distinct
    have lower := unitSeparation (p := p) i j distinct
    rw [same, dist_self] at lower
    exact zero_lt_one.not_ge lower
  refine ⟨infinite_range_of_injective injective, isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩,
    eq_empty_of_forall_notMem fun z near => ?_⟩
  · rintro _ ⟨i, rfl⟩
    have positive : 0 < p := zero_lt_one.trans_le Fact.out
    rw [unitVector, lp.norm_single positive]
    norm_num
  obtain ⟨selection, increasing, limit⟩ :=
    (theorem_6_7_2_v (x := unitVector p) (z := z)).mpr (.inr near)
  exact noCauchySelection (x := unitVector p) zero_lt_one
    (fun i j less => unitSeparation j i less.ne') increasing limit.cauchySeq

theorem noRelativeCompactness (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ definition_7_11_2 (lp (fun _ : ℕ => ℝ) p) := by
  intro property
  obtain ⟨infinite, bound, noLimit⟩ := unitFamily (p := p)
  exact (theorem_7_11_1_iii.mp property _ infinite bound).ne_empty noLimit

theorem example_7_12_3_failure :
    ¬ definition_7_11_2 SquareSummableSequences ∧
      ∀ x : SquareSummableSequences, ∃! y, Nearest x univ y :=
  ⟨noRelativeCompactness 2, example_7_12_3 univ_nonempty isClosed_univ (convex_univ)⟩
abbrev AmbientProjectionDoesNotImplyUniversalNearestPoints := example_7_12_3_failure

theorem p138_l27_family {S : Set SquareSummableSequences} (contains : ∀ n, unitVector 2 n ∈ S) :
    ¬ definition_7_11_2 S := by
  intro property
  let vectors : ℕ → S := fun n => ⟨unitVector 2 n, contains n⟩
  have bounded : IsBounded (range vectors) := by
    apply isBounded_image_subtype_val.mp
    rw [← range_comp]
    exact (unitFamily (p := 2)).2.1
  obtain ⟨_, _, increasing, limit⟩ := theorem_7_11_1_iv.mp property vectors bounded
  exact noCauchySelection (x := vectors) zero_lt_one
    (fun i j less => unitSeparation (p := 2) j i less.ne') increasing limit.cauchySeq
abbrev AnySquareSummableSubspaceContainingTheUnitVectorsFailsUniversalProjection := @p138_l27_family

theorem p139_l24 (x : BoundedSequences) : x ∈ range (unitVector ∞) ↔
    ∃ i, x i = 1 ∧ ∀ j, j ≠ i → x j = 0 := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, lp.single_apply_self _ _ _, fun _ different => lp.single_apply_ne _ _ _ different⟩
  rintro ⟨i, one, zero⟩
  refine ⟨i, lp.ext (funext fun j => ?_)⟩
  by_cases same : j = i
  · subst j
    exact (lp.single_apply_self _ _ _).trans one.symm
  exact (lp.single_apply_ne _ _ _ same).trans (zero _ same).symm
abbrev SupremumBasisExactlyTheSequencesWithOneSingleUnitEntry := p139_l24

theorem example_7_13_3_vectors :
    (range (unitVector ∞)).Infinite ∧ Diameter (range (unitVector ∞)) = 1 ∧
      AccumulationPoints (range (unitVector ∞)) = ∅ := by
  obtain ⟨infinite, _, absent⟩ := unitFamily (p := ∞)
  refine ⟨infinite, le_antisymm ?_ ?_, absent⟩
  · refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    have upper : dist (unitVector ∞ i) (unitVector ∞ j) ≤ 1 := by
      rw [dist_eq_norm, lp.norm_eq_ciSup]
      apply ciSup_le
      intro k
      rw [lp.coeFn_sub, Pi.sub_apply]
      have coordinate (index : ℕ) : unitVector ∞ index k = if k = index then 1 else 0 := by
        split
        · subst index
          exact lp.single_apply_self _ _ _
        exact lp.single_apply_ne _ _ _ ‹k ≠ index›
      rw [coordinate i, coordinate j]
      split_ifs <;> norm_num
    exact_mod_cast upper
  have lower : 1 ≤ dist (unitVector ∞ 0) (unitVector ∞ 1) := unitSeparation _ _ zero_ne_one
  exact (show (1 : EReal) ≤ (dist (unitVector ∞ 0) (unitVector ∞ 1) : EReal) by
    exact_mod_cast lower).trans (dist_le_diameter (mem_range_self 0) (mem_range_self 1))
abbrev SupremumUnitVectorsHaveDiameterOneWithoutAccumulation := example_7_13_3_vectors

theorem example_7_13_3 :
    ¬ definition_7_11_2 BoundedSequences ∧ ¬ FiniteDimensional ℝ BoundedSequences := by
  refine ⟨noRelativeCompactness ∞, fun finite => ?_⟩
  exact noRelativeCompactness ∞ (example_7_13_5 (E := BoundedSequences))
abbrev BoundedSequencesAreInfiniteDimensionalAndFailUniversalNearestPoints := example_7_13_3

end OSearcoid.MetricSpaces.Chapter07
