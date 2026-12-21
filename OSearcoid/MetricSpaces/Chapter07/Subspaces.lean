import OSearcoid.MetricSpaces.Chapter07.Nearest
import OSearcoid.MetricSpaces.Chapter04.OpenClosed
import Mathlib.Analysis.Complex.Norm

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter07

open Set Filter Bornology Metric Chapter01 Chapter02 Chapter04 Chapter06
open scoped Topology
variable {X : Type*} [MetricSpace X]

theorem totalOnSubtype (total : boundedToTotal X) (S : Set X) : boundedToTotal S := by
  intro A bound
  exact (totallyBounded_image_iff isometry_subtype_coe.isUniformInducing).mp
    (total _ (isBounded_image_subtype_val.mpr bound))

theorem closedOfNearest {S : Set X} (property : definition_7_11_2 S) : IsClosed S :=
  (completeSpace_coe_iff_isComplete.mp (theorem_7_11_1_v.mp property).1).isClosed

theorem theorem_7_12_1 (ambient : definition_7_11_2 X) (S : Set X) :
    definition_7_11_2 S ↔ IsClosed S := by
  obtain ⟨complete, total⟩ := theorem_7_11_1_v.mp ambient
  exact ⟨closedOfNearest, fun closed => theorem_7_11_1_v.mpr
    ⟨closed.isComplete.completeSpace_coe, totalOnSubtype total S⟩⟩
abbrev NearestPointSubspacesExactlyClosedSubspaces := @theorem_7_12_1

def deletedLine := {x : ℝ | x ≠ 0}

theorem example_7_11_4_line : boundedToTotal deletedLine ∧ ¬ definition_7_11_2 deletedLine := by
  refine ⟨totalOnSubtype (fun _ => theorem_7_8_5) _, fun property => ?_⟩
  have member := (closedOfNearest property).mem_of_tendsto example_6_1_7
    (Eventually.of_forall fun n => (reciprocalBounds n).1.ne')
  exact member rfl
abbrev PuncturedLineHasTotallyBoundedBoundedSetsButNoUniversalNearestPoints :=
  example_7_11_4_line

def puncturedAxis := (fun x : ℝ => (x : ℂ)) '' deletedLine

theorem p137_l42 : ¬ ∃ z, Nearest Complex.I puncturedAxis z := by
  rintro ⟨z, nearest⟩
  obtain ⟨⟨x, nonzero, rfl⟩, minimal⟩ := (p050_l10 _ _ _).mp nearest
  change x ≠ 0 at nonzero
  have half : x/2 ∈ deletedLine := div_ne_zero nonzero (by norm_num)
  have less : dist Complex.I (x : ℂ) ≤ dist Complex.I ((x/2 : ℝ) : ℂ) :=
    (isMinOn_iff.mp minimal) _ (mem_image_of_mem _ half)
  have squares := pow_le_pow_left₀ dist_nonneg less 2
  simp only [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.I_re, Complex.ofReal_re, Complex.sub_im, Complex.I_im,
    Complex.ofReal_im] at squares
  nlinarith [sq_pos_of_ne_zero nonzero]
abbrev ImaginaryUnitHasNoClosestNonzeroReal := p137_l42

theorem p137_l46 (T : Type*) (x : ℕ → T) :
    cauchyFor (example_1_1_7 T).toSpace x ↔ ∃ z, ∀ᶠ n in atTop, x n = z := by
  classical
  letI := (example_1_1_7 T).toSpace
  constructor
  · intro cauchy
    obtain ⟨k, close⟩ := Metric.cauchySeq_iff'.mp cauchy 1 zero_lt_one
    refine ⟨x k, eventually_atTop.mpr ⟨k, fun n later => ?_⟩⟩
    by_contra different
    have small : Chapter01.discrete (x n) (x k) < 1 := close n later
    simp [Chapter01.discrete, different] at small
  rintro ⟨z, stable⟩
  have agrees : (fun _ : ℕ => z) =ᶠ[atTop] x := stable.mono fun _ equal => equal.symm
  exact (tendsto_const_nhds.congr' agrees).cauchySeq
abbrev DiscreteCauchySequencesAreEventuallyConstant := @p137_l46

theorem example_7_11_4_discrete (T : Type*) [Infinite T] :
    letI := (example_1_1_7 T).toSpace
    CompleteSpace T ∧ AccumulationPoints (univ : Set T) = ∅ ∧ ¬ definition_7_11_2 T := by
  classical
  letI := (example_1_1_7 T).toSpace
  have noLimit : AccumulationPoints (univ : Set T) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x limit
    obtain ⟨y, _, different, near⟩ := accumulation_iff.mp limit 1 zero_lt_one
    change Chapter01.discrete x y < 1 at near
    simp [Chapter01.discrete, different.symm] at near
  refine ⟨Metric.complete_of_cauchySeq_tendsto ?_, noLimit, fun property => ?_⟩
  · intro x cauchy
    obtain ⟨z, stable⟩ := (p137_l46 T x).mp cauchy
    exact ⟨z, tendsto_const_nhds.congr' (stable.mono fun _ equal => equal.symm)⟩
  have bounds := example_7_8_6 (univ : Set T) infinite_univ
  exact bounds.2 ((theorem_7_11_1_v.mp property).2 _ bounds.1)
abbrev InfiniteDiscreteMetricIsCompleteButLacksNearestPointProperty :=
  @example_7_11_4_discrete

theorem example_7_12_2_closed {S : Set ℝ} (closed : IsClosed S) : definition_7_11_2 S :=
  (theorem_7_12_1 example_7_11_3 _).mpr closed
abbrev ClosedRealSetsHaveUniversalNearestPoints := @example_7_12_2_closed

theorem example_7_12_2_intervals (a b : ℝ) : definition_7_11_2 (Icc a b) ∧
    definition_7_11_2 (Ici a) ∧ definition_7_11_2 (Iic b) :=
  ⟨example_7_12_2_closed isClosed_Icc, example_7_12_2_closed isClosed_Ici,
    example_7_12_2_closed isClosed_Iic⟩
abbrev ClosedIntervalsAndRaysHaveUniversalNearestPoints := example_7_12_2_intervals

theorem example_7_12_2_cantor : definition_7_11_2 cantorSet :=
  example_7_12_2_closed isClosed_cantorSet
abbrev CantorSetHasUniversalNearestPoints := example_7_12_2_cantor

theorem p138_l20 {A : Set countingNumbers} (bound : IsBounded A) : A.Finite := by
  obtain ⟨C, ceiling⟩ := (isBounded_image_subtype_val.mpr bound).bddAbove
  obtain ⟨k, large⟩ := exists_nat_gt C
  let count (n : ℕ) : countingNumbers := ⟨(n : ℝ)+1, ⟨n, rfl⟩⟩
  apply ((finite_lt_nat k).image count).subset
  intro x member
  obtain ⟨n, value⟩ := x.property
  have below : x.val ≤ C := ceiling (mem_image_of_mem _ member)
  have earlier : (n : ℝ) < k := by linarith
  exact ⟨n, show n < k by exact_mod_cast earlier, Subtype.ext value⟩
abbrev BoundedCollectionsOfCountingNumbersAreFinite := @p138_l20

theorem example_7_12_2_counts : definition_7_11_2 countingNumbers :=
  theorem_7_11_1_iii.mpr fun _ infinite bound => (infinite (p138_l20 bound)).elim
abbrev CountingNumbersSatisfyTheAccumulationTestVacuously := example_7_12_2_counts

theorem example_7_12_2_open {A : Set ℝ} (openSet : IsOpen A) (present : A.Nonempty)
    (proper : A ≠ univ) : ¬ definition_7_11_2 A := by
  intro property
  exact proper ((isClopen_iff.mp ⟨closedOfNearest property, openSet⟩).resolve_left present.ne_empty)
abbrev NonemptyProperOpenRealIntervalsFailNearestPointProperty := @example_7_12_2_open

end OSearcoid.MetricSpaces.Chapter07
