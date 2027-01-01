import Copson.MetricSpaces.Chapter01.Convergence
import Copson.MetricSpaces.Chapter01.Fields
import Copson.MetricSpaces.Chapter03.Adherence
import Mathlib.Topology.Instances.Rat

noncomputable section
open Filter Metric Set Topology
namespace Copson.MetricSpaces.Chapter04

variable {X : Type*} [MetricSpace X] {terms : ℕ → X} {a b : X}

theorem p052_l04 (terms : ℕ → X) (a : X) :
    Tendsto terms atTop (𝓝 a) ↔ Tendsto (fun n => dist (terms n) a) atTop (𝓝 0) :=
  tendsto_iff_dist_tendsto_zero
abbrev MetricLimitByDistance := @p052_l04

theorem p052_l06 (terms : ℕ → X) (a : X) :
    Tendsto terms atTop (𝓝 a) ↔ ∀ ε > 0, ∃ start, ∀ n ≥ start,
      0 ≤ dist (terms n) a ∧ dist (terms n) a < ε := by
  simp only [Metric.tendsto_nhds, eventually_atTop, dist_nonneg, true_and]
abbrev MetricLimitTail := @p052_l06

theorem p052_l10 (first : Tendsto terms atTop (𝓝 a)) (second : Tendsto terms atTop (𝓝 b)) :
    a = b := tendsto_nhds_unique first second
abbrev UniqueMetricLimit := @p052_l10

theorem p052_l15 (exceptions : {n | terms n ≠ a}.Finite) : Tendsto terms atTop (𝓝 a) := by
  have stable : ∀ᶠ n in atTop, terms n = a := by
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
    exact exceptions
  exact tendsto_const_nhds.congr' (stable.mono fun _ equality => equality.symm)
abbrev EventuallyConstantLimit := @p052_l15

abbrev p052_l17 := @Chapter01.p005_l10
abbrev MetricSubsequence := @p052_l17

theorem p052_l18 {indices : ℕ → ℕ} (increasing : StrictMono indices) :
    (∀ n, n ≤ indices n) ∧ Tendsto indices atTop atTop :=
  ⟨increasing.id_le, increasing.tendsto_atTop⟩
abbrev SelectionEscapesEveryPrefix := @p052_l18

theorem p052_l19 {selected : ℕ → X} (selection : @Chapter01.IsSubsequence X terms selected)
    (converges : Tendsto terms atTop (𝓝 a)) : Tendsto selected atTop (𝓝 a) := by
  obtain ⟨indices, increasing, rfl⟩ := selection
  exact converges.comp increasing.tendsto_atTop
abbrev SelectedLimit := @p052_l19

theorem p052_l20 (different : a ≠ b) :
    let alternating : ℕ → X := fun n => if n % 2 = 1 then a else b
    range alternating = {a, b} ∧ ¬ Function.Injective alternating ∧
      alternating ≠ (fun n => alternating (n + 1)) := by
  intro alternating
  refine ⟨?_, fun injective => (show (0 : ℕ) ≠ 2 by decide) (injective rfl), ?_⟩
  · ext x
    constructor
    · rintro ⟨n, rfl⟩
      unfold alternating
      split <;> simp
    · rintro (rfl | member)
      · exact ⟨1, rfl⟩
      · obtain rfl := mem_singleton_iff.mp member
        exact ⟨0, rfl⟩
  · exact fun same => different (congrFun same 0).symm
abbrev AlternationAndItsRange := @p052_l20

theorem p052_l28_counterexample :
    AccPt (0 : ℝ) (𝓟 univ) ∧ (0 : ℝ) ∈ univ ∧
      ball (0 : ℝ) (min 1 (dist (0 : ℝ) 0)) = ∅ := by
  refine ⟨(Chapter03.p038_l21 _ _).mpr ?_, mem_univ _, by simp⟩
  intro radius positive
  exact ⟨radius / 2, ⟨mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos positive)]
    exact half_lt_self positive), mem_univ _⟩, (half_pos positive).ne'⟩
abbrev ZeroInitialRadius := p052_l28_counterexample

-- `distinct` added because of Errata Copson-014.
theorem p052_l28_corrected {A : Set X} (accumulated : AccPt a (𝓟 A))
    {first : X} (member : first ∈ A) (distinct : first ≠ a) :
    ∃ points : ℕ → X, points 0 = first ∧ (∀ n, points n ∈ A ∧ points n ≠ a) ∧
      (∀ n, dist (points (n + 1)) a < min (1 / ((n : ℝ) + 1)) (dist (points n) a)) ∧
      Function.Injective points ∧ Tendsto points atTop (𝓝 a) := by
  let Candidates := {x : X // x ∈ A ∧ x ≠ a}
  have step (n : ℕ) (previous : Candidates) :
      ∃ next : Candidates, dist next.val a < min (1 / ((n : ℝ) + 1)) (dist previous.val a) := by
    obtain ⟨next, ⟨inside, belongs⟩, different⟩ := (Chapter03.p038_l21 a A).mp accumulated _
      (lt_min (by positivity : 0 < 1 / ((n : ℝ) + 1)) (dist_pos.mpr previous.property.2))
    exact ⟨⟨next, belongs, different⟩, mem_ball.mp inside⟩
  choose next closer using step
  let chosen : ℕ → Candidates := Nat.rec (motive := fun _ => Candidates) ⟨first, member, distinct⟩ next
  let points := fun n => (chosen n).val
  have control (n : ℕ) : dist (points (n + 1)) a <
      min (1 / ((n : ℝ) + 1)) (dist (points n) a) := closer n (chosen n)
  have decreasing : StrictAnti (fun n => dist (points n) a) :=
    strictAnti_nat_of_succ_lt fun n => (lt_min_iff.mp (control n)).2
  refine ⟨points, rfl, fun n => (chosen n).property, control,
    fun _ _ same => decreasing.injective (congrArg (fun x => dist x a) same), ?_⟩
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg)
      (fun n => (lt_min_iff.mp (control n)).1.le))
abbrev ShrinkingWitnessConstruction := @p052_l28_corrected

theorem p052_l25 {A : Set X} (accumulated : AccPt a (𝓟 A)) :
    ∃ points : ℕ → X, (∀ n, points n ∈ A ∧ points n ≠ a) ∧
      Function.Injective points ∧ Tendsto points atTop (𝓝 a) := by
  obtain ⟨first, ⟨_, member⟩, different⟩ := (Chapter03.p038_l21 a A).mp accumulated 1 one_pos
  obtain ⟨points, _, valid, _, injective, converges⟩ :=
    p052_l28_corrected accumulated member different
  exact ⟨points, valid, injective, converges⟩
abbrev DistinctSequenceAtAccumulationPoint := @p052_l25

theorem p053_l09 (a : X) (converges : Tendsto terms atTop (𝓝 b)) :
    Tendsto (fun n => dist a (terms n)) atTop (𝓝 (dist a b)) :=
  tendsto_const_nhds.dist converges
abbrev DistanceToFixedPointLimit := @p053_l09

theorem p053_l11 (a b c : X) : |dist a b - dist a c| ≤ dist b c :=
  Chapter02.p026_l14 Chapter02.p025_l13 a b c
abbrev FixedPointDistanceError := @p053_l11

theorem p053_l16 {other : ℕ → X} (first : Tendsto terms atTop (𝓝 a))
    (second : Tendsto other atTop (𝓝 b)) :
    Tendsto (fun n => dist (terms n) (other n)) atTop (𝓝 (dist a b)) :=
  first.dist second
abbrev TwoMovingPointsLimit := @p053_l16

theorem p053_l20 (a b c d : X) : |dist a b - dist c d| ≤ dist a c + dist b d := by
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (abs_dist_sub_le a c b) |>.1,
    abs_le.mp (abs_dist_sub_le a c b) |>.2, abs_le.mp (p053_l11 c b d) |>.1,
    abs_le.mp (p053_l11 c b d) |>.2]
abbrev TwoMovingPointsError := @p053_l20

theorem p053_l29 (values : ℕ → ℝ) :
    (∃ limit, Tendsto values atTop (𝓝 limit)) ↔
      ∀ ε > 0, ∃ start, ∀ n ≥ start, ∀ m > n, |values m - values n| < ε :=
  (Chapter01.p021_l33 values).trans (Chapter01.p021_l28 values)
abbrev RealStrictPairCriterion := p053_l29

abbrev p053_l33 (values : ℕ → ℝ) := CauchySeq values
abbrev RealCauchy := p053_l33

theorem p054_l02 (terms : ℕ → X) :
    CauchySeq terms ↔ ∀ ε > 0, ∃ start, ∀ n ≥ start, ∀ m > n, dist (terms m) (terms n) < ε := by
  rw [Metric.cauchySeq_iff]
  constructor
  · intro control ε positive
    obtain ⟨start, bound⟩ := control ε positive
    exact ⟨start, fun n late m later => bound m (late.trans later.le) n late⟩
  · intro control ε positive
    obtain ⟨start, bound⟩ := control ε positive
    refine ⟨start, fun m lateM n lateN => ?_⟩
    rcases lt_trichotomy n m with earlier | rfl | later
    · exact bound n lateN m earlier
    · simpa using positive
    · rw [dist_comm]; exact bound m lateM n later
abbrev CauchyOrderedPairs := @p054_l02

theorem p054_l08 (converges : Tendsto terms atTop (𝓝 a)) : CauchySeq terms :=
  converges.cauchySeq
abbrev LimitImpliesCauchy := @p054_l08

lemma isometryCauchy {Y : Type*} [MetricSpace Y] {embed : X → Y} (preserves : Isometry embed)
    (terms : ℕ → X) : CauchySeq (embed ∘ terms) ↔ CauchySeq terms := by
  simp only [Metric.cauchySeq_iff, Function.comp_apply, preserves.dist_eq]

lemma rationalIsometry : Isometry (fun q : ℚ => (q : ℝ)) :=
  Isometry.of_dist_eq fun x y => Rat.dist_cast x y

def p054_l18 (n : ℕ) := Chapter01.factorialSum (n + 1) - 1
abbrev PositiveFactorialSums := p054_l18

theorem p054_l21 : CauchySeq PositiveFactorialSums ∧
    ¬ ∃ limit, Tendsto PositiveFactorialSums atTop (𝓝 limit) := by
  have increasing : Monotone Chapter01.factorialSum := by
    apply monotone_nat_of_le_succ
    intro n
    unfold Chapter01.factorialSum
    rw [Finset.sum_range_succ (n := n + 1)]
    exact le_add_of_nonneg_right (by positivity)
  have bounded : BddAbove (range (fun n => (Chapter01.factorialSum n : ℝ))) := by
    refine ⟨3, ?_⟩
    rintro _ ⟨n, rfl⟩
    change (Chapter01.factorialSum n : ℝ) ≤ 3
    exact_mod_cast (Chapter01.p018_l17.2.1 n).le
  have realLimit := tendsto_atTop_ciSup
    (show Monotone (fun n => (Chapter01.factorialSum n : ℝ)) from
      fun _ _ order => Rat.cast_le.mpr (increasing order)) bounded
  constructor
  · apply (isometryCauchy rationalIsometry _).mp
    simpa only [Function.comp_def, PositiveFactorialSums, p054_l18, Rat.cast_sub, Rat.cast_one]
      using (((tendsto_add_atTop_iff_nat 1).mpr realLimit).sub
        (tendsto_const_nhds (x := (1 : ℝ)))).cauchySeq
  · rintro ⟨limit, converges⟩
    have rationalLimit : Tendsto Chapter01.factorialSum atTop (𝓝 (limit + 1)) := by
      apply (tendsto_add_atTop_iff_nat 1).mp
      simpa [PositiveFactorialSums, p054_l18] using
        converges.add (tendsto_const_nhds (x := (1 : ℚ)))
    exact Chapter01.p018_l17.2.2 ⟨_, isLUB_of_tendsto_atTop increasing rationalLimit⟩
abbrev FactorialSumsLackRationalLimit := p054_l21

theorem p054_l23_counterexample : (1 / ((0 : ℝ) + 1)) ∉ Ioo (0 : ℝ) 1 := by norm_num
abbrev FirstReciprocalIsEndpoint := p054_l23_counterexample

def interiorReciprocal (n : ℕ) : Ioo (0 : ℝ) 1 :=
  ⟨1 / (((n + 1 : ℕ) : ℝ) + 1), by
    constructor
    · positivity
    · rw [div_lt_one (by positivity)]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]⟩

-- The sequence starts at 1/2 because of Errata Copson-015.
theorem p054_l23_corrected : CauchySeq interiorReciprocal ∧
    ¬ ∃ limit, Tendsto interiorReciprocal atTop (𝓝 limit) := by
  have ambient : Tendsto (Subtype.val ∘ interiorReciprocal) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_add_atTop_iff_nat 1).mpr tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨(isometryCauchy isometry_subtype_coe _).mp ambient.cauchySeq, ?_⟩
  rintro ⟨limit, converges⟩
  exact limit.property.1.ne (tendsto_nhds_unique ambient
    (continuous_subtype_val.continuousAt.tendsto.comp converges))
abbrev ReciprocalTailLacksInteriorLimit := p054_l23_corrected

theorem p054_l27 (X : Type*) [MetricSpace X] :
    CompleteSpace X ↔ ∀ terms : ℕ → X, CauchySeq terms → ∃ a, Tendsto terms atTop (𝓝 a) :=
  ⟨fun complete _ cauchy => cauchySeq_tendsto_of_complete cauchy,
    Metric.complete_of_cauchySeq_tendsto⟩
abbrev SequentialCompleteness := p054_l27

theorem p054_l16 : ¬ CompleteSpace ℚ :=
  fun complete => p054_l21.2 ((p054_l27 ℚ).mp complete _ p054_l21.1)
abbrev IncompleteRationalLine := p054_l16

theorem p054_l30 {values : ℕ → ℝ} (lower : BddBelow (range values))
    (upper : BddAbove (range values)) :
    (∃ limit, Tendsto values atTop (𝓝 limit)) ∨ liminf values atTop < limsup values atTop := by
  obtain ⟨indices, increasing, tends⟩ := (Chapter01.p021_l20 lower upper).1
  rcases (Chapter01.p021_l17 upper increasing tends).eq_or_lt with same | gap
  · exact Or.inl ⟨_, (Chapter01.p021_l25 lower upper _).mpr ⟨rfl, same⟩⟩
  · exact Or.inr gap
abbrev BoundedRealAlternatives := @p054_l30

theorem p055_l04 (cauchy : CauchySeq terms) {indices : ℕ → ℕ} (increasing : StrictMono indices)
    (selected : Tendsto (terms ∘ indices) atTop (𝓝 a)) : Tendsto terms atTop (𝓝 a) :=
  tendsto_nhds_of_cauchySeq_of_subseq cauchy increasing.tendsto_atTop selected
abbrev CauchySubsequenceDeterminesLimit := @p055_l04

theorem p054_l33 (cauchy : CauchySeq terms) :
    Bornology.IsBounded (range terms) ∧
      ((∃ limit, Tendsto terms atTop (𝓝 limit)) ∨
        ∀ indices : ℕ → ℕ, StrictMono indices → ¬∃ limit, Tendsto (terms ∘ indices) atTop (𝓝 limit)) := by
  refine ⟨cauchy.isBounded_range, or_iff_not_imp_left.mpr ?_⟩
  rintro noLimit indices increasing ⟨limit, converges⟩
  exact noLimit ⟨limit, p055_l04 cauchy increasing converges⟩
abbrev BoundedCauchyAlternatives := @p054_l33

theorem p054_l33_b (bounded : Bornology.IsBounded (range terms)) :
    (∃ limit, Tendsto terms atTop (𝓝 limit)) ∨
      (∃ ε > 0, ∃ bound : ℝ, ∀ start, ∃ n ≥ start, ∃ m > n,
        ε ≤ dist (terms m) (terms n) ∧ dist (terms m) (terms n) ≤ bound) ∨
      (CauchySeq terms ∧ ∀ indices : ℕ → ℕ, StrictMono indices →
        ¬∃ limit, Tendsto (terms ∘ indices) atTop (𝓝 limit)) := by
  by_cases cauchy : CauchySeq terms
  · rcases (p054_l33 cauchy).2 with converges | none
    · exact .inl converges
    · exact .inr (.inr ⟨cauchy, none⟩)
  rw [p054_l02] at cauchy
  push Not at cauchy
  obtain ⟨ε, positive, separated⟩ := cauchy
  obtain ⟨bound, controls⟩ := Metric.isBounded_iff.mp bounded
  refine .inr (.inl ⟨ε, positive, bound, fun start => ?_⟩)
  obtain ⟨n, late, m, later, apart⟩ := separated start
  exact ⟨n, late, m, later, apart, controls (mem_range_self m) (mem_range_self n)⟩
abbrev BoundedMetricTrichotomy := @p054_l33_b

theorem p055_l11 (cauchy : CauchySeq terms) {indices : ℕ → ℕ} (increasing : StrictMono indices)
    (selected : Tendsto (terms ∘ indices) atTop (𝓝 a)) {ε : ℝ} (positive : 0 < ε) :
    ∃ start, ∀ n ≥ start, (∀ m > n, dist (terms (indices m)) (terms n) < ε) ∧
      dist a (terms n) ≤ ε := by
  obtain ⟨start, bound⟩ := (p054_l02 terms).mp cauchy ε positive
  refine ⟨start, fun n late => ?_⟩
  have selectedBound (m : ℕ) (later : n < m) :=
    bound n late _ (later.trans_le (increasing.id_le m))
  exact ⟨selectedBound, le_of_tendsto (selected.dist tendsto_const_nhds)
    ((eventually_gt_atTop n).mono fun m later => (selectedBound m later).le)⟩
abbrev TailEstimateAfterSelection := @p055_l11

end Copson.MetricSpaces.Chapter04
