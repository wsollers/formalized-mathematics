import Bruckner.ElementaryRealAnalysis.Chapter02.Cauchy
import Bruckner.ElementaryRealAnalysis.Chapter05.ContinuityRelativeExercises
import Bruckner.ElementaryRealAnalysis.Chapter05.UniformCore

/-! §5.6, Exercises 8–9 and 11–12; Notes 122 and 124–125.
Index zero denotes the first sequence term or the first interval. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology NNReal

theorem exercise_5_6_8 {E : Set ℝ} {f : ℝ → ℝ} {x : ℕ → ℝ}
    (hf : UniformContinuousOn f E) (hx : ∀ n, x n ∈ E) (hc : CauchySeq x) :
    (∀ n, (f ∘ x) n ∈ f '' E) ∧ CauchySeq (f ∘ x) := by
  refine ⟨fun n => ⟨x n, hx n, rfl⟩, (Chapter02.p107_l05 _).mpr ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := (definition_5_46 _ _).mp hf ε hε
  obtain ⟨N, hN⟩ := (Chapter02.p107_l05 _).mp hc δ hδ
  exact ⟨N, fun n hn m hm => h _ (hx n) _ (hx m) (hN n hn m hm)⟩

abbrev UniformMapsPreserveCauchySequencesInTheirImage := @exercise_5_6_8

theorem exercise_5_6_8_counterexample :
    ∃ (f : ℝ → ℝ) (x : ℕ → ℝ), ContinuousOn f (Ioi 0) ∧ ¬ UniformContinuousOn f (Ioi 0) ∧
      (∀ n, x n ∈ Ioi 0) ∧ CauchySeq x ∧ ¬ CauchySeq (f ∘ x) := by
  let f : ℝ → ℝ := fun t => 1 / t
  let x : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hx (n : ℕ) : x n ∈ Ioi 0 := one_div_pos.mpr (by positivity : 0 < (n : ℝ) + 1)
  have hc : CauchySeq x := Chapter02.exercise_2_12_1
  have ht : Tendsto (f ∘ x) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    simp only [Function.comp_apply, f, x, one_div_one_div]
    exact le_add_of_nonneg_right zero_le_one
  have hn : ¬ CauchySeq (f ∘ x) :=
    fun h => not_bddAbove_of_tendsto_atTop ht (Chapter02.exercise_2_12_4 _ h).1
  exact ⟨f, x, continuousOn_const.div continuousOn_id (fun _ h => (mem_Ioi.mp h).ne'),
    fun hu => hn (exercise_5_6_8 hu hx hc).2, hx, hc, hn⟩

abbrev ReciprocalDestroysPositiveCauchySequence := exercise_5_6_8_counterexample

theorem exercise_5_6_9_definition (E : Set ℝ) (f : ℝ → ℝ) :
    (∃ M : ℝ, 0 < M ∧ ∀ x ∈ E, ∀ y ∈ E, |f x - f y| ≤ M * |x - y|) ↔
      ∃ K : ℝ≥0, 0 < K ∧ LipschitzOnWith K f E := by
  constructor
  · rintro ⟨M, hM, h⟩
    refine ⟨⟨M, hM.le⟩, hM, ?_⟩
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    change dist (f x) (f y) ≤ M * dist x y
    simpa only [Real.dist_eq] using h x hx y hy
  · rintro ⟨K, hK, h⟩
    refine ⟨K, NNReal.coe_pos.mpr hK, ?_⟩
    simpa only [lipschitzOnWith_iff_dist_le_mul, Real.dist_eq] using h

abbrev PositiveLipschitzBoundOnRealSet := exercise_5_6_9_definition

theorem exercise_5_6_9 {E : Set ℝ} {f : ℝ → ℝ}
    (h : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ E, ∀ y ∈ E, |f x - f y| ≤ M * |x - y|) :
    UniformContinuousOn f E := by
  obtain ⟨_, _, hK⟩ := (exercise_5_6_9_definition E f).mp h
  exact hK.uniformContinuousOn

abbrev PositiveLipschitzBoundImpliesUniformContinuity := @exercise_5_6_9

theorem note_5_6_9 : UniformContinuousOn Real.sqrt (Icc (0 : ℝ) 1) :=
  theorem_5_48 note_117.1

abbrev SquareRootUniformOnUnitInterval := note_5_6_9

theorem exercise_5_6_9_converse :
    ∃ f : ℝ → ℝ, UniformContinuousOn f (Icc 0 1) ∧
      ¬ ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        |f x - f y| ≤ M * |x - y| :=
  ⟨Real.sqrt, note_5_6_9, note_117.2⟩

abbrev UniformOnUnitIntervalNeedNotBeLipschitz := exercise_5_6_9_converse

theorem exercise_5_6_11 :
    ContinuousOn (fun x : ℝ => x ^ 2) (Set.univ : Set ℝ) ∧
    (∀ n : ℕ, IsCompact (Icc ((n : ℝ) + 1) ((n : ℝ) + 2)) ∧
      UniformContinuousOn (fun x : ℝ => x ^ 2) (Icc ((n : ℝ) + 1) ((n : ℝ) + 2))) ∧
    ¬ UniformContinuousOn (fun x : ℝ => x ^ 2)
      (⋃ n : ℕ, Icc ((n : ℝ) + 1) ((n : ℝ) + 2)) := by
  have hc : Continuous (fun x : ℝ => x ^ 2) := continuous_pow 2
  refine ⟨hc.continuousOn, fun _ => ⟨isCompact_Icc, theorem_5_48 hc.continuousOn⟩, ?_⟩
  intro hu
  obtain ⟨δ, hδ, h⟩ := (definition_5_46 _ _).mp hu 1 zero_lt_one
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let a := (n : ℝ) + 1
  let t := 1 / a
  have ha : 0 < a := by dsimp only [a]; positivity
  have ht : 0 < t := one_div_pos.mpr ha
  have ht₁ : t ≤ 1 := (div_le_one ha).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have he : a * t = 1 := mul_one_div_cancel ha.ne'
  have h₁ : a ∈ Icc ((n : ℝ) + 1) ((n : ℝ) + 2) := ⟨le_rfl, by dsimp only [a]; linarith⟩
  have h₂ : a + t ∈ Icc ((n : ℝ) + 1) ((n : ℝ) + 2) := by
    refine ⟨le_add_of_nonneg_right ht.le, ?_⟩
    dsimp only [a]
    linarith
  have hd : |a + t - a| < δ := by rw [add_sub_cancel_left, abs_of_pos ht]; exact hn
  have hb := h (a + t) (mem_iUnion.mpr ⟨n, h₂⟩) a (mem_iUnion.mpr ⟨n, h₁⟩) hd
  nlinarith [(abs_lt.mp hb).2, sq_nonneg t]

abbrev SquareUniformOnEachUnitIntervalButNotTheirUnion := exercise_5_6_11

theorem note_5_6_11_dyadic {f : ℝ → ℝ} (hf : ContinuousOn f (Set.univ : Set ℝ)) :
    UniformContinuousOn f (⋃ n : ℕ, Icc ((1 / 2 : ℝ) ^ (n + 1)) ((1 / 2 : ℝ) ^ n)) := by
  have hu := theorem_5_48 (hf.mono (subset_univ (Icc (0 : ℝ) 1)))
  apply hu.mono
  refine iUnion_subset fun n x hx => ?_
  exact ⟨(by positivity : 0 ≤ (1 / 2 : ℝ) ^ (n + 1)).trans hx.1,
    hx.2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩

abbrev DyadicIntervalsCannotWitnessFailureForGlobalContinuousMap := @note_5_6_11_dyadic

theorem exercise_5_6_12 {a b : ℝ} {f : ℝ → ℝ} (hf : ¬ UniformContinuousOn f (Icc a b)) :
    ∃ (x y : ℕ → ℝ) (c : ℝ), 0 < c ∧ (∀ n, x n ∈ Icc a b) ∧ (∀ n, y n ∈ Icc a b) ∧
      Tendsto (fun n => x n - y n) atTop (𝓝 0) ∧ ∀ n, c < |f (x n) - f (y n)| :=
  p345_l22 hf

abbrev FailureOfIntervalUniformityGivesSeparatedImagePairs := @exercise_5_6_12

end Bruckner.ElementaryRealAnalysis.Chapter05
