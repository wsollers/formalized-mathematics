import Bruckner.ElementaryRealAnalysis.Chapter04.DerivedExercises
import Bruckner.ElementaryRealAnalysis.Chapter05.ContinuityRelative
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-! §5.4.3, Exercises 15–20 and Notes 114–117.
Counting points start at one; the dyadic lists start at exponent zero. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology Real NNReal

theorem note_114 : ∀ x ∈ Chapter04.CountingPoints,
    x ∈ Chapter04.CountingPoints \ derivedSet Chapter04.CountingPoints := by
  rw [Chapter04.example_4_4_3]
  exact fun _ hx => hx

abbrev CountingDomainHasOnlyIsolatedPoints := note_114

theorem exercise_5_4_15 :
    ContinuousOn (fun x : ℝ => 1 / x ^ 2) Chapter04.CountingPoints := by
  intro x hx
  exact (definition_5_33 hx _).mpr (Or.inl (note_114 x hx))

abbrev InverseSquaresContinuousOnCountingPoints := exercise_5_4_15

section Isolation

variable {A : Set ℝ} {x : ℝ}

theorem exercise_5_4_16_epsilon_delta (hx : x ∈ A) (hi : x ∉ derivedSet A) (f : ℝ → ℝ) :
    ContinuousWithinAt f A x := by
  obtain ⟨δ, hδ, hsep⟩ := Chapter04.p243_l13 (E := A) (x := x) ⟨hx, hi⟩
  apply (definition_5_32 hx f).mpr
  intro ε hε
  refine ⟨δ, hδ, fun y hy hd => ?_⟩
  have he : y = x := by
    by_contra hn
    rw [← Real.dist_eq] at hd
    exact hd.not_ge (hsep y hy hn)
  simpa only [he, sub_self, abs_zero] using hε

abbrev IsolatedContinuityBySeparationRadius := @exercise_5_4_16_epsilon_delta

theorem exercise_5_4_16 (hx : x ∈ A) (hi : x ∉ derivedSet A) (f : ℝ → ℝ) :
    ContinuousWithinAt f A x := by
  exact (definition_5_33 hx f).mpr (Or.inl ⟨hx, hi⟩)

abbrev IsolatedContinuityByLimitAlternative := @exercise_5_4_16

theorem exercise_5_4_16_neighborhood (hx : x ∈ A) (hi : x ∉ derivedSet A) (f : ℝ → ℝ) :
    ContinuousWithinAt f A x := by
  obtain ⟨δ, hδ, he⟩ := (Chapter04.definition_4_3 A x).mp ⟨hx, hi⟩
  apply (definition_5_34 hx f).mpr
  intro V _ hv
  refine ⟨Ioo (x - δ) (x + δ), isOpen_Ioo,
    ⟨sub_lt_self x hδ, lt_add_of_pos_right x hδ⟩, ?_⟩
  rw [he, image_singleton, singleton_subset_iff]
  exact hv

abbrev IsolatedContinuityBySingletonNeighborhood := @exercise_5_4_16_neighborhood

theorem exercise_5_4_16_sequence (hx : x ∈ A) (hi : x ∉ derivedSet A) (f : ℝ → ℝ) :
    ContinuousWithinAt f A x := by
  apply (definition_5_35 hx f).mpr
  intro u hA hu
  obtain ⟨N, hN⟩ := Chapter04.exercise_4_2_22 A u x hA hu ⟨hx, hi⟩
  apply tendsto_const_nhds.congr'
  exact eventually_atTop.mpr ⟨N, fun n hn => congrArg f (hN n hn).symm⟩

abbrev IsolatedContinuityByEventualEquality := @exercise_5_4_16_sequence

end Isolation

private theorem continuityAtSequenceLimit {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hne : ∀ n, u n ≠ 0) (f : ℝ → ℝ) :
    ContinuousWithinAt f (insert 0 (range u)) 0 ↔
      Tendsto (fun n => f (u n)) atTop (𝓝 (f 0)) := by
  have hz : (0 : ℝ) ∈ insert 0 (range u) := mem_insert _ _
  constructor
  · intro hf
    exact (definition_5_35 hz f).mp hf u (fun n => Or.inr (mem_range_self n)) hu
  · intro ht
    apply (definition_5_34 hz f).mpr
    intro V hV hv
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_mem (hV.mem_nhds hv))
    let S := u '' Iio N
    have hS : S.Finite := (Set.finite_Iio N).image u
    refine ⟨Sᶜ, hS.isClosed.isOpen_compl, ?_, ?_⟩
    · rintro ⟨n, _, he⟩
      exact hne n he
    · rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
      rcases hy' with rfl | ⟨n, rfl⟩
      · exact hv
      · exact hN n (le_of_not_gt fun hn => hy ⟨n, hn, rfl⟩)

private theorem continuityOnSequenceAndLimit {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hne : ∀ n, u n ≠ 0) (f : ℝ → ℝ) :
    ContinuousOn f (insert 0 (range u)) ↔ ContinuousWithinAt f (insert 0 (range u)) 0 := by
  have hd := Chapter04.exercise_4_2_19 u 0 hu hne
  have hc : closure (range u) = insert 0 (range u) := by
    rw [closure_eq_self_union_derivedSet, hd, union_singleton]
  have ha : derivedSet (insert 0 (range u)) = {0} := by
    rw [← hc, derivedSet_closure, hd]
  refine ⟨fun h => h 0 (mem_insert _ _), ?_⟩
  intro h x hx
  by_cases he : x = 0
  · subst x
    exact h
  · exact exercise_5_4_16 hx (by rwa [ha, mem_singleton_iff]) f

private theorem dyadicPowersTendToZero :
    Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem note_115 (f : ℝ → ℝ) :
    ContinuousWithinAt f (insert 0 (range fun n : ℕ => (1 / 2 : ℝ) ^ n)) 0 ↔
      Tendsto (fun n : ℕ => f ((1 / 2 : ℝ) ^ n)) atTop (𝓝 (f 0)) := by
  exact continuityAtSequenceLimit dyadicPowersTendToZero (fun _ => by positivity) f

abbrev DyadicContinuityAtZeroByValues := note_115

theorem exercise_5_4_17 (f : ℝ → ℝ) :
    ContinuousOn f (insert 0 (range fun n : ℕ => (1 / 2 : ℝ) ^ n)) ↔
      Tendsto (fun n : ℕ => f ((1 / 2 : ℝ) ^ n)) atTop (𝓝 (f 0)) := by
  exact (continuityOnSequenceAndLimit dyadicPowersTendToZero (fun _ => by positivity) f).trans
    (note_115 f)

abbrev ContinuousAssignmentsOnDyadicsAndZero := exercise_5_4_17

theorem exercise_5_4_18 (f : ℝ → ℝ) :
    ContinuousOn f (insert 0 (range (fun n : ℕ => (1 / 2 : ℝ) ^ n) ∪
        range (fun n : ℕ => -((1 / 2 : ℝ) ^ n)))) ↔
      Tendsto (fun n : ℕ => f ((1 / 2 : ℝ) ^ n)) atTop (𝓝 (f 0)) ∧
      Tendsto (fun n : ℕ => f (-((1 / 2 : ℝ) ^ n))) atTop (𝓝 (f 0)) := by
  have ht : Tendsto (fun n : ℕ => -((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa only [neg_zero] using dyadicPowersTendToZero.neg
  have hn : ∀ n : ℕ, -((1 / 2 : ℝ) ^ n) ≠ 0 := fun n => neg_ne_zero.mpr (by positivity)
  rw [insert_union_distrib, continuousOn_union_iff_of_isClosed
    dyadicPowersTendToZero.isCompact_insert_range.isClosed ht.isCompact_insert_range.isClosed]
  exact and_congr (exercise_5_4_17 f) ((continuityOnSequenceAndLimit ht hn f).trans
    (continuityAtSequenceLimit ht hn f))

abbrev BothDyadicTailsMustApproachTheSameValue := exercise_5_4_18

theorem note_116 {A : Set ℝ} {x : ℝ} (hx : x ∈ A) {f : ℝ → ℝ}
    (hf : ContinuousWithinAt f A x) :
    (x ∈ A \ derivedSet A → (𝓝[A \ {x}] x) = ⊥ ∧
      ∀ L : ℝ, Tendsto f (𝓝[A \ {x}] x) (𝓝 L)) ∧
    (x ∉ A \ derivedSet A → x ∈ derivedSet A ∧ Tendsto f (𝓝[A \ {x}] x) (𝓝 (f x))) := by
  constructor
  · intro hi
    exact ⟨not_neBot.mp (mt (p285_l11 A x).mpr hi.2), p286_l14 hi.2 f⟩
  · exact fun hi => ((definition_5_33 hx f).mp hf).resolve_left hi

abbrev IsolatedVacuityVersusGenuineContinuousLimit := @note_116

theorem exercise_5_4_19_counterexample :
    ∃ (A : Set ℝ) (x : ℝ) (f : ℝ → ℝ), x ∈ A ∧ ContinuousWithinAt f A x ∧
      ¬ (𝓝[A \ {x}] x).NeBot := by
  refine ⟨{0}, 0, id, mem_singleton _, continuousWithinAt_singleton, not_neBot.mpr ?_⟩
  rw [sdiff_self, nhdsWithin_empty]

abbrev SingletonContinuityWithoutMeaningfulLimit := exercise_5_4_19_counterexample

theorem exercise_5_4_19 {A : Set ℝ} {x : ℝ} (hx : x ∈ A) {f : ℝ → ℝ}
    (hf : ContinuousWithinAt f A x) :
    ((𝓝[A \ {x}] x).NeBot ∧ Tendsto f (𝓝[A \ {x}] x) (𝓝 (f x))) ↔ x ∈ derivedSet A := by
  refine ⟨fun h => (p285_l11 A x).mpr h.1, fun ha => ⟨(p285_l11 A x).mp ha, ?_⟩⟩
  exact ((note_116 hx hf).2 (fun hi => hi.2 ha)).2

abbrev MeaningfulContinuousLimitExactlyAtAccumulationPoints := @exercise_5_4_19

theorem exercise_5_4_20_definition (a b : ℝ) (f : ℝ → ℝ) :
    (∃ M : ℝ, 0 < M ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ M * |x - y|) ↔
      ∃ K : ℝ≥0, 0 < K ∧ LipschitzOnWith K f (Icc a b) := by
  constructor
  · rintro ⟨M, hM, h⟩
    refine ⟨⟨M, hM.le⟩, hM, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    change dist (f x) (f y) ≤ M * dist x y
    simpa only [Real.dist_eq] using h x hx y hy
  · rintro ⟨K, hK, h⟩
    refine ⟨K, NNReal.coe_pos.mpr hK, ?_⟩
    simpa only [lipschitzOnWith_iff_dist_le_mul, Real.dist_eq] using h

abbrev PositiveLipschitzBoundOnClosedInterval := exercise_5_4_20_definition

theorem exercise_5_4_20 {a b : ℝ} {f : ℝ → ℝ}
    (h : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ M * |x - y|) :
    ContinuousOn f (Icc a b) := by
  obtain ⟨_, _, hK⟩ := (exercise_5_4_20_definition a b f).mp h
  exact hK.continuousOn

abbrev LipschitzBoundImpliesIntervalContinuity := @exercise_5_4_20

theorem note_117 :
    ContinuousOn Real.sqrt (Icc (0 : ℝ) 1) ∧
      ¬ ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        |√x - √y| ≤ M * |x - y| := by
  refine ⟨Real.continuous_sqrt.continuousOn, ?_⟩
  rintro ⟨M, hM, h⟩
  let t := 1 / (M + 1)
  have ht : 0 < t := one_div_pos.mpr (by linarith)
  have he : (M + 1) * t = 1 := mul_one_div_cancel (by linarith : M + 1 ≠ 0)
  rw [add_mul, one_mul] at he
  have hlt : t < 1 := by linarith [mul_pos hM ht]
  have hx : t ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg t, by nlinarith [mul_lt_mul_of_pos_left hlt ht]⟩
  have hb := h (t ^ 2) hx 0 ⟨le_rfl, zero_le_one⟩
  simp only [Real.sqrt_sq ht.le, Real.sqrt_zero, sub_zero, abs_of_pos ht,
    abs_of_nonneg (sq_nonneg t)] at hb
  have hm : M * t < 1 := by linarith
  apply hb.not_gt
  simpa only [one_mul, pow_two, mul_assoc] using mul_lt_mul_of_pos_right hm ht

abbrev SquareRootViolatesEveryPositiveLipschitzBound := note_117

theorem exercise_5_4_20_converse :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc (0 : ℝ) 1) ∧
      ¬ ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        |f x - f y| ≤ M * |x - y| := by
  exact ⟨Real.sqrt, note_117⟩

abbrev ContinuousIntervalFunctionNeedNotBeLipschitz := exercise_5_4_20_converse

end Bruckner.ElementaryRealAnalysis.Chapter05
