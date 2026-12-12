import Abbott.UnderstandingAnalysis.Chapter02.LimitAlgebra

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem PositiveNaturalsUnbounded : ¬ BoundedSequence (fun n : ℕ+ => (n:ℝ)) := by
  intro h
  obtain ⟨M,_,hM⟩ := (definition_2_3_1 _).1 h
  obtain ⟨n,hn⟩ := Chapter01.theorem_1_4_2_i M
  have hh := hM n
  rw [abs_of_pos (by positivity)] at hh
  linarith

theorem PositiveNaturalsDivergent : Divergent (fun n : ℕ+ => (n:ℝ)) := by
  rintro ⟨L,h⟩
  exact PositiveNaturalsUnbounded (theorem_2_3_2 _ L h)

theorem exercise_2_3_7_a : ∃ a b : ℕ+ → ℝ, Divergent a ∧ Divergent b ∧
    Tendsto (fun n => a n+b n) atTop (𝓝 0) := by
  refine ⟨AlternatingSigns,fun n => -AlternatingSigns n,AlternatingSignsDivergent,?_,?_⟩
  · rintro ⟨L,h⟩
    exact AlternatingSignsDivergent ⟨-L,by simpa using h.neg⟩
  · simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ+ => (0:ℝ)) atTop (𝓝 0))
abbrev TwoDivergentSequencesCanHaveConvergentSum := exercise_2_3_7_a

theorem exercise_2_3_7_b (a b : ℕ+ → ℝ) (L M : ℝ) (ha : Tendsto a atTop (𝓝 L))
    (hs : Tendsto (fun n => a n+b n) atTop (𝓝 M)) : ¬ Divergent b := by
  intro h
  apply h
  exact ⟨M-L,by simpa using hs.sub ha⟩
abbrev ConvergentSumAndSummandForceOtherSummandToConverge := exercise_2_3_7_b

theorem exercise_2_3_7_c : ∃ b : ℕ+ → ℝ, Tendsto b atTop (𝓝 0) ∧
    (∀ n, b n≠0) ∧ Divergent (fun n => 1/b n) := by
  refine ⟨fun n => 1/(n:ℝ),PositiveReciprocalTendstoZero,fun n => by positivity,?_⟩
  simpa using PositiveNaturalsDivergent
abbrev NonzeroConvergentTermsCanHaveDivergentReciprocals := exercise_2_3_7_c

theorem exercise_2_3_7_d (a b : ℕ+ → ℝ) (L : ℝ) (hb : Tendsto b atTop (𝓝 L))
    (h : BoundedSequence (fun n => a n-b n)) : BoundedSequence a := by
  obtain ⟨M,hM,h1⟩ := (definition_2_3_1 _).1 h
  obtain ⟨K,hK,h2⟩ := (definition_2_3_1 _).1 (theorem_2_3_2 _ _ hb)
  apply (definition_2_3_1 _).2
  refine ⟨M+K,by positivity,fun n => ?_⟩
  have hh := abs_add_le (a n-b n) (b n)
  simp only [sub_add_cancel] at hh
  exact hh.trans (add_le_add (h1 n) (h2 n))
abbrev BoundedDifferenceFromConvergentSequenceIsBounded := exercise_2_3_7_d

theorem exercise_2_3_7_e : ∃ a b : ℕ+ → ℝ, Tendsto a atTop (𝓝 0) ∧
    Tendsto (fun n => a n*b n) atTop (𝓝 0) ∧ Divergent b := by
  exact ⟨fun _ => 0,AlternatingSigns,tendsto_const_nhds,by simpa using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ+ => (0:ℝ)) atTop (𝓝 0)),AlternatingSignsDivergent⟩
abbrev ConvergentProductAndFactorNeedNotForceOtherFactor := exercise_2_3_7_e

noncomputable def SingletonJump (x : ℝ) : ℝ := if x=0 then 1 else 0

theorem exercise_2_3_8_b : Tendsto (fun n : ℕ+ => 1/(n:ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ+ => SingletonJump (1/(n:ℝ))) atTop (𝓝 0) ∧ SingletonJump 0≠0 := by
  refine ⟨PositiveReciprocalTendstoZero,?_,by norm_num [SingletonJump]⟩
  have he : (fun n : ℕ+ => SingletonJump (1/(n:ℝ))) = (fun _ => (0:ℝ)) := by
    funext n; simp [SingletonJump]
  rw [he]
  exact tendsto_const_nhds
abbrev DiscontinuousFunctionCanChangeLimitValue := exercise_2_3_8_b

theorem exercise_2_3_9_b : ∃ a b : ℕ+ → ℝ, BoundedSequence a ∧
    Tendsto b atTop (𝓝 1) ∧ Divergent (fun n => a n*b n) := by
  refine ⟨AlternatingSigns,fun _ => 1,?_,tendsto_const_nhds,?_⟩
  · exact (definition_2_3_1 _).2 ⟨1,by norm_num,fun n => by simp [AlternatingSigns,abs_pow]⟩
  · simpa using AlternatingSignsDivergent
abbrev BoundedTimesNonzeroConvergentSequenceNeedNotConverge := exercise_2_3_9_b

theorem exercise_2_3_10_a : ∃ a b : ℕ+ → ℝ,
    Tendsto (fun n => a n-b n) atTop (𝓝 0) ∧ Divergent a ∧ Divergent b := by
  exact ⟨AlternatingSigns,AlternatingSigns,by simpa using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ+ => (0:ℝ)) atTop (𝓝 0)),
    AlternatingSignsDivergent,AlternatingSignsDivergent⟩
abbrev NullDifferenceDoesNotEstablishExistenceOfLimits := exercise_2_3_10_a

end Abbott.UnderstandingAnalysis.Chapter02
