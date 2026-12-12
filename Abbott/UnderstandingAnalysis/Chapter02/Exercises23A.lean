import Abbott.UnderstandingAnalysis.Chapter02.LimitAlgebra

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem exercise_2_3_2_a (a : ℕ+ → ℝ) (ha : Tendsto a atTop (𝓝 2)) :
    Tendsto (fun n => (2*a n-1)/3) atTop (𝓝 1) := by
  rw [definition_2_2_3]
  intro ε hε
  obtain ⟨N,hN⟩ := (definition_2_2_3 _ _).1 ha ε hε
  refine ⟨N,fun n hn => ?_⟩
  have he : (2*a n-1)/3-1 = (2/3)*(a n-2) := by ring
  rw [he,abs_mul]
  norm_num only [abs_of_pos (by norm_num : (0:ℝ)<2/3)]
  have hh := hN n hn
  nlinarith [abs_nonneg (a n-2)]
abbrev AffineLimitFromEpsilonDefinition := exercise_2_3_2_a

theorem exercise_2_3_2_b (a : ℕ+ → ℝ) (ha : Tendsto a atTop (𝓝 2)) :
    Tendsto (fun n => 1/a n) atTop (𝓝 (1/2)) := by
  rw [definition_2_2_3]
  intro ε hε
  obtain ⟨N,hN⟩ := (definition_2_2_3 _ _).1 ha (min 1 ε) (lt_min (by norm_num) hε)
  refine ⟨N,fun n hn => ?_⟩
  have hh := hN n hn
  have h1 : |a n-2| < 1 := hh.trans_le (min_le_left _ _)
  have he : |a n-2| < ε := hh.trans_le (min_le_right _ _)
  have hp : 1 < a n := by have := (abs_lt.mp h1).1; linarith
  have hid : 1/a n-1/2 = -(a n-2)/(2*a n) := by field_simp; ring
  rw [hid,abs_div,abs_neg,abs_of_pos (by positivity : 0<2*a n)]
  apply (div_lt_iff₀ (by positivity)).2
  nlinarith
abbrev ReciprocalLimitAtTwoFromEpsilonDefinition := exercise_2_3_2_b

theorem exercise_2_3_4_a (a : ℕ+ → ℝ) (ha : Tendsto a atTop (𝓝 0))
    (_hd : ∀ n, 1+3*a n-4*(a n)^2 ≠ 0) :
    Tendsto (fun n => (1+2*a n)/(1+3*a n-4*(a n)^2)) atTop (𝓝 1) := by
  convert ((tendsto_const_nhds (x := (1:ℝ))).add (ha.const_mul 2)).div
    (((tendsto_const_nhds (x := (1:ℝ))).add (ha.const_mul 3)).sub ((ha.pow 2).const_mul 4)) (by norm_num) using 1 <;> norm_num <;> rfl
abbrev QuadraticRationalLimitAtZero := exercise_2_3_4_a

theorem exercise_2_3_4_b (a : ℕ+ → ℝ) (ha : Tendsto a atTop (𝓝 0)) (hne : ∀ n, a n≠0) :
    Tendsto (fun n => ((a n+2)^2-4)/a n) atTop (𝓝 4) := by
  have hfun : (fun n => ((a n+2)^2-4)/a n) = (fun n => a n+4) := by
    funext n; field_simp [hne n]; ring
  rw [hfun]
  simpa using ha.add_const 4
abbrev RemovableQuadraticQuotientLimit := exercise_2_3_4_b

theorem exercise_2_3_4_c (a : ℕ+ → ℝ) (ha : Tendsto a atTop (𝓝 0)) (hne : ∀ n, a n≠0)
    (_hd : ∀ n, 1/a n+5 ≠ 0) :
    Tendsto (fun n => (2/a n+3)/(1/a n+5)) atTop (𝓝 2) := by
  have hfun : (fun n => (2/a n+3)/(1/a n+5)) = (fun n => (2+3*a n)/(1+5*a n)) := by
    funext n
    field_simp [hne n]
  rw [hfun]
  convert ((tendsto_const_nhds (x := (2:ℝ))).add (ha.const_mul 3)).div
    ((tendsto_const_nhds (x := (1:ℝ))).add (ha.const_mul 5)) (by norm_num) using 1 <;> norm_num <;> rfl
abbrev ReciprocalRationalExpressionLimit := exercise_2_3_4_c

theorem exercise_2_3_9_a (a b : ℕ+ → ℝ) (ha : BoundedSequence a) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => a n*b n) atTop (𝓝 0) := by
  obtain ⟨M,hM,hbound⟩ := (definition_2_3_1 _).1 ha
  rw [definition_2_2_3]
  intro ε hε
  obtain ⟨N,hN⟩ := (definition_2_2_3 _ _).1 hb (ε/M) (div_pos hε hM)
  refine ⟨N,fun n hn => ?_⟩
  rw [sub_zero,abs_mul]
  have hh := hN n hn
  simp only [sub_zero] at hh
  exact (mul_le_mul_of_nonneg_right (hbound n) (abs_nonneg _)).trans_lt
    (by have := (lt_div_iff₀ hM).1 hh; nlinarith)
abbrev BoundedTimesNullSequenceIsNull := exercise_2_3_9_a

theorem exercise_2_3_9_c (a b : ℕ+ → ℝ) (M : ℝ) (ha : Tendsto a atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 M)) : Tendsto (fun n => a n*b n) atTop (𝓝 0) := by
  simpa [mul_comm] using exercise_2_3_9_a b a (theorem_2_3_2 b M hb) ha
abbrev ProductLimitWhenFirstLimitIsZero := exercise_2_3_9_c

theorem theorem_P061L011 : Tendsto (fun n : ℕ+ => 2*(n:ℝ)/((n:ℝ)+2)) atTop (𝓝 2) := by
  have hfun : (fun n : ℕ+ => 2*(n:ℝ)/((n:ℝ)+2)) = (fun n : ℕ+ => 2/(1+2*(1/(n:ℝ)))) := by
    funext n
    field_simp
  rw [hfun]
  convert (tendsto_const_nhds (x := (2:ℝ))).div ((tendsto_const_nhds (x := (1:ℝ))).add (PositiveReciprocalTendstoZero.const_mul 2)) (by norm_num) using 1 <;> norm_num <;> rfl
abbrev OpeningRationalSequenceLimit := theorem_P061L011

end Abbott.UnderstandingAnalysis.Chapter02
