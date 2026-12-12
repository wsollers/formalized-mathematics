import Abbott.UnderstandingAnalysis.Chapter02.SequenceExamples

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

def Verconges (a : ℕ+ → ℝ) (L : ℝ) : Prop :=
  ∃ ε > 0, ∀ N : ℕ+, ∀ n ≥ N, |a n-L| < ε

theorem VercongesIffBounded (a : ℕ+ → ℝ) (L : ℝ) :
    Verconges a L ↔ ∃ M > 0, ∀ n, |a n| ≤ M := by
  constructor
  · rintro ⟨ε,hε,h⟩
    refine ⟨ε+|L|,by positivity,fun n => ?_⟩
    have ht := abs_add_le (a n-L) L
    have he := h n n le_rfl
    simpa only [sub_add_cancel] using (ht.trans (by linarith : |a n-L|+|L| ≤ ε+|L|))
  · rintro ⟨M,hM,h⟩
    refine ⟨M+|L|+1,by positivity,fun N n _ => ?_⟩
    have ht := abs_sub (a n) L
    have hn := h n
    linarith

noncomputable def AlternatingSigns (n : ℕ+) : ℝ := (-1)^(n:ℕ)

theorem AlternatingSignsEven (N : ℕ+) : AlternatingSigns (2*N) = 1 := by
  simp [AlternatingSigns,pow_mul]

theorem AlternatingSignsOdd (N : ℕ+) : AlternatingSigns (2*N+1) = -1 := by
  simp [AlternatingSigns,pow_add,pow_mul]

theorem AlternatingSignsDivergent : Divergent AlternatingSigns := by
  rintro ⟨L,hL⟩
  have h1 := LimitOfFrequentConstant _ L 1 hL (fun N =>
    ⟨2*N,by change (N:ℕ) ≤ 2*(N:ℕ); omega,AlternatingSignsEven N⟩)
  have h2 := LimitOfFrequentConstant _ L (-1) hL (fun N =>
    ⟨2*N+1,by change (N:ℕ) ≤ 2*(N:ℕ)+1; omega,AlternatingSignsOdd N⟩)
  linarith

theorem exercise_2_2_1_a : (∀ L, Verconges AlternatingSigns L) ∧ Divergent AlternatingSigns := by
  refine ⟨fun L => (VercongesIffBounded _ _).2 ⟨1,by norm_num,?_⟩,AlternatingSignsDivergent⟩
  intro n
  simp [AlternatingSigns,abs_pow]
abbrev VercongentSequenceNeedNotConverge := exercise_2_2_1_a

theorem exercise_2_2_1_b : Verconges AlternatingSigns 0 ∧ Verconges AlternatingSigns 2 :=
  ⟨exercise_2_2_1_a.1 0,exercise_2_2_1_a.1 2⟩
abbrev VercongentLimitsNeedNotBeUnique := exercise_2_2_1_b

theorem exercise_2_2_1_c (a : ℕ+ → ℝ) (L : ℝ) :
    Verconges a L ↔ ∃ M > 0, ∀ n, |a n| ≤ M := VercongesIffBounded a L
abbrev VerconvergenceIsPreciselyBoundedness := exercise_2_2_1_c

theorem exercise_2_2_2_a : Tendsto (fun n : ℕ+ => (2*(n:ℝ)+1)/(5*(n:ℝ)+4)) atTop (𝓝 (2/5)) := by
  rw [definition_2_2_3]
  intro ε hε
  obtain ⟨N,hN⟩ := Chapter01.PositiveReciprocalSmall ε hε
  refine ⟨N,fun n hn => ?_⟩
  have hp : (0:ℝ) < n := by positivity
  have he : (2*(n:ℝ)+1)/(5*(n:ℝ)+4)-2/5 = -3/(25*(n:ℝ)+20) := by field_simp; ring
  rw [he,abs_div]
  norm_num only [abs_of_pos (by positivity : (0:ℝ)<25*(n:ℝ)+20),abs_of_neg (by norm_num : (-3:ℝ)<0),neg_neg]
  have hb : 3/(25*(n:ℝ)+20) ≤ 1/(n:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hp).2
    nlinarith
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  exact hb.trans_lt ((one_div_le_one_div_of_le (by positivity) hn').trans_lt hN)
abbrev LinearRationalSequenceLimitFromDefinition := exercise_2_2_2_a

theorem exercise_2_2_2_b : Tendsto (fun n : ℕ+ => 2*(n:ℝ)^2/((n:ℝ)^3+3)) atTop (𝓝 0) := by
  rw [definition_2_2_3]
  intro ε hε
  obtain ⟨N,hN⟩ := Chapter01.PositiveReciprocalSmall (ε/2) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  have hp : (0:ℝ) < n := by positivity
  rw [sub_zero,abs_of_pos (by positivity)]
  have hb : 2*(n:ℝ)^2/((n:ℝ)^3+3) ≤ 2/(n:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hp).2
    nlinarith
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hh := (one_div_le_one_div_of_le (by positivity) hn').trans_lt hN
  calc
    _ ≤ 2/(n:ℝ) := hb
    _ < ε := by rw [show 2/(n:ℝ) = 2*(1/(n:ℝ)) by ring]; linarith
abbrev PolynomialRationalSequenceLimitFromDefinition := exercise_2_2_2_b

theorem exercise_2_2_3_a {C S : Type*} (attends : S → C → Prop) (height : S → ℝ) :
    (¬ ∀ c, ∃ s, attends s c ∧ 7 ≤ height s) ↔
    ∃ c, ∀ s, attends s c → height s < 7 := by
  push Not
  rfl
abbrev NegationOfTallStudentAtEveryCollege := @exercise_2_2_3_a

theorem exercise_2_2_3_b {C P S : Type*} (works : P → C → Prop)
    (takes : S → P → Prop) (gradeA gradeB : S → P → Prop) :
    (¬ ∀ c, ∃ p, works p c ∧ ∀ s, takes s p → gradeA s p ∨ gradeB s p) ↔
    ∃ c, ∀ p, works p c → ∃ s, takes s p ∧ ¬ gradeA s p ∧ ¬ gradeB s p := by
  push Not
  rfl
abbrev NegationOfGenerousProfessorAtEveryCollege := @exercise_2_2_3_b

theorem exercise_2_2_3_c {C S : Type*} (attends : S → C → Prop) (height : S → ℝ) :
    (¬ ∃ c, ∀ s, attends s c → 6 ≤ height s) ↔
    ∀ c, ∃ s, attends s c ∧ height s < 6 := by
  push Not
  rfl
abbrev NegationOfCollegeWithOnlyTallStudents := @exercise_2_2_3_c

theorem exercise_2_2_4_a : {n | AlternatingSigns n = 1}.Infinite ∧
    ¬ Tendsto AlternatingSigns atTop (𝓝 1) := by
  refine ⟨(PositiveInfiniteIffFrequent _).2 (fun N =>
    ⟨2*N,by change (N:ℕ) ≤ 2*(N:ℕ); omega,AlternatingSignsEven N⟩),?_⟩
  intro h
  exact AlternatingSignsDivergent ⟨1,h⟩
abbrev InfinitelyManyOnesDoNotForceConvergence := exercise_2_2_4_a

theorem exercise_2_2_4_b (a : ℕ+ → ℝ) (L : ℝ)
    (h : {n | a n=1}.Infinite) (hL : Tendsto a atTop (𝓝 L)) : L=1 :=
  LimitOfFrequentConstant a L 1 hL ((PositiveInfiniteIffFrequent _).1 h)
abbrev ConvergentSequenceWithInfinitelyManyOnesHasLimitOne := exercise_2_2_4_b

theorem exercise_2_2_6 (a : ℕ+ → ℝ) (L M : ℝ)
    (hL : Tendsto a atTop (𝓝 L)) (hM : Tendsto a atTop (𝓝 M)) : L=M :=
  theorem_2_2_7 a L M hL hM
abbrev ReproveUniquenessOfSequenceLimits := exercise_2_2_6

end Abbott.UnderstandingAnalysis.Chapter02
