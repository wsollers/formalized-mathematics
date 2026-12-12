import Abbott.UnderstandingAnalysis.Chapter02.SeriesAlgebra

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem exercise_2_7_4_a : ∃ a b : ℕ+ → ℝ,
    ¬ ConvergentSeries a ∧ ¬ ConvergentSeries b ∧ ConvergentSeries (fun n => a n*b n) := by
  refine ⟨fun n => 1/(n:ℝ),fun n => 1/(n:ℝ),example_2_4_5,example_2_4_5,?_⟩
  obtain ⟨L,_,hL⟩ := example_2_4_4
  refine ⟨L,?_⟩
  have he : (fun n : ℕ+ => 1/(n:ℝ)* (1/(n:ℝ)))=fun n : ℕ+ => 1/(n:ℝ)^2 := by
    funext n; ring
  rw [he]
  exact hL
abbrev DivergentSeriesCanHaveConvergentTermwiseProduct := exercise_2_7_4_a

theorem AlternatingSignSquare (n : ℕ+) : ((-1:ℝ)^((n:ℕ)+1))^2=1 := by
  rw [← pow_mul,mul_comm, pow_mul]
  norm_num

theorem exercise_2_7_4_b : ∃ a b : ℕ+ → ℝ, ConvergentSeries a ∧ BoundedSequence b ∧
    ¬ ConvergentSeries (fun n => a n*b n) := by
  let a := AlternatingTerm (fun n : ℕ+ => 1/(n:ℝ))
  let b := fun n : ℕ+ => (-1:ℝ)^((n:ℕ)+1)
  refine ⟨a,b,theorem_P086L087.1,?_,?_⟩
  · exact (definition_2_3_1 _).2 ⟨1,by norm_num,fun n => by simp [b,abs_pow]⟩
  · have he : (fun n => a n*b n)=fun n : ℕ+ => 1/(n:ℝ) := by
      funext n
      dsimp [a,b,AlternatingTerm]
      calc
        _ = ((-1:ℝ)^((n:ℕ)+1))^2*(1/(n:ℝ)) := by ring
        _ = _ := by rw [AlternatingSignSquare,one_mul]
    rw [he]
    exact example_2_4_5
abbrev BoundedMultiplierCanDestroySeriesConvergence := exercise_2_7_4_b

noncomputable def EvenReciprocalTerms (n : ℕ+) : ℝ := (1+AlternatingSigns n)/(2*(n:ℝ))

theorem EvenReciprocalBounds (n : ℕ+) : 0 ≤ EvenReciprocalTerms n ∧ EvenReciprocalTerms n ≤ 1/(n:ℝ) := by
  have h : |AlternatingSigns n|≤1 := by simp [AlternatingSigns,abs_pow]
  obtain ⟨hl,hu⟩ := abs_le.mp h
  constructor
  · exact div_nonneg (by linarith) (by positivity)
  · change (1+AlternatingSigns n)/(2*(n:ℝ))≤1/(n:ℝ)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [show (0:ℝ)<(n:ℝ) by positivity]

theorem EvenReciprocalDivergent : ¬ ConvergentSeries EvenReciprocalTerms := by
  intro h
  have halt := ConvergentSeriesScale _ (1/2) theorem_P086L087.1
  have hh := ConvergentSeriesAdd _ _ h halt
  have he : (fun n => EvenReciprocalTerms n+(1/2)*AlternatingTerm (fun k : ℕ+ => 1/(k:ℝ)) n)=
      fun n : ℕ+ => (1/2)/(n:ℝ) := by
    funext n
    simp only [EvenReciprocalTerms,AlternatingSigns,AlternatingTerm,pow_add,pow_one]
    ring
  rw [he] at hh
  exact ScaledHarmonicDivergent (1/2) (by norm_num) hh

theorem exercise_2_7_4_d : (∀ n,0 ≤ EvenReciprocalTerms n ∧ EvenReciprocalTerms n ≤ 1/(n:ℝ)) ∧
    ¬ ConvergentSeries (fun n : ℕ+ => (-1:ℝ)^(n:ℕ)*EvenReciprocalTerms n) := by
  refine ⟨EvenReciprocalBounds,?_⟩
  have he : (fun n : ℕ+ => (-1:ℝ)^(n:ℕ)*EvenReciprocalTerms n)=EvenReciprocalTerms := by
    funext n
    have hs : ((-1:ℝ)^(n:ℕ))^2=1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
    dsimp [EvenReciprocalTerms,AlternatingSigns]
    field_simp
    nlinarith
  rw [he]
  exact EvenReciprocalDivergent
abbrev ReciprocallyBoundedTermsNeedMonotonicityForAlternatingTest := exercise_2_7_4_d

theorem AlternatingRootReciprocalConverges :
    ConvergentSeries (AlternatingTerm (fun n : ℕ+ => 1/Real.sqrt (n:ℝ))) := by
  apply theorem_2_7_7 _ _ example_2_2_5
  intro i j hij
  apply one_div_le_one_div_of_le (by positivity)
  apply Real.sqrt_le_sqrt
  exact_mod_cast hij

theorem AlternatingRootReciprocalSquare (n : ℕ+) :
    (AlternatingTerm (fun n : ℕ+ => 1/Real.sqrt (n:ℝ)) n)^2=1/(n:ℝ) := by
  rw [AlternatingTerm,mul_pow,AlternatingSignSquare,one_mul,div_pow,one_pow,Real.sq_sqrt (by positivity)]

theorem exercise_2_7_8_b : ∃ a b : ℕ+ → ℝ, ConvergentSeries a ∧
    Tendsto b atTop (𝓝 0) ∧ ¬ ConvergentSeries (fun n => a n*b n) := by
  let a := AlternatingTerm (fun n : ℕ+ => 1/Real.sqrt (n:ℝ))
  refine ⟨a,a,AlternatingRootReciprocalConverges,theorem_2_7_3 a AlternatingRootReciprocalConverges,?_⟩
  have he : (fun n => a n*a n)=fun n : ℕ+ => 1/(n:ℝ) := by
    funext n
    rw [← pow_two]
    exact AlternatingRootReciprocalSquare n
  rw [he]
  exact example_2_4_5
abbrev EvenNullMultipliersCanDestroyConditionalSeriesConvergence := exercise_2_7_8_b

end Abbott.UnderstandingAnalysis.Chapter02
