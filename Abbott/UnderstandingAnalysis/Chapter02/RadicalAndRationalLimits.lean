import Abbott.UnderstandingAnalysis.Chapter02.Exercises23A

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem RadicalDifferenceIdentity (x : ℝ) (hx : 0<x) :
    x-Real.sqrt (x^2+2*x) = -2/(1+Real.sqrt (1+2/x)) := by
  have hp : 0 ≤ 1+2/x := by positivity
  have hs := Real.sq_sqrt hp
  have he : x^2+2*x = x^2*(1+2/x) := by field_simp
  rw [he,Real.sqrt_mul (sq_nonneg x),Real.sqrt_sq hx.le]
  apply (eq_div_iff (by positivity : 1+Real.sqrt (1+2/x)≠0)).2
  have hh : x*(Real.sqrt (1+2/x))^2 = x+2 := by rw [hs]; field_simp
  nlinarith

theorem exercise_2_3_6 : Tendsto (fun n : ℕ+ => (n:ℝ)-Real.sqrt ((n:ℝ)^2+2*(n:ℝ)))
    atTop (𝓝 (-1)) := by
  have hr : Tendsto (fun n : ℕ+ => Real.sqrt (1+2/(n:ℝ))) atTop (𝓝 1) := by
    have h := (PositiveReciprocalTendstoZero.const_mul 2).const_add 1
    have h' : Tendsto (fun n : ℕ+ => 1+2/(n:ℝ)) atTop (𝓝 1) := by
      convert h using 1
      · funext n; ring
      · norm_num
    simpa only [Function.comp_def,Real.sqrt_one] using Real.continuous_sqrt.continuousAt.tendsto.comp h'
  have he : (fun n : ℕ+ => (n:ℝ)-Real.sqrt ((n:ℝ)^2+2*(n:ℝ))) =
      (fun n : ℕ+ => -2/(1+Real.sqrt (1+2/(n:ℝ)))) := by
    funext n
    exact RadicalDifferenceIdentity _ (by positivity)
  rw [he]
  convert (tendsto_const_nhds (x := (-2:ℝ))).div (hr.const_add 1) (by norm_num) using 1 <;> norm_num <;> rfl
abbrev RadicalDifferenceConvergesToMinusOne := exercise_2_3_6

noncomputable def RationalApproximant (L : ℝ) (n : ℕ+) : ℚ :=
  Classical.choose (exists_rat_btwn (show L-1/(n:ℝ) < L+1/(n:ℝ) by linarith [show (0:ℝ)<1/(n:ℝ) by positivity]))

theorem RationalApproximantError (L : ℝ) (n : ℕ+) : |(RationalApproximant L n:ℝ)-L| < 1/(n:ℝ) := by
  have h := Classical.choose_spec (exists_rat_btwn (show L-1/(n:ℝ) < L+1/(n:ℝ) by linarith [show (0:ℝ)<1/(n:ℝ) by positivity]))
  change L-1/(n:ℝ) < (RationalApproximant L n:ℝ) ∧ (RationalApproximant L n:ℝ) < L+1/(n:ℝ) at h
  rw [abs_lt]
  constructor <;> linarith

theorem RationalApproximantsConverge (L : ℝ) : Tendsto (fun n => (RationalApproximant L n:ℝ)) atTop (𝓝 L) := by
  rw [definition_2_2_3]
  intro ε hε
  obtain ⟨N,hN⟩ := (definition_2_2_3 _ _).1 PositiveReciprocalTendstoZero ε hε
  refine ⟨N,fun n hn => (RationalApproximantError L n).trans ?_⟩
  simpa using hN n hn

theorem exercise_2_3_12_c : ∃ a : ℕ+ → ℝ, (∀ n, ∃ q : ℚ, (q:ℝ)=a n) ∧
    Tendsto a atTop (𝓝 (Real.sqrt 2)) ∧ ¬ ∃ q : ℚ, (q:ℝ)=Real.sqrt 2 := by
  refine ⟨fun n => (RationalApproximant (Real.sqrt 2) n:ℝ),fun n => ⟨_,rfl⟩,
    RationalApproximantsConverge _,?_⟩
  rintro ⟨q,hq⟩
  exact irrational_sqrt_two.ne_rat q hq.symm
abbrev RationalTermsCanConvergeToAnIrrationalLimit := exercise_2_3_12_c

end Abbott.UnderstandingAnalysis.Chapter02
