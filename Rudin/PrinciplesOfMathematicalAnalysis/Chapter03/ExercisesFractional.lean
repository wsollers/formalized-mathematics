import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.ExercisesNewton
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology
set_option autoImplicit false
noncomputable def exercise_3_17_iterate (a x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => (a+exercise_3_17_iterate a x n)/(1+exercise_3_17_iterate a x n)
noncomputable abbrev FractionalSquareRootIteration := @exercise_3_17_iterate

theorem helper_fractional_error (a y : ℝ) (ha : 0 ≤ a) (hy : 0 < y) :
    (a+y)/(1+y)-Real.sqrt a = (1-Real.sqrt a)*(y-Real.sqrt a)/(1+y) := by
  have hs := Real.sq_sqrt ha
  field_simp
  nlinarith
abbrev FractionalSquareRootErrorIdentity := @helper_fractional_error

theorem exercise_3_17_positive (a x : ℝ) (ha : 1 < a) (hx : Real.sqrt a < x) :
    ∀ n, 0 < exercise_3_17_iterate a x n := by
  intro n
  induction n with
  | zero => exact (Real.sqrt_pos.mpr (by linarith)).trans hx
  | succ n ih => exact div_pos (by linarith) (by linarith)
abbrev FractionalSquareRootIteratesArePositive := @exercise_3_17_positive

theorem exercise_3_17_alternating (a x : ℝ) (ha : 1 < a) (hx : Real.sqrt a < x) :
    ∀ n, Real.sqrt a < exercise_3_17_iterate a x (2*n) ∧
      exercise_3_17_iterate a x (2*n+1) < Real.sqrt a := by
  have ha0 : 0 < a := by linarith
  have hs : 1 < Real.sqrt a := by
    have h := Real.sq_sqrt ha0.le
    have hp := Real.sqrt_nonneg a
    nlinarith
  have flipAbove (y : ℝ) (hy : 0 < y) (h : Real.sqrt a < y) : (a+y)/(1+y) < Real.sqrt a := by
    have he := helper_fractional_error a y ha0.le hy
    have hn : (1-Real.sqrt a)*(y-Real.sqrt a)/(1+y) < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by linarith)
    linarith
  have flipBelow (y : ℝ) (hy : 0 < y) (h : y < Real.sqrt a) : Real.sqrt a < (a+y)/(1+y) := by
    have he := helper_fractional_error a y ha0.le hy
    have hn : 0 < (1-Real.sqrt a)*(y-Real.sqrt a)/(1+y) := div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
    linarith
  intro n
  induction n with
  | zero => exact ⟨hx,flipAbove x ((Real.sqrt_pos.mpr ha0).trans hx) hx⟩
  | succ n ih =>
    have he := flipBelow _ (exercise_3_17_positive a x ha hx (2*n+1)) ih.2
    have ho := flipAbove _ (exercise_3_17_positive a x ha hx (2*n+2)) he
    simpa only [show 2*(n+1)=2*n+1+1 by omega,exercise_3_17_iterate] using ⟨he,ho⟩
abbrev FractionalSquareRootIteratesAlternateAroundTheRoot := @exercise_3_17_alternating

theorem helper_fractional_two_step (a y : ℝ) (ha : 0 < a) (hy : 0 < y) :
    (a+(a+y)/(1+y))/(1+(a+y)/(1+y))-y = 2*(a-y^2)/(1+a+2*y) := by
  have h1 : 1+y ≠ 0 := by positivity
  have h2 : 1+a+2*y ≠ 0 := by positivity
  have h3 : 1+(a+y)/(1+y) ≠ 0 := by positivity
  field_simp
  ring
abbrev TwoStepFractionalSquareRootDifference := @helper_fractional_two_step

theorem exercise_3_17_monotone (a x : ℝ) (ha : 1 < a) (hx : Real.sqrt a < x) :
    StrictAnti (fun n => exercise_3_17_iterate a x (2*n)) ∧
    StrictMono (fun n => exercise_3_17_iterate a x (2*n+1)) := by
  have hs := Real.sq_sqrt (by linarith : 0 ≤ a)
  have hp := exercise_3_17_positive a x ha hx
  have hb := exercise_3_17_alternating a x ha hx
  constructor
  · apply strictAnti_nat_of_succ_lt
    intro n
    have he := helper_fractional_two_step a _ (by linarith) (hp (2*n))
    have hn : 2*(a-exercise_3_17_iterate a x (2*n)^2)/(1+a+2*exercise_3_17_iterate a x (2*n)) < 0 := by
      apply div_neg_of_neg_of_pos
      · nlinarith [(hb n).1,Real.sqrt_nonneg a]
      · linarith [hp (2*n)]
    rw [show 2*(n+1)=2*n+1+1 by omega,exercise_3_17_iterate,exercise_3_17_iterate]
    linarith
  · apply strictMono_nat_of_lt_succ
    intro n
    have he := helper_fractional_two_step a _ (by linarith) (hp (2*n+1))
    have hn : 0 < 2*(a-exercise_3_17_iterate a x (2*n+1)^2)/(1+a+2*exercise_3_17_iterate a x (2*n+1)) := by
      apply div_pos
      · nlinarith [(hb n).2,hp (2*n+1)]
      · linarith [hp (2*n+1)]
    change exercise_3_17_iterate a x ((2*n+1)+1+1)-exercise_3_17_iterate a x (2*n+1) = _ at he
    rw [show 2*(n+1)+1=(2*n+1)+1+1 by omega]
    linarith
abbrev OddFractionalIteratesDecreaseAndEvenIteratesIncrease := @exercise_3_17_monotone
theorem exercise_3_17_limit (a x : ℝ) (ha : 1 < a) (hx : Real.sqrt a < x) :
    definition_3_1 (exercise_3_17_iterate a x) (Real.sqrt a) := by
  have hp := exercise_3_17_positive a x ha hx
  have hb := exercise_3_17_alternating a x ha hx
  have hm := (exercise_3_17_monotone a x ha hx).1.antitone
  have hbound : BddBelow (Set.range (fun n => exercise_3_17_iterate a x (2*n))) :=
    ⟨Real.sqrt a,by rintro y ⟨n,rfl⟩;exact (hb n).1.le⟩
  have ht := tendsto_atTop_ciInf hm hbound
  let L := ⨅ n,exercise_3_17_iterate a x (2*n)
  have hL : Real.sqrt a ≤ L := le_ciInf (fun n => (hb n).1.le)
  have hL0 : 0 < L := (Real.sqrt_pos.mpr (by linarith)).trans_le hL
  have hd : 1+L ≠ 0 := by positivity
  have hf : 0 < (a+L)/(1+L) := div_pos (by linarith) (by linarith)
  have hd2 : 1+(a+L)/(1+L) ≠ 0 := by positivity
  have ht1 := (ht.const_add a).div (ht.const_add 1) hd
  have ht2 := (ht1.const_add a).div (ht1.const_add 1) hd2
  have ht2' : Tendsto (fun n => exercise_3_17_iterate a x (2*(n+1))) atTop
      (𝓝 ((a+(a+L)/(1+L))/(1+(a+L)/(1+L)))) := by
    simpa only [show ∀ n : ℕ,2*(n+1)=2*n+1+1 from fun n => by omega,
      exercise_3_17_iterate,Pi.add_apply,Pi.div_apply,Pi.div_def,L] using ht2
  have htshift : Tendsto (fun n => exercise_3_17_iterate a x (2*(n+1))) atTop (𝓝 L) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have he := tendsto_nhds_unique htshift ht2'
  have hdif := helper_fractional_two_step a L (by linarith) hL0
  have hzero : 2*(a-L^2)/(1+a+2*L)=0 := by linarith
  have hnum : 2*(a-L^2)=0 := (div_eq_zero_iff.mp hzero).resolve_right (by positivity)
  have hroot : L=Real.sqrt a := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ a),Real.sqrt_nonneg a]
  have hteven : Tendsto (fun n => exercise_3_17_iterate a x (2*n)) atTop (𝓝 (Real.sqrt a)) := hroot ▸ ht
  have htodd : Tendsto (fun n => exercise_3_17_iterate a x (2*n+1)) atTop (𝓝 ((a+Real.sqrt a)/(1+Real.sqrt a))) := by
    simpa only [exercise_3_17_iterate,Pi.add_apply,Pi.div_apply,Pi.div_def] using
      (hteven.const_add a).div (hteven.const_add 1) (by positivity : 1+Real.sqrt a ≠ 0)
  have hfix : (a+Real.sqrt a)/(1+Real.sqrt a)=Real.sqrt a := by
    apply (div_eq_iff (by positivity : 1+Real.sqrt a ≠ 0)).mpr
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ a)]
  exact (helper_limit_iff _ _).mpr (helper_tendsto_even_odd _ _ hteven (hfix ▸ htodd))
abbrev FractionalSquareRootIterationConverges := @exercise_3_17_limit

theorem helper_fractional_error_ne_zero (a x : ℝ) (ha : 1 < a) (hx : Real.sqrt a < x) :
    ∀ n, exercise_3_17_iterate a x n-Real.sqrt a ≠ 0 := by
  have hs : 1 < Real.sqrt a := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ a),Real.sqrt_nonneg a]
  intro n
  induction n with
  | zero => exact (sub_pos.mpr hx).ne'
  | succ n ih =>
    change (a+exercise_3_17_iterate a x n)/(1+exercise_3_17_iterate a x n)-Real.sqrt a ≠ 0
    rw [helper_fractional_error a _ (by linarith) (exercise_3_17_positive a x ha hx n)]
    exact div_ne_zero (mul_ne_zero (by linarith) ih) (by have hp := exercise_3_17_positive a x ha hx n; positivity)
abbrev FractionalIteratesNeverReachTheRootExactly := @helper_fractional_error_ne_zero

theorem exercise_3_17_linear_rate (a x : ℝ) (ha : 1 < a) (hx : Real.sqrt a < x) :
    definition_3_1 (fun n => |(exercise_3_17_iterate a x (n+1)-Real.sqrt a)/
      (exercise_3_17_iterate a x n-Real.sqrt a)|) ((Real.sqrt a-1)/(Real.sqrt a+1)) ∧
    0 < (Real.sqrt a-1)/(Real.sqrt a+1) ∧ (Real.sqrt a-1)/(Real.sqrt a+1) < 1 := by
  have hs : 1 < Real.sqrt a := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ a),Real.sqrt_nonneg a]
  have ht := (helper_limit_iff _ _).mp (exercise_3_17_limit a x ha hx)
  have he (n : ℕ) : (exercise_3_17_iterate a x (n+1)-Real.sqrt a)/(exercise_3_17_iterate a x n-Real.sqrt a) =
      (1-Real.sqrt a)/(1+exercise_3_17_iterate a x n) := by
    change ((a+exercise_3_17_iterate a x n)/(1+exercise_3_17_iterate a x n)-Real.sqrt a)/_ = _
    rw [helper_fractional_error a _ (by linarith) (exercise_3_17_positive a x ha hx n)]
    field_simp [helper_fractional_error_ne_zero a x ha hx n]
  have hratio : Tendsto (fun n => (1-Real.sqrt a)/(1+exercise_3_17_iterate a x n)) atTop (𝓝 ((1-Real.sqrt a)/(1+Real.sqrt a))) := by
    simpa only [Pi.div_def] using (tendsto_const_nhds.div (ht.const_add 1) (by positivity : 1+Real.sqrt a ≠ 0))
  have habs := hratio.abs
  have hn : (1-Real.sqrt a)/(1+Real.sqrt a) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  have heq : |(1-Real.sqrt a)/(1+Real.sqrt a)|=(Real.sqrt a-1)/(Real.sqrt a+1) := by
    rw [abs_of_neg hn]
    ring
  refine ⟨(helper_limit_iff _ _).mpr ?_,div_pos (by linarith) (by positivity),?_⟩
  · simpa only [he,heq] using habs
  · exact (div_lt_one (by positivity)).mpr (by linarith)
abbrev FractionalIterationHasStrictlyPositiveLinearErrorRatio := @exercise_3_17_linear_rate

theorem exercise_3_17_newton_rate (a x : ℝ) (ha : 1 < a) (hx : Real.sqrt a < x) :
    definition_3_1 (fun n => (exercise_3_16_iterate a x (n+1)-Real.sqrt a)/
      (exercise_3_16_iterate a x n-Real.sqrt a)) 0 := by
  have ha0 : 0 < a := by linarith
  have ht := (helper_limit_iff _ _).mp (exercise_3_16_limit a x ha0 hx)
  have he (n : ℕ) : (exercise_3_16_iterate a x (n+1)-Real.sqrt a)/(exercise_3_16_iterate a x n-Real.sqrt a) =
      (exercise_3_16_iterate a x n-Real.sqrt a)/(2*exercise_3_16_iterate a x n) := by
    rw [(exercise_3_16_error a x ha0 hx n).1]
    have hn := (sub_pos.mpr (exercise_3_16_above a x ha0 hx n)).ne'
    field_simp
  have hd : 2*Real.sqrt a ≠ 0 := by positivity
  have hratio := (ht.sub_const (Real.sqrt a)).div (ht.const_mul 2) hd
  apply (helper_limit_iff _ _).mpr
  simpa only [he,Pi.div_def,sub_self,zero_div] using hratio
abbrev NewtonIterationHasVanishingSuccessiveErrorRatio := @exercise_3_17_newton_rate

theorem exercise_3_17 (a x : ℝ) (ha : 1 < a) (hx : Real.sqrt a < x) :
    (StrictAnti (fun n => exercise_3_17_iterate a x (2*n)) ∧
      StrictMono (fun n => exercise_3_17_iterate a x (2*n+1))) ∧
    definition_3_1 (exercise_3_17_iterate a x) (Real.sqrt a) ∧
    definition_3_1 (fun n => |(exercise_3_17_iterate a x (n+1)-Real.sqrt a)/
      (exercise_3_17_iterate a x n-Real.sqrt a)|) ((Real.sqrt a-1)/(Real.sqrt a+1)) ∧
    definition_3_1 (fun n => (exercise_3_16_iterate a x (n+1)-Real.sqrt a)/
      (exercise_3_16_iterate a x n-Real.sqrt a)) 0 :=
  ⟨exercise_3_17_monotone a x ha hx,exercise_3_17_limit a x ha hx,
    (exercise_3_17_linear_rate a x ha hx).1,exercise_3_17_newton_rate a x ha hx⟩
abbrev FractionalSquareRootIterationAndComparisonWithNewton := @exercise_3_17

theorem exercise_3_17_recursion_identity (a x : ℝ) (ha : 1 < a) (hx : Real.sqrt a < x) (n : ℕ) :
    exercise_3_17_iterate a x (n+1) = exercise_3_17_iterate a x n +
      (a-exercise_3_17_iterate a x n^2)/(1+exercise_3_17_iterate a x n) := by
  have hp := exercise_3_17_positive a x ha hx n
  change (a+exercise_3_17_iterate a x n)/(1+exercise_3_17_iterate a x n) = _
  field_simp
  ring
abbrev FractionalSquareRootRecursionDifferenceForm := @exercise_3_17_recursion_identity
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
