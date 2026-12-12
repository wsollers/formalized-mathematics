import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.ExercisesCesaro
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology
set_option autoImplicit false
noncomputable def exercise_3_16_iterate (a x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => (exercise_3_16_iterate a x n + a / exercise_3_16_iterate a x n)/2
noncomputable abbrev NewtonSquareRootSequence := @exercise_3_16_iterate

theorem helper_newton_error (a x : ℝ) (ha : 0 ≤ a) (hx : x ≠ 0) :
    (x+a/x)/2-Real.sqrt a = (x-Real.sqrt a)^2/(2*x) := by
  have h := Real.sq_sqrt ha
  field_simp
  nlinarith
abbrev ExactNewtonSquareRootError := @helper_newton_error

theorem exercise_3_16_above (a x : ℝ) (ha : 0 < a) (hx : Real.sqrt a < x) :
    ∀ n, Real.sqrt a < exercise_3_16_iterate a x n := by
  intro n
  induction n with
  | zero => exact hx
  | succ n ih =>
    have hp : 0 < exercise_3_16_iterate a x n := (Real.sqrt_pos.mpr ha).trans ih
    have he := helper_newton_error a (exercise_3_16_iterate a x n) ha.le hp.ne'
    have hpos : 0 < (exercise_3_16_iterate a x n-Real.sqrt a)^2/(2*exercise_3_16_iterate a x n) := by positivity
    change Real.sqrt a < (exercise_3_16_iterate a x n+a/exercise_3_16_iterate a x n)/2
    linarith
abbrev NewtonSquareRootIteratesStayAboveTheRoot := @exercise_3_16_above

theorem exercise_3_16_decreasing (a x : ℝ) (ha : 0 < a) (hx : Real.sqrt a < x) :
    StrictAnti (exercise_3_16_iterate a x) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  have hb := exercise_3_16_above a x ha hx n
  have hp : 0 < exercise_3_16_iterate a x n := (Real.sqrt_pos.mpr ha).trans hb
  have hs := Real.sq_sqrt ha.le
  have hdiv : a/exercise_3_16_iterate a x n < exercise_3_16_iterate a x n :=
    (div_lt_iff₀ hp).mpr (by nlinarith [Real.sqrt_nonneg a])
  change (exercise_3_16_iterate a x n+a/exercise_3_16_iterate a x n)/2 < exercise_3_16_iterate a x n
  linarith
abbrev NewtonSquareRootIteratesStrictlyDecrease := @exercise_3_16_decreasing

theorem exercise_3_16_limit (a x : ℝ) (ha : 0 < a) (hx : Real.sqrt a < x) :
    definition_3_1 (exercise_3_16_iterate a x) (Real.sqrt a) := by
  have hb := exercise_3_16_above a x ha hx
  have hm := (exercise_3_16_decreasing a x ha hx).antitone
  have hbound : BddBelow (Set.range (exercise_3_16_iterate a x)) := ⟨Real.sqrt a,by rintro y ⟨n,rfl⟩;exact (hb n).le⟩
  have ht := tendsto_atTop_ciInf hm hbound
  let L := ⨅ n,exercise_3_16_iterate a x n
  have hL : Real.sqrt a ≤ L := le_ciInf (fun n => (hb n).le)
  have hL0 : 0 < L := (Real.sqrt_pos.mpr ha).trans_le hL
  have hrec : Tendsto (fun n => exercise_3_16_iterate a x (n+1)) atTop (𝓝 ((L+a/L)/2)) := by
    simpa only [exercise_3_16_iterate,Pi.div_apply,L] using (ht.add (tendsto_const_nhds.div ht hL0.ne')).div_const 2
  have hshift : Tendsto (fun n => exercise_3_16_iterate a x (n+1)) atTop (𝓝 L) := ht.comp (tendsto_add_atTop_nat 1)
  have he := tendsto_nhds_unique hshift hrec
  have hsq : L^2=a := by
    have hh : a/L=L := by linarith
    have hh' := (div_eq_iff hL0.ne').mp hh
    nlinarith
  have heq : L=Real.sqrt a := by nlinarith [Real.sq_sqrt ha.le,Real.sqrt_nonneg a]
  exact (helper_limit_iff _ _).mpr (heq ▸ ht)
abbrev NewtonSquareRootIteratesConvergeToTheRoot := @exercise_3_16_limit

theorem exercise_3_16_error (a x : ℝ) (ha : 0 < a) (hx : Real.sqrt a < x) (n : ℕ) :
    exercise_3_16_iterate a x (n+1)-Real.sqrt a =
      (exercise_3_16_iterate a x n-Real.sqrt a)^2/(2*exercise_3_16_iterate a x n) ∧
    (exercise_3_16_iterate a x n-Real.sqrt a)^2/(2*exercise_3_16_iterate a x n) <
      (exercise_3_16_iterate a x n-Real.sqrt a)^2/(2*Real.sqrt a) := by
  have hb := exercise_3_16_above a x ha hx n
  have hp := Real.sqrt_pos.mpr ha
  refine ⟨helper_newton_error a _ ha.le (hp.trans hb).ne', ?_⟩
  exact div_lt_div_of_pos_left (sq_pos_of_pos (sub_pos.mpr hb)) (by positivity) (by linarith)
abbrev NewtonSquareRootErrorRecurrenceAndQuadraticBound := @exercise_3_16_error

theorem exercise_3_16_double_exponential (a x : ℝ) (ha : 0 < a) (hx : Real.sqrt a < x) :
    ∀ n, exercise_3_16_iterate a x (n+1)-Real.sqrt a <
      (2*Real.sqrt a)*((x-Real.sqrt a)/(2*Real.sqrt a))^(2^(n+1)) := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hB : 0 < 2*Real.sqrt a := by positivity
  have hq : 0 < (x-Real.sqrt a)/(2*Real.sqrt a) := by positivity
  intro n
  induction n with
  | zero =>
    have h := (exercise_3_16_error a x ha hx 0).1.trans_lt (exercise_3_16_error a x ha hx 0).2
    simpa only [exercise_3_16_iterate] using h.trans_eq (by simp only [exercise_3_16_iterate]; norm_num; field_simp [hs.ne'])
  | succ n ih =>
    have h := (exercise_3_16_error a x ha hx (n+1)).1.trans_lt (exercise_3_16_error a x ha hx (n+1)).2
    have hepos : 0 < exercise_3_16_iterate a x (n+1)-Real.sqrt a := sub_pos.mpr (exercise_3_16_above a x ha hx (n+1))
    have hsq : (exercise_3_16_iterate a x (n+1)-Real.sqrt a)^2 <
      ((2*Real.sqrt a)*((x-Real.sqrt a)/(2*Real.sqrt a))^(2^(n+1)))^2 := by nlinarith
    apply lt_of_lt_of_le h
    apply le_of_lt
    apply lt_of_lt_of_eq ((div_lt_div_iff_of_pos_right hB).mpr hsq)
    rw [pow_succ (2:ℕ) (n+1),pow_mul]
    field_simp
abbrev DoublyExponentialNewtonSquareRootErrorBound := @exercise_3_16_double_exponential

theorem exercise_3_16_numeric :
    (2-Real.sqrt 3)/(2*Real.sqrt 3) < (1:ℝ)/10 ∧
    exercise_3_16_iterate 3 2 4-Real.sqrt 3 < 4*(10:ℝ)^(-16:ℤ) ∧
    exercise_3_16_iterate 3 2 5-Real.sqrt 3 < 4*(10:ℝ)^(-32:ℤ) := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hx : Real.sqrt 3 < 2 := by nlinarith
  have hB : 0 < 2*Real.sqrt 3 := by positivity
  have hq0 : 0 < (2-Real.sqrt 3)/(2*Real.sqrt 3) := by positivity
  have hq : (2-Real.sqrt 3)/(2*Real.sqrt 3) < (1:ℝ)/10 := by
    apply (div_lt_iff₀ hB).mpr
    have hlow : (5:ℝ)/3 < Real.sqrt 3 := by nlinarith
    linarith
  have h16 := exercise_3_16_double_exponential 3 2 (by norm_num) hx 3
  have h32 := exercise_3_16_double_exponential 3 2 (by norm_num) hx 4
  norm_num only [Nat.reduceAdd,Nat.reducePow] at h16 h32
  have hp16 := pow_le_pow_left₀ hq0.le hq.le 16
  have hp32 := pow_le_pow_left₀ hq0.le hq.le 32
  have hb16 := mul_le_mul_of_nonneg_left hp16 hB.le
  have hb32 := mul_le_mul_of_nonneg_left hp32 hB.le
  refine ⟨hq,?_,?_⟩
  · apply lt_trans (h16.trans_le hb16)
    norm_num
    linarith
  · apply lt_trans (h32.trans_le hb32)
    norm_num
    linarith
abbrev NewtonSquareRootThreeNumericalErrorBounds := @exercise_3_16_numeric

theorem exercise_3_16 (a x : ℝ) (ha : 0 < a) (hx : Real.sqrt a < x) :
    StrictAnti (exercise_3_16_iterate a x) ∧
    definition_3_1 (exercise_3_16_iterate a x) (Real.sqrt a) ∧
    (∀ n, exercise_3_16_iterate a x (n+1)-Real.sqrt a =
      (exercise_3_16_iterate a x n-Real.sqrt a)^2/(2*exercise_3_16_iterate a x n) ∧
      (exercise_3_16_iterate a x n-Real.sqrt a)^2/(2*exercise_3_16_iterate a x n) <
      (exercise_3_16_iterate a x n-Real.sqrt a)^2/(2*Real.sqrt a)) ∧
    (∀ n, exercise_3_16_iterate a x (n+1)-Real.sqrt a <
      (2*Real.sqrt a)*((x-Real.sqrt a)/(2*Real.sqrt a))^(2^(n+1))) :=
  ⟨exercise_3_16_decreasing a x ha hx,exercise_3_16_limit a x ha hx,
    exercise_3_16_error a x ha hx,exercise_3_16_double_exponential a x ha hx⟩
abbrev NewtonSquareRootIterationAndQuadraticConvergence := @exercise_3_16

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
