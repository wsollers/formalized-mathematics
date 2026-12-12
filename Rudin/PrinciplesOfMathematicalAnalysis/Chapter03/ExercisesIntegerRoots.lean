import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.ExercisesNewton
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology
set_option autoImplicit false
noncomputable def exercise_3_18_step (p : ℕ) (a y : ℝ) : ℝ :=
  (((p:ℝ)-1)*y+a/y^(p-1))/p
noncomputable abbrev NewtonPositiveIntegerRootStep := @exercise_3_18_step
noncomputable def exercise_3_18_iterate (p : ℕ) (a x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => exercise_3_18_step p a (exercise_3_18_iterate p a x n)
noncomputable abbrev NewtonPositiveIntegerRootSequence := @exercise_3_18_iterate

theorem helper_integer_root_step_lower (p : ℕ) (hp : 0 < p) (r y : ℝ) (hr : 0 < r) (hy : 0 < y) :
    r ≤ exercise_3_18_step p (r^p) y := by
  have hBern := pow_add_mul_le_add_pow hy.le (show 0 ≤ 2*y+(r-y) by linarith) p
  simp only [add_sub_cancel] at hBern
  have he : y^p=y^(p-1)*y := by rw [← pow_succ]; congr 1; omega
  rw [he] at hBern
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hyP : 0 < y^(p-1) := by positivity
  change r ≤ (((p:ℝ)-1)*y+r^p/y^(p-1))/p
  apply (le_div_iff₀ hpR).mpr
  apply (mul_le_mul_iff_left₀ hyP).mp
  have hcancel : y^(p-1)*(r^p/y^(p-1))=r^p := by field_simp
  nlinarith
abbrev NewtonIntegerRootStepLiesAboveTheRoot := @helper_integer_root_step_lower

theorem helper_integer_root_step_decrease (p : ℕ) (hp : 0 < p) (r y : ℝ) (hr : 0 < r) (hy : r ≤ y) :
    exercise_3_18_step p (r^p) y ≤ y := by
  have hy0 : 0 < y := hr.trans_le hy
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hpow := pow_le_pow_left₀ hr.le hy p
  have he : y^p=y^(p-1)*y := by rw [← pow_succ]; congr 1; omega
  rw [he] at hpow
  have hdiv : r^p/y^(p-1) ≤ y := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  change (((p:ℝ)-1)*y+r^p/y^(p-1))/p ≤ y
  apply (div_le_iff₀ hpR).mpr
  nlinarith
abbrev NewtonIntegerRootStepDecreasesAboveTheRoot := @helper_integer_root_step_decrease

theorem exercise_3_18_positive_and_above (p : ℕ) (hp : 0 < p) (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    (∀ n, 0 < exercise_3_18_iterate p a x n) ∧
    (∀ n, a^((p:ℝ)⁻¹) ≤ exercise_3_18_iterate p a x (n+1)) := by
  let r := a^((p:ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos ha _
  have hrp : r^p=a := Real.rpow_inv_natCast_pow ha.le hp.ne'
  have hpos : ∀ n, 0 < exercise_3_18_iterate p a x n := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      have h := helper_integer_root_step_lower p hp r _ hr ih
      rw [hrp] at h
      exact hr.trans_le h
  refine ⟨hpos,fun n => ?_⟩
  have h := helper_integer_root_step_lower p hp r _ hr (hpos n)
  rwa [hrp] at h
abbrev IntegerRootNewtonIteratesArePositiveAndAboveAfterOneStep := @exercise_3_18_positive_and_above

theorem exercise_3_18_decreasing_tail (p : ℕ) (hp : 0 < p) (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    Antitone (fun n => exercise_3_18_iterate p a x (n+1)) := by
  apply antitone_nat_of_succ_le
  intro n
  have h := helper_integer_root_step_decrease p hp (a^((p:ℝ)⁻¹)) _
    (Real.rpow_pos_of_pos ha _) ((exercise_3_18_positive_and_above p hp a x ha hx).2 n)
  rw [Real.rpow_inv_natCast_pow ha.le hp.ne'] at h
  exact h
abbrev IntegerRootNewtonTailIsNonincreasing := @exercise_3_18_decreasing_tail
theorem exercise_3_18_limit (p : ℕ) (hp : 0 < p) (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    definition_3_1 (exercise_3_18_iterate p a x) (a^((p:ℝ)⁻¹)) := by
  let r := a^((p:ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos ha _
  have hrp : r^p=a := Real.rpow_inv_natCast_pow ha.le hp.ne'
  have hb := (exercise_3_18_positive_and_above p hp a x ha hx).2
  have hm := exercise_3_18_decreasing_tail p hp a x ha hx
  have hbound : BddBelow (Set.range (fun n => exercise_3_18_iterate p a x (n+1))) :=
    ⟨r,by rintro y ⟨n,rfl⟩;exact hb n⟩
  have ht := tendsto_atTop_ciInf hm hbound
  let L := ⨅ n,exercise_3_18_iterate p a x (n+1)
  have hL : r ≤ L := le_ciInf hb
  have hL0 : 0 < L := hr.trans_le hL
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hpow : L^(p-1) ≠ 0 := pow_ne_zero _ hL0.ne'
  have hrec := ((ht.const_mul ((p:ℝ)-1)).add
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)).div (ht.pow (p-1)) hpow)).div_const (p:ℝ)
  have hrec' : Tendsto (fun n => exercise_3_18_iterate p a x (n+1+1)) atTop
      (𝓝 (exercise_3_18_step p a L)) := by
    simpa only [exercise_3_18_iterate,exercise_3_18_step,Pi.div_def,Pi.div_apply,L] using hrec
  have htshift : Tendsto (fun n => exercise_3_18_iterate p a x (n+1+1)) atTop (𝓝 L) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have he := tendsto_nhds_unique htshift hrec'
  have he' : L*p=((p:ℝ)-1)*L+a/L^(p-1) := (eq_div_iff hpR.ne').mp he
  have he'' : a/L^(p-1)=L := by nlinarith
  have hLp : L^p=a := by
    have hmul := (div_eq_iff hpow).mp he''
    rw [show p=p-1+1 by omega,pow_succ]
    nlinarith
  have heq : L=r := (pow_left_inj₀ hL0.le hr.le hp.ne').mp (hLp.trans hrp.symm)
  apply (helper_limit_iff _ _).mpr
  apply (tendsto_add_atTop_iff_nat 1).mp
  change Tendsto (fun n => exercise_3_18_iterate p a x (n+1)) atTop (𝓝 r)
  rw [← heq]
  exact ht
abbrev IntegerRootNewtonIterationConverges := @exercise_3_18_limit

theorem exercise_3_18_one (a x : ℝ) (n : ℕ) : exercise_3_18_iterate 1 a x (n+1)=a := by
  simp [exercise_3_18_iterate,exercise_3_18_step]
abbrev FirstRootNewtonIterationReachesTheAnswerImmediately := @exercise_3_18_one

theorem exercise_3_18_source_recursion (p : ℕ) (hp : 0 < p) (a x : ℝ) (n : ℕ) :
    exercise_3_18_iterate p a x (n+1) =
      (((p:ℝ)-1)/p)*exercise_3_18_iterate p a x n +
      (a/p)*exercise_3_18_iterate p a x n^(-(p:ℤ)+1) := by
  have he : -(p:ℤ)+1 = -((p-1:ℕ):ℤ) := by omega
  simp only [he,zpow_neg,zpow_natCast,exercise_3_18_iterate,exercise_3_18_step]
  ring
abbrev IntegerRootIterationMatchesThePrintedRecursion := @exercise_3_18_source_recursion

theorem exercise_3_18 (p : ℕ) (hp : 0 < p) (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    (∀ n, 0 < exercise_3_18_iterate p a x n) ∧
    (∀ n, a^((p:ℝ)⁻¹) ≤ exercise_3_18_iterate p a x (n+1)) ∧
    Antitone (fun n => exercise_3_18_iterate p a x (n+1)) ∧
    definition_3_1 (exercise_3_18_iterate p a x) (a^((p:ℝ)⁻¹)) :=
  ⟨(exercise_3_18_positive_and_above p hp a x ha hx).1,
    (exercise_3_18_positive_and_above p hp a x ha hx).2,
    exercise_3_18_decreasing_tail p hp a x ha hx,exercise_3_18_limit p hp a x ha hx⟩
abbrev BehaviorOfNewtonIterationForPositiveIntegerRoots := @exercise_3_18
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
