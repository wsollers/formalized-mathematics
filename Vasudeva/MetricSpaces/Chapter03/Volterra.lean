import Vasudeva.MetricSpaces.Chapter03.Contractions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter03
open Set Function MeasureTheory Real Chapter01
variable {A : ℝ} {w G : ℝ → ℝ}

abbrev Curves (A : ℝ) := C(Icc 0 A, ℝ)
def volterra (positive : 0 < A) (regular : Continuous w) (u : Curves A) : Curves A :=
  ⟨fun t => ∫ s in (0:ℝ)..t.val, extension positive.le u s * w s,
    (continuousIndefinite _ ((u.continuous.comp continuous_projIcc).mul regular) 0).comp
      continuous_subtype_val⟩

lemma volterraDifference (positive : 0 < A) (regular : Continuous w) (u v : Curves A)
    (t : Icc 0 A) :
    volterra positive regular u t - volterra positive regular v t =
    ∫ s in (0:ℝ)..t.val, (extension positive.le u s - extension positive.le v s) * w s := by
  have integrable (p : Curves A) : IntervalIntegrable (fun s => extension positive.le p s * w s)
      volume 0 t.val :=
    ((p.continuous.comp continuous_projIcc).mul regular).intervalIntegrable _ _
  simp only [volterra, ContinuousMap.coe_mk, ← intervalIntegral.integral_sub
    (integrable u) (integrable v), sub_mul]

lemma integralStep (regular : Continuous w) (primitive : ∀ t, HasDerivAt G (w t) t)
    (zero : G 0 = 0) (n : ℕ) (t : ℝ) :
    (∫ s in (0:ℝ)..t, G s^n / n.factorial * w s) = G t^(n+1)/(n+1).factorial := by
  have continuous := continuous_iff_continuousAt.mpr (fun s => (primitive s).continuousAt)
  have derivative (s : ℝ) :
      HasDerivAt (fun y => G y^(n+1)/(n+1).factorial) (G s^n / n.factorial * w s) s := by
    convert ((primitive s).pow (n+1)).div_const ((n+1).factorial:ℝ) using 1
    rw [Nat.factorial_succ]
    push_cast
    simp only [Nat.add_sub_cancel]
    field_simp; ring
  have result := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (fun s _ => derivative s)
    (((continuous.pow n).div_const _).mul regular |>.intervalIntegrable _ _)
  simpa [zero] using result

-- 162:9-16 Iterated positive weighted primitives have a factorial pointwise estimate.
theorem p162_l09 (positive : 0 < A) (regular : Continuous w) (nonnegative : ∀ s ∈ Icc 0 A, 0 ≤ w s)
    (primitive : ∀ t, HasDerivAt G (w t) t) (zero : G 0 = 0)
    (u v : Curves A) (n : ℕ) (t : Icc 0 A) :
    let T := volterra positive regular
    dist (T^[n] u t) (T^[n] v t) ≤ G t.val ^ n / n.factorial * dist u v := by
  intro T
  induction n generalizing t with
  | zero => simpa using (ContinuousMap.dist_apply_le_dist (f := u) (g := v) t)
  | succ n previous =>
    rw [iterate_succ_apply', iterate_succ_apply', dist_eq_norm, volterraDifference,
      ← integralStep regular primitive zero, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.norm_integral_le_of_norm_le t.property.1
      (Filter.Eventually.of_forall fun s member => ?_) ?_
    · have inside : s ∈ Icc 0 A := ⟨member.1.le, member.2.trans t.property.2⟩
      rw [norm_mul, ← dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (nonnegative s inside)]
      simp only [extension, projIcc_of_mem _ inside]
      exact (mul_le_mul_of_nonneg_right (previous ⟨s,inside⟩) (nonnegative s inside)).trans_eq
        (by dsimp; ring)
    · have continuous := continuous_iff_continuousAt.mpr (fun s => (primitive s).continuousAt)
      exact ((((continuous.pow n).div_const _).mul regular).mul continuous_const).intervalIntegrable _ _
abbrev WeightedPrimitiveEstimate := @p162_l09

-- 162:17-28 A unit gap between inputs attains the same coefficient at every point.
theorem p162_l17 (positive : 0 < A) (regular : Continuous w)
    (primitive : ∀ t, HasDerivAt G (w t) t) (zero : G 0 = 0)
    (u v : Curves A) (gap : ∀ t, u t - v t = 1) (n : ℕ) (t : Icc 0 A) :
    let T := volterra positive regular
    T^[n] u t - T^[n] v t = G t.val ^ n / n.factorial := by
  intro T
  induction n generalizing t with
  | zero => simpa using gap t
  | succ n previous =>
    rw [iterate_succ_apply', iterate_succ_apply', volterraDifference, ← integralStep regular primitive zero]
    apply intervalIntegral.integral_congr
    intro s member
    have inside := uIcc_subset_Icc (left_mem_Icc.mpr positive.le) t.property member
    simp only [extension, projIcc_of_mem _ inside]
    exact congrArg (· * w s) (previous ⟨s,inside⟩)
abbrev WeightedPrimitiveEquality := @p162_l17

lemma weightedCriterion (positive : 0 < A) (regular : Continuous w)
    (nonnegative : ∀ s ∈ Icc 0 A, 0 ≤ w s) (primitive : ∀ t, HasDerivAt G (w t) t)
    (zero : G 0 = 0) (range : ∀ s ∈ Icc 0 A, G s ∈ Icc 0 (G A)) (n : ℕ) :
    Contraction ((volterra positive regular)^[n]) ↔ G A ^ n / n.factorial < 1 := by
  have endpoint : A ∈ Icc 0 A := right_mem_Icc.mpr positive.le
  have nonnegativeEnd := (range A endpoint).1
  constructor
  · rintro ⟨c, _, shrinks⟩
    let u : Curves A := ContinuousMap.const _ 1
    let v : Curves A := ContinuousMap.const _ 0
    have gap : dist u v ≤ 1 :=
      (ContinuousMap.dist_le zero_le_one).mpr fun _ => by norm_num [u, v, Real.dist_eq]
    let T := volterra positive regular
    have bound := (ContinuousMap.dist_apply_le_dist (f := T^[n] u) (g := T^[n] v) ⟨A,endpoint⟩).trans
      (shrinks.dist_le_mul u v)
    rw [Real.dist_eq, p162_l17 positive regular primitive zero u v (fun _ => sub_zero 1)] at bound
    exact lt_of_le_of_lt ((le_abs_self _).trans bound)
      ((mul_le_of_le_one_right c.coe_nonneg gap).trans_lt (NNReal.coe_lt_one.mpr shrinks.1))
  intro small
  apply contractionOfBound small
  intro u v
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro x
  refine (p162_l09 positive regular nonnegative primitive zero u v n x).trans ?_
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (range x.val x.property).1 (range x.val x.property).2 _) (by positivity))
    dist_nonneg

-- 149:59-78 Two decreasing affine inputs retain their distance after one sine-weighted step.
theorem p149_l59 :
    let T := volterra (by positivity : 0 < π/2) continuous_sin
    let x : Curves (π/2) := ⟨fun t => -t.val, by fun_prop⟩
    let y : Curves (π/2) := ⟨fun t => 1-t.val, by fun_prop⟩
    dist x y = 1 ∧ dist (T x) (T y) = 1 := by
  intro T x y
  let last : Icc 0 (π/2) := ⟨π/2, by constructor <;> first | positivity | exact le_rfl⟩
  have attains (f g : Curves (π/2)) (bound : ∀ t, dist (g t) (f t) ≤ 1)
      (peak : dist (g last) (f last) = 1) : dist f g = 1 := by
    rw [dist_comm]
    exact le_antisymm ((ContinuousMap.dist_le zero_le_one).mpr bound)
      (peak.symm.trans_le (ContinuousMap.dist_apply_le_dist last))
  have gap (t : Icc 0 (π/2)) : y t - x t = 1 := by simp [x, y]
  have derivative (t : ℝ) : HasDerivAt (fun s => 1 - cos s) (sin t) t := by
    simpa using (hasDerivAt_cos t).const_sub 1
  have image (t : Icc 0 (π/2)) : T y t - T x t = 1 - cos t.val := by
    simpa [T] using p162_l17 (by positivity : 0 < π/2) continuous_sin derivative
      (by simp) y x gap 1 t
  refine ⟨attains x y (fun t => by simp [Real.dist_eq, gap]) (by simp [Real.dist_eq, gap]),
    attains (T x) (T y) (fun t => ?_) (by simp [Real.dist_eq, image, last])⟩
  rw [Real.dist_eq, image, abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
  exact sub_le_self _ (cos_nonneg_of_mem_Icc
    ⟨by linarith [t.property.1, pi_pos], t.property.2⟩)
abbrev SineStepPreservesAffineGap := p149_l59

-- 149:53-150:23 The sine-weighted primitive is not contracting, but its square is.
theorem example_3_7_15 :
    let T := volterra (by positivity : 0 < π/2) continuous_sin
    ¬Contraction T ∧ Contraction (T^[2]) ∧
      ∀ u v, dist (T^[2] u) (T^[2] v) ≤ 1/2 * dist u v := by
  intro T
  have positive : 0 < π/2 := by positivity
  have weight (t : ℝ) (inside : t ∈ Icc 0 (π/2)) : 0 ≤ sin t :=
    sin_nonneg_of_mem_Icc ⟨inside.1, by linarith [inside.2]⟩
  let G := fun t => 1 - cos t
  have derivative (s : ℝ) : HasDerivAt G (sin s) s := by
    simpa [G] using (hasDerivAt_cos s).const_sub 1
  have zero : G 0 = 0 := by simp [G]
  have range (s : ℝ) (inside : s ∈ Icc 0 (π/2)) : G s ∈ Icc 0 (G (π/2)) := by
    have lower := cos_nonneg_of_mem_Icc (show s ∈ Icc (-(π/2)) (π/2) from
      ⟨by linarith [inside.1], inside.2⟩)
    simp [G, lower, cos_le_one]
  have criterion := weightedCriterion positive continuous_sin weight derivative zero range
  refine ⟨?_, (criterion 2).mpr (by norm_num [G]), fun u v => ?_⟩
  · simpa [G, T] using mt (criterion 1).mp (by norm_num [G])
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  refine (p162_l09 positive continuous_sin weight derivative zero u v 2 t).trans ?_
  have upper : G t.val ≤ 1 := by simpa [G] using (range t.val t.property).2
  exact mul_le_mul_of_nonneg_right (by
    norm_num [Nat.factorial]
    nlinarith [pow_le_one₀ (range t.val t.property).1 upper (n := 2)]) dist_nonneg
abbrev SineWeightedSquare := example_3_7_15

def primitive (positive : 0 < A) := volterra positive (continuous_const (y := (1:ℝ)))

-- 162:1-28 The exact contraction test for the n-fold integration operator.
theorem exercise_3_8_30_criterion (positive : 0 < A) (n : ℕ) :
    Contraction ((primitive positive)^[n]) ↔ A^n / n.factorial < 1 :=
  weightedCriterion positive continuous_const (fun _ _ => zero_le_one)
    (G := id) (fun t => hasDerivAt_id t) rfl (fun _ h => h) n
abbrev PrimitiveContractionTest := @exercise_3_8_30_criterion

-- 162:29-35 Consecutive factorial roots increase strictly.
theorem p162_l29 {n : ℕ} (positive : 0 < n) :
    (n.factorial : ℝ) ^ (n:ℝ)⁻¹ < ((n+1).factorial : ℝ) ^ ((n+1:ℕ):ℝ)⁻¹ := by
  let A := (n.factorial : ℝ) ^ (n:ℝ)⁻¹
  have eq : A^n = (n.factorial:ℝ) := rpow_inv_natCast_pow (by positivity) positive.ne'
  have below : A < (n:ℝ)+1 := by
    apply (rpow_inv_lt_iff_of_pos (by positivity) (by positivity) (by positivity)).mpr
    rw [rpow_natCast]
    exact (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n).trans_lt
      (pow_lt_pow_left₀ (by linarith) (by positivity) positive.ne')
  have pos : 0 < A := by unfold A; positivity
  have strict : A^(n+1) < ((n+1).factorial:ℝ) := by
    rw [pow_succ, eq, Nat.factorial_succ]
    push_cast
    rw [mul_comm]
    exact mul_lt_mul_of_pos_right below (by positivity)
  by_contra! reverse
  have wrong := pow_le_pow_left₀ (by positivity) reverse (n+1)
  rw [rpow_inv_natCast_pow (by positivity) (Nat.succ_ne_zero n)] at wrong
  exact strict.not_ge wrong
abbrev IncreasingFactorialRoots := @p162_l29

-- 162:7-38 A suitable interval length separates any two successive positive iterates.
theorem exercise_3_8_30_separation {n : ℕ} (positive : 0 < n) :
    ∃ (A : ℝ) (width : 0 < A), Contraction ((primitive width)^[n+1]) ∧
      ¬Contraction ((primitive width)^[n]) := by
  obtain ⟨A, lower, upper⟩ := exists_between (p162_l29 positive)
  have width : 0 < A := lt_trans (by positivity) lower
  refine ⟨A, width, ?_⟩
  rw [exercise_3_8_30_criterion, exercise_3_8_30_criterion,
    div_lt_one (by positivity), div_lt_one (by positivity)]
  have large := pow_lt_pow_left₀ lower (by positivity) positive.ne'
  have small := pow_lt_pow_left₀ upper width.le (Nat.succ_ne_zero n)
  rw [rpow_inv_natCast_pow (by positivity) positive.ne'] at large
  rw [rpow_inv_natCast_pow (by positivity) (Nat.succ_ne_zero n)] at small
  exact ⟨small, large.not_gt⟩
abbrev SeparateIntegrationPowers := @exercise_3_8_30_separation

end Vasudeva.MetricSpaces.Chapter03
