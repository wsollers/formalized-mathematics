import Copson.MetricSpaces.Chapter08.Fredholm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open Filter Set Function Metric MeasureTheory Topology
open scoped Interval
namespace Copson.MetricSpaces.Chapter08

abbrev triangle (a b : ℝ) := integralRegion a b id
variable {a b M k scale : ℝ} {K : Kernel} (order : a ≤ b)

def triangleData (regular : ContinuousOn K (triangle a b)) : IntegralData a b id K :=
  ⟨continuous_id, mapsTo_id _, regular⟩

def p134_l23 (regular : ContinuousOn K (triangle a b)) (φ : IntervalFunctions a b) (scale : ℝ) :=
  integralStep order (triangleData regular) φ scale
abbrev VolterraStep := @p134_l23

variable (regular : ContinuousOn K (triangle a b)) (φ : IntervalFunctions a b)

include regular in
theorem p134_l29 : ∃ m M : ℝ, 0 < M ∧ (∀ t, |φ t| ≤ m) ∧ ∀ p ∈ triangle a b, |K p| ≤ M := by
  obtain ⟨M, positive, bound⟩ := kernel_bound (triangleData regular)
  refine ⟨dist φ 0, M, positive, fun t => ?_, bound⟩
  simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := φ) (g := 0) t
abbrev TriangleKernelAndDatumBounds := @p134_l29

theorem p134_l30 (positive : 0 < M) (bound : ∀ p ∈ triangle a b, |K p| ≤ M)
    (scale : ℝ) (x y : IntervalFunctions a b) (s : Icc a b) :
    dist (VolterraStep order regular φ scale x s) (VolterraStep order regular φ scale y s)
      ≤ |scale| * M*(b-a)*dist x y :=
  integral_estimate order (triangleData regular) positive bound φ x y scale s
abbrev VolterraPointEstimate := @p134_l30

theorem p135_l02 (positive : 0 < M) (bound : ∀ p ∈ triangle a b, |K p| ≤ M)
    (scale : ℝ) (x y : IntervalFunctions a b) :
    dist (VolterraStep order regular φ scale x) (VolterraStep order regular φ scale y)
      ≤ |scale| * M*(b-a)*dist x y := by
  have width := sub_nonneg.mpr order
  exact (ContinuousMap.dist_le (by positivity)).mpr
    (p134_l30 order regular φ positive bound scale x y)
abbrev VolterraUniformEstimate := @p135_l02

theorem p135_l03_counterexample (scale : ℝ) :
    ContractionOn (1/2) univ
      (VolterraStep order (K := fun _ => 0) continuousOn_const φ scale) := by
  refine ⟨⟨by norm_num, fun x _ y _ => ?_⟩, by norm_num⟩
  have constant (z : IntervalFunctions a b) :
      VolterraStep order (K := fun _ => 0) continuousOn_const φ scale z = φ := by
    ext s
    simp [VolterraStep, p134_l23, integralStep, integralPart]
  rw [constant, constant, dist_self]
  positivity
abbrev ZeroKernelAlwaysContracts := @p135_l03_counterexample

-- `small` is sufficient, not necessary, because of Errata Copson-048.
theorem p135_l03_corrected (positive : 0 < M) (bound : ∀ p ∈ triangle a b, |K p| ≤ M)
    (small : |scale| * M*(b-a) < 1) :
    ∃ k, ContractionOn k univ (VolterraStep order regular φ scale) := by
  obtain ⟨k, lower, upper⟩ := exists_between small
  have width := sub_nonneg.mpr order
  exact ⟨k, ⟨lt_of_le_of_lt (by positivity) lower, fun x _ y _ =>
    (p135_l02 order regular φ positive bound scale x y).trans
      (mul_le_mul_of_nonneg_right lower.le dist_nonneg)⟩, upper⟩
abbrev VolterraSmallParameterSuffices := @p135_l03_corrected

abbrev p135_l05 := @Nat.iterate
abbrev RepeatedComposition := @p135_l05

def p135_l11 (K : Kernel) : ℕ → Kernel
  | 0 => K
  | n+1 => fun p => ∫ u in p.2..p.1, K (p.1,u) * p135_l11 K n (u,p.2)
abbrev IteratedKernel := p135_l11

private lemma power_primitive (a s : ℝ) (n : ℕ) :
    (∫ t in a..s, (t-a)^n) = (s-a)^(n+1) / (n+1) := by
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => t^n), integral_pow]
  simp

-- Factorial of the kernel index because of Errata Copson-050.
theorem p135_l17 (positive : 0 < M) (bound : ∀ p ∈ triangle a b, |K p| ≤ M)
    (n : ℕ) (p : ℝ × ℝ) (inside : p ∈ triangle a b) :
    |IteratedKernel K n p| ≤ M^(n+1)*(p.1-p.2)^n/n.factorial := by
  induction n generalizing p with
  | zero => simpa [IteratedKernel, p135_l11] using bound p inside
  | succ n previous =>
    let C := M^(n+2) / (n.factorial : ℝ)
    change |∫ u in p.2..p.1, K (p.1,u) * IteratedKernel K n (u,p.2)| ≤ _
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∫ u in p.2..p.1, C * (u-p.2)^n := by
        refine intervalIntegral.norm_integral_le_of_norm_le inside.2.2
          (Eventually.of_forall fun u hu => ?_) ((by fun_prop : Continuous
            (fun u => C*(u-p.2)^n)).intervalIntegrable _ _)
        have lower := inside.2.1.trans hu.1.le
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (bound (p.1,u) ⟨inside.1, lower, hu.2⟩)
          (previous (u,p.2) ⟨⟨lower, hu.2.trans inside.1.2⟩, inside.2.1, hu.1.le⟩)
          (abs_nonneg _) positive.le).trans_eq (by dsimp [C] <;> ring)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, power_primitive, Nat.factorial_succ]
        dsimp [C]
        push_cast
        field_simp
        <;> ring
abbrev IteratedKernelEstimate := @p135_l17

theorem p135_l18_counterexample :
    let K : Kernel := fun _ => 1
    ContinuousOn K (triangle 0 1) ∧ (∀ p ∈ triangle 0 1, |K p| ≤ 1) ∧
      (1,0) ∈ triangle 0 1 ∧
      ¬ |IteratedKernel K 0 (1,0)| ≤ (1 : ℝ)^1 * (1-0)^0 / (Nat.factorial 2 : ℝ) := by
  intro K
  refine ⟨continuousOn_const, fun _ _ => by simp [K], ?_, ?_⟩
  · norm_num [triangle, integralRegion]
  · norm_num [IteratedKernel, p135_l11, K, Nat.factorial]
abbrev IndependentFactorialIndexFails := p135_l18_counterexample

theorem p135_l14 (positive : 0 < M) (bound : ∀ p ∈ triangle a b, |K p| ≤ M)
    (p : ℝ × ℝ) (inside : p ∈ triangle a b) :
    |IteratedKernel K 1 p| ≤ M^2*(p.1-p.2) ∧
    |IteratedKernel K 2 p| ≤ M^3*(p.1-p.2)^2/2 := by
  constructor
  · simpa using p135_l17 positive bound 1 p inside
  · simpa [Nat.factorial] using p135_l17 positive bound 2 p inside
abbrev SecondAndThirdKernelBounds := @p135_l14

theorem p135_l09_counterexample :
    let datum : IntervalFunctions 0 1 := 1
    let step := VolterraStep zero_le_one (K := fun _ => 1) continuousOn_const datum 1
    let left : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    step^[2] 0 left ≠ datum left + (∫ _ in (0 : ℝ)..1, (1 : ℝ)) +
      (∫ t in (0 : ℝ)..left.val, IteratedKernel (fun _ => 1) 1 (left,t) * 0) := by
  intro datum step left
  change step (step 0) left ≠ _
  norm_num [step, VolterraStep, p134_l23, integralStep, integralPart, datum, left]
abbrev ConstantKernelDetectsWrongUpperLimit := p135_l09_counterexample

theorem p135_l09_corrected (scale : ℝ) (n : ℕ) (x : IntervalFunctions a b) :
    let step := VolterraStep order regular φ scale
    let linearPart := VolterraStep order regular 0 scale
    step^[n] x = (∑ i ∈ Finset.range n, linearPart^[i] φ) + linearPart^[n] x := by
  intro step linearPart
  have affine (u v : IntervalFunctions a b) : step u - step v = linearPart (u-v) := by
    ext s
    rw [ContinuousMap.sub_apply]
    change integralStep order (triangleData regular) φ scale u s -
      integralStep order (triangleData regular) φ scale v s = _
    rw [integral_difference]
    simp [linearPart, VolterraStep, p134_l23, integralStep, integralPart, extendInterval]
  have difference (m : ℕ) (u v : IntervalFunctions a b) :
      step^[m] u - step^[m] v = linearPart^[m] (u-v) := by
    induction m with
    | zero => rfl
    | succ m previous =>
      rw [iterate_succ_apply', iterate_succ_apply', affine, previous, iterate_succ_apply']
  have zero : step 0 = φ := by
    ext s
    simp [step, VolterraStep, p134_l23, integralStep, integralPart, extendInterval]
  have origin (m : ℕ) : step^[m] 0 = ∑ i ∈ Finset.range m, linearPart^[i] φ := by
    induction m with
    | zero => simp
    | succ m previous =>
      rw [iterate_succ_apply, zero, Finset.sum_range_succ, ← previous, add_comm,
        ← sub_eq_iff_eq_add]
      simpa using difference m φ 0
  rw [← origin, add_comm, ← sub_eq_iff_eq_add]
  simpa using difference n x 0
abbrev VolterraAffineIterates := @p135_l09_corrected

theorem p135_l23 (positive : 0 < M) (bound : ∀ p ∈ triangle a b, |K p| ≤ M)
    (scale : ℝ) (x y : IntervalFunctions a b) (n : ℕ) (s : Icc a b) :
    let step := VolterraStep order regular φ scale
    dist (step^[n] x s) (step^[n] y s) ≤ (|scale| * M*(s-a))^n/n.factorial * dist x y := by
  intro step
  induction n generalizing s with
  | zero => simpa using ContinuousMap.dist_apply_le_dist (f := x) (g := y) s
  | succ n previous =>
    let C := M*(|scale| * M)^n/(n.factorial : ℝ)*dist x y
    let u := step^[n] x
    let v := step^[n] y
    have estimate : ‖∫ t in a..(s : ℝ), K (s,t) * (extendInterval order u t -
        extendInterval order v t)‖ ≤ ∫ t in a..(s : ℝ), C*(t-a)^n := by
      refine intervalIntegral.norm_integral_le_of_norm_le s.property.1
        (Eventually.of_forall fun t ht => ?_)
        ((by fun_prop : Continuous (fun t => C*(t-a)^n)).intervalIntegrable _ _)
      have time : t ∈ Icc a b := ⟨ht.1.le, ht.2.trans s.property.2⟩
      rw [Real.norm_eq_abs, abs_mul, ← Real.dist_eq]
      unfold extendInterval
      rw [projIcc_of_mem order time]
      exact (mul_le_mul (bound (s,t) ⟨s.property, ht.1.le, ht.2⟩) (previous ⟨t,time⟩)
        dist_nonneg positive.le).trans_eq (by
          dsimp [C]
          rw [mul_pow (|scale| * M) (t-a)]
          ring)
    rw [iterate_succ_apply', iterate_succ_apply', Real.dist_eq]
    change |integralStep order (triangleData regular) φ scale u s -
      integralStep order (triangleData regular) φ scale v s| ≤ _
    rw [integral_difference, abs_mul]
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, power_primitive] at estimate
    apply (mul_le_mul_of_nonneg_left estimate (abs_nonneg scale)).trans_eq
    rw [Nat.factorial_succ, mul_pow (|scale| * M) ((s : ℝ)-a)]
    dsimp [C]
    push_cast
    field_simp
    <;> ring
abbrev VolterraFactorialPointEstimate := @p135_l23

theorem p136_l02 (positive : 0 < M) (bound : ∀ p ∈ triangle a b, |K p| ≤ M)
    (scale : ℝ) (n : ℕ) (x y : IntervalFunctions a b) :
    let step := VolterraStep order regular φ scale
    dist (step^[n] x) (step^[n] y) ≤ (|scale| * M*(b-a))^n/n.factorial * dist x y := by
  intro step
  have width := sub_nonneg.mpr order
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro s
  have span := sub_nonneg.mpr s.property.1
  have larger := sub_le_sub_right s.property.2 a
  exact (p135_l23 order regular φ positive bound scale x y n s).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left larger (by positivity)) n)
        (by positivity)) dist_nonneg)
abbrev VolterraFactorialUniformEstimate := @p136_l02

theorem p136_l04 (C : ℝ) : Tendsto (fun n : ℕ => C^n/(n.factorial : ℝ)) atTop (𝓝 0) :=
  (Real.summable_pow_div_factorial C).tendsto_atTop_zero
abbrev FactorialDominatesPowers := p136_l04

theorem p136_l06_counterexample : ¬ ∃ n : ℕ, (0 : ℝ)^n/(n.factorial : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  rintro ⟨_ | n, h⟩ <;> simp at h
abbrev ZeroBaseNoStrictFactorialRatio := p136_l06_counterexample

-- Zero parameter allowed for because of Errata Copson-051.
theorem p136_l06_corrected (scale : ℝ) :
    ∃ n : ℕ, 0 < n ∧ ∃ k, ContractionOn k univ ((VolterraStep order regular φ scale)^[n]) := by
  obtain ⟨M, positive, bound⟩ := kernel_bound (triangleData regular)
  obtain ⟨n, large, small⟩ := ((eventually_gt_atTop 0).and
    ((p136_l04 (|scale| * M*(b-a))).eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)))).exists
  refine ⟨n, large, 1/2, ⟨by norm_num, ?_⟩, by norm_num⟩
  intro x _ y _
  exact (p136_l02 order regular φ positive bound scale n x y).trans
    (mul_le_mul_of_nonneg_right small.le dist_nonneg)
abbrev SomeVolterraIterateContracts := @p136_l06_corrected

theorem p136_l12 (positive : 0 < M) (bound : ∀ p ∈ triangle a b, |K p| ≤ M)
    {m : ℝ} (size : ∀ t, |φ t| ≤ m) (scale : ℝ) (n : ℕ) :
    let step := VolterraStep order regular φ scale
    dist (step^[n] 0) 0 ≤ m * ∑ i ∈ Finset.range n, (|scale| * M*(b-a))^i/i.factorial := by
  intro step
  have nonneg := (abs_nonneg _).trans (size ⟨a,le_rfl,order⟩)
  have width := sub_nonneg.mpr order
  have first : dist (step 0) 0 ≤ m := by
    apply (ContinuousMap.dist_le nonneg).mpr
    intro t
    simpa [step, VolterraStep, p134_l23, integralStep, integralPart, extendInterval, Real.dist_eq]
      using size t
  induction n with
  | zero => simp
  | succ n previous =>
    rw [Finset.sum_range_succ, mul_add, iterate_succ_apply]
    apply (dist_triangle _ (step^[n] 0) _).trans
    rw [add_comm, mul_comm m (_ / _)]
    exact add_le_add previous ((p136_l02 order regular φ positive bound scale n (step 0) 0).trans
      (mul_le_mul_of_nonneg_left first (by positivity)))
abbrev VolterraIterateDisplacement := @p136_l12

theorem p136_l14 (small : k < 1) (scale : ℝ) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ dist 0 ((VolterraStep order regular φ scale)^[n] 0) < δ*(1-k) := by
  have positive := sub_pos.mpr small
  obtain ⟨δ, large⟩ := exists_gt (dist 0 ((VolterraStep order regular φ scale)^[n] 0)/(1-k))
  exact ⟨δ, lt_of_le_of_lt (by positivity) large, (div_lt_iff₀ positive).mp large⟩
abbrev VolterraRadiusChoice := @p136_l14

theorem p136_l16 (scale : ℝ) :
    ∃ n : ℕ, 0 < n ∧ ∃! x, (VolterraStep order regular φ scale)^[n] x = x := by
  obtain ⟨n, positive, k, contracts⟩ := p136_l06_corrected order regular φ scale
  exact ⟨n, positive, globalFixed contracts.1.1.le contracts.2
    (fun x y => contracts.1.2 x (mem_univ _) y (mem_univ _))⟩
abbrev UniqueVolterraPowerFixedPoint := @p136_l16

theorem p134_l12 (scale : ℝ) : ∃! x, VolterraStep order regular φ scale x = x := by
  obtain ⟨n, _, power⟩ := p136_l16 order regular φ scale
  have restricted : ∃! z, z ∈ univ ∧ (VolterraStep order regular φ scale)^[n] z = z := by
    simpa using power
  simpa using p120_l15_corrected restricted (fun _ _ _ => mem_univ _)
abbrev VolterraExistenceUniqueness := @p134_l12

end Copson.MetricSpaces.Chapter08
