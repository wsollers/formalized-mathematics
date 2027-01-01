import Vasudeva.MetricSpaces.Chapter03.Uniform
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Lp.lpSpace

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter03
open Function Set Filter Topology
open scoped NNReal
variable {X : Type*} [MetricSpace X] {T : X → X}

-- 139:58-62 Strictly positive contraction coefficient.
def definition_3_7_1 (T : X → X) := ∃ c : ℝ≥0, 0 < c ∧ ContractingWith c T
abbrev Contraction := @definition_3_7_1

lemma contractionOfBound {c : ℝ} (small : c < 1)
    (bound : ∀ x y, dist (T x) (T y) ≤ c * dist x y) : Contraction T := by
  obtain ⟨r, larger, strict⟩ := exists_between (max_lt (by norm_num : (0:ℝ) < 1) small)
  have positive : 0 < r := lt_of_le_of_lt (le_max_left _ _) larger
  refine ⟨⟨r, positive.le⟩, positive, strict, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  exact (bound x y).trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans larger.le) dist_nonneg)

-- 140:1-2 Contractions are uniformly continuous.
theorem p140_l01 (shrinks : Contraction T) : UniformContinuous T := by
  obtain ⟨_, _, estimate⟩ := shrinks
  exact estimate.toLipschitzWith.uniformContinuous
abbrev ContractionUniform := @p140_l01

-- 140:3-10 A derivative bound on the interior suffices for an interval self-map.
theorem example_3_7_2_i {a b c : ℝ} {f : ℝ → ℝ} (stable : MapsTo f (Icc a b) (Icc a b))
    (regular : ContinuousOn f (Icc a b)) (smooth : DifferentiableOn ℝ f (Ioo a b))
    (small : c < 1) (bound : ∀ x ∈ Ioo a b, |deriv f x| ≤ c) :
    Contraction (fun x : Icc a b => (⟨f x, stable x.property⟩ : Icc a b)) := by
  have ordered (x y : Icc a b) (lt : x.val < y.val) :
      dist (f y) (f x) ≤ c * dist y.val x.val := by
    have inclusion := Ioo_subset_Ioo x.property.1 y.property.2
    obtain ⟨z, interior, slope⟩ := exists_deriv_eq_slope f lt
      (regular.mono (Icc_subset_Icc x.property.1 y.property.2)) (smooth.mono inclusion)
    have estimate := bound z (inclusion interior)
    rw [slope, abs_div] at estimate
    rw [Real.dist_eq, Real.dist_eq]
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr lt.ne'))).mp estimate
  apply contractionOfBound small
  intro x y
  change dist (f x) (f y) ≤ c * dist x.val y.val
  rcases lt_trichotomy x.val y.val with less | same | more
  · rw [dist_comm, dist_comm x.val]; exact ordered x y less
  · simp [same]
  · exact ordered y x more
abbrev IntervalDerivativeContraction := @example_3_7_2_i

-- 140:11-38 Coordinate halving on the square-summable real sequences.
theorem example_3_7_2_ii :
    Contraction (fun x : lp (fun _ : ℕ => ℝ) 2 => (1/2 : ℝ) • x) := by
  apply contractionOfBound (by norm_num : (1/2:ℝ) < 1)
  intro x y
  rw [dist_eq_norm, ← smul_sub, norm_smul, dist_eq_norm, Real.norm_eq_abs, abs_of_pos (by norm_num)]
abbrev HalveSquareSummable := example_3_7_2_ii

-- 140:44-45 The power threshold in the equivalent form n a^(n-1) < 1.
theorem p140_l44 {n : ℕ} (degree : 1 < n) {a : ℝ} (positive : 0 < a)
    (small : n * a^(n-1) < 1) :
    ∃ T : Icc 0 a → Icc 0 a, (∀ x, (T x).val = x.val ^ n) ∧ Contraction T := by
  have upper : a < 1 := by
    by_contra! large
    exact small.not_ge (one_le_mul_of_one_le_of_one_le (by exact_mod_cast degree.le)
      (one_le_pow₀ large))
  have stable : MapsTo (fun x : ℝ => x^n) (Icc 0 a) (Icc 0 a) :=
    fun x member => ⟨pow_nonneg member.1 _, (pow_le_of_le_one member.1
      (member.2.trans upper.le) (by omega : n ≠ 0)).trans member.2⟩
  refine ⟨_, fun x => rfl, example_3_7_2_i stable (by fun_prop) (by fun_prop) small ?_⟩
  intro x inside
  rw [(hasDerivAt_pow n x).deriv, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg inside.1.le _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ inside.1.le inside.2.le _) (Nat.cast_nonneg _)
abbrev PowerThreshold := @p140_l44

-- 140:39-44 In particular the reciprocal-successor radius works.
theorem example_3_7_2_iii {n : ℕ} (degree : 1 < n) :
    let a := 1 / (n+1 : ℝ)
    ∃ T : Icc 0 a → Icc 0 a, (∀ x, (T x).val = x.val ^ n) ∧ Contraction T := by
  intro a
  have positive : 0 < a := by unfold a; positivity
  have above : (1 : ℝ) < n := by exact_mod_cast degree
  have small : a < 1 := (div_lt_one (by positivity : (0:ℝ) < n+1)).mpr
    (above.trans (lt_add_one _))
  apply p140_l44 degree positive
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one positive.le small.le (by omega : n-1 ≠ 0)) (Nat.cast_nonneg n)) ?_
  rw [show a = 1/(n+1 : ℝ) from rfl, ← mul_div_assoc, div_lt_one (by positivity)]
  linarith
abbrev PowerOnShortInterval := @example_3_7_2_iii

-- 140:46-47 Fixed points.
def definition_3_7_3 {Y : Type*} (f : Y → Y) (x : Y) := IsFixedPt f x
abbrev FixedPoint := @definition_3_7_3

-- 140:51-141:10 Consecutive steps shrink geometrically, yielding a Cauchy orbit before completeness.
theorem equation_3_16 {c : ℝ≥0} (contracting : ContractingWith c T) (x : X) :
    (∀ n : ℕ, dist (T^[n] x) (T^[n+1] x) ≤ dist x (T x) * (c:ℝ)^n) ∧
      CauchySeq (fun n => T^[n] x) := by
  have estimate := contracting.toLipschitzWith.dist_iterate_succ_le_geometric x
  exact ⟨estimate, cauchySeq_of_le_geometric (c:ℝ) (dist x (T x)) contracting.1 estimate⟩
abbrev GeometricOrbitSteps := @equation_3_16

-- 141:3-10 The entire remaining orbit lies within the geometric tail bound.
theorem p141_l03 {c : ℝ≥0} (contracting : ContractingWith c T) (x : X) {n m : ℕ}
    (order : n ≤ m) :
    dist (T^[m] x) (T^[n] x) ≤ (c : ℝ)^n / (1-c) * dist x (T x) := by
  have denominator : 0 < 1 - (c : ℝ) := contracting.one_sub_K_pos
  have finite : dist (T^[n] x) (T^[m] x) * (1-c) ≤
      ((c : ℝ)^n - (c : ℝ)^m) * dist x (T x) := by
    induction m, order using Nat.le_induction with
    | base => simp
    | succ m _ previous =>
      have triangle := dist_triangle (T^[n] x) (T^[m] x) (T^[m+1] x)
      have step := (equation_3_16 contracting x).1 m
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right triangle denominator.le,
        mul_le_mul_of_nonneg_right step denominator.le]
  rw [dist_comm, div_mul_eq_mul_div₀, le_div_iff₀ denominator]
  exact finite.trans (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) dist_nonneg)
abbrev OrbitTailEstimate := @p141_l03

-- 140:49-141:15 Banach's conclusion together with convergence from any starting point.
theorem theorem_3_7_4 [Nonempty X] [CompleteSpace X] (shrinks : Contraction T) :
    ∃ z, T z = z ∧ (∀ y, T y = y → y = z) ∧
      ∀ x, Tendsto (fun n => T^[n] x) atTop (𝓝 z) := by
  obtain ⟨_, _, estimate⟩ := shrinks
  exact ⟨_, estimate.fixedPoint_isFixedPt, fun _ fixed => estimate.fixedPoint_unique fixed,
    estimate.tendsto_iterate_fixedPoint⟩
abbrev BanachIteration := @theorem_3_7_4

-- 141:16-19 The strict inequality cannot hold on the diagonal of an inhabited space.
theorem p141_l19_counterexample (x : X) (T : X → X) :
    ¬∀ u v, dist (T u) (T v) < dist u v := by
  intro strict
  simpa using strict x x
abbrev StrictDecreaseFailsOnDiagonal := @p141_l19_counterexample

-- 141:16-26 Strict decrease for distinct points is not enough.
-- `x ≠ y` added because of Errata Vasudeva-029.
theorem remark_3_7_5 :
    let halfLine := Ici (1:ℝ)
    CompleteSpace halfLine ∧ ∃ T : halfLine → halfLine,
      (∀ x, (T x).val = x.val + 1/x.val) ∧ (∀ x, T x ≠ x) ∧
      ∀ x y, x ≠ y → dist (T x) (T y) < dist x y := by
  intro halfLine
  have pos (x : halfLine) : 0 < x.val := zero_lt_one.trans_le x.property
  refine ⟨isClosed_Ici.completeSpace_coe,
    fun x => ⟨_, x.property.trans (le_add_of_nonneg_right (one_div_pos.mpr (pos x)).le)⟩,
    fun x => rfl, ?_, ?_⟩
  · intro x same
    have eq : x.val + 1/x.val = x.val := congrArg Subtype.val same
    linarith [one_div_pos.mpr (pos x)]
  intro x y different
  have lower : 1 ≤ x.val * y.val :=
    one_le_mul_of_one_le_of_one_le (mem_Ici.mp x.property) (mem_Ici.mp y.property)
  have identity : x.val + 1/x.val - (y.val + 1/y.val) =
      (x.val-y.val)*(1-1/(x.val*y.val)) := by
    field_simp [(pos x).ne', (pos y).ne']; ring
  change dist (x.val+1/x.val) (y.val+1/y.val) < dist x.val y.val
  rw [Real.dist_eq, Real.dist_eq, identity, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one lower |>.trans_eq
      (one_div_one : (1:ℝ)/1 = 1)))]
  exact mul_lt_of_lt_one_right (abs_pos.mpr (sub_ne_zero.mpr (fun eq => different (Subtype.ext eq))))
    (sub_lt_self _ (one_div_pos.mpr (mul_pos (pos x) (pos y))))
abbrev StrictDecreaseWithoutFixedPoint := remark_3_7_5

-- 141:27-47 Reassemble a finite set of arithmetic subsequences.
theorem proposition_3_7_6 {k : ℕ} (positive : 0 < k) {u : ℕ → X} {z : X}
    (limits : ∀ j : Fin k, Tendsto (fun m => u (m*k+j.val)) atTop (𝓝 z)) :
    Tendsto u atTop (𝓝 z) := by
  intro S member
  have joint : ∀ᶠ m in atTop, ∀ j : Fin k, u (m*k+j.val) ∈ S :=
    eventually_all.mpr fun j => limits j member
  obtain ⟨N, tail⟩ := eventually_atTop.1 joint
  refine eventually_atTop.2 ⟨N*k, fun n late => ?_⟩
  have inside := tail (n/k) ((Nat.le_div_iff_mul_le positive).mpr late) ⟨n%k, Nat.mod_lt n positive⟩
  simpa [Nat.div_add_mod, Nat.mul_comm (n/k)] using inside
abbrev ResidueClassLimits := @proposition_3_7_6

-- 142:1-27 A contracting power suffices; the argument does not need continuity of T.
theorem corollary_3_7_7 [CompleteSpace X] [Nonempty X] {k : ℕ} (positive : 0 < k)
    (shrinks : Contraction (T^[k])) :
    ∃ z, T z = z ∧ (∀ y, T y = y → y = z) ∧
      ∀ x, Tendsto (fun n => T^[n] x) atTop (𝓝 z) := by
  obtain ⟨_, _, estimate⟩ := shrinks
  refine ⟨_, estimate.isFixedPt_fixedPoint_iterate, fun y fixed =>
    estimate.fixedPoint_unique ((show IsFixedPt T y from fixed).iterate k), fun x =>
    proposition_3_7_6 positive fun j => ?_⟩
  simp only [iterate_add_apply, mul_comm _ k, iterate_mul]
  exact estimate.tendsto_iterate_fixedPoint _
abbrev ContractingIterate := @corollary_3_7_7

-- 161:63-68 No topology is needed to recover a unique fixed point.
theorem exercise_3_8_28 {Y : Type*} {f : Y → Y} {n : ℕ} {x : Y}
    (fixed : f^[n] x = x) (unique : ∀ y, f^[n] y = y → y = x) :
    f x = x ∧ ∀ y, f y = y → y = x := by
  refine ⟨unique _ ?_, fun y eq => unique _ ((show IsFixedPt f y from eq).iterate n)⟩
  rw [← iterate_succ_apply, iterate_succ_apply', fixed]
abbrev UniqueFixedPointOfPower := @exercise_3_8_28

end Vasudeva.MetricSpaces.Chapter03
