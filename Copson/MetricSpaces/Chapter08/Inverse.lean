import Copson.MetricSpaces.Chapter08.Parameters

noncomputable section
open Function Metric Set Filter Topology
namespace Copson.MetricSpaces.Chapter08

variable {F : ℝ → ℝ} {a b m M δ k stepSize x y : ℝ}

def p137_l25 (F : ℝ → ℝ) (a δ m M : ℝ) :=
  0 < m ∧ ∀ x ∈ ball a δ, ∀ y ∈ ball a δ, x ≠ y → (F x-F y)/(x-y) ∈ Icc m M
abbrev SecantBounds := p137_l25

def p137_l32 (F : ℝ → ℝ) (stepSize x t : ℝ) := x+stepSize*(t-F x)
abbrev InverseIteration := p137_l32

theorem p138_l04 (data : SecantBounds F a δ m M) : ContinuousOn F (ball a δ) := by
  apply LipschitzOnWith.continuousOn (K := M.toNNReal)
  apply LipschitzOnWith.of_dist_le'
  intro x left y right
  by_cases same : x = y
  · simp [same]
  have slope := data.2 x left y right same
  rw [Real.dist_eq, Real.dist_eq]
  have bound := mul_le_mul_of_nonneg_right slope.2 (abs_nonneg (x-y))
  rwa [← abs_of_pos (data.1.trans_le slope.1), ← abs_mul, div_mul_cancel₀ _
    (sub_ne_zero.mpr same)] at bound
abbrev SecantContinuity := @p138_l04

-- Only on `ball a δ` because of Errata Copson-052.
theorem p138_l05 (data : SecantBounds F a δ m M) (stepSize : ℝ) (s : Set ℝ) :
    ContinuousOn (uncurry (InverseIteration F stepSize)) (ball a δ ×ˢ s) :=
  continuousOn_fst.add (continuousOn_const.mul (continuousOn_snd.sub
    ((p138_l04 data).comp continuousOn_fst (fun _ hp => hp.1))))
abbrev JointInverseIterationContinuity := @p138_l05

theorem p138_l05_counterexample :
    ∃ f : ℝ → ℝ, SecantBounds f 0 1 1 2 ∧ f 0 = 0 ∧ f 2 = 0 ∧
      ¬ Continuous (uncurry (InverseIteration f 1)) := by
  let f := fun z : ℝ => if z = 2 then 0 else z
  have inside (z : ℝ) (hz : z ∈ ball (0 : ℝ) 1) : z ≠ 2 := by
    rintro rfl
    norm_num [mem_ball, Real.dist_eq] at hz
  refine ⟨f, ⟨one_pos, fun x hx y hy different => ?_⟩, by simp [f], by simp [f], ?_⟩
  · simp [f, inside x hx, inside y hy, div_self (sub_ne_zero.mpr different)]
    <;> norm_num
  · intro joint
    have slice : Continuous (fun z => InverseIteration f 1 z 0) :=
      joint.comp (continuous_id.prodMk continuous_const)
    have away : (fun z => InverseIteration f 1 z 0) =ᶠ[𝓝[>] (2 : ℝ)] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin] with z greater
      simp [InverseIteration, p137_l32, f, (show 2 < z from greater).ne']
    have impossible := tendsto_nhds_unique
      ((slice.continuousWithinAt (x := 2) (s := Ioi 2)).tendsto.congr' away) tendsto_const_nhds
    norm_num [InverseIteration, p137_l32, f] at impossible
abbrev LocalSecantsDoNotControlExterior := p138_l05_counterexample

theorem p138_l09 (different : x ≠ y) (t : ℝ) :
    dist (InverseIteration F stepSize x t) (InverseIteration F stepSize y t) ≤ k * dist x y ↔
      stepSize * ((F x-F y)/(x-y)) ∈ Icc (1-k) (1+k) := by
  have ne := sub_ne_zero.mpr different
  have expression : InverseIteration F stepSize x t - InverseIteration F stepSize y t =
      (1-stepSize*((F x-F y)/(x-y))) * (x-y) := by
    unfold InverseIteration p137_l32
    field_simp
    <;> ring
  rw [Real.dist_eq, Real.dist_eq, expression, abs_mul, mul_le_mul_iff_left₀ (abs_pos.mpr ne),
    abs_le, mem_Icc]
  constructor <;> rintro ⟨lower, upper⟩ <;> constructor <;> linarith
abbrev SecantContractionEquivalence := @p138_l09

theorem p138_l14 (positive : 0 < m) (ordered : m ≤ M) :
    let stepSize := 2/(M+m)
    let k := (M-m)/(M+m)
    0 < stepSize ∧ 0 ≤ k ∧ k < 1 ∧ stepSize*m = 1-k ∧ stepSize*M = 1+k := by
  have denominator : 0 < M+m := by linarith
  exact ⟨by positivity, div_nonneg (sub_nonneg.mpr ordered) denominator.le,
    (div_lt_iff₀ denominator).mpr (by linarith), by field_simp; ring, by field_simp; ring⟩
abbrev BalancedSecantConstants := @p138_l14

theorem p138_l15_counterexample :
    SecantBounds id 0 1 1 1 ∧ ¬ (0 : ℝ) < (1-1)/(1+1) := by
  refine ⟨⟨one_pos, fun x _ y _ different => ?_⟩, by norm_num⟩
  simp [div_self (sub_ne_zero.mpr different)]
abbrev EqualSecantBoundsGiveZero := p138_l15_counterexample

-- `strict` added because of Errata Copson-051.
theorem p138_l15_corrected (data : SecantBounds F a δ m M) (strict : m < M) (t : ℝ) :
    ContractionOn ((M-m)/(M+m)) (ball a δ) (fun x => InverseIteration F (2/(M+m)) x t) := by
  obtain ⟨step, _, small, low, high⟩ := p138_l14 data.1 strict.le
  refine ⟨⟨div_pos (sub_pos.mpr strict) (by linarith [data.1]), ?_⟩, small⟩
  intro x left y right
  by_cases same : x = y
  · simp [same]
  have slope := data.2 x left y right same
  exact (p138_l09 same t).mpr
    ⟨low.ge.trans (mul_le_mul_of_nonneg_left slope.1 step.le),
      (mul_le_mul_of_nonneg_left slope.2 step.le).trans high.le⟩
abbrev BalancedInverseContraction := @p138_l15_corrected

theorem p138_l18 (base : F a = b) (positive : 0 < stepSize) (balance : stepSize*m = 1-k) (t : ℝ) :
    dist a (InverseIteration F stepSize a t) < δ*(1-k) ↔ |t-b| < m*δ := by
  rw [Real.dist_eq, InverseIteration, p137_l32, base, show a-(a+stepSize*(t-b)) = -(stepSize*(t-b)) by ring,
    abs_neg, abs_mul,
    abs_of_pos positive, ← balance, show δ*(stepSize*m) = stepSize*(m*δ) by ring, mul_lt_mul_iff_right₀ positive]
abbrev InverseDisplacementTest := @p138_l18

theorem p137_l28 (data : SecantBounds F a δ m M) (radius : 0 < δ) (base : F a = b) :
    ∃ α : ℝ → ℝ, α b = a ∧ ContinuousOn α (ball b (m*δ)) ∧
      ∀ t ∈ ball b (m*δ), α t ∈ ball a δ ∧ F (α t) = t ∧
        ∀ x ∈ ball a δ, F x = t → x = α t := by
  let upper := max M m + m
  have positive := data.1
  have strict : m < upper := lt_add_of_le_of_pos (le_max_right _ _) positive
  let stepSize := 2/(upper+m)
  let k := (upper-m)/(upper+m)
  obtain ⟨step, _, _, low, _⟩ := p138_l14 positive strict.le
  have enlarged : SecantBounds F a δ m upper := by
    refine ⟨positive, fun x left y right different => ?_⟩
    have slope := data.2 x left y right different
    exact ⟨slope.1, slope.2.trans (le_add_of_le_of_nonneg (le_max_left _ _) positive.le)⟩
  have setup : ParameterData (InverseIteration F stepSize) a b δ (m*δ) k := by
    exact ⟨radius, mul_pos positive radius, p138_l05 data _ _, fun t ht =>
      ⟨p138_l15_corrected enlarged strict t,
        (p138_l18 base step low t).mpr (by simpa [mem_ball, Real.dist_eq] using ht)⟩⟩
  obtain ⟨α, regular, solves, unique⟩ := p137_l03 setup
  have criterion (z t : ℝ) : InverseIteration F stepSize z t = z ↔ F z = t := by
    simp [InverseIteration, p137_l32, show stepSize ≠ 0 from step.ne', sub_eq_zero, eq_comm]
  exact ⟨α, (unique _ (mem_ball_self (mul_pos positive radius)) _ (mem_ball_self radius)
      ((criterion _ _).mpr base)).symm, regular, fun t ht =>
    ⟨(solves t ht).1, (criterion _ _).mp (solves t ht).2,
      fun x hx root => unique t ht x hx ((criterion _ _).mpr root)⟩⟩
abbrev InverseFromSecantBounds := @p137_l28

end Copson.MetricSpaces.Chapter08
