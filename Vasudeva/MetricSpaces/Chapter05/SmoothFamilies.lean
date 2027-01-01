import Vasudeva.MetricSpaces.Chapter05.Ascoli
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.CompactConvergence

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter05
open Filter Set Metric Topology Chapter01 Chapter02

theorem p205_l41_counterexample :
    (1 : ℝ) ∈ UnitSegment ∧ (0 : ℝ) ∈ UnitSegment ∧ (1 : ℝ) ≠ 0 ∧
      ¬∃ t : ℝ, 1 < t ∧ t < 0 := by
  exact ⟨by norm_num [UnitSegment], by norm_num [UnitSegment], one_ne_zero,
    fun ⟨_, lower, upper⟩ => (not_lt_of_ge zero_le_one) (lower.trans upper)⟩
abbrev ReversePairHasNoOrderedIntermediatePoint := p205_l41_counterexample

-- `ordered` added because of Errata Vasudeva-046.
theorem p205_l41_corrected {f g : ℝ → ℝ} (derivative : ∀ x ∈ UnitSegment,
    HasDerivWithinAt f (g x) UnitSegment x) (x y : UnitSegment) (ordered : x.val < y.val) :
    ∃ t ∈ Ioo x.val y.val, |(f x.val - f y.val)/(x.val-y.val)| = |g t| := by
  have regular : ContinuousOn f UnitSegment := fun t member => (derivative t member).continuousWithinAt
  obtain ⟨t, inside, chord⟩ := exists_hasDerivAt_eq_slope f g ordered
    (regular.mono (Icc_subset_Icc x.property.1 y.property.2)) fun s member => by
      have interior := Ioo_subset_Ioo x.property.1 y.property.2 member
      exact (derivative s (Ioo_subset_Icc_self interior)).hasDerivAt
        (Icc_mem_nhds interior.1 interior.2)
  refine ⟨t, inside, ?_⟩
  rw [chord, abs_div, abs_div, abs_sub_comm (f x.val), abs_sub_comm x.val]
abbrev OrderedChordMeanValue := @p205_l41_corrected

theorem p205_l47 {f g : ℝ → ℝ} (derivative : ∀ x ∈ UnitSegment,
    HasDerivWithinAt f (g x) UnitSegment x) {M : ℝ} (bounded : ∀ x ∈ UnitSegment, |g x| ≤ M)
    (x y : UnitSegment) : dist (f x.val) (f y.val) ≤ M * dist x y := by
  rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  exact (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    derivative (fun t inside => by simpa [Real.norm_eq_abs] using bounded t inside)
    y.property x.property
abbrev BoundedDerivativeControlsChords := @p205_l47

theorem exercise_5_6_19 {K : Set UnitCurve} {M : ℝ} (positive : 0 < M)
    (regular : ∀ f ∈ K, ∃ g : ℝ → ℝ, ∀ x ∈ UnitSegment,
      HasDerivWithinAt (extendCurve f) (g x) UnitSegment x ∧ |g x| ≤ M) :
    definition_5_5_1 K := by
  intro ε tolerance
  refine ⟨ε/M, div_pos tolerance positive, fun f inside x y near => ?_⟩
  obtain ⟨g, controls⟩ := regular f inside
  have estimate := p205_l47 (f := extendCurve f) (g := g) (M := M)
    (fun t member => (controls t member).1) (fun t member => (controls t member).2) x y
  simpa [extendCurve] using
    estimate.trans_lt ((lt_div_iff₀' positive).mp near)
abbrev EquicontinuityByDerivativeBound := @exercise_5_6_19

structure AnchoredJet (f g h : ℝ → ℝ) : Prop where
  base : f 0 = 0
  slope : g 0 = 0
  first : ∀ t ∈ UnitSegment, HasDerivWithinAt f (g t) UnitSegment t
  second : ∀ t ∈ UnitSegment, HasDerivWithinAt g (h t) UnitSegment t
  bounded : ∀ t ∈ UnitSegment, |h t| ≤ 1

variable {f g h : ℝ → ℝ}

theorem p207_l12 (jet : AnchoredJet f g h) (x : UnitSegment) :
    ∃ t ∈ Ioo (0 : ℝ) 1, f x.val = h t / 2 * x.val ^ 2 := by
  rcases x.property.1.eq_or_lt with zero | positive
  · exact ⟨1/2, by norm_num, by rw [← zero, jet.base]; ring⟩
  let remainder := fun t => f t + (x.val-t)*g t
  let weight := fun t => (x.val-t)^2
  have regular : ContinuousOn remainder (Icc 0 x.val) := by
    have first : ContinuousOn f UnitSegment := fun t member => (jet.first t member).continuousWithinAt
    have second : ContinuousOn g UnitSegment := fun t member => (jet.second t member).continuousWithinAt
    exact (first.add ((continuousOn_const.sub continuousOn_id).mul second)).mono
      (Icc_subset_Icc le_rfl x.property.2)
  have slope (t : ℝ) (inside : t ∈ Ioo 0 x.val) :
      HasDerivAt remainder ((x.val-t)*h t) t := by
    have member : t ∈ UnitSegment := ⟨inside.1.le, inside.2.le.trans x.property.2⟩
    have neighborhood : UnitSegment ∈ 𝓝 t :=
      Icc_mem_nhds inside.1 (inside.2.trans_le x.property.2)
    have derivative := ((jet.first t member).hasDerivAt neighborhood).add
      (((hasDerivAt_id' t).const_sub x.val).mul ((jet.second t member).hasDerivAt neighborhood))
    apply derivative.congr_deriv
    ring
  have weightSlope (t : ℝ) (_ : t ∈ Ioo 0 x.val) :
      HasDerivAt weight (-2*(x.val-t)) t := by
    apply (((hasDerivAt_id' t).const_sub x.val).pow 2).congr_deriv
    norm_num <;> ring
  obtain ⟨t, inside, identity⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    remainder (fun t => (x.val-t)*h t) positive regular slope weight
      (fun t => -2*(x.val-t)) (by unfold weight; fun_prop) weightSlope
  refine ⟨t, ⟨inside.1, inside.2.trans_le x.property.2⟩, ?_⟩
  simp only [weight, remainder, jet.base, jet.slope, sub_self, sub_zero, zero_mul, mul_zero,
    add_zero, zero_pow (by decide : 2 ≠ 0)] at identity
  apply mul_right_cancel₀ (sub_pos.mpr inside.2).ne'
  linarith
abbrev AnchoredQuadraticRemainder := @p207_l12

theorem p207_l21 (jet : AnchoredJet f g h) (x : UnitSegment) :
    |f x.val| ≤ 1/2 ∧ |g x.val| ≤ 1 ∧
      ∀ y : UnitSegment, dist (f x.val) (f y.val) ≤ dist x y := by
  have slope (z : UnitSegment) : |g z.val| ≤ 1 := by
    have comparison := p205_l47 jet.second jet.bounded z origin
    simp only [origin, Subtype.dist_eq, Real.dist_eq, jet.slope, sub_zero, one_mul,
      abs_of_nonneg z.property.1] at comparison
    exact comparison.trans z.property.2
  obtain ⟨t, inside, formula⟩ := p207_l12 jet x
  refine ⟨?_, slope x, fun y => ?_⟩
  · rw [formula, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg x.val)]
    exact (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ x.property.1 x.property.2)).trans
        (div_le_div_of_nonneg_right (jet.bounded t (Ioo_subset_Icc_self inside)) (by norm_num))
  simpa using p205_l47 jet.first (M := 1) (fun z member => slope ⟨z, member⟩) x y
abbrev AnchoredValueSlopeAndChordBounds := @p207_l21

theorem exercise_5_6_24 (u v w : ℕ → ℝ → ℝ) (jets : ∀ n, AnchoredJet (u n) (v n) (w n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ limit : UnitCurve,
      TendstoUniformly (fun n (x : UnitSegment) => u (φ n) x.val) limit atTop := by
  let curves : ℕ → UnitCurve := fun n => ⟨fun x => u n x.val,
    (show ContinuousOn (u n) UnitSegment from fun t member =>
      ((jets n).first t member).continuousWithinAt).restrict⟩
  have bounded : definition_5_5_3 (range curves) := by
    refine ⟨1/2, by norm_num, ?_⟩
    rintro _ ⟨n,rfl⟩ x
    exact (p207_l21 (jets n) x).1
  have common : definition_5_5_1 (range curves) := by
    intro ε positive
    refine ⟨ε, positive, ?_⟩
    rintro _ ⟨n,rfl⟩ x y near
    exact ((p207_l21 (jets n) x).2.2 y).trans_lt near
  obtain ⟨points, dense⟩ := TopologicalSpace.exists_dense_seq UnitSegment
  obtain ⟨φ, ordered, coordinateLimits⟩ := p197_l07 bounded curves (fun n => mem_range_self n) points
  have cauchy := p198_l01 common (u := curves ∘ φ) (fun n => mem_range_self (φ n))
    dense coordinateLimits
  obtain ⟨limit, converges⟩ := cauchySeq_tendsto_of_complete cauchy
  exact ⟨φ, ordered, limit, ContinuousMap.tendsto_iff_tendstoUniformly.mp converges⟩
abbrev BoundedSecondDerivativeSubsequence := exercise_5_6_24

end Vasudeva.MetricSpaces.Chapter05
