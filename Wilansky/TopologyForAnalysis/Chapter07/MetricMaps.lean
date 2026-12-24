import Wilansky.TopologyForAnalysis.Chapter07.Countable
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.UniformSpace.UniformApproximation

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter07
open Set Filter Topology Function

theorem problem_7_1_111_a : ∃ f : Ici (0 : ℝ) → Ici (0 : ℝ), Isometry f ∧ ¬ Surjective f := by
  let shift := fun x : Ici (0 : ℝ) =>
    (⟨x.val + 1, mem_Ici.mpr (add_nonneg (mem_Ici.mp x.property) zero_le_one)⟩ : Ici (0 : ℝ))
  refine ⟨shift, isometry_iff_dist_eq.2 (fun x y => ?_), fun onto => ?_⟩
  · simp [shift, Subtype.dist_eq, Real.dist_eq]
  obtain ⟨x, same⟩ := onto ⟨0, mem_Ici.mpr le_rfl⟩
  have impossible : x.val + 1 = 0 := congrArg Subtype.val same
  linarith [mem_Ici.mp x.property]
abbrev RayIsometricToProperPart := problem_7_1_111_a

theorem problem_7_1_111_b {M : Type*} [MetricSpace M] [CompactSpace M]
    {f : M → M} (rigid : Isometry f) : Surjective f := by
  intro point
  by_contra missing
  obtain ⟨ε, positive, ball⟩ := Metric.mem_nhds_iff.1
    ((isCompact_range rigid.continuous).isClosed.isOpen_compl.mem_nhds
      (show point ∉ range f from missing))
  let orbit := fun n : ℕ => f^[n] point
  have ordered (m n : ℕ) (less : m < n) : ε ≤ dist (orbit m) (orbit n) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt less)
    have preserves (i : ℕ) : Isometry f^[i] := by
      induction i with
      | zero => exact isometry_id
      | succ i prior => rw [iterate_succ]; exact prior.comp rigid
    unfold orbit
    rw [show m.succ + k = m + (k+1) by omega, iterate_add_apply,
      (preserves m).dist_eq, dist_comm, iterate_succ_apply']
    exact le_of_not_gt fun close => ball close (mem_range_self _)
  refine problem_7_1_6 (terms := orbit) positive ?_ (theorem_7_1_2_ii.1 inferInstance orbit)
  intro m n distinct
  rcases lt_or_gt_of_ne distinct with less | greater
  · exact ordered m n less
  · rw [dist_comm]; exact ordered n m greater
abbrev CompactSelfIsometryOnto := @problem_7_1_111_b

theorem problem_7_1_112 : ∃ f : unitInterval → unitInterval, IsEmbedding f ∧ ¬ Surjective f := by
  let halve := fun x : unitInterval => (⟨x.val / 2, by
    constructor <;> linarith [x.property.1, x.property.2]⟩ : unitInterval)
  have regular : Continuous halve := (continuous_subtype_val.div_const 2).subtype_mk _
  refine ⟨halve, Chapter05.theorem_5_4_9 regular ?_, fun onto => ?_⟩
  · intro x y same
    exact Subtype.ext (by linarith [show x.val/2 = y.val/2 from congrArg Subtype.val same])
  obtain ⟨x, same⟩ := onto 1
  linarith [show x.val/2 = 1 from congrArg Subtype.val same, x.property.2]
abbrev CompactIntervalContainsHomeomorphicCopy := problem_7_1_112

theorem problem_7_1_113 : ∃ S : Set ℂ, Bornology.IsBounded S ∧
    ∃ f : S → S, Isometry f ∧ ¬ Surjective f := by
  let angle : ℝ := 2 * Real.pi * Real.sqrt 2
  let rotation := Complex.exp (angle * Complex.I)
  have unit : ‖rotation‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let orbit := range (fun n : ℕ => rotation ^ n)
  let shift : orbit → orbit := fun point => ⟨rotation * point.val, by
    obtain ⟨n, same⟩ := point.property
    exact ⟨n+1, by simp [pow_succ', same]⟩⟩
  refine ⟨orbit, (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset ?_,
    shift, isometry_iff_dist_eq.2 ?_, fun onto => ?_⟩
  · rintro _ ⟨n, rfl⟩
    simp [Metric.mem_closedBall, norm_pow, unit]
  · intro x y
    change dist (rotation * x.val) (rotation * y.val) = dist x.val y.val
    rw [dist_eq_norm, ← mul_sub, norm_mul, unit, one_mul, dist_eq_norm]
  obtain ⟨point, same⟩ := onto ⟨1, 0, pow_zero _⟩
  obtain ⟨n, power⟩ := point.property
  change rotation ^ n = point.val at power
  have returns : rotation ^ (n+1) = 1 := by
    rw [pow_succ', power]; exact congrArg Subtype.val same
  unfold rotation at returns
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at returns
  obtain ⟨k, relation⟩ := returns
  have imaginary := congrArg Complex.im relation
  simp [angle] at imaginary
  have irrational := irrational_natCast_mul_iff.2
    (And.intro (Nat.succ_ne_zero n) irrational_sqrt_two)
  apply irrational.ne_int k
  push_cast
  apply mul_left_cancel₀ (show (2 : ℝ) * Real.pi ≠ 0 by positivity)
  nlinarith only [imaginary]
abbrev BoundedPlanarRotationIntoProperSubset := problem_7_1_113

theorem problem_7_1_120 {M : Type*} [MetricSpace M] [CompactSpace M]
    {maps : ℕ → M → M} {limit : M → M} (regular : ∀ n, Continuous (maps n))
    (onto : ∀ n, Surjective (maps n)) (uniform : TendstoUniformly maps limit atTop) :
    Surjective limit := by
  intro target
  choose source hitsTarget using fun n => onto n target
  obtain ⟨point, indices, increasing, converges⟩ := CompactSpace.tendsto_subseq source
  have continuous := uniform.continuous (Eventually.of_forall regular).frequently
  have selected : TendstoUniformly (maps ∘ indices) limit atTop :=
    fun _ near => increasing.tendsto_atTop.eventually (uniform _ near)
  have imageLimit := selected.tendsto_comp continuous.continuousAt converges
  refine ⟨point, tendsto_nhds_unique imageLimit ?_⟩
  exact tendsto_const_nhds.congr' (.of_forall fun n => (hitsTarget (indices n)).symm)
abbrev ContinuousSurjectionLimitOnto := @problem_7_1_120

theorem problem_7_1_118 {M : Type*} [MetricSpace M] [CompactSpace M]
    (maps : ℕ → M ≃ₜ M) {limit : M → M}
    (uniform : TendstoUniformly (fun n => ⇑(maps n)) limit atTop) : Surjective limit :=
  problem_7_1_120 (fun n => (maps n).continuous) (fun n => (maps n).surjective) uniform
abbrev UniformHomeomorphismLimitOnto := @problem_7_1_118

def layers : Set ℝ := {x | ∃ (q : ℚ) (n : ℕ), x = q + n * Real.sqrt 2}

def translateLayer (r : ℚ) : layers → layers := fun x => ⟨x.val + r, by
  obtain ⟨q, n, same⟩ := x.property
  exact ⟨q + r, n, by rw [same]; push_cast; ring⟩⟩

def layerHomeomorphism (r : ℚ) : layers ≃ₜ layers where
  toFun := translateLayer r
  invFun := translateLayer (-r)
  left_inv x := Subtype.ext (by simp [translateLayer])
  right_inv x := Subtype.ext (by simp [translateLayer])
  continuous_toFun := (continuous_subtype_val.add continuous_const).subtype_mk _
  continuous_invFun := (continuous_subtype_val.add continuous_const).subtype_mk _

theorem problem_7_1_119 : ∃ (maps : ℕ → layers ≃ₜ layers) (limit : layers → layers),
    TendstoUniformly (fun n => ⇑(maps n)) limit atTop ∧ ¬ Surjective limit ∧
      ¬ CompactSpace layers := by
  obtain ⟨terms, rational, converges⟩ := mem_closure_iff_seq_limit.1
    (show Real.sqrt 2 ∈ closure (range ((↑) : ℚ → ℝ)) from Rat.denseRange_cast _)
  choose q rationalTerm using rational
  let limit : layers → layers := fun x => ⟨x.val + Real.sqrt 2, by
    obtain ⟨r, n, same⟩ := x.property
    exact ⟨r, n+1, by rw [same]; push_cast; ring⟩⟩
  let maps := layerHomeomorphism ∘ q
  have uniform : TendstoUniformly (fun n => ⇑(maps n)) limit atTop := by
    apply Metric.tendstoUniformly_iff.2
    intro ε positive
    filter_upwards [Metric.tendsto_nhds.1 converges ε positive] with n close x
    change dist (x.val + Real.sqrt 2) (x.val + (q n : ℝ)) < ε
    rw [dist_add_left, rationalTerm, dist_comm]
    exact close
  have misses : ¬ Surjective limit := by
    intro onto
    obtain ⟨x, same⟩ := onto ⟨0, 0, 0, by simp⟩
    obtain ⟨r, n, layer⟩ := x.property
    have zero : x.val + Real.sqrt 2 = 0 := congrArg Subtype.val same
    apply (irrational_natCast_mul_iff.2
      (And.intro (Nat.succ_ne_zero n) irrational_sqrt_two)).ne_rat (-r)
    push_cast
    linarith
  exact ⟨maps, limit, uniform, misses, fun compact => misses (problem_7_1_118 maps uniform)⟩
abbrev NoncompactTranslationsLoseSurjectivity := problem_7_1_119

end Wilansky.TopologyForAnalysis.Chapter07
