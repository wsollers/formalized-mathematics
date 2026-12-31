import Wilansky.TopologyForAnalysis.Chapter03.ArithmeticExamples
import Wilansky.TopologyForAnalysis.Chapter10.Summable
import Wilansky.TopologyForAnalysis.Chapter11.Completion
import Wilansky.TopologyForAnalysis.Chapter12.NullSequences
import Wilansky.TopologyForAnalysis.Chapter12.VectorConstructions

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology Chapter02 Chapter03 Chapter10 Chapter11 Chapter12
open scoped ZeroAtInfty

abbrev WeakStarOne := WeakDual ℝ RealNullSequences

private def pulse (i : ℕ) : RealNullSequences where
  toFun j := if j = i then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_atTop]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with j later using (if_neg later.ne').symm

private def truncateNull (x : RealNullSequences) (n : ℕ) : RealNullSequences :=
  ∑ i ∈ Finset.range n, x i • pulse i

private theorem truncateNull_apply (x : RealNullSequences) (n k : ℕ) :
    truncateNull x n k = if k < n then x k else 0 := by
  let read : RealNullSequences →ₗ[ℝ] ℝ :=
    { toFun := fun y => y k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change read (∑ i ∈ Finset.range n, x i • pulse i) = _
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,show ∀ i, read (pulse i) = if k = i then 1 else 0 from
    fun i => rfl]
  simp [mul_ite]

private theorem truncateNull_limit (x : RealNullSequences) :
    Tendsto (truncateNull x) atTop (𝓝 x) := by
  have null : Tendsto x atTop (𝓝 0) := by simpa using zero_at_infty x
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨N,small⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp null (ε/2) (half_pos pos))
  filter_upwards [eventually_ge_atTop N] with n late
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self pos)
  change ‖(truncateNull x n - x).toBCF‖ ≤ ε / 2
  apply (BoundedContinuousFunction.norm_le (half_pos pos).le).mpr
  intro k
  change ‖truncateNull x n k - x k‖ ≤ ε / 2
  rw [truncateNull_apply]
  split
  · simpa using (half_pos pos).le
  · rename_i ge
    simpa [dist_zero_right] using (small k (late.trans (not_lt.mp ge))).le

-- The coefficients are determined by the coordinate pulses. Convergence
-- on every null sequence is exactly the test in Example 12.4.7.
private theorem pulseSeries (f : WeakStarOne) (x : RealNullSequences) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, f (pulse i) * x i) atTop (𝓝 (f x)) := by
  apply (f.toStrongDual.continuous.tendsto x |>.comp (truncateNull_limit x)).congr
  intro n
  change f.toStrongDual (truncateNull x n) = _
  simp only [truncateNull,map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem coefficientsSummable (f : WeakStarOne) : Summable fun i => |f (pulse i)| := by
  apply example_12_4_7 (fun i => f (pulse i))
  intro x null
  let y : RealNullSequences :=
    { toFun := x
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by rwa [cocompact_eq_atTop] }
  exact ⟨f y,pulseSeries f y⟩

def weakStarCoefficients (f : WeakStarOne) : SummableSpace ℕ :=
  ⟨fun i => f (pulse i),memℓp_gen (by simpa [Real.norm_eq_abs] using coefficientsSummable f)⟩

theorem weakStarOnePairing (f : WeakStarOne) (x : RealNullSequences) :
    HasSum (fun i => weakStarCoefficients f i * x i) (f x) := by
  obtain ⟨g,series,_⟩ := example_12_4_5 _ (coefficientsSummable f)
  have same := tendsto_nhds_unique (series x).tendsto_sum_nat (pulseSeries f x)
  rw [← same]
  exact series x

theorem weakStarOneIdentification : Function.Bijective weakStarCoefficients := by
  constructor
  · intro f g equal
    apply WeakDual.toStrongDual.injective
    apply ContinuousLinearMap.ext
    intro x
    have series := weakStarOnePairing f x
    rw [equal] at series
    exact series.unique (weakStarOnePairing g x)
  intro a
  obtain ⟨f,series,_⟩ := example_12_4_5 a ((p218_l09_iff _).mp (lp.memℓp a)).2
  refine ⟨f.toWeakDual,lp.ext (funext fun i => ?_)⟩
  change f (pulse i) = a i
  rw [← (series (pulse i)).tsum_eq,tsum_eq_single i]
  · change a i * (if i = i then 1 else 0) = a i
    simp
  intro j ne
  change a j * (if j = i then 1 else 0) = 0
  rw [if_neg ne,mul_zero]

-- A linear form on c₀ that vanishes on every pulse need not be continuous.
private theorem missingForm : ∃ L : RealNullSequences →ₗ[ℝ] ℝ,
    ∀ f : WeakStarOne, ∃ x, f x ≠ L x := by
  let S : Submodule ℝ RealNullSequences :=
    { carrier := {x | ∀ᶠ n in atTop, x n = 0}
      zero_mem' := Eventually.of_forall fun _ => rfl
      add_mem' := by
        intro x y hx hy
        filter_upwards [hx,hy] with k a b
        change x k + y k = 0
        rw [a,b,add_zero]
      smul_mem' := by
        intro c x hx
        filter_upwards [hx] with k a
        change c * x k = 0
        rw [a,mul_zero] }
  let v : RealNullSequences :=
    { toFun := reciprocal
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by rw [cocompact_eq_atTop]; exact reciprocalLimit }
  have outside : v ∉ S := by
    intro finite
    obtain ⟨n,zero⟩ := (show ∀ᶠ n in atTop, v n = 0 from finite).exists
    exact (reciprocalPositive n).ne' zero
  obtain ⟨L,values⟩ := problem_12_4_5 S outside 0 1
  have unit : L v = 1 := by simpa using values 0 1
  have vanishes (i : ℕ) : L (pulse i) = 0 := by
    have finite : pulse i ∈ S := by
      change ∀ᶠ n in atTop, pulse i n = 0
      filter_upwards [eventually_gt_atTop i] with n later using if_neg later.ne'
    simpa using values ⟨pulse i,finite⟩ 0
  refine ⟨L,fun f => ?_⟩
  by_contra! equal
  have same : weakStarCoefficients f = weakStarCoefficients 0 := by
    exact lp.ext (funext fun i => (equal (pulse i)).trans (vanishes i))
  have zero := weakStarOneIdentification.injective same
  exact zero_ne_one (show (0 : ℝ) = 1 by simpa [zero,unit] using equal v)

-- Interpolate L on each finite span. The resulting net is pointwise
-- eventually constant at every test vector, but its limit is not in c₀*.
private theorem weakStarOneIncomplete :
    ¬ @CompleteSpace WeakStarOne (IsTopologicalAddGroup.rightUniformSpace WeakStarOne) := by
  classical
  letI := IsTopologicalAddGroup.rightUniformSpace WeakStarOne
  haveI : IsUniformAddGroup WeakStarOne := isUniformAddGroup_of_addCommGroup
  obtain ⟨L,missing⟩ := missingForm
  have interpolate (F : Finset RealNullSequences) :
      ∃ f : WeakStarOne, ∀ x ∈ F, f x = L x := by
    let S := Submodule.span ℝ (F : Set RealNullSequences)
    haveI : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ F.finite_toSet
    let restriction := L.comp S.subtype
    obtain ⟨g,agrees,_⟩ := theorem_12_4_1 S
      ⟨restriction,restriction.continuous_of_finiteDimensional⟩
    exact ⟨g.toWeakDual,fun x member => agrees ⟨x,Submodule.subset_span member⟩⟩
  choose net agrees using interpolate
  let evaluate : WeakStarOne →+ (RealNullSequences → ℝ) :=
    { toFun := fun f x => f x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have induced : IsInducing evaluate := ⟨rfl⟩
  have uniform := AddMonoidHom.isUniformInducing_of_isInducing induced
  have limit : Tendsto (evaluate ∘ net) atTop (𝓝 (L : RealNullSequences → ℝ)) := by
    apply tendsto_pi_nhds.mpr
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({x} : Finset RealNullSequences)] with F larger
    exact (agrees F x (larger (Finset.mem_singleton_self x))).symm
  have cauchy : Cauchy (Filter.map net atTop) := by
    rw [← uniform.cauchy_map_iff,Filter.map_map]
    exact limit.cauchy_map
  intro complete
  haveI : CompleteSpace WeakStarOne := complete
  obtain ⟨f,converges⟩ := cauchy_map_iff_exists_tendsto.mp cauchy
  obtain ⟨x,diff⟩ := missing f
  exact diff (congrFun (tendsto_nhds_unique ((induced.continuous.tendsto f).comp converges) limit) x)

theorem p356_l52 :
    letI := IsTopologicalAddGroup.rightUniformSpace WeakStarOne
    QuasiCompleteSpace ℝ WeakStarOne ∧ ¬ CompleteSpace WeakStarOne := by
  letI := IsTopologicalAddGroup.rightUniformSpace WeakStarOne
  refine ⟨⟨fun {_} bounded closed => ?_⟩,weakStarOneIncomplete⟩
  exact (WeakDual.isCompact_of_bounded_of_closed
    (WeakDual.isBounded_iff_isVonNBounded.mpr bounded) closed).isComplete
abbrev BoundedlyCompleteIncompleteWeakStarOne := p356_l52

theorem p356_l62 :
    letI := IsTopologicalAddGroup.rightUniformSpace WeakStarOne
    NeumannComplete WeakStarOne ∧ ¬ CompleteSpace WeakStarOne := by
  letI := IsTopologicalAddGroup.rightUniformSpace WeakStarOne
  haveI : IsUniformAddGroup WeakStarOne := isUniformAddGroup_of_addCommGroup
  haveI : QuasiCompleteSpace ℝ WeakStarOne := p356_l52.1
  refine ⟨fun S closed small => ?_,weakStarOneIncomplete⟩
  exact small.isCompact_of_isComplete
    (QuasiCompleteSpace.quasiComplete (small.isVonNBounded ℝ) closed)
abbrev NeumannCompleteIncompleteWeakStarOne := p356_l62

end Wilansky.TopologyForAnalysis.Appendix
