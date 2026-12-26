import Wilansky.TopologyForAnalysis.Chapter13.WeakBalls

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter13
open Set Topology Filter
open scoped BoundedContinuousFunction
universe u

inductive Sample (X : Type u)
  | point (x : X)
  | edge (x y : X)

instance (X : Type u) : TopologicalSpace (Sample X) := ⊥
instance (X : Type u) : DiscreteTopology (Sample X) := ⟨rfl⟩

variable {X : Type u} [MetricSpace X]
open Sample

def slopeSpace (X : Type u) [MetricSpace X] : Submodule ℝ (Sample X →ᵇ ℝ) where
  carrier := {f | ∀ x y, f (point x) - f (point y) = f (edge x y) * dist x y}
  zero_mem' := by intro x y; simp
  add_mem' := by
    intro f g left right x y
    change f (point x) + g (point x) - (f (point y) + g (point y)) =
      (f (edge x y) + g (edge x y)) * dist x y
    linarith [left x y,right x y]
  smul_mem' := by
    intro c f relation x y
    change c * f (point x) - c * f (point y) = c * f (edge x y) * dist x y
    rw [← mul_sub,relation x y,mul_assoc]

def pointForm (x : X) : StrongDual ℝ (slopeSpace X) :=
  (BoundedContinuousFunction.evalCLM ℝ (point x)).comp (slopeSpace X).subtypeL

private lemma pointFormContinuous : Continuous (pointForm (X := X)) := by
  apply Metric.continuous_iff.mpr
  intro x ε positive
  refine ⟨ε,positive,fun y near => ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ near
  apply ContinuousLinearMap.opNorm_le_bound _ dist_nonneg
  intro f
  change ‖f.val (point y) - f.val (point x)‖ ≤ dist y x * ‖f.val‖
  rw [f.property y x,norm_mul,Real.norm_of_nonneg dist_nonneg,mul_comm]
  exact mul_le_mul_of_nonneg_left (f.val.norm_coe_le_norm _) dist_nonneg

private def distanceSample (x : X) : Sample X → ℝ
  | point y => min 1 (dist y x)
  | edge y z => (min 1 (dist y x) - min 1 (dist z x)) / dist y z

private lemma sampleBound (x : X) (s : Sample X) : |distanceSample x s| ≤ 1 := by
  cases s with
  | point y =>
    exact (abs_of_nonneg (le_min zero_le_one dist_nonneg)).trans_le (min_le_left _ _)
  | edge y z =>
    by_cases equal : y = z
    · simp [distanceSample,equal]
    rw [distanceSample,abs_div,abs_of_pos (dist_pos.mpr equal),
      div_le_iff₀ (dist_pos.mpr equal),one_mul,abs_le]
    have left := dist_triangle y z x
    have right := dist_triangle z y x
    rw [dist_comm z y] at right
    simp only [min_def]
    split_ifs <;> constructor <;> linarith [dist_nonneg (x := y) (y := z)]

private def distanceTest (x : X) : slopeSpace X := by
  let f := BoundedContinuousFunction.mkOfBound
    (⟨distanceSample x,continuous_of_discreteTopology⟩ : C(Sample X,ℝ)) 2 (by
      intro s t
      change dist (distanceSample x s) (distanceSample x t) ≤ 2
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [abs_le.mp (sampleBound x s),abs_le.mp (sampleBound x t)])
  refine ⟨f,fun y z => ?_⟩
  change min 1 (dist y x) - min 1 (dist z x) =
    (min 1 (dist y x) - min 1 (dist z x)) / dist y z * dist y z
  by_cases equal : y = z
  · simp [equal]
  · rw [div_mul_cancel₀ _ (dist_pos.mpr equal).ne']

theorem problem_13_4_202 (X : Type u) [MetricSpace X] :
    IsEmbedding (fun x : X => toWeakSpace ℝ (StrongDual ℝ (slopeSpace X)) (pointForm x)) := by
  let code := fun x : X => toWeakSpace ℝ (StrongDual ℝ (slopeSpace X)) (pointForm x)
  have regular : Continuous code :=
    (toWeakSpaceCLM ℝ _).continuous.comp pointFormContinuous
  let observe := fun x : X => NormedSpace.inclusionInDoubleDual ℝ (slopeSpace X) (distanceTest x)
  have value (x y : X) : observe x (underlying (code y)) = min 1 (dist y x) := rfl
  refine ⟨isInducing_iff_nhds.mpr (fun x => le_antisymm
    (map_le_iff_le_comap.mp (regular.tendsto x)) ?_),?_⟩
  · intro U near
    obtain ⟨r,positive,inside⟩ := Metric.mem_nhds_iff.mp near
    have hit : observe x (underlying (code x)) < min 1 r := by
      rw [value,dist_self,min_eq_right zero_le_one]
      exact lt_min zero_lt_one positive
    refine ⟨_,((weakCoordinate (observe x)).continuousAt (gt_mem_nhds hit)),fun y small => ?_⟩
    change observe x (underlying (code y)) < min 1 r at small
    rw [value] at small
    exact inside ((min_lt_iff.mp small).resolve_left (not_lt.mpr (min_le_left _ _)) |>.trans_le
      (min_le_right _ _))
  · intro x y same
    have equal := congrArg (fun v => observe x (underlying v)) (show code x = code y from same)
    rw [value,value,dist_self,min_eq_right zero_le_one] at equal
    by_contra different
    exact (lt_min zero_lt_one (dist_pos.mpr (Ne.symm different))).ne equal
abbrev MetricSpaceEmbedsInWeakDualOfSlopeSpace := @problem_13_4_202 -- 318:59-62 | Bounded vertex and slope data make point evaluations norm continuous; truncated distance tests recover the metric topology even for weak dual convergence. | BoundedContinuousFunction.evalCLM,NormedSpace.inclusionInDoubleDual

end Wilansky.TopologyForAnalysis.Chapter13
