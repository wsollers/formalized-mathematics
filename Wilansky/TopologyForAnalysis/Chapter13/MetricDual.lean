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

private lemma pointFormBound (x y : X) (f : slopeSpace X) :
    ‖pointForm y f - pointForm x f‖ ≤ dist y x * ‖f‖ := by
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

abbrev weakOnStrongDual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  toWeakSpace ℝ (StrongDual ℝ E)

private lemma weakFormEmbedding {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (forms : X → StrongDual ℝ E) (tests : X → E)
    (bound : ∀ x y f, ‖forms y f - forms x f‖ ≤ dist y x * ‖f‖)
    (sample : ∀ x y, forms y (tests x) = min 1 (dist y x)) :
    IsEmbedding (fun x => weakOnStrongDual E (forms x)) := by
  have continuous : Continuous forms := by
    apply Metric.continuous_iff.mpr
    intro x ε positive
    refine ⟨ε,positive,fun y near => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt ((forms y - forms x).opNorm_le_bound dist_nonneg (bound x y)) near
  let code := fun x => weakOnStrongDual E (forms x)
  have regular : Continuous code :=
    (toWeakSpaceCLM ℝ (StrongDual ℝ E)).continuous.comp continuous
  let observe := fun x => NormedSpace.inclusionInDoubleDual ℝ E (tests x)
  have value (x y : X) : observe x (underlying (code y)) = min 1 (dist y x) := sample x y
  refine ⟨isInducing_iff_nhds.mpr (fun x => le_antisymm
    (map_le_iff_le_comap.mp (regular.tendsto x)) ?_),?_⟩
  · intro U near
    obtain ⟨r,positive,inside⟩ := Metric.mem_nhds_iff.mp near
    have hit : observe x (underlying (code x)) < min 1 r := by
      rw [value,dist_self,min_eq_right zero_le_one]
      exact lt_min zero_lt_one positive
    have window : {v : WeakSpace ℝ (StrongDual ℝ E) | observe x (underlying v) < min 1 r}
        ∈ 𝓝 (code x) :=
      (weakCoordinate (observe x)).continuousAt.preimage_mem_nhds (gt_mem_nhds hit)
    refine ⟨_,window,fun y small => ?_⟩
    change observe x (underlying (code y)) < min 1 r at small
    rw [value] at small
    exact inside ((min_lt_iff.mp small).resolve_left (not_lt.mpr (min_le_left _ _)) |>.trans_le
      (min_le_right _ _))
  · intro x y same
    have equal := congrArg (fun v => observe x (underlying v)) (show code x = code y from same)
    rw [value,value,dist_self,min_eq_right zero_le_one] at equal
    by_contra different
    exact (lt_min zero_lt_one (dist_pos.mpr (Ne.symm different))).ne equal

theorem problem_13_4_202 (X : Type u) [MetricSpace X] :
    IsEmbedding (fun x : X => weakOnStrongDual (slopeSpace X) (pointForm x)) :=
  weakFormEmbedding (E := ↥(slopeSpace X)) pointForm distanceTest pointFormBound (fun _ _ => rfl)
abbrev MetricSpaceEmbedsInWeakDualOfSlopeSpace := @problem_13_4_202 -- 318:59-62 | Bounded vertex and slope data make point evaluations norm continuous; truncated distance tests recover the metric topology even for weak dual convergence. | BoundedContinuousFunction.evalCLM,NormedSpace.inclusionInDoubleDual

end Wilansky.TopologyForAnalysis.Chapter13
