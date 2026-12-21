import Wilansky.TopologyForAnalysis.Chapter13.UniformTests
import Mathlib.Topology.Metrizable.Uniformity
import Wilansky.TopologyForAnalysis.Chapter03.Arithmetic
import Wilansky.TopologyForAnalysis.Chapter03.NetProblems
import Wilansky.TopologyForAnalysis.Chapter12.VectorConstructions
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter13
open Filter Set Topology Chapter02 Chapter03

def entire : Submodule ℝ C(ℂ,ℂ) where
  carrier := {f | Differentiable ℂ (⇑f)}
  zero_mem' := differentiable_const _
  add_mem' := fun _ _ left right => Differentiable.add left right
  smul_mem' := by
    intro r f smooth
    change Differentiable ℂ fun z => r • f z
    simpa only [Complex.real_smul] using (show Differentiable ℂ (⇑f) from smooth).const_mul (r : ℂ)

def disk (n : ℕ) := Metric.closedBall (0 : ℂ) (n + 1 : ℝ)
local instance (n : ℕ) : CompactSpace (disk n) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
def onDisk (n : ℕ) : entire →ₗ[ℝ] C(disk n,ℂ) where
  toFun f := f.val.comp ⟨Subtype.val,continuous_subtype_val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem problem_13_2_113_metric : TopologicalSpace.MetrizableSpace entire := inferInstance
abbrev EntireFunctionsAreMetrizable := problem_13_2_113_metric -- 308:7-9 | The inherited compact-open topology on entire maps is metrizable.
theorem problem_13_2_113_max (n : ℕ) (f : entire) :
    IsGreatest (range fun x : disk n => ‖f.val x‖) ‖onDisk n f‖ := by
  have center : (0 : ℂ) ∈ disk n := Metric.mem_closedBall_self (by positivity)
  obtain ⟨z,_,largest⟩ := isCompact_univ.exists_isMaxOn
    ⟨(⟨0,center⟩ : disk n),mem_univ _⟩ (onDisk n f).continuous.norm.continuousOn
  have upper : ‖onDisk n f‖ ≤ ‖onDisk n f z‖ :=
    ((onDisk n f).norm_le (norm_nonneg _)).mpr fun x => largest (mem_univ x)
  refine ⟨⟨z,le_antisymm ((onDisk n f).norm_coe_le_norm z) upper⟩,?_⟩
  rintro _ ⟨x,rfl⟩
  exact (onDisk n f).norm_coe_le_norm x
abbrev DiskSupremumIsMaximum := problem_13_2_113_max -- 308:14-15 | On each closed disk a point attains the restriction norm. | IsCompact.exists_isMaxOn,ContinuousMap.norm_coe_le_norm
def problem_13_2_113_formula (f : entire) := ∑' n, weighted n ‖onDisk n f‖
abbrev EntireDiskGauge := problem_13_2_113_formula -- 308:7-15 | Combine the sup norms on the positive integral closed disks with compressed geometric weights.

private def diskDistance (n : ℕ) (f g : entire) := ‖onDisk n (f - g)‖
private lemma validDisk (n : ℕ) : IsSemimetric (diskDistance n) := by
  have same : diskDistance n = fun f g => dist (onDisk n f) (onDisk n g) := by
    ext; simp [diskDistance,dist_eq_norm]
  rw [same]
  exact ⟨fun _ _ => dist_nonneg,fun _ _ => dist_comm _ _,fun _ => dist_self _,
    fun _ _ _ => dist_triangle _ _ _⟩

private lemma diskLimit {D : Type*} [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (family : D → entire) (f : entire) :
    Tendsto (fun i => EntireDiskGauge (family i - f)) atTop (𝓝 0) ↔
      Tendsto family atTop (𝓝 f) := by
  change Tendsto (FrechetCombination (fun n i => ‖onDisk n (family i - f)‖)
    (fun _ _ => norm_nonneg _)) atTop (𝓝 0) ↔ _
  rw [theorem_3_5_2,
    tendsto_subtype_rng,ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  have convertDisk (n : ℕ) :
      Tendsto (fun i => ‖onDisk n (family i - f)‖) atTop (𝓝 0) ↔
        TendstoUniformlyOn (fun i => ⇑(family i).val) f.val atTop (disk n) := by
    simp_rw [map_sub,← tendsto_iff_norm_sub_tendsto_zero,
      ContinuousMap.tendsto_iff_tendstoUniformly,tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    rfl
  constructor
  · intro diskLimits K compact
    obtain ⟨r,bound⟩ := compact.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨n,large⟩ := exists_nat_gt r
    exact ((convertDisk n).mp (diskLimits n)).mono
      (bound.trans (Metric.closedBall_subset_closedBall (by linarith : r ≤ (n : ℝ)+1)))
  · exact fun limits n => (convertDisk n).mpr (limits _ (isCompact_closedBall _ _))

theorem problem_13_2_113_paranorm : Chapter12.Paranorm EntireDiskGauge := by
  have valid := problem_3_5_101_a validDisk
  refine ⟨fun f => by simpa [CombinedDistance,p064_l26,diskDistance,EntireDiskGauge,
    problem_13_2_113_formula] using valid.nonnegative f 0,?_,?_,?_,?_⟩
  · simpa [CombinedDistance,p064_l26,diskDistance,EntireDiskGauge,problem_13_2_113_formula]
      using valid.diagonal 0
  · intro f
    simp [EntireDiskGauge,problem_13_2_113_formula]
  · intro f g
    simpa [CombinedDistance,p064_l26,diskDistance,EntireDiskGauge,problem_13_2_113_formula]
      using valid.triangle (f+g) g 0
  · intro a b u f scalar functions
    exact (diskLimit _ _).mpr (scalar.smul ((diskLimit u f).mp functions))
abbrev EntireGaugeIsParanorm := problem_13_2_113_paranorm -- 308:9-15 | Each disk supplies a translation invariant pseudometric; the combined gauge also respects simultaneous scalar and function limits.

theorem problem_13_2_113 :
    DistanceTopology (fun f g => EntireDiskGauge (f-g)) =
      CompactTests (fun f : entire => ⇑f.val) := by
  rw [compactInduced (fun f : entire => f.val)]
  apply (problem_3_4_1_b _ _).mpr
  have same {D : Type} [Preorder D] [IsDirectedOrder D] [Nonempty D] (u : D → entire) (f : entire) :=
    (distanceLimit (Chapter12.p288_l13 problem_13_2_113_paranorm) u f atTop).trans (diskLimit u f)
  exact ⟨fun _ _ _ _ u f => (same u f).mp,fun _ _ _ _ u f => (same u f).mpr⟩
abbrev EntireParanormInducesCompactOpen := problem_13_2_113 -- 308:7-15 | Disk convergence and convergence on arbitrary compact tests give identical net limits, hence identical topologies.

end Wilansky.TopologyForAnalysis.Chapter13
