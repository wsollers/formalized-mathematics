import Wilansky.TopologyForAnalysis.Chapter12.Duality
import Wilansky.TopologyForAnalysis.Chapter06.Products
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Filter Topology Metric

section Seminormed
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

theorem problem_12_4_14_b (S : Set E) (nonempty : S.Nonempty) :
    @T2Space (ContinuousRealDual E) (RestrictedWeakStar S nonempty) ↔
      Dense (Submodule.span ℝ S : Set E) := by
  let restriction := fun f : ContinuousRealDual E => fun x : S => f x
  letI : TopologicalSpace (ContinuousRealDual E) := RestrictedWeakStar S nonempty
  constructor
  · intro separated
    haveI : T2Space (ContinuousRealDual E) := separated
    have inducing : IsInducing restriction := ⟨rfl⟩
    have injective := inducing.injective
    intro x
    by_contra absent
    let T := (Submodule.span ℝ S).topologicalClosure
    obtain ⟨f,vanishes,value⟩ := problem_12_4_13 T isClosed_closure (x := x) absent
    have zero : f = 0 := injective (funext fun y => vanishes y
      (subset_closure (Submodule.subset_span y.property)))
    rw [zero] at value
    exact zero_ne_one value
  intro dense
  suffices Function.Injective restriction from this.isEmbedding_induced.t2Space
  intro f g equal
  apply DFunLike.ext'
  apply f.continuous.ext_on dense g.continuous
  have included : Submodule.span ℝ S ≤ (f - g).ker :=
    Submodule.span_le.mpr fun x member => sub_eq_zero.mpr (congrFun equal ⟨x,member⟩)
  exact fun _ hit => sub_eq_zero.mp (included hit)
abbrev RestrictedWeakStarHausdorffIffTotal := @problem_12_4_14_b -- 294:34-35

theorem problem_12_4_118 {S : Set E} (dense : Dense S) (f : ℕ → StrongDual ℝ E)
    (bounded : BddAbove (range fun n => ‖f n‖))
    (test : ∀ s ∈ S, Tendsto (fun n => f n s) atTop (𝓝 0)) (x : E) :
    Tendsto (fun n => f n x) atTop (𝓝 0) := by
  obtain ⟨M,upper⟩ := bounded
  have nonneg := (norm_nonneg (f 0)).trans (upper (mem_range_self 0))
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  obtain ⟨s,inside,close⟩ := dense.exists_dist_lt x
    (show 0 < (ε/2)/(M+1) by positivity)
  rw [dist_eq_norm,lt_div_iff₀ (by positivity)] at close
  filter_upwards [(Metric.tendsto_nhds.mp (test s inside)) (ε/2) (half_pos positive)] with n small
  have bound := ((f n).le_opNorm (x-s)).trans
    (mul_le_mul_of_nonneg_right (upper (mem_range_self n)) (norm_nonneg _))
  rw [map_sub] at bound
  apply lt_of_le_of_lt (dist_triangle _ (f n s) _)
  rw [dist_eq_norm]
  linarith [norm_nonneg (x-s)]
abbrev BoundedFormsConvergeOnDenseTests := @problem_12_4_118 -- 296:27-31
end Seminormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem problem_12_4_115 (infinite : ¬ Module.Finite ℝ E) :
    closure (toWeakSpace ℝ E '' sphere 0 1) = toWeakSpace ℝ E '' closedBall 0 1 := by
  apply Subset.antisymm
  · apply closure_minimal (image_mono sphere_subset_closedBall)
    rw [← closure_eq_iff_isClosed,← (convex_closedBall (0 : E) 1).toWeakSpace_closure ℝ,
      isClosed_closedBall.closure_eq]
  rintro _ ⟨x,inside,rfl⟩
  have size : ‖x‖ ≤ 1 := by simpa using mem_closedBall.mp inside
  let eval := fun v : WeakSpace ℝ E => fun f : StrongDual ℝ E => f ((toWeakSpace ℝ E).symm v)
  have induced : IsInducing eval := ⟨rfl⟩
  apply mem_closure_iff_nhds.mpr
  intro U near
  rw [induced.nhds_eq_comap] at near
  obtain ⟨V,openV,included⟩ := mem_comap.mp near
  obtain ⟨tests,finite,determined⟩ := Chapter06.p119_l36 openV
  haveI := finite.fintype
  let restrict : E →ₗ[ℝ] (tests → ℝ) := LinearMap.pi (fun f : tests => f.val.toLinearMap)
  have nontrivial : restrict.ker ≠ ⊥ := fun trivial =>
    infinite (FiniteDimensional.of_injective restrict (LinearMap.ker_eq_bot.mp trivial))
  obtain ⟨v,kernel,nonzero⟩ := restrict.ker.ne_bot_iff.mp nontrivial
  let a := 2 / ‖v‖
  have positive := norm_pos_iff.mpr nonzero
  have bound : 1 ≤ ‖x + a • v‖ := by
    have twice : ‖a • v‖ = 2 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < a by unfold a; positivity)]
      exact div_mul_cancel₀ _ positive.ne'
    have estimate := norm_sub_le (x + a • v) x
    rw [add_sub_cancel_left,twice] at estimate
    linarith
  have interval : (1 : ℝ) ∈ Icc ‖x + (0 : ℝ) • v‖ ‖x + a • v‖ := ⟨by simpa,bound⟩
  obtain ⟨t,_,unit⟩ := intermediate_value_Icc (show 0 ≤ a by unfold a; positivity)
    (f := fun t : ℝ => ‖x + t • v‖) (by fun_prop) interval
  refine ⟨_,included (determined (eval (toWeakSpace ℝ E (x + t • v))) ?_),
    x + t • v,by simpa [mem_sphere] using unit,rfl⟩
  intro f member
  have zero : f v = 0 := congrFun (show restrict v = 0 from kernel) ⟨f,member⟩
  change f (x + t • v) = f x
  simp [zero]
abbrev WeakClosureOfSphereIsClosedBall := @problem_12_4_115 -- 296:17

theorem corollary_12_4_3 (infinite : ¬ Module.Finite ℝ E) :
    (0 : WeakSpace ℝ E) ∈ closure (toWeakSpace ℝ E '' sphere 0 1) := by
  rw [problem_12_4_115 infinite]
  exact ⟨0,by simp,map_zero _⟩
abbrev WeakUnitSphereAccumulatesAtZero := @corollary_12_4_3 -- 290:41-53

theorem corollary_12_4_4 (infinite : ¬ Module.Finite ℝ E) :
    ¬ Continuous (toWeakSpace ℝ E).symm := by
  intro regular
  have member := regular.closure_preimage_subset (sphere (0 : E) 1)
    (closure_mono (show toWeakSpace ℝ E '' sphere 0 1 ⊆ (toWeakSpace ℝ E).symm ⁻¹' sphere 0 1 by
      rintro _ ⟨x,hit,rfl⟩; simpa using hit) (corollary_12_4_3 infinite))
  simp [isClosed_sphere.closure_eq,mem_sphere] at member
abbrev InfiniteDimensionalWeakTopologyStrictlyCoarser := @corollary_12_4_4 -- 290:54-59

end Wilansky.TopologyForAnalysis.Chapter12
