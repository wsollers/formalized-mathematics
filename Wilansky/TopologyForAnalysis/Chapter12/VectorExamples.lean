import Wilansky.TopologyForAnalysis.Chapter12.VectorConstructions
import Wilansky.TopologyForAnalysis.Chapter08.Evaluation
import Mathlib.Topology.ContinuousMap.Bounded.Normed

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Filter Topology TopologicalSpace Metric
open scoped Pointwise BoundedContinuousFunction

private def boundedTest {X : Type*} [TopologicalSpace X] (f : C(X,unitInterval)) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => (f x).val,continuous_subtype_val.comp f.continuous⟩ 1 (by
      intro x y
      change dist (f x).val (f y).val ≤ 1
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [(f x).property.1,(f x).property.2,(f y).property.1,(f y).property.2])

theorem problem_12_4_103 (X : Type*) [TopologicalSpace X] [T35Space X] :
    CompleteSpace (X →ᵇ ℝ) ∧
      IsEmbedding (fun x : X => (BoundedContinuousFunction.evalCLM ℝ x :
        WeakDual ℝ (X →ᵇ ℝ))) := by
  let e : X → WeakDual ℝ (X →ᵇ ℝ) := fun x => BoundedContinuousFunction.evalCLM ℝ x
  have regular : Continuous e := WeakDual.continuous_of_continuous_eval fun f => f.continuous
  refine ⟨inferInstance,isInducing_iff_nhds.mpr (fun x => le_antisymm
    (map_le_iff_le_comap.mp (regular.tendsto x)) ?_),?_⟩
  · intro N near
    obtain ⟨U,inside,opened,member⟩ := mem_nhds_iff.mp near
    obtain ⟨f,continuousF,zero,one⟩ := completelyRegularSpace_iff_isOpen.mp
      (inferInstance : CompletelyRegularSpace X) x U opened member
    let test := boundedTest (⟨f,continuousF⟩ : C(X,unitInterval))
    have hit : e x test ≠ 1 := by change (f x).val ≠ 1; simp [zero]
    refine ⟨_,(isOpen_compl_singleton.preimage (WeakDual.eval_continuous test)).mem_nhds hit,?_⟩
    intro y passes
    exact inside (Classical.byContradiction fun outside => passes
      (show (f y).val = 1 by simp [one outside]))
  intro x y equal
  apply Chapter08.theorem_8_2_1.injective
  exact funext fun f => Subtype.ext (congrArg
    (fun g : WeakDual ℝ (X →ᵇ ℝ) => g (boundedTest f)) equal)
abbrev TychonoffEmbeddingIntoWeakStarBanachDual := @problem_12_4_103 -- 294:53-295:19 BoundedContinuousFunction.evalCLM

theorem problem_12_4_107 (s : TopologicalSpace ℝ) (vector : VectorTopology s) :
    s = (inferInstance : TopologicalSpace ℝ) ∨ s = ⊤ := by
  let euclidean := (inferInstance : TopologicalSpace ℝ)
  have smaller : euclidean ≤ s := by
    apply continuous_id_iff_le.mp
    have scale : @Continuous ℝ ℝ euclidean s (fun a : ℝ => a • (1 : ℝ)) :=
      vector.2.continuous_smul.comp (continuous_id.prodMk continuous_const)
    simpa [smul_eq_mul] using scale
  by_cases closed : @IsClosed ℝ s {0}
  · left
    apply le_antisymm _ smaller
    apply continuous_id_iff_le.mp
    exact (@problem_12_4_104 ℝ _ _ s vector.1 vector.2 (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).mpr closed
  right
  letI := s
  haveI := vector.1
  haveI := vector.2
  let S := (⊥ : Submodule ℝ ℝ).topologicalClosure
  have nonzero : S ≠ ⊥ := by
    intro same
    apply closed
    exact closure_eq_iff_isClosed.mp (congrArg (fun T : Submodule ℝ ℝ => (T : Set ℝ)) same)
  obtain ⟨x,member,different⟩ := S.ne_bot_iff.mp nonzero
  have dense : Dense ({0} : Set ℝ) := fun y =>
    show y ∈ S by simpa [smul_eq_mul,different] using S.smul_mem (y/x) member
  apply le_antisymm le_top
  intro U opened
  rcases U.eq_empty_or_nonempty with empty | inhabited
  · rw [empty]; exact isOpen_empty
  have full : U = univ := eq_univ_of_forall fun y => by
    obtain ⟨z,hit,zero⟩ := (dense.preimage (Homeomorph.addLeft (-y)).isOpenMap)
      .inter_open_nonempty U opened inhabited
    have same : z = y := by simpa [neg_add_eq_zero] using (show -y+z = 0 from zero)
    exact same ▸ hit
  rw [full]
  exact isOpen_univ
abbrev OnlyEuclideanAndIndiscreteRealVectorTopologies := problem_12_4_107 -- 295:32-33

section DenseSubspaces
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private theorem denseOfApproximation (S : Submodule ℝ E) {r R : ℝ}
    (positive : 0 < R) (smaller : r < R)
    (approximate : ball (0 : E) R ⊆ (S : Set E) + ball 0 r) : Dense (S : Set E) := by
  have radius : 0 < r := by
    obtain ⟨_,_,z,small,_⟩ := approximate (mem_ball_self positive)
    exact dist_nonneg.trans_lt (mem_ball.mp small)
  intro x
  by_contra outside
  obtain ⟨f,vanishes,unit⟩ := problem_12_4_13 S.topologicalClosure
    S.isClosed_topologicalClosure (x := x) outside
  obtain ⟨c,larger,inside⟩ := exists_between smaller
  have pos := radius.trans larger
  have nonzero : f ≠ 0 := fun zero => zero_ne_one (by simpa [zero] using unit)
  have estimate : ‖f‖ ≤ ‖f‖ * r / c := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro y size
    have small : c • y ∈ ball (0 : E) R := by
      simpa [mem_ball,norm_smul,Real.norm_eq_abs,abs_of_pos pos,size] using inside
    obtain ⟨s,member,z,near,equal⟩ := approximate small
    have value : c * ‖f y‖ = ‖f z‖ := by
      rw [← abs_of_pos pos,← Real.norm_eq_abs,← norm_smul,← map_smul,← equal,
        map_add,vanishes s (S.le_topologicalClosure member),zero_add]
    rw [le_div_iff₀ pos,mul_comm, value]
    exact f.le_opNorm_of_le (by simpa [mem_ball] using (mem_ball.mp near).le)
  exact (not_lt_of_ge ((le_div_iff₀ pos).mp estimate))
    (mul_lt_mul_of_pos_left larger (norm_pos_iff.mpr nonzero))

theorem problem_12_4_113 (S : Submodule ℝ E) {r : ℝ} (smaller : r < 1)
    (approximate : ball (0 : E) 1 ⊆ (S : Set E) + ball 0 r) : Dense (S : Set E) :=
  denseOfApproximation S zero_lt_one smaller approximate
abbrev ApproximationWithinSmallerRadiusGivesDensity := @problem_12_4_113 -- 295:55-60

theorem problem_12_4_114_a {U : Set E} (near : U ∈ 𝓝 0) (small : TotallyBounded U) :
    ∃ S : Submodule ℝ E, FiniteDimensional ℝ S ∧ Dense (S : Set E) := by
  obtain ⟨R,positive,inside⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨centers,finite,cover⟩ := Metric.totallyBounded_iff.mp small _ (half_pos positive)
  refine ⟨Submodule.span ℝ centers,FiniteDimensional.span_of_finite ℝ finite,
    denseOfApproximation _ positive (half_lt_self positive) ?_⟩
  intro x member
  obtain ⟨y,chosen,close⟩ := mem_iUnion₂.mp (cover (inside member))
  exact ⟨y,Submodule.subset_span chosen,x-y,by
    simpa [mem_ball,dist_eq_norm] using close,add_sub_cancel _ _⟩
abbrev TotallyBoundedNeighborhoodGivesDenseFiniteSpan := @problem_12_4_114_a -- 296:11-14
end DenseSubspaces

theorem problem_12_4_114_b (E : Type*) [AddCommGroup E] [Module ℝ E]
    (infinite : ¬ Module.Finite ℝ E) :
    letI := Chapter02.asSpace (p288_l13 (example_12_4_3 (0 : Seminorm ℝ E)))
    (univ : Set E) ∈ 𝓝 (0 : E) ∧ TotallyBounded (univ : Set E) ∧ ¬ Module.Finite ℝ E := by
  letI := Chapter02.asSpace (p288_l13 (example_12_4_3 (0 : Seminorm ℝ E)))
  refine ⟨univ_mem,Metric.totallyBounded_iff.mpr fun ε pos =>
    ⟨{0},finite_singleton _,fun x _ => mem_iUnion₂.mpr ⟨0,rfl,?_⟩⟩,infinite⟩
  exact show (0 : ℝ) < ε from pos
abbrev ZeroSeminormIsTotallyBoundedInEveryDimension := @problem_12_4_114_b -- 296:14-16

end Wilansky.TopologyForAnalysis.Chapter12
