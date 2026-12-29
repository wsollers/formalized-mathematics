import Wilansky.TopologyForAnalysis.Chapter12.IrregularGraphs

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Topology TopologicalSpace Filter Chapter02

-- Identify the two carriers before intersecting their families of opens.
theorem closedGraphOfHausdorffCommonOpens {X Y : Type*} [t : TopologicalSpace X]
    [s : TopologicalSpace Y] (e : X ≃ Y) (separated : @T2Space X (t ⊔ induced e s)) :
    Chapter06.ClosedGraph e := by
  -- Only the targets use the common opens; the product still uses t and s.
  have first := continuous_le_rng (show t ≤ t ⊔ induced e s from le_sup_left)
    (continuous_fst : Continuous (Prod.fst : X × Y → X))
  have inverseProjection : @Continuous (X × Y) X _ (induced e s) (e.symm ∘ Prod.snd) := by
    apply continuous_induced_rng.mpr
    simpa [Function.comp_def] using (continuous_snd : Continuous (Prod.snd : X × Y → Y))
  have second := continuous_le_rng (show induced e s ≤ t ⊔ induced e s from le_sup_right)
    inverseProjection
  have description : Chapter06.Graph e = {p : X × Y | p.1 = e.symm p.2} := by
    ext p
    change p.2 = e p.1 ↔ p.1 = e.symm p.2
    exact ⟨fun h => by rw [h,e.symm_apply_apply],fun h => by rw [h,e.apply_symm_apply]⟩
  rw [Chapter06.ClosedGraph,Chapter06.p135_l45,description]
  exact @isClosed_eq X (X × Y) (t ⊔ induced e s) _ separated _ _ first second

theorem problem_12_2_125 {G H : Type*}
    [Group G] [m : MetricSpace G] [IsTopologicalGroup G] [SeparableSpace G] [LocallyCompactSpace G]
    [Group H] [n : MetricSpace H] [IsTopologicalGroup H] [SeparableSpace H] [LocallyCompactSpace H]
    (e : G ≃* H) (different : m.toUniformSpace.toTopologicalSpace ≠
      induced e n.toUniformSpace.toTopologicalSpace) :
    ¬ @IsTopologicalGroup G (m.toUniformSpace.toTopologicalSpace ⊔
      induced e n.toUniformSpace.toTopologicalSpace) _ := by
  intro law
  have closed : Chapter06.ClosedGraph e := by
    let join := m.toUniformSpace.toTopologicalSpace ⊔ induced e n.toUniformSpace.toTopologicalSpace
    letI := m.toUniformSpace.toTopologicalSpace
    have closedUnit : @IsClosed G join {1} := by
      apply (@isOpen_compl_iff G {1} join).mp
      apply isOpen_sup.mpr
      refine ⟨isOpen_compl_singleton,?_⟩
      have same : ({1} : Set G)ᶜ = e ⁻¹' ({e 1} : Set H)ᶜ := by ext; simp
      exact isOpen_induced_iff.mpr ⟨_,isOpen_compl_singleton,same.symm⟩
    have separated : @T2Space G join := by
      letI := join
      exact IsTopologicalGroup.t2Space_iff_one_closed.mpr closedUnit
    exact closedGraphOfHausdorffCommonOpens e.toEquiv separated
  have regular := problem_12_2_122 e.toMonoidHom closed
  have openE := problem_12_2_117_a (f := e.toMonoidHom) regular e.surjective
  exact different (show IsEmbedding e from
    (show IsHomeomorph e from ⟨regular,openE,e.bijective⟩).isEmbedding).eq_induced
abbrev DistinctLocallyCompactSeparableGroupMetricsHaveNongroupIntersection := @problem_12_2_125 -- 280:41-46

theorem problem_12_2_126 :
    ∃ s t : TopologicalSpace (Multiplicative ℝ),
      @IsTopologicalGroup (Multiplicative ℝ) s _ ∧ @IsTopologicalGroup (Multiplicative ℝ) t _ ∧
      @IsCompletelyMetrizableSpace (Multiplicative ℝ) s ∧
      @IsCompletelyMetrizableSpace (Multiplicative ℝ) t ∧
      ¬ @IsTopologicalGroup (Multiplicative ℝ) (s ⊔ t) _ := by
  obtain ⟨f,_,discontinuous⟩ := p273_l21
  let e : Multiplicative ℝ ≃* Multiplicative ℝ := f.toMultiplicative
  let s := (inferInstance : TopologicalSpace (Multiplicative ℝ))
  have distinct : s ≠ induced e s := fun equal => discontinuous (continuous_iff_le_induced.mpr equal.le)
  refine ⟨s,induced e s,inferInstance,topologicalGroup_induced e.toMonoidHom,inferInstance,?_,
    problem_12_2_125 e distinct⟩
  have closed := @IsClosedEmbedding.mk _ _ (induced e s) s e
    e.injective.isEmbedding_induced (by rw [e.surjective.range_eq]; exact isClosed_univ)
  exact @IsClosedEmbedding.IsCompletelyMetrizableSpace _ _ (induced e s) s inferInstance e closed
abbrev IntersectionFailureEvenForCompleteCommutativeGroups := problem_12_2_126 -- 280:47-50

def graphLength (f : ℝ →+ ℝ) (x : Multiplicative ℝ) := |x.toAdd| + |f x.toAdd|
theorem problem_12_2_129_length (f : ℝ →+ ℝ) : AbsoluteValueFunction (graphLength f) := by
  apply p258_l43
  refine ⟨fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _),by simp [graphLength],?_,?_⟩
  · intro x
    change |-x.toAdd| + |f (-x.toAdd)| = _
    simp [graphLength]
  intro x y
  change |x.toAdd + y.toAdd| + |f (x.toAdd + y.toAdd)| ≤ _
  rw [map_add]
  unfold graphLength
  linarith [abs_add_le x.toAdd y.toAdd,abs_add_le (f x.toAdd) (f y.toAdd)]
abbrev SumOfCoordinateLengthsIsGroupLength := problem_12_2_129_length -- 280:57-60

def graphMetric (f : ℝ →+ ℝ) :=
  asSpace (example_12_1_1 (problem_12_2_129_length f).toLengthLaws)

private theorem graphDistance (f : ℝ →+ ℝ) (x y : ℝ) :
    @dist (Multiplicative ℝ) (graphMetric f).toDist (.ofAdd x) (.ofAdd y) =
      |y-x| + |f y-f x| := by
  change |-x+y| + |f (-x+y)| = _
  rw [neg_add_eq_sub,map_sub]

theorem problem_12_2_129_graph (f : ℝ →+ ℝ) :
    @IsEmbedding (Multiplicative ℝ) (ℝ × ℝ) (graphMetric f).toUniformSpace.toTopologicalSpace _
      (fun x => (x.toAdd,f x.toAdd)) := by
  letI := graphMetric f
  letI := (graphMetric f).toUniformSpace.toTopologicalSpace
  let e := fun x : Multiplicative ℝ => (x.toAdd,f x.toAdd)
  refine ⟨isInducing_iff_nhds.mpr fun x => ?_,fun x y equal => congrArg Prod.fst equal⟩
  refine Metric.nhds_basis_ball.ext (Metric.nhds_basis_ball.comap e) ?_ ?_
  · intro r positive
    refine ⟨r/2,half_pos positive,fun y hit => ?_⟩
    change dist (y.toAdd,f y.toAdd) (x.toAdd,f x.toAdd) < r/2 at hit
    rw [Prod.dist_eq,max_lt_iff,dist_comm,dist_comm (f y.toAdd),Real.dist_eq,Real.dist_eq] at hit
    exact (graphDistance f y.toAdd x.toAdd).trans_lt (by linarith [hit.1,hit.2])
  intro r positive
  refine ⟨r,positive,fun y hit => ?_⟩
  have small := (graphDistance f y.toAdd x.toAdd).symm.trans_lt (Metric.mem_ball.mp hit)
  change dist (y.toAdd,f y.toAdd) (x.toAdd,f x.toAdd) < r
  rw [Prod.dist_eq,max_lt_iff,dist_comm,dist_comm (f y.toAdd),Real.dist_eq,Real.dist_eq]
  constructor <;> linarith [abs_nonneg (x.toAdd-y.toAdd),abs_nonneg (f x.toAdd - f y.toAdd)]
abbrev GraphLengthTopologyIsInducedFromPlane := problem_12_2_129_graph -- 280:62-64

theorem problem_12_2_129 (f : ℝ →+ ℝ) (fixed : f 1 = 1) :
    @closure (Multiplicative ℝ) (graphMetric f).toUniformSpace.toTopologicalSpace
      (range fun r : ℚ => Multiplicative.ofAdd (r : ℝ)) =
      {x | f x.toAdd = x.toAdd} := by
  letI := (graphMetric f).toUniformSpace.toTopologicalSpace
  let rational (r : ℚ) := Multiplicative.ofAdd (r : ℝ)
  let e := fun x : Multiplicative ℝ => (x.toAdd,f x.toAdd)
  have agrees (r : ℚ) : f r = (r : ℝ) := by simpa [fixed] using p272_l52 f r 1
  rw [(problem_12_2_129_graph f).closure_eq_preimage_closure_image]
  apply Subset.antisymm
  · intro x member
    exact closure_minimal (show e '' range rational ⊆ {p : ℝ × ℝ | p.2 = p.1} by
      rintro _ ⟨_,⟨r,rfl⟩,rfl⟩; exact agrees r) (isClosed_eq continuous_snd continuous_fst) member
  intro x hit
  change (x.toAdd,f x.toAdd) ∈ closure (e '' range rational)
  rw [show f x.toAdd = x.toAdd from hit]
  apply (continuous_id.prodMk continuous_id : Continuous (fun y : ℝ => (y,y))).closure_preimage_subset
  apply closure_mono _ (Rat.denseRange_cast x.toAdd)
  rintro _ ⟨r,rfl⟩
  exact ⟨rational r,mem_range_self r,Prod.ext rfl (agrees r)⟩
abbrev GraphMetricRationalClosureIsFixedLocus := problem_12_2_129 -- 280:62-64

theorem problem_12_2_129_note (f : ℝ →+ ℝ) (fixed : f 1 = 1) (irregular : ¬ Continuous f) :
    @SeparableSpace (Multiplicative ℝ) (graphMetric f).toUniformSpace.toTopologicalSpace ∧
    ¬ @Dense (Multiplicative ℝ) (graphMetric f).toUniformSpace.toTopologicalSpace
      (range fun r : ℚ => Multiplicative.ofAdd (r : ℝ)) := by
  letI := (graphMetric f).toUniformSpace.toTopologicalSpace
  refine ⟨(problem_12_2_129_graph f).separableSpace,fun dense => irregular ((p273_l07 f).mpr ?_)⟩
  intro x
  have member := dense (Multiplicative.ofAdd x)
  rw [problem_12_2_129 f fixed] at member
  rw [fixed,mul_one]
  exact member
abbrev GraphMetricSeparableWithoutDenseRationals := problem_12_2_129_note -- 280:63-64

end Wilansky.TopologyForAnalysis.Chapter12
