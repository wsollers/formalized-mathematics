import Laures.ABasicCourseInTopology.Chapter09.SphereTangents
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Orientation

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Chapter05 Module Submodule Set Topology NormedSpace
open scoped Manifold InnerProductSpace

variable {n k : ℕ}

def p198_l04 (reference plane : Planes ℝ n k) (transverse : Disjoint plane.val reference.valᗮ) :
    plane.val ≃ₗ[ℝ] reference.val := by
  let restrictProjection := reference.val.orthogonalProjectionOnto.toLinearMap.comp plane.val.subtype
  refine LinearMap.linearEquivOfInjective restrictProjection ?_ (plane.property.trans reference.property.symm)
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro vector kernel
  have normal : vector.val ∈ reference.valᗮ :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mp (show restrictProjection vector = 0 from kernel)
  exact Subtype.ext (Submodule.disjoint_def.mp transverse vector.val vector.property normal)
abbrev ProjectionBetweenTransversePlanes := @p198_l04

-- Nontransversality has a unit-vector witness in the intersection.
theorem p198_l04_open (reference : Planes ℝ n k) :
    IsOpen {plane : Planes ℝ n k | Disjoint plane.val reference.valᗮ} := by
  let sphere := Metric.sphere (0 : Coord ℝ n) 1
  letI : CompactSpace ↥sphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Coord ℝ n) 1)
  letI := compactFrames (K := ℝ) (n := n) (k := k)
  letI := exercise_5_2_91_grassmann (K := ℝ) (n := n) (k := k)
  let read (pair : Frame ℝ n k × ↥sphere) := frameSpan pair.1
  let vector (pair : Frame ℝ n k × ↥sphere) := pair.2.val
  have continuousVector : Continuous vector := continuous_snd.subtype_val
  have continuousProjection : Continuous (fun pair => Chapter05.projection (read pair) (vector pair)) := by
    have formula (frame : Frame ℝ n k) (x : Coord ℝ n) :
        Chapter05.projection (frameSpan frame) x = ∑ i, ⟪frame.val i,x⟫_ℝ • frame.val i := by
      have frameExpansion := congrArg (frameSpan frame).val.subtype
        ((frameBasis frame).orthogonalProjectionOnto_apply_eq_sum x)
      simpa [Chapter05.projection,map_sum] using frameExpansion
    simp only [read,formula]
    refine continuous_finsetSum _ fun index _ => ?_
    have column : Continuous (fun pair : Frame ℝ n k × ↥sphere => pair.1.val index) :=
      (continuous_apply index).comp continuous_fst.subtype_val
    exact (column.inner (𝕜 := ℝ) continuousVector).smul column
  let witnesses := {pair | Chapter05.projection (read pair) (vector pair) = vector pair ∧
    vector pair ∈ reference.valᗮ}
  have closed : IsClosed witnesses := (isClosed_eq continuousProjection continuousVector).inter
    (reference.val.isClosed_orthogonal.preimage continuousVector)
  have complement : {plane : Planes ℝ n k | Disjoint plane.val reference.valᗮ}ᶜ =
      read '' witnesses := by
    ext plane
    constructor
    · intro failure
      change ¬ Disjoint plane.val reference.valᗮ at failure
      rw [Submodule.disjoint_def] at failure
      push_neg at failure
      obtain ⟨x,inPlane,normal,nonzero⟩ := failure
      obtain ⟨frame,rfl⟩ := p100_l32 plane
      let unit : ↥sphere := ⟨normalize x,mem_sphere_zero_iff_norm.mpr (norm_normalize nonzero)⟩
      exact ⟨(frame,unit),⟨(frameSpan frame).val.starProjection_eq_self_iff.mpr
        ((frameSpan frame).val.smul_mem ‖x‖⁻¹ inPlane),(reference.valᗮ).smul_mem ‖x‖⁻¹ normal⟩,rfl⟩
    · rintro ⟨pair,⟨fixed,normal⟩,rfl⟩ transverse
      have zero := Submodule.disjoint_def.mp transverse (vector pair)
        ((read pair).val.starProjection_eq_self_iff.mp fixed) normal
      have unit : ‖vector pair‖ = 1 := mem_sphere_zero_iff_norm.mp pair.2.property
      have nonzero : vector pair ≠ 0 := norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)
      exact nonzero zero
  rw [← isClosed_compl_iff,complement]
  exact (p101_l04.continuous.comp continuous_fst).isClosedMap _ closed
abbrev TransversePlanePatchOpen := @p198_l04_open

def p198_l10 (reference plane : Planes ℝ n k) (transverse : Disjoint plane.val reference.valᗮ)
    (basis : Basis (Fin k) ℝ reference.val) : Basis (Fin k) ℝ plane.val :=
  basis.map (ProjectionBetweenTransversePlanes reference plane transverse).symm
abbrev TransportPlaneBasis := @p198_l10

theorem example_9_4_2_manifold {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (model : ModelWithCorners ℝ E H) [IsManifold model 1 M] :
    VectorBundle ℝ E (TangentSpace model : M → Type _) := by infer_instance
abbrev ManifoldTangentVectorBundle := @example_9_4_2_manifold

theorem p204_l33_counterexample : Subsingleton (Planes ℝ 1 1) := by
  have top (plane : Planes ℝ 1 1) : plane.val = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [plane.property]; simp [Coord])
  exact ⟨fun left right => Subtype.ext ((top left).trans (top right).symm)⟩
abbrev LineGrassmannianOfLineIsPoint := p204_l33_counterexample

def p205_l10_vector {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    Orientation ℝ V (Fin (finrank ℝ V)) :=
  (Module.finBasis ℝ V).orientation
abbrev OrientFiniteRealSpace := @p205_l10_vector

def p205_l11 {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    V ≃ₗ[K] Module.Dual K V :=
  (Module.finBasis K V).toDualEquiv
abbrev NoncanonicalVectorSpaceDuality := @p205_l11

theorem p205_l04 {K : Type*} [RCLike K] {V : Unit → Type*} [∀ u, AddCommGroup (V u)]
    [∀ u, Module K (V u)] [TopologicalSpace (Σ u, V u)] (bundle : FixedRankVectorBundle V K k) :
    ∃ frame : FrameField V K k, FrameChart V frame univ := by
  obtain ⟨region,_,inside,frame,chart⟩ := bundle.2 ()
  have whole : region = univ := eq_univ_of_forall fun ⟨⟩ => inside
  exact ⟨frame,whole ▸ chart⟩
abbrev LinearChartOverPoint := @p205_l04

theorem p205_l16 {B : Type*} [TopologicalSpace B] [DiscreteTopology B] (rank : B → ℕ) :
    VariableRankLocalProducts (fun base => Rn (rank base)) ℝ ∧
      ∀ base, finrank ℝ (Rn (rank base)) = rank base := by
  let V (base : B) := Rn (rank base)
  refine ⟨⟨continuous_sigma fun _ => continuous_const,fun center => ?_⟩,fun _ => by simp [Rn]⟩
  let axes (base : ↥({center} : Set B)) : V base.val ≃ₗ[ℝ] V center := by
    obtain ⟨base,same⟩ := base
    change base = center at same
    subst base
    exact LinearEquiv.refl ℝ _
  refine ⟨{center},isOpen_discrete _,rfl,axes,?_,?_⟩
  · apply (IsEmbedding.sigmaMk (σ := V) (i := center)).isInducing.continuous_iff.mpr
    refine continuous_subtype_val.congr ?_
    rintro ⟨⟨base,vector⟩,(same : base = center)⟩
    subst base
    rfl
  · refine ((continuous_sigmaMk (σ := V) (i := center)).comp continuous_snd).congr ?_
    rintro ⟨⟨base,(same : base = center)⟩,vector⟩
    subst base
    rfl
abbrev ArbitraryRanksOnDiscreteSummands := @p205_l16

end Laures.ABasicCourseInTopology.Chapter09
