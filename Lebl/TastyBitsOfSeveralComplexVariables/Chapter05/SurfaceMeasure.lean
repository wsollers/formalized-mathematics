import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.GraphFrame
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Hardy
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Transport
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Surface measure for the Hardy space

On p. 165 Lebl takes ordinary surface measure on the smooth compact
boundary. Define it in Euclidean coordinates, using
Hausdorff measure normalized to agree with Lebesgue measure on every
flat hyperplane. This avoids a choice of charts in the definition.

Propositions 2.2.6 and 2.2.9 supply local graphs. A Lipschitz bound on
the graph gives a finite upper bound locally. A Lipschitz bound on its
projection gives positive area to every relative neighborhood.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.BoundaryArea
open Chapter01 Chapter02 Graph MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff
variable {n : ℕ} {U W : Set (E n)} {x : E n}

abbrev dim (n : ℕ) := Module.finrank ℝ (Graph.H n)

lemma dim_eq (n : ℕ) : dim n = 2*n - 1 := by
  simp [dim, Graph.H]

def factor (n : ℕ) : ℝ≥0 :=
  Measure.addHaarScalarFactor (volume : Measure (Graph.H n)) μH[dim n]

def euclideanArea (n : ℕ) : Measure (E n) :=
  factor n • μH[dim n]

-- Fix the scalar in Euclidean coordinates. The metric on the product
-- coordinate space used for Hardy traces would give a different area.
lemma flat_area {e : Graph.H n → E n} (isometry : Isometry e) (D : Set (Graph.H n)) :
    euclideanArea n (e '' D) = volume D := by
  rw [euclideanArea, Measure.smul_apply, isometry.hausdorffMeasure_image (Or.inl (by positivity))]
  exact congrArg (fun μ : Measure (Graph.H n) => μ D)
    (Measure.isAddLeftInvariant_eq_smul (volume : Measure (Graph.H n)) μH[dim n]).symm

def graph (C : Chart n) (y : Graph.H n) := position C (y, 0)
def project (C : Chart n) (x : E n) := (C.frame.symm x).1

lemma project_graph (C : Chart n) (y : Graph.H n) : project C (graph C y) = y := by
  simp [project, graph, position]

lemma continuous_graph (C : Chart n) : Continuous (graph C) :=
  (position_smooth C).continuous.comp (continuous_id.prodMk continuous_const)

-- Strictly negative height means interior and strictly positive height
-- precludes membership in the closure. Hence boundary height is zero.
lemma frontier_graph (C : Chart n) (o : IsOpen U) (v : IsOpen W) (fit : fits C U W)
    (inside : x ∈ W) (boundary : x ∈ frontier U) : graph C (project C x) = x := by
  have zero : (flatten C x).2 = 0 := by
    have c : Continuous (fun z => (flatten C z).2) := by
      unfold flatten
      have := C.smooth.continuous
      fun_prop
    apply le_antisymm
    · by_contra! h
      obtain ⟨z, hz, mem⟩ := mem_closure_iff_nhds.mp boundary.1 _
        (inter_mem (v.mem_nhds inside) (c.continuousAt.preimage_mem_nhds (lt_mem_nhds h)))
      exact (not_lt_of_ge (le_of_lt (show 0 < (flatten C z).2 from hz.2))) ((fit z hz.1).mp mem)
    exact not_lt.mp (fun h => boundary.2 (o.interior_eq.symm ▸ (fit _ inside).mpr h))
  apply C.frame.symm.injective
  have eq : (C.frame.symm x).2 = C.height (C.frame.symm x).1 := sub_eq_zero.mp zero
  simp [project, graph, position, ← eq]

-- Conversely, approach the zero height from inside the subgraph.
lemma graph_frontier (C : Chart n) (v : IsOpen W) (fit : fits C U W) {y : Graph.H n}
    (inside : graph C y ∈ W) : graph C y ∈ frontier U := by
  have outside : graph C y ∉ U := fun h => by
    have lt := (fit _ inside).mp h
    simp [flatten, graph, position] at lt
  refine ⟨?_, fun h => outside (interior_subset h)⟩
  have c : Continuous (fun t : ℝ => position C (y, t)) :=
    (position_smooth C).continuous.comp (continuous_const.prodMk continuous_id)
  have lim : Tendsto (fun t : ℝ => position C (y, t)) (𝓝[<] 0) (𝓝 (graph C y)) :=
    c.continuousWithinAt
  exact mem_closure_of_tendsto lim (by
    filter_upwards [lim.eventually (v.mem_nhds inside), self_mem_nhdsWithin]
      with t ht neg
    exact (fit _ ht).mpr (by simpa [flatten, position] using (show t < 0 from neg)))

lemma chart_at (o : IsOpen U) (boundary : GraphBoundary U) (hx : x ∈ frontier U) :
    ∃ (W : Set (E n)) (C : Chart n), IsOpen W ∧ x ∈ W ∧ fits C U W := by
  obtain ⟨W, v, inside, _, _, chart, fit⟩ := local_chart o boundary hx.1 isOpen_univ (subset_univ _)
  cases chart with
  | none => exact False.elim (hx.2 (o.interior_eq.symm ▸ fit inside))
  | some C => exact ⟨W, C, v, inside, fit⟩

lemma projection_lipschitz (C : Chart n) :
    ∃ K : ℝ≥0, LipschitzWith K (project C) :=
  ⟨_, ((ContinuousLinearMap.fst ℝ (Graph.H n) ℝ).comp C.frame.symm.toContinuousLinearMap).lipschitz⟩

-- The closed unit ball in the projected coordinates is compact.
-- Only a neighborhood of the boundary point needs to lie on its graph.
lemma finite_boundary_area (o : IsOpen U) (boundary : GraphBoundary U) (compact : IsCompact (frontier U)) :
    μH[dim n] (frontier U) < ⊤ := by
  apply compact.measure_lt_top_of_nhdsWithin
  intro x hx
  obtain ⟨W, C, v, inside, fit⟩ := chart_at o boundary hx
  obtain ⟨_, lip⟩ := projection_lipschitz C
  let D := closedBall (project C x) 1
  have graphSmooth : ContDiff ℝ 1 (graph C) :=
    (position_smooth C).comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨K, bound⟩ := graphSmooth.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (project C x) 1) (isCompact_closedBall _ _)
  refine ⟨graph C '' D, ?_, ?_⟩
  · have near : project C ⁻¹' D ∈ 𝓝 x := lip.continuous.continuousAt.preimage_mem_nhds
      (closedBall_mem_nhds _ one_pos)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (v.mem_nhds inside),
      mem_nhdsWithin_of_mem_nhds near] with z hz hW hD
    exact ⟨_, hD, frontier_graph C o v fit hW hz⟩
  · apply lt_of_le_of_lt (bound.hausdorffMeasure_image_le (by positivity))
    rw [ENNReal.rpow_natCast]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
      (isCompact_closedBall _ _).measure_lt_top

-- The projection contains a whole neighborhood in the model hyperplane.
-- A set of zero Hausdorff measure could not have such a projection.
lemma positive_neighborhood_area (o : IsOpen U) (boundary : GraphBoundary U) {S : Set (E n)}
    (hx : x ∈ frontier U) (near : S ∈ 𝓝[frontier U] x) : 0 < μH[dim n] S := by
  obtain ⟨W, C, v, inside, fit⟩ := chart_at o boundary hx
  obtain ⟨K, lip⟩ := projection_lipschitz C
  have eq := frontier_graph C o v fit inside hx
  obtain ⟨V, good, sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp near
  have large : project C '' S ∈ 𝓝 (project C x) := by
    have nh : V ∩ W ∈ 𝓝 (graph C (project C x)) := by
      rw [eq]; exact inter_mem good (v.mem_nhds inside)
    filter_upwards [(continuous_graph C).continuousAt.preimage_mem_nhds nh] with y hy
    exact ⟨graph C y, sub ⟨hy.1, graph_frontier C v fit hy.2⟩, project_graph C y⟩
  have pos : 0 < μH[dim n] (project C '' S) := by
    obtain ⟨V, subV, opened, nonempty⟩ := _root_.mem_nhds_iff.mp large
    exact lt_of_lt_of_le (opened.measure_pos (μ := μH[dim n]) ⟨_, nonempty⟩) (measure_mono subV)
  exact (ENNReal.mul_pos_iff.mp (pos.trans_le
    (lip.hausdorffMeasure_image_le (by positivity) S))).2

def domain (D : Set (Space n)) := (euclid n).symm ⁻¹' D

lemma frontier_domain (D : Set (Space n)) :
    euclid n '' frontier D = frontier (domain D) :=
  (congrFun (euclid n).symm.toHomeomorph.image_symm (frontier D)).trans
    ((euclid n).symm.toHomeomorph.preimage_frontier D)

-- Pull the defining function back under the coordinate equivalence and
-- keep both signs in the definition of smooth boundary from §2.2.
lemma smooth_domain {D : Set (Space n)} (smooth : Chapter02.SmoothBoundary D) :
    Chapter02.SmoothBoundary (domain D) := by
  let e := (euclid n).symm
  have hypersurface : definition_2_2_1 (⊤ : ℕ∞) (frontier D) :=
    fun p hp => (smooth.2 p hp).imp fun _ h => h.1
  have transport := proposition_2_2_6 isOpen_univ isOpen_univ
    (e.symm.contDiff.restrict_scalars ℝ).contDiffOn (e.contDiff.restrict_scalars ℝ).contDiffOn
    (mapsTo_univ _ _) (mapsTo_univ _ _) (fun z _ => e.apply_symm_apply z)
    (fun z _ => e.symm_apply_apply z) (subset_univ _) hypersurface
  refine ⟨smooth.1.preimage e.continuous, ?_⟩
  intro z hz
  have side : e z ∈ frontier D := by
    change z ∈ e.toHomeomorph ⁻¹' frontier D
    rw [Homeomorph.preimage_frontier]
    exact hz
  obtain ⟨r, hr⟩ := smooth.2 _ side
  have pull := ((transport.2 _ side).2 r hr.1).1
  have edge : e.symm '' frontier D = frontier (domain D) := frontier_domain D
  rw [e.symm_apply_apply, edge] at pull
  refine ⟨r ∘ e, pull, ?_⟩
  change ∀ᶠ y in 𝓝 z, (y ∈ e ⁻¹' D ↔ _ ) ∧
    (y ∉ closure (e.toHomeomorph ⁻¹' D) ↔ 0 < (r ∘ e) y)
  rw [← e.toHomeomorph.preimage_closure]
  exact e.continuous.continuousAt.eventually hr.2

def includeSurface (D : Set (Space n)) (p : Surface D) : E n := euclid n p.val

lemma embedding (D : Set (Space n)) : MeasurableEmbedding (includeSurface D) :=
  (euclid n).toHomeomorph.measurableEmbedding.comp
    (MeasurableEmbedding.subtype_coe isClosed_frontier.measurableSet)

lemma entire (D : Set (Space n)) :
    includeSurface D '' univ = frontier (domain D) := by
  rw [← frontier_domain]
  change ((euclid n) ∘ Subtype.val) '' univ = _
  rw [Set.image_comp, image_univ, Subtype.range_coe]

lemma relative {D : Set (Space n)} {S : Set (Surface D)} (op : IsOpen S)
    {p : Surface D} (hp : p ∈ S) :
    includeSurface D '' S ∈ 𝓝[frontier (domain D)] (includeSurface D p) := by
  obtain ⟨V, v, e⟩ := isOpen_induced_iff.mp op
  have h : p.val ∈ V := by change p ∈ Subtype.val ⁻¹' V; rwa [e]
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨euclid n '' V, ((euclid n).isOpenMap _ v).mem_nhds ⟨p.val, h, rfl⟩, ?_⟩
  rintro _ ⟨⟨x, hx, rfl⟩, onBoundary⟩
  rw [← frontier_domain, (euclid n).injective.mem_set_image] at onBoundary
  exact ⟨⟨x, onBoundary⟩, by rw [← e]; exact hx, rfl⟩

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.BoundaryArea

namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Chapter01 MeasureTheory Set BoundaryArea
open scoped ENNReal
variable {n : ℕ} {U : Set (Space n)}

/-- Surface measure on the boundary subtype used by the Hardy space.
The metric used to compute area is the Euclidean metric on ℂⁿ. -/
def smoothSurfaceMeasure (U : Set (Space n)) : Measure (Surface U) :=
  (euclideanArea n).comap (includeSurface U)

/-- Lebl, p. 165, lines 17–19. Ordinary surface measure is finite and
has full support on a smooth compact boundary. -/
theorem p165_l18_area (smooth : Chapter02.SmoothBoundary U)
    (compact : IsCompact (frontier U)) :
    IsFiniteMeasure (smoothSurfaceMeasure U) ∧
    (smoothSurfaceMeasure U).IsOpenPosMeasure := by
  have euclidean := smooth_domain smooth
  have graphBoundary : GraphBoundary (domain U) := by
    by_cases hn : n = 0
    · subst n
      intro z hz
      obtain ⟨ρ, ⟨_, V, near, _, _, regular⟩, _⟩ := euclidean.2 z hz
      apply False.elim
      apply (regular z (mem_of_mem_nhds near)).1
      apply ContinuousLinearMap.ext
      intro v
      rw [Subsingleton.elim v 0, map_zero, map_zero]
    letI : NeZero n := ⟨hn⟩
    exact Graph.graph_of_smooth euclidean
  have compactImage : IsCompact (frontier (domain U)) := by
    rw [← frontier_domain]
    exact compact.image (euclid n).continuous
  constructor
  · constructor
    rw [smoothSurfaceMeasure, (embedding U).comap_apply, entire, euclideanArea,
      Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top
      (finite_boundary_area euclidean.1 graphBoundary compactImage)
  constructor
  rintro S op ⟨p, hp⟩
  have edge : includeSurface U p ∈ frontier (domain U) := by
    rw [← frontier_domain]
    exact ⟨_, p.property, rfl⟩
  have pos := positive_neighborhood_area euclidean.1 graphBoundary edge (relative op hp)
  rw [smoothSurfaceMeasure, (embedding U).comap_apply, euclideanArea, Measure.smul_apply,
    ENNReal.smul_def, smul_eq_mul]
  have factorPos : 0 < factor n := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  exact mul_ne_zero (ENNReal.coe_ne_zero.mpr factorPos.ne') pos.ne'

abbrev FiniteFullSupportSurfaceMeasure := @p165_l18_area

lemma bounded_surface_measure (smooth : Chapter02.SmoothBoundary U)
    (bounded : Bornology.IsBounded U) :
    IsFiniteMeasure (smoothSurfaceMeasure U) ∧ (smoothSurfaceMeasure U).IsOpenPosMeasure :=
  p165_l18_area smooth (bounded.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure)

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
