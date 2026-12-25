import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.OpenBand
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
## A geometric obstruction to the closed-band reading, p. 224

For a nonempty compact band in dimension at least two, smoothness
of the upper bound on the entire projection prevents its frontier
from being a smooth embedded hypersurface. Over a horizontal maximum,
take the upper endpoint. The derivative of a putative frontier chart
would lose one horizontal direction. The graph bound forces the lost
direction to have zero vertical derivative as well.

This concerns the closed fibers and the smooth-boundary integral of
Appendix C. It leaves separate questions for piecewise smooth chains
and bounds smooth only over an open projection.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Function Filter
open scoped ContDiff Topology
variable {n : ℕ} {K : Set (R (n + 1))} {j : Fin (n + 1)}

namespace BandFrontier

def horizontal (j : Fin (n + 1)) : R (n + 1) →L[ℝ] R n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (j.succAbove i)

lemma graphBound (b : Band K j) {p} (hp : p ∈ K) : p j ≤ b.hi (horizontal j p) := by
  have h := (b.section_eq _ (mem_image_of_mem (projection j) hp) (p j)).mp
    (by simpa [fiber, projection, Fin.insertNth_self_removeNth] using hp)
  exact h.2

lemma highest (b : Band K j) (nonempty : K.Nonempty) (compact : IsCompact K) (i : Fin n) :
    ∃ p ∈ frontier K, p j = b.hi (horizontal j p) ∧
      ∀ q ∈ K, horizontal j q i ≤ horizontal j p i := by
  have hc : Continuous (projection j) := (horizontal j).continuous
  obtain ⟨y,hy,maximal⟩ := (compact.image hc).exists_isMaxOn (nonempty.image _)
    (continuous_apply i).continuousOn
  let p := fiber j y (b.hi y)
  have hp : p ∈ K := (b.section_eq _ hy _).mpr ⟨ends b hy,le_rfl⟩
  have eq : horizontal j p = y := Fin.removeNth_insertNth (α := fun _ => ℝ) j (b.hi y) y
  have vertical : p j = b.hi y := Fin.insertNth_apply_same _ _ _
  refine ⟨p, ⟨subset_closure hp, ?_⟩, by rw [eq, vertical], ?_⟩
  · intro inside
    have cont := (OpenBand.fiberDerivative (j := j) y (b.hi y)).continuousAt
    have pre : ∀ᶠ t in 𝓝[>] (b.hi y), fiber j y t ∈ K :=
      cont.continuousWithinAt.eventually (mem_interior_iff_mem_nhds.mp inside)
    obtain ⟨t,ht,gt⟩ := (pre.and self_mem_nhdsWithin).exists
    exact (not_le.mpr gt) ((b.section_eq y hy t).mp ht).2
  intro q hq
  rw [eq]
  exact maximal (mem_image_of_mem _ hq)

/-- At a point of the upper graph every tangent derivative's
vertical component is determined by its horizontal projection. -/
lemma fullProjection (b : Band K j) (closed : IsClosed K)
    (c : Patch (frontier K) n) {x} (hx : x ∈ source c) (inside : source c ∈ 𝓝 x)
    (edge : c.φ x j = b.hi (horizontal j (c.φ x))) :
    Surjective ((horizontal j).comp (fderiv ℝ c.φ x)) := by
  let D := fderiv ℝ c.φ x
  let H := (horizontal j).comp D
  let V : R (n + 1) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have dc : HasFDerivAt c.φ D x := ((c.smooth x hx).differentiableAt (by simp)).hasFDerivAt
  have target : ∀ y ∈ source c, c.φ y ∈ K :=
    fun y hy => closed.frontier_subset (c.into hy).1
  have proj (y) (hy : y ∈ source c) : (horizontal j ∘ c.φ) y ∈ projection j '' K :=
    mem_image_of_mem (projection j) (target y hy)
  have dh := ((b.smoothHi _ (proj x hx)).differentiableWithinAt
    (by simp)).hasFDerivWithinAt
  have diff := dh.comp_hasFDerivAt x ((horizontal j).hasFDerivAt.comp x dc)
    (eventually_of_mem inside proj)
  have extreme : IsLocalMax ((V ∘ c.φ) - (b.hi ∘ (horizontal j ∘ c.φ))) x := by
    filter_upwards [inside] with y hy
    change c.φ y j - b.hi (horizontal j (c.φ y)) ≤ c.φ x j - b.hi (horizontal j (c.φ x))
    rw [edge, sub_self]
    exact sub_nonpos.mpr (graphBound b (target y hy))
  have zero := extreme.hasFDerivAt_eq_zero ((V.hasFDerivAt.comp x dc).sub diff)
  let L := fderivWithin ℝ b.hi (projection j '' K) (horizontal j (c.φ x))
  have factor (v : R n) : D v j = L (H v) := by
    apply sub_eq_zero.mp
    exact congrArg (fun A : R n →L[ℝ] ℝ => A v) zero
  apply (LinearMap.injective_iff_surjective (f := H.toLinearMap)).mp
  intro u v h
  change H u = H v at h
  apply c.rank x hx
  funext m
  refine j.succAboveCases ?_ (fun i => ?_) m
  · exact (factor u).trans ((congrArg L h).trans (factor v).symm)
  exact congrFun h i

end BandFrontier

open BandFrontier in
/-- A compact nonempty closed band with smooth bounds over the whole
projection does not have a smooth embedded frontier in dimensions ≥ 2. -/
lemma noSmoothFrontier (positive : 0 < n) (b : Band K j)
    (nonempty : K.Nonempty) (compact : IsCompact K) : ¬ Embedded (frontier K) n := by
  let i : Fin n := ⟨0, positive⟩
  obtain ⟨p,hp,edge,maximum⟩ := highest b nonempty compact i
  rintro ⟨charts, noEdge⟩
  obtain ⟨c,hw⟩ := charts p hp
  let x := c.back p
  have hx : x ∈ source c := c.onto ⟨hp,hw⟩
  have eq : c.φ x = p := c.right ⟨hp,hw⟩
  have inside : source c ∈ 𝓝 x := by
    by_contra he
    have bad : p ∈ Boundary (frontier K) n := ⟨hp,c,hw,he⟩
    rw [noEdge] at bad
    exact bad
  have onto := fullProjection b compact.isClosed c hx inside (by rw [eq]; exact edge)
  let A : R n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have extreme : IsLocalMax (A ∘ (horizontal j ∘ c.φ)) x := by
    filter_upwards [inside] with y hy
    change horizontal j (c.φ y) i ≤ horizontal j (c.φ x) i
    rw [eq]
    exact maximum _ (compact.isClosed.frontier_subset (c.into hy).1)
  have dc := ((c.smooth x hx).differentiableAt (by simp)).hasFDerivAt
  have zero := extreme.hasFDerivAt_eq_zero
    (A.hasFDerivAt.comp x ((horizontal j).hasFDerivAt.comp x dc))
  obtain ⟨v,hv⟩ := onto (fun _ => 1)
  have impossible : A ((horizontal j).comp (fderiv ℝ c.φ x) v) = 0 :=
    congrArg (fun L : R n →L[ℝ] ℝ => L v) zero
  rw [hv] at impossible
  exact one_ne_zero impossible

/-- The boundary in the sense of Theorem C.6 would have to be
the actual frontier, so the band itself cannot be a full-dimensional
embedded manifold with boundary either. -/
theorem p224_l54_obstruction (positive : 0 < n) (b : Band K j)
    (nonempty : K.Nonempty) (compact : IsCompact K) :
    ¬ Embedded (frontier K) n ∧ ¬ EmbeddedWithBoundary K (n + 1) := by
  have obstruction := noSmoothFrontier positive b nonempty compact
  refine ⟨obstruction, fun charts => obstruction ?_⟩
  have same : frontier K = Boundary K (n + 1) := by
    rw [frontier, compact.isClosed.closure_eq]
    ext p
    by_cases hp : p ∈ K
    · obtain ⟨c,w⟩ := charts p hp
      have criterion := (p217_l08_corrected c (c.onto ⟨hp,w⟩)).1
      rw [c.right ⟨hp,w⟩] at criterion
      simp [hp, mem_interior_iff_mem_nhds, criterion]
    exact iff_of_false (fun h => hp h.1) (fun h => hp h.1)
  rw [same]
  exact p218_l03

abbrev ClosedBandFrontierObstruction := @p224_l54_obstruction

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
