import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Hausdorff

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.Chapter05

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]

abbrev p118_l37 (S : Set M) := IsProperMap (Subtype.val : S → M)
abbrev ProperInclusion := @p118_l37

theorem proposition_5_5 (S : Set M) : p118_l37 S ↔ IsClosed S := by
  constructor
  · intro h
    have hc := h.isClosedMap Set.univ isClosed_univ
    simpa only [Set.image_univ, Subtype.range_coe] using hc
  · intro h
    exact h.isProperMap_subtypeVal
abbrev ProperInclusionIffClosed := @proposition_5_5

theorem corollary_5_6 [T2Space M] {S : Set M} (h : IsCompact S) : p118_l37 S :=
  (proposition_5_5 S).mpr h.isClosed
abbrev CompactProperInclusion := @corollary_5_6

theorem theorem_5_27 {F : M → N} {i : P → M} (hF : ContMDiff I J ∞ F) (hi : ContMDiff K I ∞ i) :
    ContMDiff K J ∞ (fun x => F (i x)) := hF.comp hi
abbrev RestrictSmoothDomain := @theorem_5_27

end Lee.IntroductionToSmoothManifolds.Chapter05
