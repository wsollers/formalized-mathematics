import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.LinearAlgebra.Dimension.Finrank

noncomputable section
namespace Dieudonne.TreatiseOnAnalysis3.Chapter16
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]

/-- 16.9.1 · Smooth compatibility of group operations. -/
abbrev p070_l31 (A : Type*) [Group A] [TopologicalSpace A] [ChartedSpace H A] := LieGroup I ∞ A
abbrev RealLieGroup := @p070_l31

/-- 16.9.1 · Smooth group operations give smooth division. -/
theorem p070_l36 [LieGroup I ∞ G] : ContMDiff (I.prod I) I ∞ (fun p : G × G => p.1 * p.2⁻¹) :=
  (contMDiff_fst : ContMDiff (I.prod I) I ∞ (@Prod.fst G G)).mul
    (contMDiff_snd : ContMDiff (I.prod I) I ∞ (@Prod.snd G G)).inv
abbrev SmoothDivision := @p070_l36

/-- 16.9.1 · Left and right translations are smooth for every multiplier, including its inverse. -/
theorem p070_l40 [LieGroup I ∞ G] (a : G) : ContMDiff I I ∞ (fun x => a * x) ∧
    ContMDiff I I ∞ (fun x => x * a) := ⟨contMDiff_mul_left, contMDiff_mul_right⟩
abbrev SmoothTranslations := @p070_l40

/-- 16.9.1 · Inner automorphisms are smooth. -/
theorem p071_l05 [LieGroup I ∞ G] (a : G) : ContMDiff I I ∞ (fun x => (a * x) * a⁻¹) :=
  (SmoothTranslations I a⁻¹).2.comp (SmoothTranslations I a).1
abbrev SmoothConjugation := @p071_l05

/-- 16.9.2 · The additive group of a real normed space is a Lie group. -/
theorem p071_l08 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    LieAddGroup 𝓘(ℝ, V) ∞ V := by infer_instance
abbrev VectorSpaceLieGroup := @p071_l08

/-- 16.10.1 · The joint action map of a given left action is smooth. -/
abbrev p077_l20 {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    (J : ModelWithCorners ℝ F K) (A X : Type*) [Group A] [TopologicalSpace A] [ChartedSpace H A]
    [TopologicalSpace X] [ChartedSpace K X] [MulAction A X] := ContMDiffSMul I J ∞ A X
abbrev SmoothLeftAction := @p077_l20

/-- 16.11.8 · Underlying set of p-planes in a finite-dimensional space. -/
def p089_l30 (k V : Type*) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (p : ℕ) := {W : Submodule k V // Module.finrank k W = p}
abbrev GrassmannSet := @p089_l30

/-- 16.14.2 · The right action of a subgroup on its ambient group is free. -/
theorem p110_l08 (S : Subgroup G) (x : G) (s : S) (h : x * (s : G) = x) : s = 1 := by
  apply Subtype.ext
  exact mul_left_cancel (h.trans (mul_one x).symm)
abbrev SubgroupRightTranslationFree := @p110_l08

end Dieudonne.TreatiseOnAnalysis3.Chapter16
