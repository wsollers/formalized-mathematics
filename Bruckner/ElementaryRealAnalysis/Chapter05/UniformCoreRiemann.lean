import Bruckner.ElementaryRealAnalysis.Chapter05.UniformCore
import Mathlib.Analysis.BoxIntegral.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! §5.6, the forward reference to integration. The one-coordinate box
uses ordinary Riemann parameters: a constant mesh control and closed-piece
tags. Its volume factor reduces to length, not a point-dependent gauge. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter BoxIntegral
open scoped Topology

theorem p345_l11 {a b : ℝ} {f : ℝ → ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    let I : Box (Fin 1) := ⟨fun _ => a, fun _ => b, fun _ => hab⟩
    UniformContinuousOn f (Icc a b) ∧
      ∃ y : ℝ, Tendsto (fun π : TaggedPrepartition I =>
        ∑ J ∈ π.boxes, (J.upper 0 - J.lower 0) * f (π.tag J 0))
        (IntegrationParams.Riemann.toFilteriUnion I ⊤) (𝓝 y) := by
  intro I
  refine ⟨theorem_5_48 hf, ?_⟩
  have hproj : MapsTo (fun t : Fin 1 → ℝ => t 0) (Box.Icc I) (Icc a b) :=
    fun _ ht => ⟨ht.1 0, ht.2 0⟩
  have hc : ContinuousOn (fun t : Fin 1 → ℝ => f (t 0)) (Box.Icc I) :=
    hf.comp' (continuous_apply (0 : Fin 1)).continuousOn hproj
  have hi : BoxIntegral.Integrable I IntegrationParams.Riemann
      (fun t => f (t 0)) (BoxAdditiveMap.volume (E := ℝ)) :=
    BoxIntegral.integrable_of_continuousOn IntegrationParams.Riemann hc MeasureTheory.volume
  obtain ⟨y, hy⟩ := hi
  have hsum : integralSum (I := I) (fun t => f (t 0)) (BoxAdditiveMap.volume (E := ℝ)) =
      fun π : TaggedPrepartition I => ∑ J ∈ π.boxes, (J.upper 0 - J.lower 0) * f (π.tag J 0) := by
    funext π
    simp only [integralSum, BoxAdditiveMap.volume_apply, Fin.prod_univ_one, smul_eq_mul]
  refine ⟨y, ?_⟩
  rw [← hsum]
  exact hy

abbrev ContinuousIntervalMapsHaveConvergentRiemannSums := @p345_l11

end Bruckner.ElementaryRealAnalysis.Chapter05
