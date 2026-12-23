import Tao.Analysis2.Chapter04.ComplexReciprocal
import Tao.Analysis2.Chapter01.FiniteConvergence

/-! Lemma 4.6.13 and Exercise 4.6.9 (PDF 99, 101).
The exact Euclidean distance in two real coordinates identifies
the metric. Apply the coordinate convergence theorem of Chapter 1. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Complex Chapter01 Filter Topology

def p099_l29 (z w : ℂ) := ‖z-w‖

abbrev complexDistance := p099_l29

def complexCoordinates (z : ℂ) : Coordinates 2 := ![z.re,z.im]

theorem p099_l37 (z w : ℂ) :
    complexDistance z w = euclideanDistance (complexCoordinates z) (complexCoordinates w) := by
  simp [complexDistance,p099_l29,definition_4_6_10,euclideanDistance,complexCoordinates,
    Fin.sum_univ_two]

abbrev ComplexEuclideanDistance := p099_l37

theorem complexCoordinatesBijective : Function.Bijective complexCoordinates := by
  constructor
  · intro z w h
    exact Complex.ext (congrFun h 0) (congrFun h 1)
  · intro v
    refine ⟨complexPair (v 0) (v 1),?_⟩
    funext i
    fin_cases i <;> rfl

theorem lemma_4_6_13_metric : MetricLaws complexDistance := by
  rw [show complexDistance = fun z w => euclideanDistance (complexCoordinates z)
    (complexCoordinates w) from funext fun z => funext (p099_l37 z)]
  exact pullbackLaws (example_1_1_6 2) _ complexCoordinatesBijective.1

abbrev ComplexMetricLaws := lemma_4_6_13_metric

theorem lemma_4_6_13 (u : ℕ → ℂ) (z : ℂ) :
    ConvergesIn complexDistance 1 u z ↔
      RealConvergence 1 (fun n => (u n).re) z.re ∧ RealConvergence 1 (fun n => (u n).im) z.im := by
  have he : ConvergesIn complexDistance 1 u z ↔
      ConvergesIn euclideanDistance 1 (complexCoordinates ∘ u) (complexCoordinates z) := by
    simp only [ConvergesIn,definition_1_1_14,p099_l37,Function.comp_apply]
  obtain ⟨h₁,h₂,h₃⟩ := proposition_1_1_18 1 (complexCoordinates ∘ u) (complexCoordinates z)
  rw [he,h₁,h₂,h₃,Fin.forall_fin_two]
  rfl

abbrev ComplexConvergenceByParts := lemma_4_6_13

theorem complexLimitByParts (u : ℕ → ℂ) (z : ℂ) :
    Tendsto u atTop (𝓝 z) ↔ Tendsto (fun n => (u n).re) atTop (𝓝 z.re) ∧
      Tendsto (fun n => (u n).im) atTop (𝓝 z.im) := by
  have h := lemma_4_6_13 u z
  rw [show complexDistance = dist from funext fun _ => funext fun _ => (dist_eq_norm ..).symm,
    convergenceBridge,realConvergence_iff,realConvergence_iff] at h
  exact h

abbrev exercise_4_6_9 := And.intro lemma_4_6_13_metric lemma_4_6_13
abbrev VerifyComplexConvergence := exercise_4_6_9

theorem p099_l44 : CompleteSpace ℂ ∧ ConnectedSpace ℂ ∧ ¬CompactSpace ℂ := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  refine ⟨(completeSpace_congr Complex.isUniformEmbedding_equivRealProd).mpr inferInstance,
    e.symm.surjective.connectedSpace e.symm.continuous,fun h => ?_⟩
  haveI : CompactSpace (ℝ × ℝ) := e.compactSpace
  haveI : CompactSpace ℝ := Function.Surjective.compactSpace
    (f := Prod.fst (β := ℝ)) continuous_fst (fun x => ⟨(x,0),rfl⟩)
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ)) inferInstance

abbrev ComplexPlaneProperties := p099_l44

end

end Tao.Analysis2.Chapter04
