import Wilansky.TopologyForAnalysis.Chapter08.OnePoint
import Wilansky.TopologyForAnalysis.Chapter03.ArithmeticExamples

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology Filter OnePoint Chapter02 Chapter03 Metric

abbrev RoundSphere (dimension : ℕ) :=
  ↥(sphere (0 : EuclideanSpace ℝ (Fin (dimension+1))) 1)

def problem_8_1_108 (n : ℕ+) :
    OnePoint (EuclideanSpace ℝ (Fin n.val)) ≃ₜ RoundSphere n.val :=
  onePointEquivSphereOfFinrankEq (by simp)
abbrev EuclideanOnePointSphere := problem_8_1_108

def spaceToBall {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (center : V) (radius : ℝ) (positive : 0 < radius) : V ≃ₜ ball center radius := by
  let chart : OpenPartialHomeomorph V V := OpenPartialHomeomorph.univBall center radius
  exact ((Homeomorph.Set.univ V).symm.trans
    (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source center radius).symm)).trans
    (chart.toHomeomorphSourceTarget.trans
      (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target center positive)))

def openSegmentLine : Ioo (0 : ℝ) 1 ≃ₜ ℝ := by
  rw [Real.Ioo_eq_ball]
  exact (spaceToBall _ _ (by norm_num)).symm

def example_8_1_3_interval : OnePoint (↥(Ioo (0 : ℝ) 1)) ≃ₜ RoundSphere 1 :=
  openSegmentLine.onePointCongr.trans (onePointEquivSphereOfFinrankEq (by simp))
abbrev OpenSegmentCompactifiesToCircle := example_8_1_3_interval

theorem example_8_1_3_discrete :
    ∃ curve : OnePoint ℕ → ℝ, IsEmbedding curve ∧ curve ∞ = 0 ∧
      ∀ n : ℕ, curve n = reciprocal n := by
  let curve : OnePoint ℕ → ℝ := fun p => p.elim 0 reciprocal
  have cont : Continuous curve := (continuous_iff_from_nat curve).mpr reciprocalLimit
  refine ⟨curve,(cont.isClosedEmbedding ?_).toIsEmbedding,rfl,fun _ => rfl⟩
  intro a b
  induction a using OnePoint.rec <;> induction b using OnePoint.rec
  · exact fun _ => rfl
  · exact fun equal => ((reciprocalPositive _).ne equal).elim
  · exact fun equal => ((reciprocalPositive _).ne' equal).elim
  · exact fun equal => congrArg OnePoint.some (reciprocalDecreases.injective equal)
abbrev CompactifiedNaturalsAsReciprocals := example_8_1_3_discrete

def problem_8_1_3 : OnePoint (↥(ball (0 : ℂ) 1)) ≃ₜ RoundSphere 2 :=
  (spaceToBall (0 : ℂ) 1 one_pos).symm.onePointCongr.trans
    (onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex]))
abbrev OpenComplexDiskCompactifiesToSphere := problem_8_1_3

def problem_8_1_105_a : OnePoint (ℝ × ℝ) ≃ₜ RoundSphere 2 :=
  onePointEquivSphereOfFinrankEq (by simp [Module.finrank_prod])
abbrev CompactifiedPlaneIsSphere := problem_8_1_105_a

def problem_8_1_105_b : (OnePoint ℝ × OnePoint ℝ) ≃ₜ (RoundSphere 1 × RoundSphere 1) :=
  let circle : OnePoint ℝ ≃ₜ RoundSphere 1 := onePointEquivSphereOfFinrankEq (by simp)
  circle.prodCongr circle
abbrev ProductOfCompactifiedLinesIsTorus := problem_8_1_105_b

end Wilansky.TopologyForAnalysis.Chapter08
