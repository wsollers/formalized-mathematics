import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Selection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Equicontinuity

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06
open Set Metric Filter Topology
open scoped Real

/-- The point at angle θ on the unit circle. -/
def unitPhase (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

lemma unitPhase_norm (θ : ℝ) : ‖unitPhase θ‖ = 1 := by
  simp [unitPhase]

/-- The wave in Exercise 6.1.13 with a real phase parameter. -/
def rotatingWave (θ : ℝ) (t : Icc (0 : ℝ) 1) : ℂ :=
  unitPhase (2 * π * t.val + θ)

lemma rotatingWave_factor (θ : ℝ) (t : Icc (0 : ℝ) 1) :
    rotatingWave θ t = unitPhase (2 * π * t.val) * unitPhase θ := by
  rw [rotatingWave, unitPhase, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

/-- Supplied solution of Exercise 6.1.13(a), p. 153. Multiplication by
a phase preserves both the norm and the distance between any two values.
Thus the modulus of continuity of the original wave works for every n. -/
theorem exercise_6_1_13_a :
    UniformEquicontinuous (fun n : ℕ => rotatingWave (n+1 : ℕ)) ∧
    JointBound (fun n : ℕ => rotatingWave (n+1 : ℕ)) := by
  constructor
  · let base (t : Icc (0 : ℝ) 1) := unitPhase (2 * π * t.val)
    have continuous : Continuous base := by
      unfold base unitPhase
      fun_prop
    have uniform := CompactSpace.uniformContinuous_of_continuous continuous
    apply Metric.uniformEquicontinuous_iff.mpr
    intro ε positive
    obtain ⟨δ, radius, close⟩ := Metric.uniformContinuous_iff.mp uniform ε positive
    refine ⟨δ, radius, fun x y near n => ?_⟩
    rw [dist_eq_norm, rotatingWave_factor, rotatingWave_factor, ← sub_mul, norm_mul,
      unitPhase_norm, mul_one]
    exact (dist_eq_norm (base x) (base y)) ▸ close near
  · refine ⟨1, fun n x => ?_⟩
    exact (unitPhase_norm _).le
abbrev RotatingWaveBounds := exercise_6_1_13_a

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06
