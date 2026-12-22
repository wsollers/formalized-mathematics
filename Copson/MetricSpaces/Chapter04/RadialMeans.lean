import Copson.MetricSpaces.Chapter04.WeightedProducts
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit

noncomputable section
open Metric Set Real Filter Topology
namespace Copson.MetricSpaces.Chapter04

abbrev disc := ball (0 : ℂ) 1
abbrev Radius := Ico (0 : ℝ) 1

instance : Nonempty Radius := ⟨⟨0, le_rfl, one_pos⟩⟩

def radial (f : ℂ → ℂ) (r : Radius) :=
  Real.sqrt (circleAverage (fun z => ‖f z‖ ^ 2) 0 r.val)

lemma radialNonneg (f : ℂ → ℂ) (r : Radius) : 0 ≤ radial f r := sqrt_nonneg _

lemma radialSquare (f : ℂ → ℂ) (r : Radius) :
    radial f r ^ 2 = circleAverage (fun z => ‖f z‖ ^ 2) 0 r.val :=
  Real.sq_sqrt (circleAverage_nonneg_of_nonneg fun _ _ => sq_nonneg _)

theorem exercise_4_11_integral (f : ℂ → ℂ) (r : Radius) :
    radial f r ^ 2 = (2 * π)⁻¹ * ∫ θ in -π..π, ‖f (circleMap 0 r.val θ)‖ ^ 2 := by
  let samples := fun θ => ‖f (circleMap 0 r.val θ)‖ ^ 2
  have periodic : Function.Periodic samples (2 * π) :=
    fun θ => by simp [samples, periodic_circleMap 0 r.val θ]
  have shifted := periodic.intervalIntegral_add_eq 0 (-π)
  rw [zero_add, show -π + 2 * π = π by ring] at shifted
  rw [radialSquare, circleAverage, smul_eq_mul]
  exact congrArg ((2 * π)⁻¹ * ·) shifted
abbrev NormalizedRadialIntegral := exercise_4_11_integral

lemma circleInDisc (r : Radius) : sphere (0 : ℂ) |r.val| ⊆ disc := by
  rw [abs_of_nonneg r.property.1]
  exact fun _ onCircle => (mem_sphere.mp onCircle).trans_lt r.property.2

private lemma averageScale (c : ℝ) (f : ℂ → ℝ) (r : Radius) :
    circleAverage (fun z => c * f z) 0 r.val = c * circleAverage f 0 r.val := by
  simp only [← smul_eq_mul, circleAverage_fun_smul]

lemma radialTriangle {f g : ℂ → ℂ} (left : ContinuousOn f disc) (right : ContinuousOn g disc)
    (r : Radius) : radial (f + g) r ≤ radial f r + radial g r := by
  have bound (a b : ℝ) (aboveA : radial f r < a) (aboveB : radial g r < b) :
      radial (f + g) r ≤ a + b := by
    have positiveA := (radialNonneg f r).trans_lt aboveA
    have positiveB := (radialNonneg g r).trans_lt aboveB
    have first := left.mono (circleInDisc r)
    have second := right.mono (circleInDisc r)
    have partF : ContinuousOn (fun z => ((a + b) * b) * ‖f z‖ ^ 2) (sphere 0 |r.val|) :=
      continuousOn_const.mul (first.norm.pow 2)
    have partG : ContinuousOn (fun z => ((a + b) * a) * ‖g z‖ ^ 2) (sphere 0 |r.val|) :=
      continuousOn_const.mul (second.norm.pow 2)
    have total : ContinuousOn (fun z => (a * b) * ‖(f + g) z‖ ^ 2) (sphere 0 |r.val|) :=
      continuousOn_const.mul ((first.add second).norm.pow 2)
    have estimate := circleAverage_mono total.circleIntegrable'
      (partF.add partG).circleIntegrable' (fun z _ => by
        simp only [Pi.add_apply]
        calc
          _ ≤ (a * b) * (‖f z‖ + ‖g z‖) ^ 2 := by
            gcongr; exact norm_add_le _ _
          _ ≤ _ := by nlinarith [sq_nonneg (b * ‖f z‖ - a * ‖g z‖)])
    rw [circleAverage_add partF.circleIntegrable' partG.circleIntegrable',
      averageScale _ _ r, averageScale _ _ r, averageScale _ _ r,
      ← radialSquare, ← radialSquare, ← radialSquare] at estimate
    apply (sq_le_sq₀ (radialNonneg _ _) (by positivity : 0 ≤ a + b)).mp
    apply (mul_le_mul_iff_right₀ (show 0 < a * b by positivity)).mp
    refine estimate.trans ?_
    calc
      _ ≤ (a + b) * b * a ^ 2 + (a + b) * a * b ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (radialNonneg _ _) aboveA.le _) (by positivity))
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (radialNonneg _ _) aboveB.le _) (by positivity))
      _ = _ := by ring
  by_contra! gap
  let δ := (radial (f + g) r - (radial f r + radial g r)) / 3
  have positive : 0 < δ := by unfold δ; linarith
  have estimate := bound _ _ (lt_add_of_pos_right _ positive) (lt_add_of_pos_right _ positive)
  unfold δ at estimate
  linarith

lemma radialSymmetry (f g : ℂ → ℂ) (r : Radius) : radial (f - g) r = radial (g - f) r := by
  unfold radial
  simp only [Pi.sub_apply, norm_sub_rev (f _) (g _)]

lemma radialUniformBound {f : ℂ → ℂ} (continuous : ContinuousOn f disc) (r : Radius)
    {bound : ℝ} (nonneg : 0 ≤ bound)
    (control : ∀ z ∈ sphere (0 : ℂ) |r.val|, ‖f z‖ ≤ bound) : radial f r ≤ bound :=
  Real.sqrt_le_iff.mpr ⟨nonneg,
    circleAverage_mono_on_of_le_circle ((continuous.mono (circleInDisc r)).norm.pow 2).circleIntegrable'
      fun z member => pow_le_pow_left₀ (norm_nonneg _) (control z member) _⟩

private lemma averageNormBound {f : ℂ → ℂ} (continuous : ContinuousOn f disc) (r : Radius) :
    circleAverage (fun z => ‖f z‖) 0 r.val ≤ radial f r := by
  let average := circleAverage (fun z => ‖f z‖) 0 r.val
  have norms := (continuous.mono (circleInDisc r)).norm
  have squares : ContinuousOn (fun z => ‖f z‖ ^ 2) (sphere 0 |r.val|) := norms.pow 2
  have scaled : ContinuousOn (fun z => (2 * average) * ‖f z‖) (sphere 0 |r.val|) :=
    continuousOn_const.mul norms
  have constant : ContinuousOn (fun _ : ℂ => average ^ 2) (sphere 0 |r.val|) := continuousOn_const
  have comparison := circleAverage_mono scaled.circleIntegrable'
    (squares.add constant).circleIntegrable' (fun z _ => by
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖f z‖ - average)])
  rw [circleAverage_add squares.circleIntegrable' constant.circleIntegrable',
    circleAverage_const, averageScale _ _ r, ← radialSquare] at comparison
  change 2 * average * average ≤ radial f r ^ 2 + average ^ 2 at comparison
  change average ≤ radial f r
  nlinarith [radialNonneg f r]

theorem exercise_4_11_ii {f : ℂ → ℂ} (regular : DifferentiableOn ℂ f disc)
    (r : Radius) {w : ℂ} (inside : ‖w‖ < r.val) :
    ‖f w‖ ≤ r.val / (r.val - ‖w‖) * radial f r := by
  have absRadius := abs_of_nonneg r.property.1
  have insideBall : w ∈ ball (0 : ℂ) |r.val| := by simpa [mem_ball, absRadius] using inside
  have analytic := regular.diffContOnCl_ball (c := (0 : ℂ)) (R := |r.val|)
    (closedBall_subset_ball (absRadius.trans_lt r.property.2))
  let kernel := fun z => ((z - 0) / (z - w)) • f z
  let factor := r.val / (r.val - ‖w‖)
  have positive : 0 < factor := div_pos ((norm_nonneg _).trans_lt inside) (sub_pos.mpr inside)
  have onCircle (z : ℂ) (member : z ∈ sphere (0 : ℂ) |r.val|) : ‖z‖ = r.val := by
    simpa [mem_sphere, absRadius] using member
  have nonzero (z : ℂ) (member : z ∈ sphere (0 : ℂ) |r.val|) : z - w ≠ 0 := by
    rintro zero
    exact inside.ne ((congrArg norm (sub_eq_zero.mp zero)).symm.trans (onCircle _ member))
  have boundary := regular.continuousOn.mono (circleInDisc r)
  have kernelContinuous : ContinuousOn kernel (sphere 0 |r.val|) :=
    ((continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const)
      nonzero).smul boundary
  calc
    _ = ‖circleAverage kernel 0 r.val‖ := congrArg norm (analytic.circleAverage_smul_div insideBall).symm
    _ ≤ circleAverage (fun z => ‖kernel z‖) 0 r.val := by
      rw [circleAverage, circleAverage, norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral.norm_integral_le_integral_norm two_pi_pos.le) (by positivity)
    _ ≤ circleAverage (fun z => factor * ‖f z‖) 0 r.val := by
      apply circleAverage_mono kernelContinuous.norm.circleIntegrable'
        (continuousOn_const.mul boundary.norm).circleIntegrable'
      intro z member
      unfold kernel
      rw [norm_smul, norm_div, sub_zero, onCircle z member]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact div_le_div_of_nonneg_left r.property.1 (sub_pos.mpr inside)
        (by simpa [onCircle z member] using norm_sub_norm_le z w)
    _ ≤ _ := by
      rw [averageScale _ _ r]
      exact mul_le_mul_of_nonneg_left (averageNormBound regular.continuousOn r) positive.le
abbrev HardyInteriorEvaluation := @exercise_4_11_ii

end Copson.MetricSpaces.Chapter04
