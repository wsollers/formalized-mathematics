import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Forms
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Real
open scoped Real
local notation "R" n:max => Fin n → ℝ
variable {a b : ℝ}

theorem helper_ball_volume (n : ℕ) :
    volume {x : R n | ∑ j, (x j)^2 ≤ 1} =
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    Metric.isClosed_closedBall.measurableSet.nullMeasurableSet]
  congr 1
  ext x
  simp only [mem_preimage,Metric.mem_closedBall,dist_zero_right,mem_setOf_eq]
  have h := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  change ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i, (x i)^2 at h
  rw [← h]
  exact sq_le_one_iff₀ (norm_nonneg _)
noncomputable abbrev CoordinateBallVolume := @helper_ball_volume

theorem example_10_12_area (ha : 0 < a) (hb : 0 < b) :
    volume {x : R 2 | (x 0 / a)^2 + (x 1 / b)^2 ≤ 1} = ENNReal.ofReal (π*a*b) := by
  let M := Matrix.diagonal (![a,b] : Fin 2 → ℝ)
  let L := Matrix.toLin' M
  have eq (x : R 2) : L x = ![a*x 0,b*x 1] := by
    funext j
    fin_cases j <;> simp [L,M,Matrix.mulVec, dotProduct, Fin.sum_univ_two,Matrix.diagonal]
  have u : {x : R 2 | (x 0 / a)^2 + (x 1 / b)^2 ≤ 1} =
      L '' {x : R 2 | ∑ j, (x j)^2 ≤ 1} := by
    ext x
    constructor
    · intro h
      refine ⟨![x 0 / a,x 1 / b],by simpa [Fin.sum_univ_two] using h,?_⟩
      rw [eq]
      funext j
      fin_cases j <;> simp <;> field_simp
    rintro ⟨y,h,rfl⟩
    simpa [eq,Fin.sum_univ_two,ha.ne',hb.ne'] using h
  have d : LinearMap.det L = a*b := by
    rw [← LinearMap.det_toMatrix']
    simp [L,M,Matrix.det_diagonal,Fin.prod_univ_two]
  rw [u,Measure.addHaar_image_linearMap,d,abs_of_pos (mul_pos ha hb),helper_ball_volume,
    EuclideanSpace.volume_closedBall_fin_two]
  rw [show π*a*b = a*b*π by ring, ENNReal.ofReal_mul (mul_pos ha hb).le]
  simp
noncomputable abbrev EllipseEnclosedArea := @example_10_12_area

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
