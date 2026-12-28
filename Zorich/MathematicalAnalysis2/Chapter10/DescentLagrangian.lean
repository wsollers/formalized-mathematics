import Zorich.MathematicalAnalysis2.Chapter10.ElapsedDescentTime

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

-- PDF 110:5–9. The first coordinate is the depth and the third
-- is the slope. The horizontal coordinate does not enter L.
def descentLagrangian (z : LagrangianPoint) : ℝ := Real.sqrt ((1 + (z 2) ^ 2) / z 0)

variable {x₁ g : ℝ}

def travelTime (g : ℝ) (f : differentiableCurves 0 x₁) : ℝ := descentTime g f x₁

-- Separate the constant factor in (10.85) from the integral.
-- Both identities refer only to values at positive depths in
-- the integration interval, independent of the endpoint convention.
theorem descentLagrangianIntegral (down : 0 < x₁) (g : ℝ) (f : differentiableCurves 0 x₁) :
    IntervalIntegrable (fun x => descentLagrangian (trajectory f x)) volume 0 x₁ ∧
    travelTime g f = 1 / Real.sqrt (2 * g) * formula_10_71 0 x₁ descentLagrangian f :=
  ⟨descentIntegrable f (right_mem_Icc.mpr down.le), rfl⟩

-- Multiplying by a positive number and undoing this multiplication
-- are both increasing. The admissible set can include prescribed
-- endpoint values or a further restriction on the regularity.
theorem p110_l05 (gravity : 0 < g) (down : 0 < x₁)
    (admissible : Set (differentiableCurves 0 x₁)) (f : differentiableCurves 0 x₁) :
    IsLocalExtrOn (travelTime g) admissible f ↔
      IsLocalExtrOn (formula_10_71 0 x₁ descentLagrangian) admissible f := by
  let scale := 1 / Real.sqrt (2 * g)
  have positive : 0 < scale := by unfold scale; positivity
  have forward : Monotone (fun t : ℝ => scale * t) :=
    fun _ _ le => mul_le_mul_of_nonneg_left le positive.le
  have reverse : Monotone (fun t : ℝ => t / scale) :=
    fun _ _ le => div_le_div_of_nonneg_right le positive.le
  have factor : travelTime g = (fun t => scale * t) ∘ formula_10_71 0 x₁ descentLagrangian :=
    funext fun h => (descentLagrangianIntegral down g h).2
  constructor
  · intro extremum
    have cancel : (fun t => t / scale) ∘ travelTime g = formula_10_71 0 x₁ descentLagrangian := by
      funext h
      rw [factor, Function.comp_apply, Function.comp_apply, mul_div_cancel_left₀ _ positive.ne']
    rw [← cancel]
    exact extremum.comp_mono reverse
  rw [factor]
  exact fun extremum => extremum.comp_mono forward

abbrev DescentLagrangianExtrema := @p110_l05

end
end Zorich.MathematicalAnalysis2.Chapter10
