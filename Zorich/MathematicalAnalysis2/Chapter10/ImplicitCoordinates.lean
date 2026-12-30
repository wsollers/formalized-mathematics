import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

local notation:max "E" d:arg => EuclideanSpace ℝ (Fin d)

variable {m n : ℕ}

-- In (10.103) the upper index labels an output coordinate.
-- Each scalar function still depends on all m + n variables.
def implicitComponent (F : E m × E n → E n) (i : Fin n) (q : E m × E n) : ℝ :=
  F q i

-- PDF 119:10–21. Compare the components of z and F(x,y).
-- The same identification of the output with its coordinate tuple
-- translates continuity at (x,y) into continuity of each component.
theorem formula_10_103 (F : E m × E n → E n) (x : E m) (y : E n) :
    (∀ z : E n, z = F (x, y) ↔ ∀ i, z i = implicitComponent F i (x, y)) ∧
    (ContinuousAt F (x, y) ↔ ∀ i, ContinuousAt (implicitComponent F i) (x, y)) := by
  constructor
  · intro z
    constructor
    · intro equation i
      rw [equation]
      rfl
    · exact fun components => PiLp.ext components
  · let coordinates : E m × E n → Fin n → ℝ := fun q => (F q).ofLp
    have tuple : ContinuousAt coordinates (x, y) ↔
        ∀ i, ContinuousAt (implicitComponent F i) (x, y) := continuousAt_pi
    rw [← tuple]
    constructor
    · intro continuous
      exact (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).continuousAt.comp continuous
    · intro continuous
      exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).continuousAt.comp continuous

abbrev CoordinateFormOfImplicitSystem := @formula_10_103

end
end Zorich.MathematicalAnalysis2.Chapter10
