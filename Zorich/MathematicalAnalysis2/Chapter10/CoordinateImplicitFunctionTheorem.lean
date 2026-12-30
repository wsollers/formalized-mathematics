import Zorich.MathematicalAnalysis2.Chapter10.ImplicitCoordinateFixedPoints

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology Set

variable {m n : ℕ}
local notation:max "E" d:arg => EuclideanSpace ℝ (Fin d)

-- PDF 120:16–22. The n coordinate functions depend only on x.
def formula_10_104 (f : E m → E n) (i : Fin n) (x : E m) := f x i

-- The point printed in 3′ has m+n entries, whereas f takes m.
-- With n positive the spaces do not even have the same dimension.
theorem p119_l55_obstruction (m n : ℕ) (positive : 0 < n) :
    Module.finrank ℝ (E m) < Module.finrank ℝ (E m × E n) := by
  rw [Module.finrank_prod]
  simp [positive]

-- PDF 119:55–120:44. Supplied proof with the hypotheses exactly on
-- the scalar components and their partial derivatives in y. In 3′
-- give both continuity at x₀ and its pullback to the displayed pair.
theorem p119_l55_corrected (F : E m × E n → E n) (p : E m × E n)
    (J : E m × E n → Matrix (Fin n) (Fin n) ℝ)
    (vanishes : ∀ i, implicitComponent F i p = 0)
    (continuous : ∀ i, ContinuousAt (implicitComponent F i) p)
    (derivatives : ∀ᶠ q in 𝓝 p, ∀ i j, HasDerivAt
      (fun t : ℝ => implicitComponent F i
        (q.1, q.2 + t • EuclideanSpace.basisFun (Fin n) ℝ j)) (J q i j) 0)
    (entries : ∀ i j, ContinuousAt (fun q => J q i j) p)
    (nonsingular : (J p).det ≠ 0) :
    ∃ U ∈ 𝓝 p.1, ∃ V ∈ 𝓝 p.2, ∃ f : E m → E n, MapsTo f U V ∧
      (∀ x ∈ U, ∀ y ∈ V, (∀ i, implicitComponent F i (x,y) = 0) ↔
        ∀ i, y i = formula_10_104 f i x) ∧
      (∀ i, p.2 i = formula_10_104 f i p.1) ∧
      ContinuousAt f p.1 ∧ ContinuousAt (fun q : E m × E n => f q.1) p := by
  let coordinates := operatorEntryHomeomorphism n n
  let B := fun q => coordinates.symm (fun i j => J q i j)
  have represents (q : E m × E n) : euclideanOperatorMatrix (B q) = J q := by
    exact congrArg Matrix.of (coordinates.apply_symm_apply (fun i j => J q i j))
  have axes : scalarPartialsNear p F B := by
    filter_upwards [derivatives] with q hq
    rw [represents]
    exact hq
  have columns : ContinuousAt B p := by
    rw [p119_l49]
    simpa only [represents] using entries
  have invertible : B p ∈ invertibleOperators ℝ (E n) (E n) := by
    rw [p119_l51, represents]
    exact nonsingular
  have atBase : F p = 0 := PiLp.ext vanishes
  have regular : ContinuousAt F p := (formula_10_103 F p.1 p.2).2.mpr continuous
  obtain ⟨U, first, V, second, f, maps, graph, center, limit⟩ :=
    coordinateFixedPointGraph atBase regular axes columns invertible
  refine ⟨U, first, V, second, f, maps, ?_, ?_, limit, limit.comp continuousAt_fst⟩
  · intro x hx y hy
    constructor
    · intro zeros i
      have equals := (graph x hx y hy).mp (PiLp.ext zeros)
      rw [equals]
      rfl
    · intro solution i
      have zero := (graph x hx y hy).mpr (PiLp.ext solution)
      unfold implicitComponent
      rw [zero]
      rfl
  · intro i
    exact congrArg (fun v : E n => v i) center

abbrev CoordinatesOfImplicitFunction := @formula_10_104
abbrev ImplicitFunctionArgumentDimension := p119_l55_obstruction
abbrev CoordinateImplicitFunctionTheorem := @p119_l55_corrected

end
end Zorich.MathematicalAnalysis2.Chapter10
