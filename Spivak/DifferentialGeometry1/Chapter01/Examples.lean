import Spivak.DifferentialGeometry1.Chapter01.LocalModels
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section
namespace Spivak.DifferentialGeometry1.Chapter01
open Metric Set

/-- The unit n-sphere in real (n+1)-space. -/
def p021_l24 (n : ℕ) := sphere (0 : RealSpace (n + 1)) 1
abbrev Sphere := @p021_l24

/-- The stereographic chart is defined off its pole and has full target. -/
theorem p022_l08 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : E} (hv : ‖v‖ = 1) :
    (stereographic hv).source = {⟨v, by simp [hv]⟩}ᶜ ∧ (stereographic hv).target = univ :=
  ⟨stereographic_source hv, stereographic_target hv⟩
abbrev StereographicProjection := @p022_l08

/-- The n-fold product of the circle. -/
abbrev p022_l23 (n : ℕ) := Fin n → ↥(Sphere 1)
abbrev Torus := @p022_l23

/-- The four functions used to embed the antipodal quotient of the two-sphere. -/
def p030_l09 (x y z : ℝ) := (y * z, x * z, x * y, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2)
abbrev ProjectiveCoordinates := @p030_l09

/-- The coordinate formula is constant on antipodal pairs. -/
theorem p030_l11 (x y z : ℝ) : ProjectiveCoordinates (-x) (-y) (-z) = ProjectiveCoordinates x y z := by
  simp [ProjectiveCoordinates, p030_l09]
abbrev AntipodalEquality := @p030_l11

/-- Underlying set of projective n-space as antipodal pairs. -/
def p034_l04 (n : ℕ) : Set (Set (RealSpace (n + 1))) := (fun p => {p, -p}) '' Sphere n
abbrev ProjectiveSpace := @p034_l04

end Spivak.DifferentialGeometry1.Chapter01
