import Bruckner.ElementaryRealAnalysis.Chapter12.Partials
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! §12.2. The upper ellipsoid is a graph on the closed ellipse, but
the displayed finite slopes require an interior point. Tangency is a
first-order error estimate along the line in the base plane. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Real Filter Asymptotics
open scoped Topology

abbrev p711_l14 (z : Rn 2) := √(36 - 4 * z 0 ^ 2 - z 1 ^ 2) / 3

abbrev EllipsoidHeight := p711_l14

theorem p711_l16 (z : Rn 2) (w : ℝ) :
    (4 * z 0 ^ 2 + z 1 ^ 2 ≤ 36 ∧ w = EllipsoidHeight z) ↔
      0 ≤ w ∧ 4 * z 0 ^ 2 + z 1 ^ 2 + 9 * w ^ 2 = 36 := by
  constructor
  · rintro ⟨hz, rfl⟩
    have hs := Real.sq_sqrt (show 0 ≤ 36 - 4 * z 0 ^ 2 - z 1 ^ 2 by linarith)
    unfold EllipsoidHeight p711_l14
    exact ⟨by positivity, by linarith⟩
  · rintro ⟨hw, he⟩
    refine ⟨by nlinarith [sq_nonneg w], ?_⟩
    unfold EllipsoidHeight p711_l14
    rw [show 36 - 4 * z 0 ^ 2 - z 1 ^ 2 = (3 * w) ^ 2 by linarith,
      Real.sqrt_sq (by positivity)]
    ring

abbrev UpperHalfEllipsoidGraph := p711_l16

theorem p711_l40 (g : Rn 2 → ℝ) (z : Rn 2) (a : ℝ) :
    (HasPartialAt g 0 z a ↔ HasDerivAt (fun t => g !₂[z 0 + t, z 1]) a (0 : ℝ)) ∧
    (HasPartialAt g 1 z a ↔ HasDerivAt (fun t => g !₂[z 0, z 1 + t]) a (0 : ℝ)) := by
  have hx (t : ℝ) : z + t • Axis 0 = !₂[z 0 + t, z 1] := by
    ext i
    fin_cases i <;> simp [p713_l08]
  have hy (t : ℝ) : z + t • Axis 1 = !₂[z 0, z 1 + t] := by
    ext i
    fin_cases i <;> simp [p713_l08]
  simp only [HasPartialAt, p713_l10, HasLineDerivAt, hx, hy, iff_self, and_self]

abbrev FreezeOneCoordinateInThePlane := p711_l40

theorem example_12_1 {z : Rn 2} (hz : 4 * z 0 ^ 2 + z 1 ^ 2 < 36) :
    HasPartialAt EllipsoidHeight 0 z (-4 * z 0 / (3 * √(36 - 4 * z 0 ^ 2 - z 1 ^ 2))) ∧
    HasPartialAt EllipsoidHeight 1 z (-z 1 / (3 * √(36 - 4 * z 0 ^ 2 - z 1 ^ 2))) := by
  have hs : 0 < 36 - 4 * z 0 ^ 2 - z 1 ^ 2 := by linarith
  have hr := Real.sqrt_pos.2 hs
  have h (x : ℝ) : HasDerivAt (fun t => x + t) 1 (0 : ℝ) := (hasDerivAt_id _).const_add x
  constructor
  · apply (p711_l40 _ _ _).1.mpr
    have hd := ((((h (z 0)).fun_pow 2).const_mul 4).const_sub 36).sub_const (z 1 ^ 2)
    apply ((hd.sqrt (by simpa using hs.ne')).div_const 3).congr_deriv
    norm_num
    field_simp
    <;> ring
  · apply (p711_l40 _ _ _).2.mpr
    have hd := ((h (z 1)).fun_pow 2).const_sub (36 - 4 * z 0 ^ 2)
    apply ((hd.sqrt (by simpa using hs.ne')).div_const 3).congr_deriv
    norm_num
    field_simp
    <;> ring

abbrev InteriorSlopesOfTheUpperEllipsoid := @example_12_1

theorem p712_l18 {g : Rn 2 → ℝ} {z v : Rn 2} {a : ℝ}
    (h : HasLineDerivAt ℝ g a z v) :
    (fun t : ℝ => g (z + t • v) - (g z + a * t)) =o[𝓝 0] fun t => t := by
  simpa only [zero_smul, add_zero, sub_zero, smul_eq_mul, mul_comm, sub_add_eq_sub_sub]
    using (hasDerivAt_iff_isLittleO.mp h)

abbrev TangentLineErrorAlongAVerticalSection := @p712_l18

theorem figure_12_1 :
    let z : Rn 2 := !₂[1, 3]
    EllipsoidHeight z = √23 / 3 ∧
    ((fun t : ℝ => EllipsoidHeight (z + t • Axis 0) -
      (√23 / 3 + (-4 / (3 * √23)) * t)) =o[𝓝 0] fun t => t) ∧
    ((fun t : ℝ => EllipsoidHeight (z + t • Axis 1) -
      (√23 / 3 + (-3 / (3 * √23)) * t)) =o[𝓝 0] fun t => t) := by
  intro z
  have h := example_12_1 (z := z) (by norm_num [z])
  have h₀ : EllipsoidHeight z = √23 / 3 := by norm_num [EllipsoidHeight, p711_l14, z]
  refine ⟨h₀, ?_, ?_⟩
  · rw [← h₀]
    apply p712_l18
    convert h.1 using 1 <;> norm_num [z]
  · rw [← h₀]
    apply p712_l18
    convert h.2 using 1 <;> norm_num [z]

abbrev TangentLinesAtOneThree := figure_12_1

abbrev p717_l27 (z : Rn 2) := z 0 ^ 2 + z 0 * z 1 + 2

abbrev QuadraticSurface := p717_l27

theorem p717_l30 (t : ℝ) :
    QuadraticSurface (!₂[1, 1] + t • (!₂[1 / 2, √3 / 2] : Rn 2)) - QuadraticSurface !₂[1, 1] =
      (3 / 2 + √3 / 2) * t + (1 / 4 + √3 / 4) * t ^ 2 := by
  simp [QuadraticSurface, p717_l27, p667_l05, p667_l09]
  ring

abbrev QuadraticDirectionalIncrementExactly := p717_l30

private theorem quadraticSlope (v : Rn 2) :
    HasLineDerivAt ℝ QuadraticSurface (3 * v 0 + v 1) !₂[1, 1] v := by
  have h (i : Fin 2) : HasDerivAt (fun t : ℝ => ((!₂[1, 1] : Rn 2) + t • v) i) (v i) 0 := by
    simp only [p667_l05, p667_l09]
    exact (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add _).congr_deriv (one_mul _)
  apply ((((h 0).fun_pow 2).add ((h 0).mul (h 1))).add_const 2).congr_deriv
  norm_num
  <;> ring

theorem example_12_3 :
    HasDirectionalAt QuadraticSurface !₂[1 / 2, √3 / 2] !₂[1, 1] (3 / 2 + √3 / 2) := by
  constructor
  · rw [note_275, Fin.sum_univ_two]
    norm_num [div_pow, Real.sq_sqrt]
  · convert quadraticSlope !₂[1 / 2, √3 / 2] using 1
    norm_num
    <;> ring

abbrev DirectionalSlopeOfTheQuadraticSurface := example_12_3

theorem p718_l10 :
    HasPartialAt QuadraticSurface 0 !₂[1, 1] 3 ∧
    HasPartialAt QuadraticSurface 1 !₂[1, 1] 1 ∧
    (3 : ℝ) * (1 / 2) + 1 * (√3 / 2) = 3 / 2 + √3 / 2 := by
  refine ⟨?_, ?_, by ring⟩
  · simpa [Axis, p713_l04, EuclideanSpace.single_apply, HasPartialAt, p713_l10]
      using quadraticSlope (Axis (0 : Fin 2))
  · simpa [Axis, p713_l04, EuclideanSpace.single_apply, HasPartialAt, p713_l10]
      using quadraticSlope (Axis (1 : Fin 2))

abbrev QuadraticPartialsPredictTheSlope := p718_l10

theorem figure_12_2 :
    (fun t : ℝ => QuadraticSurface (!₂[1, 1] + t • (!₂[1 / 2, √3 / 2] : Rn 2)) -
      (4 + (3 / 2 + √3 / 2) * t)) =o[𝓝 0] fun t => t := by
  have h : QuadraticSurface !₂[1, 1] = 4 := by norm_num [QuadraticSurface, p717_l27]
  rw [← h]
  exact p712_l18 example_12_3.2

abbrev ObliqueTangentLineToTheQuadraticGraph := figure_12_2

end Bruckner.ElementaryRealAnalysis.Chapter12
