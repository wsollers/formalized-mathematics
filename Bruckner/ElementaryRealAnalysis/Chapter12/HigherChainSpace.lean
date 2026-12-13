import Bruckner.ElementaryRealAnalysis.Chapter12.HigherChainPolar
import Mathlib.Tactic.Positivity

/-! Exercises 12.5.15–16 and Notes 283–284. Cylindrical arguments are
`(r, θ, z)`. Spherical arguments are `(φ, θ, ρ)`: keeping the same three
slots makes `(z, r)` the polar image of `(ρ, φ)` with `θ` unchanged. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 HigherChainProof Filter Real
open scoped Topology

abbrev p770_l27 (f : Rn 3 → ℝ) (p : Rn 3) :=
  D₂ f 0 0 p + D₂ f 1 1 p + D₂ f 2 2 p

abbrev SpatialLaplacian := p770_l27

abbrev p770_l32 := turn (0 : Fin 3) 1

abbrev CylindricalSubstitution := p770_l32

variable {f : Rn 3 → ℝ} {q : Rn 3}

theorem note_283 (q : Rn 3) :
    let p : Rn 2 := !₂[q 0, q 1]
    CylindricalSubstitution q = !₂[PolarSubstitution p 0, PolarSubstitution p 1, q 2] ∧
    ∀ g : Rn 3 → ℝ, D₂ (g ∘ CylindricalSubstitution) 2 2 q = D₂ g 2 2 (CylindricalSubstitution q) := by
  intro p
  constructor
  · ext k
    fin_cases k <;> simp [CylindricalSubstitution, p770_l32, turn_apply, p767_l11, p]
  · intro g
    exact fixedSecond (i := 0) (j := 1) (k := 2) (by decide) (by decide) g q

abbrev CylindricalIsPolarWithUnchangedVerticalDerivative := note_283

/-- Apply the two-slot version of Exercise 12.5.14 to the first two
coordinates; the extra term is the pure second derivative in `z`. -/
theorem exercise_12_5_15 (h : Regular f (CylindricalSubstitution q)) (hr : q 0 ≠ 0) :
    let v := f ∘ CylindricalSubstitution
    SpatialLaplacian f (CylindricalSubstitution q) =
      D₂ v 0 0 q + 1 / q 0 ^ 2 * D₂ v 1 1 q + 1 / q 0 * Partial v 0 q + D₂ v 2 2 q := by
  intro v
  exact congrArg₂ (· + ·) (polarTrace (i := 0) (j := 1) h (by decide) hr)
    ((note_283 q).2 f).symm

abbrev LaplacianInCylindricalCoordinates := @exercise_12_5_15

abbrev p815_l12 := turn (2 : Fin 3) 0

abbrev MeridianSubstitution := p815_l12

abbrev p770_l35 := CylindricalSubstitution ∘ MeridianSubstitution

abbrev SphericalSubstitution := p770_l35

theorem note_284_meridian (q : Rn 3) :
    let p : Rn 2 := !₂[q 2, q 0]
    MeridianSubstitution q = !₂[PolarSubstitution p 1, q 1, PolarSubstitution p 0] ∧
    SphericalSubstitution q =
      !₂[q 2 * sin (q 0) * cos (q 1), q 2 * sin (q 0) * sin (q 1), q 2 * cos (q 0)] := by
  intro p
  constructor
  · ext k
    fin_cases k <;> simp [MeridianSubstitution, p815_l12, turn_apply, p767_l11, p]
  · ext k
    fin_cases k <;> simp [SphericalSubstitution, p770_l35, CylindricalSubstitution,
      p770_l32, MeridianSubstitution, p815_l12, turn_apply]

abbrev SecondPolarSubstitutionInTheMeridianPlane := note_284_meridian

namespace HigherChainProof

/-- Do not divide by ρ to recover the cylindrical radial derivative. -/
theorem meridianRadius {v : Rn 3 → ℝ} (h : DifferentiableAt ℝ v (MeridianSubstitution q)) :
    let u := v ∘ MeridianSubstitution
    q 2 * Partial v 0 (MeridianSubstitution q) =
      q 2 * sin (q 0) * Partial u 2 q + cos (q 0) * Partial u 0 q := by
  intro u
  have hij : (2 : Fin 3) ≠ 0 := by decide
  have hr : Partial u 2 q = radial v 2 0 q := p713_l18 (dr hij h)
  have ha : Partial u 0 q = angular v 2 0 q := p713_l18 (da hij h)
  rw [hr, ha]
  calc
    _ = q 2 * Partial v 0 (MeridianSubstitution q) * (sin (q 0) ^ 2 + cos (q 0) ^ 2) := by
      rw [sin_sq_add_cos_sq, mul_one]
    _ = _ := by unfold radial angular MeridianSubstitution p815_l12; ring

theorem sphericalAlgebra (ρ s c rr zz θθ vr R RR Φ ΦΦ : ℝ) (hr : ρ ≠ 0) (hs : s ≠ 0)
    (hmer : zz + rr = RR + 1 / ρ ^ 2 * ΦΦ + 1 / ρ * R)
    (hvr : ρ * vr = ρ * s * R + c * Φ) :
    rr + 1 / (ρ * s) ^ 2 * θθ + 1 / (ρ * s) * vr + zz =
      RR + 1 / ρ ^ 2 * ΦΦ + 1 / (ρ ^ 2 * s ^ 2) * θθ +
      2 / ρ * R + c / (ρ ^ 2 * s) * Φ := by
  have he : vr = (ρ * s * R + c * Φ) / ρ := (eq_div_iff hr).mpr ((mul_comm _ _).trans hvr)
  rw [he, show zz = RR + 1 / ρ ^ 2 * ΦΦ + 1 / ρ * R - rr from eq_sub_of_add_eq hmer]
  field_simp
  <;> ring

end HigherChainProof

theorem exercise_12_5_16 (h : Regular f (SphericalSubstitution q))
    (hρ : q 2 ≠ 0) (hs : sin (q 0) ≠ 0) :
    let u := f ∘ SphericalSubstitution
    let ρ := q 2
    let φ := q 0
    Regular u q ∧ SpatialLaplacian f (SphericalSubstitution q) =
      D₂ u 2 2 q + 1 / ρ ^ 2 * D₂ u 0 0 q + 1 / (ρ ^ 2 * sin φ ^ 2) * D₂ u 1 1 q +
      2 / ρ * Partial u 2 q + cos φ / (ρ ^ 2 * sin φ) * Partial u 0 q := by
  intro u ρ φ
  let v := f ∘ CylindricalSubstitution
  let p := MeridianSubstitution q
  have hv : Regular v p := Regular.pull (i := 0) (j := 1) (q := p) h (by decide)
  have hu : Regular u q := Regular.pull (i := 2) (j := 0) (q := q) hv (by decide)
  have hr : p 0 = ρ * sin φ := by simp [p, ρ, φ, MeridianSubstitution, p815_l12, turn_apply]
  have ht : D₂ u 1 1 q = D₂ v 1 1 p :=
    fixedSecond (i := 2) (j := 0) (k := 1) (by decide) (by decide) v q
  have hm : D₂ v 2 2 p + D₂ v 0 0 p =
      D₂ u 2 2 q + 1 / ρ ^ 2 * D₂ u 0 0 q + 1 / ρ * Partial u 2 q :=
    polarTrace (i := 2) (j := 0) hv (by decide) hρ
  have hp : p 0 ≠ 0 := by rw [hr]; exact mul_ne_zero hρ hs
  refine ⟨hu, (exercise_12_5_15 (q := p) h hp).trans ?_⟩
  change D₂ v 0 0 p + 1 / p 0 ^ 2 * D₂ v 1 1 p + 1 / p 0 * Partial v 0 p + D₂ v 2 2 p = _
  rw [hr, ← ht]
  exact sphericalAlgebra ρ (sin φ) (cos φ) _ _ _ _ _ _ _ _ hρ hs hm
    (meridianRadius (q := q) hv.near.self_of_nhds)

abbrev LaplacianInSphericalCoordinates := @exercise_12_5_16

/-- Literal right side from the image of Note 284, not the spherical
Laplacian. Both the φφ and φ coefficients require correction. -/
abbrev p815_l14 (u : Rn 3 → ℝ) (q : Rn 3) :=
  let ρ := q 2
  let φ := q 0
  D₂ u 2 2 q + 1 / ρ * D₂ u 0 0 q + 1 / (ρ ^ 2 * sin φ ^ 2) * D₂ u 1 1 q +
    2 / ρ * Partial u 2 q + cos φ / ρ ^ 2 * Partial u 0 q

abbrev PrintedSphericalExpression := p815_l14

theorem note_284_corrected (h : Regular f (SphericalSubstitution q))
    (hρ : q 2 ≠ 0) (hs : sin (q 0) ≠ 0) :
    let u := f ∘ SphericalSubstitution
    let ρ := q 2
    let φ := q 0
    PrintedSphericalExpression u q - SpatialLaplacian f (SphericalSubstitution q) =
      (1 / ρ - 1 / ρ ^ 2) * D₂ u 0 0 q +
      (cos φ / ρ ^ 2 - cos φ / (ρ ^ 2 * sin φ)) * Partial u 0 q := by
  dsimp only [PrintedSphericalExpression, p815_l14]
  rw [(exercise_12_5_16 h hρ hs).2]
  ring

abbrev ErrorInTheTwoPrintedInclinationCoefficients := @note_284_corrected

theorem note_284_counterexample :
    let z := fun x : Rn 3 => x 2
    let p : Rn 3 := !₂[π / 6, 0, 2]
    (∀ x, Regular z x) ∧ p 2 ≠ 0 ∧ sin (p 0) ≠ 0 ∧
    PrintedSphericalExpression (z ∘ SphericalSubstitution) p ≠ SpatialLaplacian z (SphericalSubstitution p) := by
  intro z p
  have hz (x : Rn 3) : Regular z x := by
    refine ⟨Eventually.of_forall fun y => coordDiff 2 y, fun i => ?_⟩
    have he : Partial z i = fun _ => if (2 : Fin 3) = i then 1 else 0 :=
      funext fun y => p713_l18 (coordPart y 2 i)
    rw [he]
    exact differentiableAt_const _
  have hr : p 2 ≠ 0 := by change (2 : ℝ) ≠ 0; norm_num
  have hs : sin (p 0) ≠ 0 := by change sin (π / 6) ≠ 0; rw [sin_pi_div_six]; norm_num
  let u := z ∘ SphericalSubstitution
  have hu : u = fun x : Rn 3 => x 2 * cos (x 0) := by
    funext x
    change SphericalSubstitution x 2 = _
    rw [(note_284_meridian x).2] <;> rfl
  have hf : Partial u 0 = fun x : Rn 3 => x 2 * -sin (x 0) := by
    rw [hu]
    funext x
    simpa using p713_l18 (partMul (coordPart x 2 0) (partCos x 0 0))
  have hf' : D₂ u 0 0 p = p 2 * -cos (p 0) := by
    unfold D₂
    rw [hf]
    have hn : HasPartialAt (fun x : Rn 3 => -sin (x 0)) 0 p (-cos (p 0)) := by
      have hsin : HasDerivAt (fun t : ℝ => sin (((p + t • Axis (0 : Fin 3)) : Rn 3) 0)) (cos (p 0)) 0 := by
        have h := partSin p 0 0
        change HasDerivAt (fun t : ℝ => sin (((p + t • Axis (0 : Fin 3)) : Rn 3) 0)) _ 0 at h
        simpa using h
      exact hsin.neg
    simpa using p713_l18 (partMul (coordPart p 2 0) hn)
  refine ⟨hz, hr, hs, ?_⟩
  apply sub_ne_zero.mp
  rw [note_284_corrected (hz _) hr hs]
  change (1 / p 2 - 1 / p 2 ^ 2) * D₂ u 0 0 p +
    (cos (p 0) / p 2 ^ 2 - cos (p 0) / (p 2 ^ 2 * sin (p 0))) * Partial u 0 p ≠ 0
  rw [hf', hf]
  dsimp only
  have hc : cos (π / 6) ≠ 0 := by rw [cos_pi_div_six]; positivity
  rw [show p 0 = π / 6 from rfl, show p 2 = 2 from rfl, sin_pi_div_six]
  calc
    _ = (-1 / 4 : ℝ) * cos (π / 6) := by ring
    _ ≠ 0 := mul_ne_zero (by norm_num) hc

abbrev VerticalProjectionRefutesNoteOnARegularChart := note_284_counterexample

theorem exercise_12_5_15_axis (h : Regular f (CylindricalSubstitution q)) (hr : q 0 = 0) :
    CylindricalSubstitution q = !₂[0, 0, q 2] ∧ D₂ (f ∘ CylindricalSubstitution) 1 1 q = 0 := by
  constructor
  · ext k
    fin_cases k <;> simp [CylindricalSubstitution, p770_l32, turn_apply, hr]
  · have hc := clearedTrace (i := 0) (j := 1) h (by decide)
    simpa [CylindricalSubstitution, p770_l32, hr] using hc.symm

abbrev CylindricalAxisCollapsesEveryAzimuth := @exercise_12_5_15_axis

theorem exercise_12_5_16_axis (h : Regular f (SphericalSubstitution q))
    (haxis : q 2 = 0 ∨ sin (q 0) = 0) :
    SphericalSubstitution q = !₂[0, 0, q 2 * cos (q 0)] ∧
    D₂ (f ∘ SphericalSubstitution) 1 1 q = 0 ∧ (q 2 = 0 → SphericalSubstitution q = 0) := by
  have hr : MeridianSubstitution q 0 = 0 := by
    simpa [MeridianSubstitution, p815_l12, turn_apply] using mul_eq_zero.mpr haxis
  obtain ⟨_, ht⟩ := exercise_12_5_15_axis (q := MeridianSubstitution q) h hr
  have hp := (note_284_meridian q).2
  rw [mul_eq_zero.mpr haxis, zero_mul, zero_mul] at hp
  refine ⟨hp, ?_, ?_⟩
  · exact (fixedSecond (i := 2) (j := 0) (k := 1) (by decide) (by decide)
      (f ∘ CylindricalSubstitution) q).trans ht
  · intro hρ
    rw [hp, hρ, zero_mul]
    ext k
    fin_cases k <;> simp

abbrev SphericalPolesLoseAzimuthAndOriginLosesBothAngles := @exercise_12_5_16_axis

namespace HigherChainProof

variable {n : ℕ}

abbrev squareCoord (k : Fin n) (x : Rn n) := x k ^ 2

theorem squareCoordRow (k i : Fin n) :
    Partial (squareCoord k) i = fun x : Rn n => 2 * x k * (if k = i then 1 else 0) := by
  funext x
  simpa [squareCoord] using p713_l18 (partPow (coordPart x k i) 2)

theorem squareCoordRegular (k : Fin n) (x : Rn n) : Regular (squareCoord k) x := by
  refine ⟨Eventually.of_forall fun y => (coordDiff k y).pow 2, fun i => ?_⟩
  rw [squareCoordRow]
  exact ((coordDiff k x).const_mul 2).mul_const _

theorem squareCoordPure (k i : Fin n) (x : Rn n) :
    D₂ (squareCoord k) i i x = if k = i then 2 else 0 := by
  unfold D₂
  rw [squareCoordRow, p713_l18 (partMul (partMul (partConst x i 2) (coordPart x k i))
    (partConst x i (if k = i then 1 else 0)))]
  by_cases h : k = i <;> simp [h]

theorem flatLine {g : Rn n → ℝ} {p : Rn n} {i : Fin n}
    (h : ∀ s : ℝ, g (p + s • Axis i) = 0) :
    Partial g i p = 0 ∧ D₂ g i i p = 0 := by
  have he (s : ℝ) : Partial g i (p + s • Axis i) = 0 := by
    apply p713_l18
    change HasDerivAt (fun t : ℝ => g (p + s • Axis i + t • Axis i)) 0 0
    simp only [add_assoc, ← add_smul, h]
    exact hasDerivAt_const (0 : ℝ) 0
  refine ⟨by simpa only [zero_smul, add_zero] using he 0, ?_⟩
  apply p713_l18
  change HasDerivAt (fun s : ℝ => Partial g i (p + s • Axis i)) 0 0
  rw [funext he]
  exact hasDerivAt_const (0 : ℝ) 0

end HigherChainProof

/-- A single polynomial shows why filling the singular coefficients with
Lean's value of division by zero is not a valid extension of any formula. -/
theorem exercise_12_5_14_singular :
    let g := squareCoord (1 : Fin 2)
    let p := (0 : Rn 2)
    (∀ x, Regular g x) ∧ PlanarLaplacian g (PolarSubstitution p) = 2 ∧
    polarSum (g ∘ PolarSubstitution) 0 1 p = 0 := by
  intro g p
  have H := flatLine (g := g ∘ PolarSubstitution) (p := p) (i := 0) (by
    intro s
    change (((p + s • Axis (0 : Fin 2)) : Rn 2) 0 * sin (((p + s • Axis (0 : Fin 2)) : Rn 2) 1)) ^ 2 = 0
    rw [p713_l08 p 0 1]
    simp [p])
  refine ⟨squareCoordRegular _, ?_, ?_⟩
  · simp [PlanarLaplacian, p767_l06, g, squareCoordPure]
  · rw [polarSum, H.2]
    simp [p]

abbrev PolarDivisionByZeroFailsForTheVerticalSquare := exercise_12_5_14_singular

theorem exercise_12_5_15_singular :
    let g := squareCoord (1 : Fin 3)
    let p := (0 : Rn 3)
    let v := g ∘ CylindricalSubstitution
    (∀ x, Regular g x) ∧ SpatialLaplacian g (CylindricalSubstitution p) = 2 ∧
    polarSum v 0 1 p + D₂ v 2 2 p = 0 := by
  intro g p v
  have H := flatLine (g := v) (p := p) (i := 0) (by
    intro s
    change (((p + s • Axis (0 : Fin 3)) : Rn 3) 0 * sin (((p + s • Axis (0 : Fin 3)) : Rn 3) 1)) ^ 2 = 0
    rw [p713_l08 p 0 1]
    simp [p])
  refine ⟨squareCoordRegular _, ?_, ?_⟩
  · simp [SpatialLaplacian, p770_l27, g, squareCoordPure]
  · have he : D₂ v 2 2 p = 0 := by
      exact ((note_283 p).2 g).trans (by simp [g, squareCoordPure])
    rw [polarSum, H.2, he]
    simp [p]

abbrev CylindricalDivisionByZeroFailsForTheSecondCoordinateSquare := exercise_12_5_15_singular

theorem exercise_12_5_16_singular (ρ : ℝ) :
    let g := squareCoord (1 : Fin 3)
    let p : Rn 3 := !₂[0, 0, ρ]
    let u := g ∘ SphericalSubstitution
    (∀ x, Regular g x) ∧ SpatialLaplacian g (SphericalSubstitution p) = 2 ∧
    D₂ u 2 2 p + 1 / ρ ^ 2 * D₂ u 0 0 p + 1 / (ρ ^ 2 * sin (p 0) ^ 2) * D₂ u 1 1 p +
      2 / ρ * Partial u 2 p + cos (p 0) / (ρ ^ 2 * sin (p 0)) * Partial u 0 p = 0 := by
  intro g p u
  have H (i : Fin 3) (hi : (1 : Fin 3) ≠ i) : Partial u i p = 0 ∧ D₂ u i i p = 0 := by
    apply flatLine
    intro s
    change ((p + s • Axis i) 2 * sin ((p + s • Axis i) 0) * sin ((p + s • Axis i) 1)) ^ 2 = 0
    rw [p713_l08 p i 1, if_neg hi]
    simp [p]
  refine ⟨squareCoordRegular _, ?_, ?_⟩
  · simp [SpatialLaplacian, p770_l27, g, squareCoordPure]
  · rw [(H 2 (by decide)).2, (H 0 (by decide)).2, (H 2 (by decide)).1, (H 0 (by decide)).1]
    simp [p]

abbrev SphericalDivisionByZeroFailsEvenAtNonzeroRadius := exercise_12_5_16_singular

end Bruckner.ElementaryRealAnalysis.Chapter12
