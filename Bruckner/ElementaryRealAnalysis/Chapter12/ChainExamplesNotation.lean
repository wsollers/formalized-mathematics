import Bruckner.ElementaryRealAnalysis.Chapter12.ChainExamples
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

/-! §12.5.3. Fixing `s` in the composite is different from fixing `x`
in the outer function. In each formula the point records the independent
variables of the function being differentiated. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 ChainExamples Real

theorem p757_l25 {x y F : Rn 2 → ℝ} {p : Rn 2} {a b : ℝ}
    (hx : HasLineDerivAt ℝ x a p (Axis 0)) (hy : HasLineDerivAt ℝ y b p (Axis 0))
    (hF : DifferentiableAt ℝ F !₂[x p, y p]) :
    Partial (fun q => F !₂[x q, y q]) 0 p = Partial F 0 !₂[x p, y p] * a ↔
      Partial F 1 !₂[x p, y p] = 0 ∨ b = 0 := by
  rw [p713_l18 (example_12_30 hx hy hF), add_eq_left, mul_eq_zero]

abbrev OnePathGivesTheWholePartialOnlyIfTheOtherVanishes := @p757_l25

theorem p757_l45 {x F : Rn 2 → ℝ} {s t a : ℝ}
    (hx : HasLineDerivAt ℝ x a !₂[s, t] (Axis 1))
    (hF : DifferentiableAt ℝ F !₂[x !₂[s, t], t]) :
    let p : Rn 2 := !₂[x !₂[s, t], t]
    HasLineDerivAt ℝ (fun q => F !₂[x q, q 1])
      (Partial F 1 p + Partial F 0 p * a) !₂[s, t] (Axis 1) := by
  intro p
  apply sliceY.mpr
  rw [add_comm]
  simpa only [mul_one] using! example_12_28 (sliceY.mp hx) (hasDerivAt_id' t) hF

abbrev DirectAndIndirectDependenceOnTheSameInput := @p757_l45

theorem example_12_33 (s t : ℝ) :
    let x := fun q : Rn 2 => exp (q 0 * q 1)
    let F := fun q : Rn 2 => q 1 * q 0
    let G := fun q : Rn 2 => q 1 * exp (q 0 * q 1)
    let p : Rn 2 := !₂[exp (s * t), t]
    HasLineDerivAt ℝ x (s * exp (s * t)) !₂[s, t] (Axis 1) ∧
    HasLineDerivAt ℝ F (exp (s * t)) p (Axis 1) ∧
    HasLineDerivAt ℝ F t p (Axis 0) ∧
    HasLineDerivAt ℝ G (exp (s * t) + s * t * exp (s * t)) !₂[s, t] (Axis 1) ∧
    HasLineDerivAt ℝ G (Partial F 1 p + Partial F 0 p * Partial x 1 !₂[s, t])
      !₂[s, t] (Axis 1) ∧
    (Partial G 1 !₂[s, t] = Partial F 1 p ↔ s = 0 ∨ t = 0) := by
  intro x F G p
  have hx : HasLineDerivAt ℝ x (s * exp (s * t)) !₂[s, t] (Axis 1) := by
    apply sliceY.mpr
    exact ((hasDerivAt_id' t).const_mul s).exp.congr_deriv (by ring)
  have hp : DifferentiableAt ℝ F p ∧ HasLineDerivAt ℝ F t p (Axis 0) ∧
      HasLineDerivAt ℝ F (exp (s * t)) p (Axis 1) := by
    rw [show F = (fun q : Rn 2 => q 0 * q 1) by funext q; exact mul_comm _ _]
    exact product (exp (s * t)) t
  have hg : HasLineDerivAt ℝ G (exp (s * t) + s * t * exp (s * t)) !₂[s, t] (Axis 1) := by
    apply sliceY.mpr
    exact ((hasDerivAt_id' t).fun_mul ((hasDerivAt_id' t).const_mul s).exp).congr_deriv
      (by ring)
  refine ⟨hx, hp.2.2, hp.2.1, hg, ?_, ?_⟩
  · rw [p713_l18 hx]
    exact p757_l45 hx hp.1
  · rw [p713_l18 hg, p713_l18 hp.2.2]
    simp [mul_eq_zero, Real.exp_ne_zero]

abbrev TimeTimesExponentialByProductAndChain := example_12_33

theorem p758_l27 {x F : Rn 2 → ℝ} {s t a : ℝ}
    (hx : HasLineDerivAt ℝ x a !₂[s, t] (Axis 1))
    (hF : DifferentiableAt ℝ F !₂[x !₂[s, t], t]) :
    let y := fun q : Rn 2 => q 1
    let p : Rn 2 := !₂[x !₂[s, t], t]
    HasDerivAt (fun u : ℝ => u) 1 t ∧ HasLineDerivAt ℝ y 1 !₂[s, t] (Axis 1) ∧
    HasLineDerivAt ℝ (fun q => F !₂[x q, y q])
      (Partial F 0 p * a + Partial F 1 p * Partial y 1 !₂[s, t]) !₂[s, t] (Axis 1) := by
  intro y p
  have hy : HasLineDerivAt ℝ y 1 !₂[s, t] (Axis 1) := sliceY.mpr (hasDerivAt_id' t)
  refine ⟨hasDerivAt_id' t, hy, ?_⟩
  rw [p713_l18 hy]
  exact example_12_30 hx hy hF

abbrev CopyTheInputToAnIdentityBranch := @p758_l27

theorem p759_l08 {f F : Rn 2 → ℝ} {s t a : ℝ}
    (hf : HasLineDerivAt ℝ f a !₂[s, t] (Axis 1))
    (hF : DifferentiableAt ℝ F !₂[f !₂[s, t], t]) :
    let p : Rn 2 := !₂[f !₂[s, t], t]
    Partial (fun q => F !₂[f q, q 1]) 1 !₂[s, t] =
      Partial F 0 p * Partial f 1 !₂[s, t] + Partial F 1 p := by
  intro p
  rw [p713_l18 (p757_l45 hf hF), p713_l18 hf, add_comm]

abbrev DistinguishTheTwoSecondPartialsByFunction := @p759_l08

-- The outer y-partial holds x fixed. Along the graph one can also use
-- y as the independent variable, but that derivative has another term.
theorem exercise_12_5_6 {F : Rn 2 → ℝ} {x : ℝ}
    (hF : DifferentiableAt ℝ F !₂[x, exp x]) :
    let p : Rn 2 := !₂[x, exp x]
    let G := fun t => F !₂[t, exp t]
    HasDerivAt G (Partial F 0 p + exp x * Partial F 1 p) x ∧
    HasLineDerivAt ℝ F ((deriv G x - Partial F 0 p) / exp x) p (Axis 1) ∧
    Partial F 1 p = (deriv G x - Partial F 0 p) / exp x ∧
    0 < exp x ∧
    HasDerivAt (fun y => F !₂[log y, y]) (Partial F 0 p / exp x + Partial F 1 p) (exp x) := by
  intro p G
  have hg : HasDerivAt G (Partial F 0 p + exp x * Partial F 1 p) x := by
    rw [mul_comm (exp x)]
    simpa only [mul_one] using example_12_28 (hasDerivAt_id' x) (Real.hasDerivAt_exp x) hF
  have he : Partial F 1 p = (deriv G x - Partial F 0 p) / exp x := by
    rw [hg.deriv, add_sub_cancel_left, mul_div_cancel_left₀ _ (Real.exp_ne_zero x)]
  refine ⟨hg, ?_, he, Real.exp_pos x, ?_⟩
  · rw [← he]
    have h := hF.hasFDerivAt.hasLineDerivAt (Axis 1)
    rw [p713_l18 h]
    exact h
  · have hlog := Real.hasDerivAt_log (Real.exp_ne_zero x)
    have hp : DifferentiableAt ℝ F !₂[log (exp x), exp x] := by
      rw [Real.log_exp]
      exact hF
    simpa only [Real.log_exp, mul_one, div_eq_mul_inv, p] using
      example_12_28 hlog (hasDerivAt_id' (exp x)) hp

abbrev RecoverTheOuterYPartialAlongTheExponentialGraph := @exercise_12_5_6

theorem exercise_12_5_6_counterexample (x : ℝ) :
    let F := fun q : Rn 2 => q 1
    let p : Rn 2 := !₂[x, exp x]
    DifferentiableAt ℝ F p ∧ HasLineDerivAt ℝ F 0 p (Axis 0) ∧
    HasLineDerivAt ℝ F 1 p (Axis 1) ∧ Partial F 1 p ≠ 0 ∧
    HasDerivAt (fun t => F !₂[t, exp t]) (exp x) x ∧
    deriv (fun t => F !₂[t, exp t]) x ≠ Partial F 0 p := by
  intro F p
  have hx : HasLineDerivAt ℝ F 0 p (Axis 0) := sliceX.mpr (hasDerivAt_const x (exp x))
  have hy : HasLineDerivAt ℝ F 1 p (Axis 1) := sliceY.mpr (hasDerivAt_id' (exp x))
  have hg : HasDerivAt (fun t => F !₂[t, exp t]) (exp x) x := Real.hasDerivAt_exp x
  refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt,
    hx, hy, ?_, hg, ?_⟩
  · rw [p713_l18 hy]
    exact one_ne_zero
  · rw [hg.deriv, p713_l18 hx]
    exact Real.exp_ne_zero x

abbrev SecondProjectionRefutesCancellationAcrossLevels := exercise_12_5_6_counterexample

theorem exercise_12_5_7 {F : Rn 2 → ℝ} (hF : Differentiable ℝ F) (r θ : ℝ) :
    let G := fun q : Rn 2 => F !₂[q 0 * cos (q 1), q 0 * sin (q 1)]
    let p : Rn 2 := !₂[r * cos θ, r * sin θ]
    HasLineDerivAt ℝ G (Partial F 0 p * cos θ + Partial F 1 p * sin θ)
      !₂[r, θ] (Axis 0) ∧
    HasLineDerivAt ℝ G (-Partial F 0 p * r * sin θ + Partial F 1 p * r * cos θ)
      !₂[r, θ] (Axis 1) := by
  intro G p
  constructor
  · apply sliceX.mpr
    simpa only [one_mul] using! example_12_28 ((hasDerivAt_id' r).mul_const (cos θ))
      ((hasDerivAt_id' r).mul_const (sin θ)) (hF p)
  · apply sliceY.mpr
    have h := example_12_28 ((Real.hasDerivAt_cos θ).const_mul r)
      ((Real.hasDerivAt_sin θ).const_mul r) (hF p)
    exact h.congr_deriv (by dsimp only [p]; ring)

abbrev PolarCoordinatePartialsIncludingRadiusZero := @exercise_12_5_7

-- Note 282: these are genuinely different families of rectangles.
theorem note_282 {x y h : ℝ} (hh : |h| < min x y) :
    0 < x + h ∧ 0 < y - h ∧
    2 * (x + h) + 2 * (y - h) = 2 * x + 2 * y ∧
    2 * (x + h) + 2 * y - (2 * x + 2 * y) = 2 * h ∧
    (x + h) * y - x * y = h * y ∧
    (x + h) * (y - h) - x * y = h * (y - x) - h ^ 2 := by
  obtain ⟨hx, hy⟩ := lt_min_iff.mp hh
  refine ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hy).2],
    ?_, ?_, ?_, ?_⟩ <;> ring

abbrev VaryWidthFixingHeightOrPerimeter := @note_282

private theorem areaInPerimeterCoordinates (x P : ℝ) :
    let B := fun q : Rn 2 => q 0 * (q 1 / 2 - q 0)
    DifferentiableAt ℝ B !₂[x, P] ∧
    HasLineDerivAt ℝ B (P / 2 - 2 * x) !₂[x, P] (Axis 0) ∧
    HasLineDerivAt ℝ B (x / 2) !₂[x, P] (Axis 1) := by
  intro B
  have h (i : Fin 2) : DifferentiableAt ℝ (fun q : Rn 2 => q i) !₂[x, P] :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
  have hB : DifferentiableAt ℝ B !₂[x, P] := by
    dsimp only [B, div_eq_mul_inv]
    exact (h 0).mul (((h 1).mul_const (2 : ℝ)⁻¹).sub (h 0))
  refine ⟨hB, sliceX.mpr ?_, sliceY.mpr ?_⟩
  · exact ((hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_sub (P / 2))).congr_deriv
      (by ring)
  · exact ((((hasDerivAt_id' P).div_const (2 : ℝ)).sub_const x).const_mul x).congr_deriv
      (by ring)

theorem exercise_12_5_8_a {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let A := fun q : Rn 2 => q 0 * q 1
    let B := fun q : Rn 2 => q 0 * (q 1 / 2 - q 0)
    let P := 2 * x + 2 * y
    0 < x ∧ x < P / 2 ∧ B !₂[x, P] = P * x / 2 - x ^ 2 ∧
    B !₂[x, P] = A !₂[x, y] ∧
    HasLineDerivAt ℝ A y !₂[x, y] (Axis 0) ∧
    HasLineDerivAt ℝ B (P / 2 - 2 * x) !₂[x, P] (Axis 0) ∧
    Partial B 0 !₂[x, P] = y - x ∧ Partial A 0 !₂[x, y] ≠ Partial B 0 !₂[x, P] := by
  intro A B P
  have ha := (product x y).2.1
  have hb := (areaInPerimeterCoordinates x P).2.1
  refine ⟨hx, by dsimp only [P]; linarith, ?_, ?_, ha, hb, ?_, ?_⟩
  · change x * (P / 2 - x) = _
    ring
  · change x * ((2 * x + 2 * y) / 2 - x) = x * y
    ring
  · rw [p713_l18 hb]
    dsimp only [P]
    ring
  · rw [p713_l18 ha, p713_l18 hb]
    dsimp only [P]
    intro he
    linarith

abbrev EqualRectangleAreasButUnequalWidthPartials := @exercise_12_5_8_a

theorem exercise_12_5_8_b (x y : ℝ) :
    let P := fun q : Rn 2 => 2 * q 0 + 2 * q 1
    let B := fun q : Rn 2 => q 0 * (q 1 / 2 - q 0)
    let G := fun q : Rn 2 => B !₂[q 0, P q]
    let p : Rn 2 := !₂[x, P !₂[x, y]]
    G = (fun q => q 0 * q 1) ∧
    HasLineDerivAt ℝ P 2 !₂[x, y] (Axis 0) ∧ HasLineDerivAt ℝ B (x / 2) p (Axis 1) ∧
    HasLineDerivAt ℝ G (Partial B 0 p + Partial B 1 p * 2) !₂[x, y] (Axis 0) ∧
    HasLineDerivAt ℝ G y !₂[x, y] (Axis 0) := by
  intro P B G p
  have hP : HasLineDerivAt ℝ P 2 !₂[x, y] (Axis 0) := by
    apply sliceX.mpr
    simpa only [mul_one] using! ((hasDerivAt_id' x).const_mul 2).add_const (2 * y)
  obtain ⟨hd, h₁, h₂⟩ := areaInPerimeterCoordinates x (P !₂[x, y])
  have hg : HasLineDerivAt ℝ G (Partial B 0 p + Partial B 1 p * 2) !₂[x, y] (Axis 0) := by
    apply sliceX.mpr
    simpa only [mul_one] using! example_12_28 (hasDerivAt_id' x) (sliceX.mp hP) hd
  refine ⟨?_, hP, h₂, hg, ?_⟩
  · funext q
    change q 0 * ((2 * q 0 + 2 * q 1) / 2 - q 0) = q 0 * q 1
    ring
  · rw [p713_l18 h₁, p713_l18 h₂] at hg
    have he : P !₂[x, y] / 2 - 2 * x + x / 2 * 2 = y := by
      change (2 * x + 2 * y) / 2 - 2 * x + x / 2 * 2 = y
      ring
    rw [he] at hg
    exact hg

abbrev RecoverFixedHeightAreaDerivativeThroughPerimeter := exercise_12_5_8_b

end Bruckner.ElementaryRealAnalysis.Chapter12
