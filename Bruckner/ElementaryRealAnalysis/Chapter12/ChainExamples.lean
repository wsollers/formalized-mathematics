import Bruckner.ElementaryRealAnalysis.Chapter12.Partials
import Bruckner.ElementaryRealAnalysis.Chapter12.Differentials
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-! §12.5.1. A path schema is expressed by the arguments of the functions
in a composite. The inputs to an outer differential need derivatives only
on the selected coordinate line. All hypotheses are local. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Real

namespace ChainExamples

theorem sliceX {f : Rn 2 → ℝ} {x y d : ℝ} :
    HasLineDerivAt ℝ f d !₂[x, y] (Axis 0) ↔ HasDerivAt (fun a => f !₂[a, y]) d x := by
  have he (h : ℝ) : (!₂[x, y] : Rn 2) + h • Axis 0 = !₂[x + h, y] := by
    ext i
    rw [p713_l08]
    fin_cases i <;> simp
  rw [hasLineDerivAt_iff_tendsto_slope_zero, hasDerivAt_iff_tendsto_slope_zero]
  simp only [he]

theorem sliceY {f : Rn 2 → ℝ} {x y d : ℝ} :
    HasLineDerivAt ℝ f d !₂[x, y] (Axis 1) ↔ HasDerivAt (fun b => f !₂[x, b]) d y := by
  have he (h : ℝ) : (!₂[x, y] : Rn 2) + h • Axis 1 = !₂[x, y + h] := by
    ext i
    rw [p713_l08]
    fin_cases i <;> simp
  rw [hasLineDerivAt_iff_tendsto_slope_zero, hasDerivAt_iff_tendsto_slope_zero]
  simp only [he]

theorem pair {x y : ℝ → ℝ} {a b t : ℝ} (hx : HasDerivAt x a t) (hy : HasDerivAt y b t) :
    HasDerivAt (fun u => (!₂[x u, y u] : Rn 2)) !₂[a, b] t := by
  have h : HasDerivAt (fun u => ![x u, y u]) ![a, b] t := by
    refine hasDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · exact hx
    · exact hy
  let L := (CartesianCoordinateEquivalence 2).symm.toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt t h

theorem square (x : ℝ) : HasDerivAt (fun u => u ^ 2) (2 * x) x := by
  simpa using hasDerivAt_pow 2 x

theorem cube (x : ℝ) : HasDerivAt (fun u => u ^ 3) (3 * x ^ 2) x := by
  simpa using hasDerivAt_pow 3 x

theorem polynomial (x y : ℝ) :
    let P := fun q : Rn 2 => q 0 ^ 2 + q 1 ^ 3
    DifferentiableAt ℝ P !₂[x, y] ∧
    HasLineDerivAt ℝ P (2 * x) !₂[x, y] (Axis 0) ∧
    HasLineDerivAt ℝ P (3 * y ^ 2) !₂[x, y] (Axis 1) := by
  intro P
  have h (i : Fin 2) : DifferentiableAt ℝ (fun q : Rn 2 => q i) !₂[x, y] :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
  exact ⟨((h 0).pow 2).add ((h 1).pow 3), sliceX.mpr ((square x).add_const (y ^ 3)),
    sliceY.mpr ((cube y).const_add (x ^ 2))⟩

theorem product (x y : ℝ) :
    let P := fun q : Rn 2 => q 0 * q 1
    DifferentiableAt ℝ P !₂[x, y] ∧
    HasLineDerivAt ℝ P y !₂[x, y] (Axis 0) ∧
    HasLineDerivAt ℝ P x !₂[x, y] (Axis 1) := by
  intro P
  have h (i : Fin 2) : DifferentiableAt ℝ (fun q : Rn 2 => q i) !₂[x, y] :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
  refine ⟨(h 0).mul (h 1), sliceX.mpr ?_, sliceY.mpr ?_⟩
  · simpa only [one_mul] using! (hasDerivAt_id' x).mul_const y
  · simpa only [mul_one] using! (hasDerivAt_id' y).const_mul x

end ChainExamples

open ChainExamples

theorem p750_l42 {n : ℕ} {u : Rn n → ℝ} {p : Rn n} {du : Rn n →L[ℝ] ℝ}
    (hu : HasFDerivAt u du p) :
    HasFDerivAt (fun q => exp (u q)) (exp (u p) • du) p :=
  (Real.hasDerivAt_exp (u p)).comp_hasFDerivAt p hu

abbrev ExponentialChainOnDifferentials := @p750_l42

-- (43)–(44): i = 0 selects x → u → z; i = 1 selects y → u → z.
theorem example_12_26 {u : Rn 2 → ℝ} {F : ℝ → ℝ} {p : Rn 2} {i : Fin 2} {a b : ℝ}
    (hu : HasLineDerivAt ℝ u a p (Axis i)) (hF : HasDerivAt F b (u p)) :
    HasLineDerivAt ℝ (fun q => F (u q)) (b * a) p (Axis i) := by
  unfold HasLineDerivAt at hu ⊢
  exact hF.comp_of_eq 0 hu (by simp)

abbrev OneIntermediatePartialChain := @example_12_26

theorem example_12_27 (x y : ℝ) :
    let G := fun q : Rn 2 => sin (q 0 ^ 2 + q 1 ^ 3)
    HasLineDerivAt ℝ G (2 * x * cos (x ^ 2 + y ^ 3)) !₂[x, y] (Axis 0) ∧
    HasLineDerivAt ℝ G (3 * y ^ 2 * cos (x ^ 2 + y ^ 3)) !₂[x, y] (Axis 1) := by
  obtain ⟨_, hx, hy⟩ := polynomial x y
  have h := Real.hasDerivAt_sin (x ^ 2 + y ^ 3)
  constructor
  · rw [mul_comm (2 * x)]
    exact example_12_26 hx h
  · rw [mul_comm (3 * y ^ 2)]
    exact example_12_26 hy h

abbrev SineOfSquarePlusCubePartials := example_12_27

-- (45): the parameter has one derivative; both paths contribute.
theorem example_12_28 {x y : ℝ → ℝ} {F : Rn 2 → ℝ} {t a b : ℝ}
    (hx : HasDerivAt x a t) (hy : HasDerivAt y b t)
    (hF : DifferentiableAt ℝ F !₂[x t, y t]) :
    HasDerivAt (fun u => F !₂[x u, y u])
      (Partial F 0 !₂[x t, y t] * a + Partial F 1 !₂[x t, y t] * b) t := by
  have h := hF.hasFDerivAt.comp_hasDerivAt t (pair hx hy)
  rw [definition_12_22 hF] at h
  exact h

abbrev TwoPathsFromOneParameter := @example_12_28

theorem example_12_29 (t : ℝ) :
    let G := fun u : ℝ => u ^ 2 * u ^ 3
    G = (fun u => u ^ 5) ∧
    HasDerivAt G (t ^ 3 * (2 * t) + t ^ 2 * (3 * t ^ 2)) t ∧
    HasDerivAt G (5 * t ^ 4) t := by
  intro G
  obtain ⟨hP, hx, hy⟩ := product (t ^ 2) (t ^ 3)
  have h := example_12_28 (square t) (cube t) hP
  rw [p713_l18 hx, p713_l18 hy] at h
  refine ⟨by funext u; dsimp only [G]; ring, h, ?_⟩
  rw [show 5 * t ^ 4 = t ^ 3 * (2 * t) + t ^ 2 * (3 * t ^ 2) by ring]
  exact h

abbrev TwoPowerPathsGiveFifthPowerDerivative := example_12_29

-- (46) for either i = 0 (vary s) or i = 1 (vary t).
theorem example_12_30 {x y F : Rn 2 → ℝ} {p : Rn 2} {i : Fin 2} {a b : ℝ}
    (hx : HasLineDerivAt ℝ x a p (Axis i)) (hy : HasLineDerivAt ℝ y b p (Axis i))
    (hF : DifferentiableAt ℝ F !₂[x p, y p]) :
    HasLineDerivAt ℝ (fun q => F !₂[x q, y q])
      (Partial F 0 !₂[x p, y p] * a + Partial F 1 !₂[x p, y p] * b) p (Axis i) := by
  unfold HasLineDerivAt at hx hy ⊢
  simpa only [zero_smul, add_zero] using
    (example_12_28 (F := F) hx hy (by simpa only [zero_smul, add_zero] using hF))

abbrev TwoIntermediatePartialChain := @example_12_30

-- On PDF 754 the plus between the last two forms should be an equals sign.
theorem example_12_31_corrected (s t : ℝ) :
    let G := fun q : Rn 2 => (q 0 * q 1) ^ 2 + exp (q 0 * q 1) ^ 3
    G = (fun q => (q 0 * q 1) ^ 2 + exp (3 * q 0 * q 1)) ∧
    HasLineDerivAt ℝ G (2 * (s * t) * t + 3 * exp (s * t) ^ 2 * (t * exp (s * t)))
      !₂[s, t] (Axis 0) ∧
    HasLineDerivAt ℝ G (2 * s * t ^ 2 + 3 * t * exp (3 * s * t)) !₂[s, t] (Axis 0) := by
  intro G
  have hexp (a b : ℝ) : exp (3 * a * b) = exp (a * b) ^ 3 := by
    rw [show 3 * a * b = a * b + a * b + a * b by ring, Real.exp_add, Real.exp_add]
    ring
  have hx := (product s t).2.1
  have hy := example_12_26 hx (Real.hasDerivAt_exp (s * t))
  obtain ⟨hP, h₁, h₂⟩ := polynomial (s * t) (exp (s * t))
  have h := example_12_30 hx hy hP
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
  rw [p713_l18 h₁, p713_l18 h₂] at h
  refine ⟨by funext q; exact congrArg ((q 0 * q 1) ^ 2 + ·) (hexp (q 0) (q 1)).symm, ?_, ?_⟩
  · rw [mul_comm t (exp (s * t))]
    exact h
  · rw [hexp, show 2 * s * t ^ 2 + 3 * t * exp (s * t) ^ 3 =
        2 * (s * t) * t + 3 * exp (s * t) ^ 2 * (exp (s * t) * t) by ring]
    exact h

abbrev SquareAndExponentialChainCorrected := example_12_31_corrected

theorem example_12_31_counterexample :
    let G := fun q : Rn 2 => (q 0 * q 1) ^ 2 + exp (q 0 * q 1) ^ 3
    HasLineDerivAt ℝ G 3 !₂[0, 1] (Axis 0) ∧
    ¬ HasLineDerivAt ℝ G
      (2 * 0 * 1 ^ 2 + 3 * exp (2 * 0 * 1) * 1 * exp (0 * 1) +
        2 * 0 * 1 ^ 2 + 3 * 1 * exp (3 * 0 * 1)) !₂[0, 1] (Axis 0) := by
  intro G
  have h : HasLineDerivAt ℝ G 3 !₂[0, 1] (Axis 0) := by
    simpa [G] using (example_12_31_corrected 0 1).2.2
  refine ⟨h, fun h' => ?_⟩
  have he := h.lineDeriv.symm.trans h'.lineDeriv
  norm_num [Real.exp_zero] at he

abbrev PrintedExponentialDerivativeCountsBothForms := example_12_31_counterexample

theorem p754_l19 (s t : ℝ) :
    HasDerivAt (fun a => (a * t) ^ 2 + exp (3 * a * t))
      (2 * s * t ^ 2 + 3 * t * exp (3 * s * t)) s := by
  have hu := (hasDerivAt_id' s).mul_const t
  have hv := ((hasDerivAt_id' s).const_mul 3).mul_const t
  exact ((hu.fun_pow 2).fun_add hv.exp).congr_deriv (by norm_num <;> ring)

abbrev DirectCheckOnTheSimplifiedExponentialSlice := p754_l19

end Bruckner.ElementaryRealAnalysis.Chapter12
