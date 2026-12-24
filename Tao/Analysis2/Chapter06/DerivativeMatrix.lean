import Tao.Analysis2.Chapter06.DifferentiabilityFromPartials

/-! PDF 140–141. Form the gradient of a scalar map, and arrange
the component gradients in rows or the coordinate derivatives
in columns. The resulting matrix acts by the total derivative. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Filter Topology

variable {m n : ℕ} [NeZero m] [NeZero n]
variable {E F : Set (RowVector n)} {x : RowVector n}
variable {f : RowVector n → RowVector m} {D : Fin n → RowVector n → RowVector m}

def p140_l03 (d : Fin n → ℝ) : RowVector n := WithLp.toLp 2 d

abbrev gradientRow := @p140_l03

def rowDot (x y : RowVector n) := ∑ j, x j * y j

def scalarMap (g : RowVector n → ℝ) (x : RowVector n) : RowVector 1 := !₂[g x]

theorem p140_l07 {g : RowVector n → ℝ} {G : RowVector n → RowVector n}
    (hFE : F ⊆ E) (hx : x ∈ interior F)
    (hp : ∀ j y, y ∈ F → HasPartial E (scalarMap g) y j !₂[G y j])
    (hc : ContinuousOn G F) (v : RowVector n) :
    Tendsto (fun t : ℝ => (g (x+t • v) - g x)/t) (𝓝[>] 0) (𝓝 (rowDot v (G x))) := by
  let P (j : Fin n) (y : RowVector n) : RowVector 1 := !₂[G y j]
  have hu (j : Fin n) : ContinuousOn (P j) F := by
    have hv : Continuous (fun w : RowVector n => (!₂[w j] : RowVector 1)) := by
      apply rowContinuous
      intro i
      fin_cases i
      simpa using! PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j
    exact hv.comp_continuousOn hc
  have h := (p139_l59 (D := P) hFE hx hp hu v).2
  have ht := rowTendsto.mp h 0
  simpa [rayQuotient,scalarMap,rowDot,rowSumAt,P,div_eq_inv_mul] using ht

abbrev GradientDirectionalFormula := @p140_l07

def p140_l37 (D : Fin n → RowVector n → RowVector m) (x : RowVector n) : RealMatrix m n :=
  Matrix.of (fun i j => D j x i)

abbrev derivativeMatrix := @p140_l37

theorem p140_l10 (D : Fin n → RowVector n → RowVector m) (x v : RowVector n) (i : Fin m) :
    partialLinearization D x v i = ∑ j, v j * D j x i := by
  rw [partialLinearization,p138_l03,rowSumAt]
  rfl

abbrev LinearizationByComponents := @p140_l10

theorem p140_l35 (D : Fin n → RowVector n → RowVector m) (x : RowVector n) :
    partialLinearization D x = matrixAction (derivativeMatrix D x) := by
  funext v
  ext i
  rw [p140_l10,p130_l03]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

abbrev LinearizationAsMatrix := @p140_l35

theorem p140_l68 (hFE : F ⊆ E) (hx : x ∈ interior F)
    (hp : ∀ j y, y ∈ F → HasPartial E f y j (D j y)) (hc : ∀ j, ContinuousOn (D j) F)
    (v : RowVector n) :
    HasTotalDerivative E f x (matrixAction (derivativeMatrix D x)) ∧
    HasDirectional E f x v (matrixAction (derivativeMatrix D x) v) ∧
    transposeRow (matrixAction (derivativeMatrix D x) v) =
      matrixProduct (derivativeMatrix D x) (transposeRow v) := by
  have h := theorem_6_3_8 hFE hx hp (fun j => hc j x (interior_subset hx))
  rw [p140_l35] at h
  exact ⟨h,lemma_6_3_5 (interior_mono hFE hx) h v,p129_l34 ..⟩

abbrev MatrixDirectionalDerivative := @p140_l68

theorem p140_l71 (D : Fin n → RowVector n → RowVector m) (x : RowVector n)
    (i : Fin m) (j : Fin n) : derivativeMatrix D x i j = transposeRow (D j x) i 0 := rfl

abbrev DerivativeColumns := @p140_l71

theorem p141_l04 (D : Fin n → RowVector n → RowVector m) (x : RowVector n) (i : Fin m) :
    derivativeMatrix D x i = (gradientRow (fun j => D j x i)).ofLp := rfl

abbrev DerivativeRows := @p141_l04

theorem p141_l14 (D : Fin n → RowVector n → RowVector 1) (x : RowVector n) :
    derivativeMatrix D x = asRowMatrix (gradientRow (fun j => D j x 0)) := by
  ext i j
  fin_cases i
  rfl

abbrev ScalarJacobianGradient := @p141_l14

end

end Tao.Analysis2.Chapter06
