import Tao.Analysis2.Chapter06.CurveDerivatives
import Tao.Analysis2.Chapter06.DerivativeMatrixExamples

/-! Example 6.4.2 (PDF 142–143). Combine two scalar maps and
stack their gradients. The Euclidean norm of the combined error
is bounded by the sum of the two scalar errors. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Filter Topology

variable {n : ℕ} [NeZero n]
variable {E : Set (RowVector n)} {f g : RowVector n → ℝ} {x u v : RowVector n}

def gradientAction (u h : RowVector n) := oneRow (rowDot h u)

def HasGradient (E : Set (RowVector n)) (f : RowVector n → ℝ) (x u : RowVector n) :=
  HasTotalDerivative E (scalarMap f) x (gradientAction u)

theorem gradientCoordinates (h : HasGradient E f x u) (hx : x ∈ interior E) (j : Fin n) :
    HasPartial E (scalarMap f) x j (oneRow (u j)) := by
  have ht := (p137_l29 hx h j).1
  simpa [gradientAction,rowDot,basisRowValue] using ht

def combine (f g : RowVector n → ℝ) (x : RowVector n) : RowVector 2 := !₂[f x,g x]
def stack (u v : RowVector n) : RealMatrix 2 n := Matrix.of (fun i j => ![u j,v j] i)

theorem stackedAction (u v z : RowVector n) :
    matrixAction (stack u v) z = !₂[rowDot z u,rowDot z v] := by
  ext i
  rw [p130_l03]
  fin_cases i <;> simp [rowDot,stack,mul_comm]

theorem combinedError (f g : RowVector n → ℝ) (x y u v : RowVector n) :
    relativeError (combine f g) (matrixAction (stack u v)) x y ≤
      relativeError (scalarMap f) (gradientAction u) x y +
      relativeError (scalarMap g) (gradientAction v) x y := by
  unfold relativeError
  rw [← add_div,oneRowNorm,oneRowNorm]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply (normLeTaxicab _).trans
  simp [Fin.sum_univ_two,stackedAction,combine,scalarMap,gradientAction,oneRow]

theorem p143_l04 (hf : HasGradient E f x u) (hg : HasGradient E g x v) :
    HasTotalDerivative E (combine f g) x (matrixAction (stack u v)) := by
  refine ⟨hf.1,hf.2.1,p130_l15 _,?_⟩
  have ht := hf.2.2.2.add hg.2.2.2
  rw [zero_add] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => div_nonneg (norm_nonneg _) (norm_nonneg _)) (fun y => combinedError f g x y u v)

abbrev PairedGradientMatrix := @p143_l04

theorem combineAction (a : RowVector 2) (u v : RowVector n) :
    gradientAction a ∘ matrixAction (stack u v) =
      gradientAction (a 0 • u + a 1 • v) := by
  funext z
  rw [Function.comp_apply,stackedAction,gradientAction,gradientAction]
  congr 1
  rw [rowDot,Fin.sum_univ_two]
  change rowDot z u * a 0 + rowDot z v * a 1 = _
  simp only [rowDot,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul,mul_add,
    Finset.sum_add_distrib,Finset.sum_mul]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem binaryGradient (hf : HasGradient E f x u) (hg : HasGradient E g x v)
    {k : RowVector 2 → ℝ} {a : RowVector 2}
    (hk : HasGradient univ k (combine f g x) a) :
    HasGradient E (k ∘ combine f g) x (a 0 • u + a 1 • v) := by
  have h := relativeChain (mapsTo_univ _ _) (p143_l04 hf hg) hk
  rw [combineAction] at h
  exact h

theorem gradientByPartials {F : Set (RowVector n)} {G : RowVector n → RowVector n}
    (hx : x ∈ interior F)
    (hp : ∀ y ∈ F, ∀ j, HasDerivAt (fun t : ℝ => f (y+t • basisRow j)) (G y j) 0)
    (hc : ∀ j, ContinuousOn (fun y => G y j) F) :
    HasGradient univ f x (G x) := by
  let D (j : Fin n) (y : RowVector n) := oneRow (G y j)
  have hu (j : Fin n) (y) (hy : y ∈ F) : HasPartial univ (scalarMap f) y j (D j y) := by
    rw [p136_l52 (by simp)]
    intro i
    fin_cases i
    exact hp y hy j
  have hd (j) : ContinuousOn (D j) F := oneRowContinuous.comp_continuousOn (hc j)
  have h := theorem_6_3_8 (subset_univ _) hx hu (fun j => hd j _ (interior_subset hx))
  have he : partialLinearization D x = gradientAction (G x) := by
    funext z
    ext i
    fin_cases i
    rw [p140_l10]
    rfl
  rw [he] at h
  exact h

end

end Tao.Analysis2.Chapter06
