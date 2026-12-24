import Tao.Analysis2.Chapter06.GradientPair

/-! Example 6.4.2 and Exercise 6.4.4, PDF 142–144. Apply
the chain rule to multiplication, addition, subtraction and division
after pairing the scalar functions. The quotient needs a nonzero
denominator at the point. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set

variable {n : ℕ} [NeZero n]
variable {E : Set (RowVector n)} {f g : RowVector n → ℝ} {x u v : RowVector n}

def multiplyPair (z : RowVector 2) := z 0 * z 1

theorem p143_l11 (z : RowVector 2) :
    HasGradient univ multiplyPair z !₂[z 1,z 0] := by
  apply gradientByPartials (G := fun y => !₂[y 1,y 0]) (F := univ) (by simp)
  · intro y _ j
    have h := (coordinateAlongLine y j 0).mul (coordinateAlongLine y j 1)
    fin_cases j <;> simpa [multiplyPair] using! h
  · intro j
    fin_cases j <;> simp <;> fun_prop

abbrev MultiplicationGradient := p143_l11

theorem p143_l13 (f g : RowVector n → ℝ) (u v : RowVector n) (x : RowVector n) :
    matrixProduct (asRowMatrix (!₂[g x,f x] : RowVector 2)) (stack u v) =
      asRowMatrix (g x • u + f x • v) := by
  ext i j
  simp [matrixProduct,definition_6_1_11,asRowMatrix,stack,Fin.sum_univ_two]

abbrev ProductGradientMatrix := @p143_l13

theorem example_6_4_2 (hf : HasGradient E f x u) (hg : HasGradient E g x v) :
    HasGradient E (f*g) x (g x • u + f x • v) := by
  have h := binaryGradient hf hg (p143_l11 (combine f g x))
  have he : multiplyPair ∘ combine f g = f*g := by
    funext z
    simp [multiplyPair,combine]
  rw [he] at h
  simpa [combine] using h

abbrev GradientProductRule := @example_6_4_2

theorem sumGradient (z : RowVector 2) :
    HasGradient univ (fun w => w 0 + w 1) z !₂[1,1] := by
  apply gradientByPartials (G := fun _ => !₂[1,1]) (F := univ) (by simp)
  · intro y _ j
    have h := (coordinateAlongLine y j 0).add (coordinateAlongLine y j 1)
    fin_cases j <;> simpa using! h
  · exact fun _ => continuousOn_const

theorem differenceGradient (z : RowVector 2) :
    HasGradient univ (fun w => w 0 - w 1) z !₂[1,-1] := by
  apply gradientByPartials (G := fun _ => !₂[1,-1]) (F := univ) (by simp)
  · intro y _ j
    have h := (coordinateAlongLine y j 0).sub (coordinateAlongLine y j 1)
    fin_cases j <;> simpa using! h
  · exact fun _ => continuousOn_const

theorem p143_l22 (hf : HasGradient E f x u) (hg : HasGradient E g x v) :
    HasGradient E (f+g) x (u+v) ∧ HasGradient E (f-g) x (u-v) := by
  constructor
  · simpa using! binaryGradient hf hg (sumGradient (combine f g x))
  · simpa [sub_eq_add_neg] using! binaryGradient hf hg (differenceGradient (combine f g x))

abbrev GradientSumDifferenceRules := @p143_l22

def dividePair (z : RowVector 2) := z 0 / z 1
def quotientGradient (z : RowVector 2) : RowVector 2 := !₂[z 1 / z 1 ^ 2, -z 0 / z 1 ^ 2]

theorem ratioGradient (z : RowVector 2) (hz : z 1 ≠ 0) :
    HasGradient univ dividePair z (quotientGradient z) := by
  let F := {w : RowVector 2 | w 1 ≠ 0}
  have ho : IsOpen F := isOpen_ne_fun (by fun_prop) continuous_const
  apply gradientByPartials (F := F) (by rw [ho.interior_eq]; exact hz)
  · intro y hy j
    have h := (coordinateAlongLine y j 0).div (coordinateAlongLine y j 1)
      (by simpa using (show y 1 ≠ 0 from hy))
    fin_cases j <;> simpa [quotientGradient,dividePair] using! h
  · intro j
    have h (w) (hw : w ∈ F) : w 1 ^ 2 ≠ 0 := pow_ne_zero 2 (show w 1 ≠ 0 from hw)
    fin_cases j <;> simp [quotientGradient] <;>
      exact ContinuousOn.div (by fun_prop) (by fun_prop) h

theorem exercise_6_4_4 (hf : HasGradient E f x u) (hg : HasGradient E g x v) (h : g x ≠ 0) :
    HasGradient E (f/g) x (((g x)^2)⁻¹ • (g x • u - f x • v)) := by
  have he : ((g x)^2)⁻¹ • (g x • u - f x • v) =
      (g x / (g x)^2) • u + (-f x / (g x)^2) • v := by
    rw [smul_sub,smul_smul,smul_smul,div_eq_inv_mul,div_eq_inv_mul,mul_neg,neg_smul,
      sub_eq_add_neg]
  rw [he]
  have hu := binaryGradient hf hg (ratioGradient (combine f g x) (by simpa [combine] using h))
  have hv : dividePair ∘ combine f g = f/g := by
    funext z
    simp [dividePair,combine]
  rw [hv] at hu
  simpa [quotientGradient,combine] using hu

abbrev GradientQuotientRule := @exercise_6_4_4

end

end Tao.Analysis2.Chapter06
