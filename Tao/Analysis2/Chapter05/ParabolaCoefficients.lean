import Tao.Analysis2.Chapter05.PeriodicParabola
import Tao.Analysis2.Chapter05.ContinuousTrigFourier
import Tao.Analysis2.Chapter05.DifferentiableFourierSeries
import Mathlib.Analysis.PSeries

/-! Exercise 5.5.2(a), PDF 123. Integrate twice by parts.
Only the boundary jump of the first derivative contributes. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter04 Complex Set

variable {n : ℤ} {f g : ℝ → ℂ}

theorem transformParts (n : ℤ) (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ x, HasDerivAt f (g x) x) :
    unitCoefficient f n * angularFactor (-n:ℤ) =
      f 1 - f 0 - unitCoefficient g n := by
  let multiplier := angularFactor (-n : ℤ)
  let slope := fun x => character (-n) x * multiplier
  have characterRule : ∀ x, HasDerivAt (character (-n)) (slope x) x :=
    fun x => harmonicDerivative ((-n : ℤ) : ℝ) x
  have continuousSlope : Continuous slope := (p113_l29 (-n)).2.mul continuous_const
  obtain ⟨z, firstArea, secondArea⟩ := p110_l36_parts zero_le_one
    (continuousComplexArea zero_le_one hg)
    (continuousComplexArea zero_le_one continuousSlope)
    (unitComplexPrimitive hd) (unitComplexPrimitive characterRule)
  have firstValue : z = unitCoefficient g n := firstArea.unique (unitCoefficientArea hg n)
  have same : f * slope = fun x => multiplier * (f x * character (-n) x) := by
    funext x
    rw [Pi.mul_apply]
    unfold slope
    ring
  have start : character (-n) 0 = 1 := harmonicAtZero _
  have finish : character (-n) 1 = 1 := harmonicAtOne _
  rw [same, finish, start, mul_one, mul_one, firstValue] at secondArea
  rw [mul_comm]
  exact ((unitCoefficientArea hf n).scale multiplier).unique secondArea

def lineAsComplex (t : ℝ) := (descendingLine t:ℂ)

theorem lineContinuous : Continuous lineAsComplex := by
  unfold lineAsComplex descendingLine
  fun_prop

theorem lineDerivative (x : ℝ) : HasDerivAt lineAsComplex (-2) x := by
  simpa using! (descendingLineDerivative x).ofReal_comp

theorem lineTransform (hn : n ≠ 0) :
    unitCoefficient lineAsComplex n * angularFactor (-n:ℤ) = -2 := by
  rw [transformParts n lineContinuous (g := fun _ => -2) continuous_const lineDerivative,
    show unitCoefficient (fun _ => -2) n = 0 from
      (unitCoefficientAgreement (constantInput (-2)) n).trans
        ((constantCoefficient (-2) n).trans (if_neg (Ne.symm hn)))]
  norm_num [lineAsComplex,descendingLine]

theorem quadraticTransform (hn : n ≠ 0) :
    ContinuousFourierTransform parabolaInput n * angularFactor (-n:ℤ)^2 = -8 := by
  have hc : Continuous (fun t => lineAsComplex t ^ 2) := lineContinuous.pow 2
  have hg : Continuous (fun t => -4 * lineAsComplex t) := continuous_const.mul lineContinuous
  have hd (x : ℝ) : HasDerivAt (fun t => lineAsComplex t ^ 2) (-4 * lineAsComplex x) x := by
    convert! (lineDerivative x).pow 2 using 1
    norm_num
    ring
  have he : ContinuousFourierTransform parabolaInput n =
      unitCoefficient (fun t => lineAsComplex t ^ 2) n := by
    have first := fourierCharacterArea parabolaInput n
    have second := unitCoefficientArea hc n
    rw [first.unique (continuousComplexArea zero_le_one
      (parabolaContinuous.2.mul (p113_l29 (-n)).2)),
      second.unique (continuousComplexArea zero_le_one (hc.mul (p113_l29 (-n)).2))]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    dsimp only [parabolaInput]
    simp only [parabolaFormula ht,ofReal_pow,lineAsComplex]
  have hu : unitCoefficient (fun t => -4 * lineAsComplex t) n =
      -4 * unitCoefficient lineAsComplex n := by
    have scaled := unitCoefficientArea hg n
    simp_rw [mul_assoc] at scaled
    exact scaled.unique ((unitCoefficientArea lineContinuous n).scale (-4))
  have ha : lineAsComplex 1 ^ 2 - lineAsComplex 0 ^ 2 = 0 := by
    norm_num [lineAsComplex,descendingLine]
  rw [he,sq,← mul_assoc,transformParts n hc hg hd,ha,hu]
  linear_combination 4 * lineTransform hn

theorem parabolaTransform (hn : n ≠ 0) :
    ContinuousFourierTransform parabolaInput n = 2 / ((firstSineZero:ℂ)^2 * (n:ℂ)^2) := by
  have hp := ofReal_ne_zero.mpr p104_l06.1.ne'
  have hk : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have ha : angularFactor (-n:ℤ)^2 = -4 * ((firstSineZero:ℂ)^2 * (n:ℂ)^2) := by
    unfold angularFactor
    rw [mul_pow,I_sq]
    push_cast
    ring
  have he := quadraticTransform hn
  rw [ha] at he
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero 2 hp) (pow_ne_zero 2 hk))).mpr
  linear_combination -he / 4

theorem parabolaTrigCoefficients (k : ℕ) :
    cosineCoefficient periodicParabola (k+1) = 4 / ((firstSineZero:ℂ)^2 * ((k:ℂ)+1)^2) ∧
    sineCoefficient periodicParabola (k+1) = 0 := by
  have hn : ((k+1:ℕ):ℤ) ≠ 0 := by omega
  obtain ⟨hp,hm⟩ := continuousTrigCoefficients parabolaInput (k+1)
  rw [parabolaTransform hn,Int.cast_natCast,Nat.cast_add,Nat.cast_one] at hp
  rw [parabolaTransform (neg_ne_zero.mpr hn),Int.cast_neg,Int.cast_natCast,
    Nat.cast_add,Nat.cast_one,neg_sq] at hm
  dsimp only [parabolaInput] at hp hm
  constructor
  · linear_combination -(hp+hm)
  · apply mul_left_cancel₀ I_ne_zero
    rw [mul_zero]
    linear_combination hp-hm

end

end Tao.Analysis2.Chapter05
