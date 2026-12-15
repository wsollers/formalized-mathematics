import Bridger.RealAnalysisConstructive.Chapter08.Phases
import Bridger.RealAnalysisConstructive.Chapter08.Examples

namespace Bridger.RealAnalysisConstructive.Chapter08
noncomputable section
open Real MeasureTheory Set Chapter05
open scoped ComplexConjugate

def definition_8_2_8 (f : CF) (a b : ℝ) (v : ℂ) :=
  RiemannValue (Complex.re ∘ f) a b v.re ∧ RiemannValue (Complex.im ∘ f) a b v.im

lemma components {f : CF} {a b : ℝ} (o : a ≤ b) (h : IntervalIntegrable f volume a b) :
    (∫ t in a..b, f t) =
      (↑(∫ t in a..b, (f t).re) : ℂ)+↑(∫ t in a..b, (f t).im)*Complex.I := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le o] at h
  simp only [intervalIntegral.integral_of_le o]
  change (∫ t in Ioc a b, f t) = ↑(∫ t in Ioc a b, RCLike.re (f t)) + ↑(∫ t in Ioc a b, RCLike.im (f t))*Complex.I
  rw [integral_re h,integral_im h]; exact (Complex.re_add_im _).symm

theorem p296_l36 {f : CF} (h : ContinuousOn f D) : definition_8_2_8 f (-π) π (∫ x in -π..π, f x) := by
  rw [components orderPi (h.intervalIntegrable_of_Icc orderPi)]
  simpa [definition_8_2_8,Function.comp_def] using
    And.intro (p292_l11 (Complex.continuous_re.comp_continuousOn h))
      (p292_l11 (Complex.continuous_im.comp_continuousOn h))

@[fun_prop] lemma contE (k : ℤ) : Continuous (E k) := by unfold E cis; fun_prop
lemma eri (x : ℝ) : (cis x).re = cos x ∧ (cis x).im = sin x := by
  simp [corollary_8_2_4,← Complex.ofReal_cos,← Complex.ofReal_sin]
theorem lemma_8_2_9 (k : ℤ) :
    (∫ t in -π..π, E k t) = if k = 0 then (2*π:ℂ) else 0 := by
  rw [components orderPi ((contE k).intervalIntegrable _ _)]
  simp_rw [E,(eri _).1,(eri _).2,cosInt,oddZero (fun x => sin (k*x)) (by intro x; simp [mul_neg])]
  split_ifs <;> simp

def liftR (f : ℝ → ℝ) : CF := fun x => f x
def coeff (f : CF) (k : ℤ) := (∫ t in -π..π, f t*E (-k) t)/(2*π:ℂ)
def mode (f : CF) (x : ℝ) : ℕ → ℂ
  | 0 => coeff f 0
  | n+1 => coeff f (n+1)*E (n+1) x + coeff f (-(n+1))*E (-(n+1)) x
def definition_8_2_10 (f : CF) (x : ℝ) (N : ℕ) := ∑ k ∈ Finset.range (N+1), mode f x k

theorem p297_l41 (x : ℝ) :
    (cis x+cis (-x))/2 = cos x ∧ (cis x-cis (-x))/(2*Complex.I) = sin x := by
  rw [corollary_8_2_4,corollary_8_2_4,cos_neg,sin_neg,Complex.ofReal_neg]
  constructor <;> field_simp <;> ring

variable {f : ℝ → ℝ}
abbrev Regular (f : ℝ → ℝ) := IntervalIntegrable f volume (-π) π
theorem p297_l42 (h : Regular f) (n : ℕ) :
    coeff (liftR f) n = (A f n-B f n*Complex.I)/2 ∧
    coeff (liftR f) (-(n:ℤ)) = (A f n+B f n*Complex.I)/2 := by
  have k (j : ℤ) : IntervalIntegrable (fun t => liftR f t*E j t) volume (-π) π :=
    (castIntegral h).mul_continuousOn (contE j).continuousOn
  constructor <;> unfold coeff <;> rw [components orderPi (k _)] <;>
    simp [liftR,E,(eri _).1,(eri _).2,A,B,moment,C,S,neg_mul,intervalIntegral.integral_neg] <;>
    ring
theorem p297_l44 (h : Regular f) : coeff (liftR f) 0 = (A f 0:ℂ)/2 := by
  simpa [B,moment,S] using (p297_l42 h 0).1

lemma realPair (h : Regular f) (x : ℝ) (n : ℕ) :
    mode (liftR f) x (n+1) = ↑(term (A f) (B f) (n+1) x) := by
  simp only [mode]
  rw [← Nat.cast_succ,(p297_l42 h _).1,(p297_l42 h _).2]
  simp only [E,Int.cast_neg,Int.cast_natCast,neg_mul,corollary_8_2_4,cos_neg,sin_neg,C,S,term]
  push_cast; ring_nf; simp [Complex.I_sq]; ring

theorem proposition_8_2_11 (h : Regular f) (x : ℝ) (N : ℕ) :
    definition_8_2_10 (liftR f) x N = ↑(definition_8_0_2 f N x) := by
  rw [definition_8_2_10,Finset.sum_range_succ']
  simp_rw [realPair h x]
  simp only [mode,p297_l44 h,definition_8_0_2,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_sum]
  ring

def definition_8_2_12 (f g : CF) := (∫ t in -π..π, f t*conj (g t))/(2*π:ℂ)
abbrev bracket := definition_8_2_12
abbrev Pairable (f g : CF) := IntervalIntegrable (fun t => f t*conj (g t)) volume (-π) π
theorem proposition_8_2_16 (g : CF) (k : ℤ) : coeff g k = bracket g (E k) := by
  simp [bracket,definition_8_2_12,coeff]
def orthogonal (f g : CF) := bracket f g = 0
def orthonormal {ι : Type} [DecidableEq ι] (v : ι → CF) :=
  ∀ j k, bracket (v j) (v k) = if j = k then 1 else 0
theorem proposition_8_2_15 : orthonormal E := by
  intro j k
  have w (x : ℝ) : E j x*conj (E k x) = E (j-k) x := by simp [E,sub_mul,cis_sub]
  unfold bracket definition_8_2_12
  simp_rw [w,lemma_8_2_9,sub_eq_zero]
  split_ifs <;> simp [pi_ne_zero]
abbrev exercise_8_2_2 := proposition_8_2_15

abbrev ComplexCellIntegral := @definition_8_2_8
abbrev ComplexIntegralBridge := @p296_l36
abbrev CharacterIntegral := @lemma_8_2_9
abbrev ComplexCoefficient := @coeff
abbrev SymmetricModes := @mode
abbrev ComplexFourierPolynomial := @definition_8_2_10
abbrev RecoverTrigFromPhases := @p297_l41
abbrev CartesianCoefficients := @p297_l42
abbrev ComplexMean := @p297_l44
abbrev FormalSeriesAgreement := @proposition_8_2_11
abbrev FunctionBracket := @definition_8_2_12
abbrev CoefficientsAreProjections := @proposition_8_2_16
abbrev FunctionOrthogonality := @orthogonal
abbrev OrthonormalFamily := @orthonormal
abbrev CharacterOrthonormality := @proposition_8_2_15
abbrev ExponentialFamilyExercise := @exercise_8_2_2

end
end Bridger.RealAnalysisConstructive.Chapter08
