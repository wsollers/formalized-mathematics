import Kinsey.TopologyOfSurfaces.Chapter11.Smooth
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.FinCases

namespace Kinsey.TopologyOfSurfaces.Chapter11
open ContinuousAlternatingMap
noncomputable section

abbrev R3 := Fin 3 → ℝ
abbrev Coeff := R3 → ℝ
abbrev Triple := Fin 3 → Coeff

abbrev definition_11_20_0 := {f : Coeff // Differentiable ℝ f}
abbrev ScalarForm := definition_11_20_0

def definition_11_20_1 (a : Triple) (_ : ∀ i, Differentiable ℝ (a i)) (p u : R3) :=
  ∑ i, a i p * u i
abbrev CovectorValue := definition_11_20_1

def minor (i j : Fin 3) (u v : R3) := u i*v j - u j*v i

def definition_11_20_2 (a : Triple) (_ : ∀ i, Differentiable ℝ (a i)) (p u v : R3) :=
  a 0 p * minor 0 1 u v + a 1 p * minor 2 0 u v + a 2 p * minor 1 2 u v
abbrev AreaFormValue := definition_11_20_2

def definition_11_20_3 (f : ScalarForm) (p u v w : R3) :=
  f.val p * (u 0*minor 1 2 v w + u 1*minor 2 0 v w + u 2*minor 0 1 v w)
abbrev VolumeFormValue := definition_11_20_3

def partialD (i : Fin 3) (f : Coeff) : Coeff := fun p => fderiv ℝ f p (Pi.single i 1)

def gradientCoeffs (f : Coeff) : Triple := fun i => partialD i f
def definition_11_21 (f : Coeff) (_ : Differentiable ℝ f) : Triple := gradientCoeffs f
abbrev ScalarDifferential := definition_11_21

theorem p248_l10 (a : Triple) (h : ∀ i, Differentiable ℝ (a i)) (p u : R3) :
    CovectorValue a h p u = a 0 p*u 0 + a 1 p*u 1 + a 2 p*u 2 :=
  Fin.sum_univ_three _
abbrev ExpandCovector := p248_l10

def p248_l14 (a : Triple) (_ : ∀ i, Differentiable ℝ (a i)) (p u v : R3) :=
  ∑ i, ∑ j, partialD j (a i) p * minor j i u v
abbrev DifferentiateEachCoefficient := p248_l14

theorem theorem_11_22 (i j : Fin 3) (u v : R3) :
    minor i j u v = -minor j i u v := by unfold minor; ring
abbrev ReverseCoordinateOrder := theorem_11_22

theorem p248_l24 (i : Fin 3) (u v : R3) : minor i i u v = 0 := sub_self _
abbrev RepeatedDifferentialVanishes := p248_l24

abbrev EuclideanForm (n k : ℕ) :=
  Chapter02.Point n → Chapter02.Point n [⋀^Fin k]→L[ℝ] ℝ

-- C² added because of Errata Kinsey-007
theorem theorem_11_23_1_corrected {n k : ℕ} {a : EuclideanForm n k}
    (ha : ContDiff ℝ 2 a) : extDeriv (extDeriv a) = 0 :=
  extDeriv_extDeriv ha (by simp)
abbrev TwiceDifferentiatedForm := @theorem_11_23_1_corrected

theorem theorem_11_23_2 {n k : ℕ} {a b : EuclideanForm n k}
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) :
    extDeriv (a+b) = extDeriv a + extDeriv b :=
  funext fun p => extDeriv_add (ha p) (hb p)
abbrev AdditiveExteriorDerivative := @theorem_11_23_2

def dOne (a : Triple) : Triple :=
  ![partialD 0 (a 1) - partialD 1 (a 0),
    partialD 2 (a 0) - partialD 0 (a 2),
    partialD 1 (a 2) - partialD 2 (a 1)]

def dTwo (a : Triple) : Coeff :=
  partialD 2 (a 0) + partialD 1 (a 1) + partialD 0 (a 2)

theorem p249_l05 (a : Triple) (h : ∀ i, Differentiable ℝ (a i)) (p u v : R3) :
    DifferentiateEachCoefficient a h p u v =
      dOne a 0 p * minor 0 1 u v + dOne a 1 p * minor 2 0 u v +
      dOne a 2 p * minor 1 2 u v := by
  simp [DifferentiateEachCoefficient,p248_l14,dOne,Fin.sum_univ_three,minor]
  ring
abbrev CollectAntisymmetricPairs := p249_l05

def wedge12 (a b : Triple) : Coeff := a 0*b 2 + a 1*b 1 + a 2*b 0

theorem p249_l16 (a : Triple) (h : ∀ i, Differentiable ℝ (a i)) :
    wedge12 (ScalarDifferential (a 0) (h 0)) ![1,0,0] +
      wedge12 (ScalarDifferential (a 1) (h 1)) ![0,1,0] +
      wedge12 (ScalarDifferential (a 2) (h 2)) ![0,0,1] = dTwo a := by
  simp [wedge12,ScalarDifferential,definition_11_21,gradientCoeffs,dTwo]
abbrev CyclicTopCoefficient := p249_l16

def times (f : Coeff) (a : Triple) : Triple := fun i => f * a i
def wedge11 (a b : Triple) : Triple :=
  ![a 0*b 1 - a 1*b 0, a 2*b 0 - a 0*b 2, a 1*b 2 - a 2*b 1]

lemma partial_add {f g : Coeff} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3) : partialD i (f+g) = partialD i f + partialD i g := by
  funext p; simp [partialD,fderiv_add (hf p) (hg p)]

lemma partial_sub {f g : Coeff} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3) : partialD i (f-g) = partialD i f - partialD i g := by
  funext p; simp [partialD,fderiv_sub (hf p) (hg p)]

lemma partial_mul {f g : Coeff} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3) : partialD i (f*g) = f*partialD i g + g*partialD i f := by
  funext p; simp [partialD,fderiv_mul (hf p) (hg p)]

lemma mixed {f : Coeff} (hf : ContDiff ℝ 2 f) (i j : Fin 3) :
    partialD i (partialD j f) = partialD j (partialD i f) := by
  funext p
  have hd := (hf.fderiv_right (m := 1) le_rfl).differentiable_one p
  unfold partialD
  rw [fderiv_clm_apply hd (differentiableAt_const (Pi.single j 1)),
    fderiv_clm_apply hd (differentiableAt_const (Pi.single i 1))]
  simpa using (hf.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)
    (Pi.single i 1) (Pi.single j 1)

lemma partial_diff {f : Coeff} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    Differentiable ℝ (partialD i f) :=
  ((hf.fderiv_right (m := 1) le_rfl).differentiable_one).clm_apply
    (differentiable_const (Pi.single i 1))

-- C² added because of Errata Kinsey-007
theorem exercise_11_25_1_sq_corrected {f : Coeff} (h : ContDiff ℝ 2 f) :
    dOne (gradientCoeffs f) = 0 := by
  funext i
  fin_cases i <;> simp [dOne,gradientCoeffs,mixed h 0 1,mixed h 2 0,mixed h 1 2]
abbrev CurlOfGradient := @exercise_11_25_1_sq_corrected

theorem exercise_11_25_1_add {f g : Coeff} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    gradientCoeffs (f+g) = gradientCoeffs f + gradientCoeffs g := funext (partial_add hf hg)
abbrev AddScalarDifferentials := @exercise_11_25_1_add

theorem exercise_11_25_1_mul {f : Coeff} {a : Triple} (hf : Differentiable ℝ f)
    (ha : ∀ i, Differentiable ℝ (a i)) :
    dOne (times f a) = wedge11 (gradientCoeffs f) a + times f (dOne a) := by
  funext i
  fin_cases i <;> simp [dOne,times,wedge11,gradientCoeffs,fun j => partial_mul hf (ha j)]
    <;> ring
abbrev ProductWithScalarForm := @exercise_11_25_1_mul

-- C² added because of Errata Kinsey-007
theorem exercise_11_25_2_sq_corrected {a : Triple} (h : ∀ i, ContDiff ℝ 2 (a i)) :
    dTwo (dOne a) = 0 := by
  simp only [dTwo,dOne,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.tail_cons,Matrix.head_cons]
  rw [partial_sub (partial_diff (h 1) 0) (partial_diff (h 0) 1),
    partial_sub (partial_diff (h 0) 2) (partial_diff (h 2) 0),
    partial_sub (partial_diff (h 2) 1) (partial_diff (h 1) 2),
    mixed (h 1) 2 0,mixed (h 0) 2 1,mixed (h 2) 1 0]
  abel
abbrev DivergenceOfCurl := @exercise_11_25_2_sq_corrected

theorem exercise_11_25_2_add {a b : Triple} (ha : ∀ i, Differentiable ℝ (a i))
    (hb : ∀ i, Differentiable ℝ (b i)) : dOne (a+b) = dOne a + dOne b := by
  funext i
  fin_cases i <;> simp [dOne,fun j => partial_add (ha j) (hb j)] <;> abel
abbrev AddCovectorDifferentials := @exercise_11_25_2_add

theorem exercise_11_25_2_mul {a b : Triple} (ha : ∀ i, Differentiable ℝ (a i))
    (hb : ∀ i, Differentiable ℝ (b i)) :
    dTwo (wedge11 a b) = wedge12 b (dOne a) - wedge12 a (dOne b) := by
  simp only [dTwo,wedge11,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.tail_cons,Matrix.head_cons]
  rw [partial_sub ((ha 0).mul (hb 1)) ((ha 1).mul (hb 0)),
    partial_sub ((ha 2).mul (hb 0)) ((ha 0).mul (hb 2)),
    partial_sub ((ha 1).mul (hb 2)) ((ha 2).mul (hb 1))]
  simp [fun i j => partial_mul (ha i) (hb j),wedge12,dOne]
  ring
abbrev GradedProductOfCovectors := @exercise_11_25_2_mul

abbrev Mixed := Coeff × Triple × Triple × Coeff

def regular (a : Mixed) := Differentiable ℝ a.1 ∧ (∀ i, Differentiable ℝ (a.2.1 i)) ∧
  (∀ i, Differentiable ℝ (a.2.2.1 i)) ∧ Differentiable ℝ a.2.2.2

def wedge (a b : Mixed) : Mixed :=
  (a.1*b.1,
    times a.1 b.2.1 + times b.1 a.2.1,
    times a.1 b.2.2.1 + wedge11 a.2.1 b.2.1 + times b.1 a.2.2.1,
    a.1*b.2.2.2 + wedge12 a.2.1 b.2.2.1 + wedge12 b.2.1 a.2.2.1 + a.2.2.2*b.1)

def signByDegree (a : Mixed) : Mixed := (a.1,-a.2.1,a.2.2.1,-a.2.2.2)
def exterior3 (a : Mixed) : Mixed := (0,gradientCoeffs a.1,dOne a.2.1,dTwo a.2.2.1)

lemma top_add {a b : Triple} (ha : ∀ i, Differentiable ℝ (a i))
    (hb : ∀ i, Differentiable ℝ (b i)) : dTwo (a+b) = dTwo a + dTwo b := by
  simp [dTwo,fun j => partial_add (ha j) (hb j)] <;> abel

lemma top_mul {f : Coeff} {a : Triple} (hf : Differentiable ℝ f)
    (ha : ∀ i, Differentiable ℝ (a i)) :
    dTwo (times f a) = wedge12 (gradientCoeffs f) a + f*dTwo a := by
  simp [dTwo,times,wedge12,gradientCoeffs,fun j => partial_mul hf (ha j)]
  ring

/-- Simultaneously in all bidegrees; `signByDegree` negates precisely the odd components. -/
theorem theorem_11_23_3 {a b : Mixed} (ha : regular a) (hb : regular b) :
    exterior3 (wedge a b) = wedge (exterior3 a) b + wedge (signByDegree a) (exterior3 b) := by
  rcases a with ⟨f,u,v,z⟩
  rcases b with ⟨g,s,t,w⟩
  obtain ⟨hf,hu,hv,hz⟩ := ha
  obtain ⟨hg,hs,ht,hw⟩ := hb
  have hfs : ∀ i, Differentiable ℝ (times f s i) := fun i => hf.mul (hs i)
  have hgu : ∀ i, Differentiable ℝ (times g u i) := fun i => hg.mul (hu i)
  have hft : ∀ i, Differentiable ℝ (times f t i) := fun i => hf.mul (ht i)
  have hgv : ∀ i, Differentiable ℝ (times g v i) := fun i => hg.mul (hv i)
  have wedgeDifferentiable : ∀ i, Differentiable ℝ (wedge11 u s i) := by
    intro i
    fin_cases i
    · exact ((hu 0).mul (hs 1)).sub ((hu 1).mul (hs 0))
    · exact ((hu 2).mul (hs 0)).sub ((hu 0).mul (hs 2))
    · exact ((hu 1).mul (hs 2)).sub ((hu 2).mul (hs 1))
  have sumDifferentiable : ∀ i, Differentiable ℝ ((times f t + wedge11 u s) i) :=
    fun i => (hft i).add (wedgeDifferentiable i)
  simp only [exterior3,wedge,signByDegree,Prod.mk_add_mk,Prod.mk.injEq]
  rw [exercise_11_25_2_add hfs hgu,exercise_11_25_1_mul hf hs,exercise_11_25_1_mul hg hu,
    top_add sumDifferentiable hgv, top_add hft wedgeDifferentiable,
    top_mul hf ht,top_mul hg hv,exercise_11_25_2_mul hu hs]
  refine ⟨by simp,?_,?_,?_⟩
  · funext i; simp [gradientCoeffs,times,partial_mul hf hg] <;> ring
  · have zeroTimes (a : Triple) : times 0 a = 0 := by
      funext i
      simp [times]
    simp only [zeroTimes,zero_add,add_zero]
    funext i; fin_cases i <;> simp [times,wedge11] <;> ring
  · simp [wedge12] <;> ring
abbrev GradedLeibnizInThreeVariables := @theorem_11_23_3

end
end Kinsey.TopologyOfSurfaces.Chapter11
