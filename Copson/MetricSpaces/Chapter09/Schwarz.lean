import Copson.MetricSpaces.Chapter09.InnerForms
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

noncomputable section
namespace Copson.MetricSpaces.Chapter09

-- The alternating term disappears on the diagonal, regardless of its size.
def weightedAreaForm (weight : ℝ) (x y : ℂ) : ℂ :=
  ⟨x.re * y.re + x.im * y.im, weight * (x.im * y.re - x.re * y.im)⟩

lemma weightedAreaLaws (weight : ℝ) : IsInnerForm Complex.ofRealHom (weightedAreaForm weight) where
  addFirst x z y := by
    apply Complex.ext <;> simp [weightedAreaForm] <;> ring
  scaleFirst scalar x y := by
    apply Complex.ext <;> simp [weightedAreaForm, Complex.smul_re, Complex.smul_im,
      smul_eq_mul] <;> ring
  swap x y := by
    apply Complex.ext <;> simp [weightedAreaForm] <;> ring
  nonnegative x := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  definite x := by
    constructor
    · intro null
      apply Complex.normSq_eq_zero.mp
      rw [Complex.normSq_apply]
      exact congrArg Complex.re null
    · rintro rfl
      apply Complex.ext <;> simp [weightedAreaForm]

theorem p145_l12_counterexample :
    ∃ pairing : ℂ → ℂ → ℂ, IsInnerForm Complex.ofRealHom pairing ∧
      (pairing Complex.I Complex.I).re * (pairing 1 1).re < ‖pairing Complex.I 1‖ ^ 2 := by
  refine ⟨weightedAreaForm 2, weightedAreaLaws 2, ?_⟩
  rw [Complex.sq_norm]
  norm_num [weightedAreaForm, Complex.normSq_apply]
abbrev AlternatingTermDefeatsModulusBound := p145_l12_counterexample

theorem p145_l13_counterexample :
    ∃ pairing : ℂ → ℂ → ℂ, IsInnerForm Complex.ofRealHom pairing ∧
      ‖pairing Complex.I 1‖ ^ 2 = (pairing Complex.I Complex.I).re * (pairing 1 1).re ∧
      LinearIndependent ℝ ![Complex.I, (1 : ℂ)] := by
  refine ⟨weightedAreaForm 1, weightedAreaLaws 1, ?_, ?_⟩
  · rw [Complex.sq_norm]
    norm_num [weightedAreaForm, Complex.normSq_apply]
  · rw [linearIndependent_fin2]
    change (1 : ℂ) ≠ 0 ∧ ∀ scalar : ℝ, scalar • (1 : ℂ) ≠ Complex.I
    refine ⟨one_ne_zero, fun scalar equal => ?_⟩
    have imaginary := congrArg Complex.im equal
    simp [Complex.smul_im] at imaginary
abbrev ModulusEqualityWithoutRealDependence := p145_l13_counterexample

private lemma scalarSchwarz {K E : Type*} [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace K E] (x y : E) :
    ‖inner K y x‖ ^ 2 ≤ RCLike.re (inner K x x) * RCLike.re (inner K y y) := by
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq, mul_comm (‖x‖ ^ 2), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

private lemma scalarEquality {K E : Type*} [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace K E] (x y : E) :
    ‖inner K y x‖ ^ 2 = RCLike.re (inner K x x) * RCLike.re (inner K y y) ↔
      ¬ LinearIndependent K ![x, y] := by
  have equalityCase : ‖inner K y x‖ = ‖y‖ * ‖x‖ ↔ y = 0 ∨ ∃ scalar : K, x = scalar • y :=
    (norm_inner_eq_norm_tfae K y x).out 0 2
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq, mul_comm (‖x‖ ^ 2), ← mul_pow,
    sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    equalityCase, linearIndependent_fin2]
  change (y = 0 ∨ ∃ scalar : K, x = scalar • y) ↔
    ¬ (y ≠ 0 ∧ ∀ scalar : K, scalar • y ≠ x)
  constructor
  · rintro (rfl | ⟨scalar, multiple⟩) independent
    · exact independent.1 rfl
    · exact independent.2 scalar multiple.symm
  · intro dependent
    by_cases zero : y = 0
    · exact Or.inl zero
    · right
      by_contra noMultiple
      exact dependent ⟨zero, fun scalar equal => noMultiple ⟨scalar, equal.symm⟩⟩

section ComplexScalars
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {pairing : E → E → ℂ}
  (laws : IsInnerForm (RingHom.id ℂ) pairing)
include laws

-- Complex scalars assumed because of Errata Copson-057.
theorem p145_l12_corrected (x y : E) :
    ‖pairing x y‖ ^ 2 ≤ (pairing x x).re * (pairing y y).re := by
  letI core := complexCore laws
  letI : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (cd := core)
  letI : InnerProductSpace ℂ E := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ E)
  exact scalarSchwarz (K := ℂ) x y
abbrev ComplexFormSchwarz := @p145_l12_corrected

-- Complex scalars assumed because of Errata Copson-057.
theorem p145_l13_corrected (x y : E) :
    ‖pairing x y‖ ^ 2 = (pairing x x).re * (pairing y y).re ↔
      ¬ LinearIndependent ℂ ![x, y] := by
  letI core := complexCore laws
  letI : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (cd := core)
  letI : InnerProductSpace ℂ E := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ E)
  exact scalarEquality (K := ℂ) x y
abbrev ComplexFormEqualityCriterion := @p145_l13_corrected
end ComplexScalars

section RealScalars
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {pairing : E → E → ℂ}
  (laws : IsInnerForm Complex.ofRealHom pairing)
include laws

theorem p145_l12_real (x y : E) :
    (pairing x y).re ^ 2 ≤ (pairing x x).re * (pairing y y).re := by
  letI core := realCore laws
  letI : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (cd := core)
  letI : InnerProductSpace ℝ E := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ E)
  have bound := scalarSchwarz (K := ℝ) x y
  rw [Real.norm_eq_abs, sq_abs] at bound
  exact bound
abbrev RealPartSchwarz := @p145_l12_real

theorem p145_l13_real (x y : E) :
    (pairing x y).re ^ 2 = (pairing x x).re * (pairing y y).re ↔
      ¬ LinearIndependent ℝ ![x, y] := by
  letI core := realCore laws
  letI : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (cd := core)
  letI : InnerProductSpace ℝ E := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ E)
  have criterion := scalarEquality (K := ℝ) x y
  rw [Real.norm_eq_abs, sq_abs] at criterion
  exact criterion
abbrev RealPartEqualityCriterion := @p145_l13_real
end RealScalars

end Copson.MetricSpaces.Chapter09
