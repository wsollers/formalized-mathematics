import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.AppendixC

open scoped ContDiff NNReal

variable {V W X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {a : V} {F G : V → W} {A B : V →L[ℝ] W}

theorem exercise_C_1 (hA : HasFDerivAt F A a) (hB : HasFDerivAt F B a) : A = B := hA.unique hB
abbrev UniqueTotalDerivative := @exercise_C_1

theorem exercise_C_2_a (h : DifferentiableAt ℝ F a) : ContinuousAt F a := h.continuousAt
abbrev DifferentiableContinuous := @exercise_C_2_a

theorem exercise_C_2_b (c : W) (a : V) : HasFDerivAt (fun _ : V => c) (0 : V →L[ℝ] W) a :=
  hasFDerivAt_const c a
abbrev DerivativeConstant := @exercise_C_2_b

theorem exercise_C_2_c (hF : HasFDerivAt F A a) (hG : HasFDerivAt G B a) :
    HasFDerivAt (F + G) (A + B) a := hF.add hG
abbrev DerivativeSum := @exercise_C_2_c

theorem exercise_C_2_d {f g : V → ℝ} {L P : V →L[ℝ] ℝ} (hf : HasFDerivAt f L a) (hg : HasFDerivAt g P a) :
    HasFDerivAt (f * g) (f a • P + g a • L) a := hf.mul hg
abbrev DerivativeProduct := @exercise_C_2_d

theorem exercise_C_2_e {f g : V → ℝ} {L P : V →L[ℝ] ℝ} (hf : HasFDerivAt f L a) (hg : HasFDerivAt g P a)
    (hn : g a ≠ 0) : HasFDerivAt (f / g) ((g a ^ 2)⁻¹ • (g a • L - f a • P)) a := by
  have he : (g a ^ 2)⁻¹ • (g a • L - f a • P) =
      f a • (-(g a ^ 2)⁻¹ • P) + (g a)⁻¹ • L := by
    ext v
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, smul_eq_mul]
    field_simp
    ring
  rw [he, show f / g = f * ((fun z : ℝ => z⁻¹) ∘ g) by funext x; exact div_eq_mul_inv _ _]
  exact exercise_C_2_d hf ((hasDerivAt_inv hn).comp_hasFDerivAt a hg)
abbrev DerivativeQuotient := @exercise_C_2_e

theorem exercise_C_2_f (T : V →L[ℝ] W) (v : V) : HasFDerivAt T T v := T.hasFDerivAt
abbrev DerivativeLinear := @exercise_C_2_f

theorem exercise_C_2_g {b : V × W → X} (hb : IsBoundedBilinearMap ℝ b) (v : V) (w : W) :
    ∃ D : V × W →L[ℝ] X, HasFDerivAt b D (v, w) ∧ ∀ x y, D (x, y) = b (v, y) + b (x, w) :=
  ⟨hb.deriv (v, w), hb.hasFDerivAt (v, w), fun x y => hb.deriv_apply (v, w) (x, y)⟩
abbrev DerivativeBilinear := @exercise_C_2_g

theorem proposition_C_3 {H : W → X} {D : W →L[ℝ] X} (hF : HasFDerivAt F A a) (hH : HasFDerivAt H D (F a)) :
    HasFDerivAt (H ∘ F) (D.comp A) a := hH.comp a hF
abbrev TotalChainRule := @proposition_C_3

theorem exercise_C_5_a {U : Set V} {f g : V → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (c : ℝ) :
    ContDiffOn ℝ ∞ (f + g) U ∧ ContDiffOn ℝ ∞ (c • f) U ∧ ContDiffOn ℝ ∞ (f * g) U :=
  ⟨hf.add hg, hf.const_smul c, hf.mul hg⟩
abbrev SmoothArithmetic := @exercise_C_5_a

theorem exercise_C_5_c {U : Set V} {f g : V → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hne : ∀ x ∈ U, g x ≠ 0) : ContDiffOn ℝ ∞ (f / g) U := hf.div hg hne
abbrev SmoothQuotient := @exercise_C_5_c

theorem corollary_C_30 {U : Set V} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) : LocallyLipschitzOn U F := by
  intro x hx
  obtain ⟨K, s, hs, h⟩ := (hF.contDiffAt (hU.mem_nhds hx)).exists_lipschitzOnWith
  exact ⟨K, s, mem_nhdsWithin_of_mem_nhds hs, h⟩
abbrev LocalLipschitzFromDerivative := @corollary_C_30

theorem lemma_C_35 {M : Type*} [MetricSpace M] [Nonempty M] [CompleteSpace M] {G : M → M} {K : ℝ≥0}
    (h : ContractingWith K G) : ∃! x, G x = x :=
  ⟨ContractingWith.fixedPoint G h, h.fixedPoint_isFixedPt, fun _ hx => h.fixedPoint_unique hx⟩
abbrev ContractionFixedPoint := @lemma_C_35

end Lee.IntroductionToSmoothManifolds.AppendixC
