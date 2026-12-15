import Bridger.RealAnalysisConstructive.Chapter08.Projection
import Mathlib.Analysis.InnerProductSpace.Orthonormal

namespace Bridger.RealAnalysisConstructive.Chapter08
noncomputable section
open Real Finset
open scoped ComplexConjugate

abbrev p299_l03 {n : ℕ} (v w : Fin n → ℝ) := dotProduct v w
variable {n : ℕ}
def definition_8_2_18 (v w : Fin n → ℂ) := ∑ k, v k*conj (w k)
abbrev dotZ := @definition_8_2_18
def p299_l34 (v : Fin n → ℂ) := √(∑ i, ‖v i‖^2)
theorem p299_l35 (v : Fin n → ℂ) : dotZ n v v = (p299_l34 v:ℂ)^2 := by
  simp [dotZ,definition_8_2_18,p299_l34,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_pow,sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
theorem p298_l05 (v : Fin n → ℂ) : p299_l34 v = 1 ↔ dotZ n v v = 1 := by
  rw [p299_l35,← Complex.ofReal_pow,Complex.ofReal_eq_one]
  have h : 0 ≤ p299_l34 v := Real.sqrt_nonneg _
  exact ⟨fun e => by rw [e,one_pow],fun e => by nlinarith⟩
abbrev p298_l46 := @Orthonormal.sum_inner_products_le
abbrev p299_l40 := @norm_inner_le_norm
theorem theorem_8_2_19 (v w : Fin n → ℂ) :
    ‖dotZ n v w‖ ≤ p299_l34 v*p299_l34 w := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

def distPoly (v w : Fin n → ℂ) (a : ℂ) := ∑ i, ‖v i-a*w i‖^2
theorem p299_l44 (v w : Fin n → ℂ) (a : ℂ) :
    distPoly v w a = (∑ i, ‖v i‖^2)-2*(dotZ n v w*conj a).re + ‖a‖^2*(∑ i, ‖w i‖^2) := by
  unfold distPoly dotZ definition_8_2_18
  simp only [sum_mul,Complex.re_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl; intro i _
  simp [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]; ring

theorem remark_8_2_20_counterexample :
    distPoly (fun _ : Fin 1 => Complex.I) (fun _ => 1) Complex.I = 0 ∧
    (1-2*Complex.I*Complex.I+Complex.I^2:ℂ) ≠ 0 := by
  constructor
  · simp [distPoly]
  rw [mul_assoc,Complex.I_mul_I,Complex.I_sq]; norm_num

theorem remark_8_2_20_corrected (v w : Fin n → ℂ) (a : ℂ) :
    let b := ∑ i, ‖w i‖^2
    let q := dotZ n v w / (b:ℂ)
    distPoly v w a = distPoly v w q + b*‖a-q‖^2 ∧ distPoly v w q ≤ distPoly v w a := by
  intro b q
  have p : 0 ≤ b := sum_nonneg fun _ _ => sq_nonneg _
  have e : dotZ n v w = q*b := by
    rcases p.eq_or_lt with z|z
    · have h := theorem_8_2_19 v w
      rw [show p299_l34 w = 0 by change √b = 0; simp [← z],mul_zero] at h
      simp [norm_le_zero_iff.mp h,← z]
    exact (div_mul_cancel₀ _ (by exact_mod_cast z.ne' : (b:ℂ) ≠ 0)).symm
  have E : distPoly v w a = distPoly v w q + b*‖a-q‖^2 := by
    rw [p299_l44,p299_l44,e]
    change _ - _ + _*b = (_ - _ + _*b) + _
    simp [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]; ring
  exact ⟨E,E.symm ▸ le_add_of_nonneg_right (mul_nonneg p (sq_nonneg _))⟩

abbrev remark_8_2_21 := @Chapter06.p226_l58_corrected

def realSystem : ℕ ⊕ ℕ → CF
  | .inl n => liftR fun x => (if n = 0 then 1 else √2)*C n x
  | .inr n => liftR fun x => √2*S (n+1) x

theorem exercise_8_2_1_orthogonal (m n : ℕ) :
    moment (S m) (C n) = 0 ∧ (m ≠ n → moment (S m) (S n) = 0 ∧ moment (C m) (C n) = 0) :=
  ⟨lemma_8_0_1_mixed m n,fun h => by
    simp [lemma_8_0_1_cos_corrected,lemma_8_0_1_sin_corrected,h]⟩

lemma scaledBracket (f g : ℝ → ℝ) (a b : ℝ) :
    bracket (liftR fun x => a*f x) (liftR fun x => b*g x) =
      ↑(a*b*moment f g/(2*π)) := by
  have e (x : ℝ) : liftR (fun x => a*f x) x * conj (liftR (fun x => b*g x) x) =
      ↑(a*b*(f x*g x)) := by simp [liftR]; ring
  unfold bracket definition_8_2_12 moment
  simp_rw [e,intervalIntegral.integral_ofReal,intervalIntegral.integral_const_mul]
  push_cast; rfl
theorem exercise_8_2_1_counterexample (a : ℂ) :
    bracket (fun t => a*S 0 t) (fun t => a*S 0 t) ≠ 1 := by
  simp [S,bracket,definition_8_2_12]
theorem exercise_8_2_1_corrected : orthonormal realSystem := by
  rintro (i|i) (j|j) <;>
    simp [realSystem,scaledBracket,lemma_8_0_1_cos_corrected,lemma_8_0_1_sin_corrected,
      lemma_8_0_1_mixed,mixed,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  all_goals
    split_ifs <;> first | omega | simp_all [pi_ne_zero,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  all_goals field_simp <;> ring

abbrev RealCoordinateProduct := @p299_l03
abbrev ComplexDotProduct := @definition_8_2_18
abbrev ComplexVectorLength := @p299_l34
abbrev VectorSelfProduct := @p299_l35
abbrev ComplexCauchySchwarz := @theorem_8_2_19
abbrev ProjectionPolynomial := @p299_l44
abbrev ImaginaryCrossTerm := @remark_8_2_20_counterexample
abbrev BestProjection := @remark_8_2_20_corrected
abbrev RealCellCauchySchwarz := @remark_8_2_21
abbrev NullSineCannotNormalize := @exercise_8_2_1_counterexample
abbrev RealOrthonormalHarmonics := @exercise_8_2_1_corrected

abbrev UnscaledOrthogonality := @exercise_8_2_1_orthogonal

abbrev UnitVectorLength := @p298_l05
abbrev AbstractBessel := @p298_l46
abbrev AbstractSchwarz := @p299_l40

end
end Bridger.RealAnalysisConstructive.Chapter08
