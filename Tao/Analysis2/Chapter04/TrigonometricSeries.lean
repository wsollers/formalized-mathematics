import Tao.Analysis2.Chapter04.ComplexExponential

/-! Definition 4.7.1 and the complex trigonometric series (PDF 102).
Separate the even and odd terms of the absolutely summable exponentials. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Complex

def definition_4_7_1_cos (z : ℂ) := (complexExp (I*z) + complexExp (-(I*z))) / 2

abbrev complexCos := definition_4_7_1_cos

def definition_4_7_1_sin (z : ℂ) := (complexExp (I*z) - complexExp (-(I*z))) / (2*I)

abbrev complexSin := definition_4_7_1_sin

def cosineTerms (z : ℂ) (n : ℕ) := (-1:ℂ)^n * z^(2*n) / ((2*n).factorial:ℂ)

def sineTerms (z : ℂ) (n : ℕ) := (-1:ℂ)^n * z^(2*n+1) / ((2*n+1).factorial:ℂ)

theorem p102_l27 (z : ℂ) (n : ℕ) :
    complexExpTerm (I*z) (2*n) = cosineTerms z n ∧
    complexExpTerm (I*z) (2*n+1) = I * sineTerms z n ∧
    complexExpTerm (-(I*z)) (2*n) = cosineTerms z n ∧
    complexExpTerm (-(I*z)) (2*n+1) = -(I * sineTerms z n) := by
  have hp : (I*z)^(2*n) = (-1:ℂ)^n * z^(2*n) := by
    rw [mul_pow,pow_mul I,I_sq]
  have hn : (-(I*z))^(2*n) = (I*z)^(2*n) := by rw [pow_mul,neg_sq,← pow_mul]
  unfold complexExpTerm cosineTerms sineTerms
  rw [pow_succ (I*z) (2*n),pow_succ (-(I*z)) (2*n),pow_succ z (2*n),hn,hp]
  exact ⟨rfl,by ring,rfl,by ring⟩

abbrev ImaginaryExponentPowers := p102_l27

theorem expParity (z : ℂ) :
    Summable (fun n => complexExpTerm z (2*n)) ∧
    Summable (fun n => complexExpTerm z (2*n+1)) := by
  have h := (exercise_4_6_12_absolute z).of_norm
  exact ⟨h.comp_injective (i := fun n => 2*n) (by intro a b h; dsimp at h; omega),
    h.comp_injective (i := fun n => 2*n+1) (by intro a b h; dsimp at h; omega)⟩

theorem p102_l37 (z : ℂ) :
    HasSum (cosineTerms z) (complexCos z) ∧ HasSum (sineTerms z) (complexSin z) := by
  obtain ⟨h₁,h₂⟩ := expParity (I*z)
  obtain ⟨h₃,h₄⟩ := expParity (-(I*z))
  have hp : complexExp (I*z) = (∑' n, cosineTerms z n) + I * (∑' n, sineTerms z n) := by
    rw [complexExp,definition_4_6_15,← tsum_even_add_odd h₁ h₂,← tsum_mul_left]
    simp only [(p102_l27 z _).1,(p102_l27 z _).2.1]
  have hn : complexExp (-(I*z)) = (∑' n, cosineTerms z n) - I * (∑' n, sineTerms z n) := by
    rw [complexExp,definition_4_6_15,← tsum_even_add_odd h₃ h₄,← tsum_mul_left]
    simp only [(p102_l27 z _).2.2.1,(p102_l27 z _).2.2.2,tsum_neg,sub_eq_add_neg]
  have hc := h₁.congr (fun n => (p102_l27 z n).1)
  have hs := (h₂.div_const I).congr (g := sineTerms z) (fun n => by
    rw [(p102_l27 z n).2.1,mul_div_cancel_left₀ _ I_ne_zero])
  constructor
  · rw [complexCos,definition_4_7_1_cos,hp,hn,show
      ((∑' n, cosineTerms z n) + I * (∑' n, sineTerms z n) +
       ((∑' n, cosineTerms z n) - I * (∑' n, sineTerms z n))) / 2 =
        ∑' n, cosineTerms z n by ring]
    exact hc.hasSum
  · rw [complexSin,definition_4_7_1_sin,hp,hn,show
      ((∑' n, cosineTerms z n) + I * (∑' n, sineTerms z n) -
       ((∑' n, cosineTerms z n) - I * (∑' n, sineTerms z n))) / (2*I) =
        ∑' n, sineTerms z n by field_simp; ring]
    exact hs.hasSum

abbrev ComplexTrigonometricSeries := p102_l37

end

end Tao.Analysis2.Chapter04
