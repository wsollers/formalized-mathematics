import Tao.Analysis2.Chapter04.PositiveSineZero
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Construction of π, Definition 4.7.4 and Euler's formula (PDF 103–104).
Use closedness of the positive zero set and strict decrease of cosine.
The resulting period also proves the observation on PDF 101. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Complex

def positiveSineZeros := {x : ℝ | 0 < x ∧ Real.sin x = 0}

theorem p103_l48 : positiveSineZeros.Nonempty ∧
    ∃ c : ℝ, 0 < c ∧ positiveSineZeros ⊆ Ici c := by
  obtain ⟨c,hc,h⟩ := exercise_4_7_2
  exact ⟨lemma_4_7_3,c,hc,fun x hx => le_of_not_gt (fun ht => h x ⟨hx.1,ht⟩ hx.2)⟩

abbrev PositiveSineZerosBound := p103_l48

theorem p103_l50 : IsClosed positiveSineZeros := by
  obtain ⟨c,hc,hs⟩ := p103_l48.2
  have he : positiveSineZeros = Ici c ∩ Real.sin ⁻¹' {0} := by
    exact Set.ext fun x => ⟨fun h => ⟨hs h,h.2⟩,fun h => ⟨hc.trans_le h.1,h.2⟩⟩
  rw [he]
  exact isClosed_Ici.inter (isClosed_singleton.preimage p103_l16.1)

abbrev PositiveSineZerosClosed := p103_l50

def definition_4_7_4 := sInf positiveSineZeros

abbrev firstSineZero := definition_4_7_4

theorem positiveZerosBoundedBelow : BddBelow positiveSineZeros :=
  ⟨0,fun _ hx => hx.1.le⟩

theorem p104_l06 : 0 < firstSineZero ∧ Real.sin firstSineZero = 0 :=
  p103_l50.csInf_mem p103_l48.1 positiveZerosBoundedBelow

abbrev FirstSineZeroPositive := p104_l06

theorem p104_l07 {x : ℝ} (hx : x ∈ Ioo 0 firstSineZero) : 0 < Real.sin x := by
  apply p103_l37 hx.1
  intro t ht h
  apply (ht.2.trans_lt hx.2).not_ge
  exact csInf_le positiveZerosBoundedBelow ⟨ht.1,h⟩

abbrev SinePositiveBeforePi := @p104_l07

theorem p104_l09 : StrictAntiOn Real.cos (Icc 0 firstSineZero) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) p103_l16.2.1.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(theorem_4_7_2_b x).2.deriv]
  exact neg_neg_of_pos (p104_l07 hx)

abbrev CosineDecreasesToPi := p104_l09

theorem p104_l10 : Real.cos firstSineZero = -1 := by
  have h := p104_l09 (left_mem_Icc.mpr p104_l06.1.le)
    (right_mem_Icc.mpr p104_l06.1.le) p104_l06.1
  rw [theorem_4_7_2_e.2] at h
  have hs := (theorem_4_7_2_a firstSineZero).1
  rw [p104_l06.2] at hs
  nlinarith

abbrev CosineAtPi := p104_l10

theorem p104_l13 : complexExp ((firstSineZero:ℂ)*I) = -1 := by
  rw [mul_comm,(theorem_4_7_2_f firstSineZero).1,p104_l10,p104_l06.2,
    ofReal_zero,ofReal_neg,ofReal_one,mul_zero,add_zero]

abbrev EulerIdentity := p104_l13

theorem p101_l03 : ¬ Function.Injective complexExp := by
  let z := (firstSineZero:ℂ)*I
  have hz : z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr p104_l06.1.ne') I_ne_zero
  have he : complexExp (z+z) = complexExp 0 := by
    rw [exercise_4_6_12_add,complexExpZero,show complexExp z = -1 from p104_l13]
    norm_num
  intro h
  have ht := h he
  rw [← two_mul] at ht
  exact mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hz ht

abbrev ComplexExponentialNotInjective := p101_l03

end

end Tao.Analysis2.Chapter04
