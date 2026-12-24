import Tao.Analysis2.Chapter06.PartialDerivatives

/-! Remark 6.3.6 and Exercise 6.3.3, PDF 136, 137 and 141.
The homogeneous cubic quotient has a derivative along every
line at zero. Its directional values fail additivity. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Filter Topology

def cubicQuotient (z : RowVector 2) : RowVector 1 := !₂[z 0 ^ 3 / (z 0 ^ 2 + z 1 ^ 2)]

theorem cubicAtOrigin : cubicQuotient 0 = 0 := by
  ext i
  fin_cases i
  simp [cubicQuotient]

theorem cubicHomogeneous (t : ℝ) (v : RowVector 2) :
    cubicQuotient (t • v) = t • cubicQuotient v := by
  by_cases ht : t = 0
  · rw [ht,zero_smul,zero_smul,cubicAtOrigin]
  ext i
  fin_cases i
  simp [cubicQuotient]
  rw [mul_pow,mul_pow,mul_pow,← mul_add,pow_succ t 2,mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero 2 ht),mul_div_assoc]

theorem exercise_6_3_3_direction (v : RowVector 2) :
    HasDirectional univ cubicQuotient 0 v (cubicQuotient v) := by
  refine ⟨by simp,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [rayQuotient,zero_add,cubicAtOrigin,sub_zero,cubicHomogeneous,inv_smul_smul₀ (ne_of_gt ht)]

abbrev CubicQuotientAllDirections := exercise_6_3_3_direction

theorem exercise_6_3_3_partial (j : Fin 2) :
    HasPartial univ cubicQuotient 0 j (cubicQuotient (basisRow j)) := by
  refine exercise_6_3_2.mpr ⟨exercise_6_3_3_direction _,?_⟩
  have he (v : RowVector 2) : cubicQuotient (-v) = -cubicQuotient v := by
    simpa using cubicHomogeneous (-1) v
  rw [← he]
  exact exercise_6_3_3_direction _

abbrev CubicQuotientAllPartials := exercise_6_3_3_partial

theorem cubicNotAdditive :
    cubicQuotient (basisRow 0 + basisRow 1) ≠
      cubicQuotient (basisRow 0) + cubicQuotient (basisRow 1) := by
  intro h
  have he := congrArg (fun z : RowVector 1 => z 0) h
  norm_num [cubicQuotient,basisRowValue] at he

theorem exercise_6_3_3 : ¬∃ L, HasTotalDerivative univ cubicQuotient 0 L := by
  rintro ⟨L,hL⟩
  have he : cubicQuotient = L := by
    funext v
    exact tendsto_nhds_unique (exercise_6_3_3_direction v).2 (lemma_6_3_5 (by simp) hL v).2
  apply cubicNotAdditive
  rw [he,hL.2.2.1.1]

abbrev CubicQuotientNotDifferentiable := exercise_6_3_3

theorem remark_6_3_6 :
    ∃ f : RowVector 2 → RowVector 1, (∀ v, ∃ a, HasDirectional univ f 0 v a) ∧
      (∀ j, ∃ a, HasPartial univ f 0 j a) ∧ ¬∃ L, HasTotalDerivative univ f 0 L :=
  ⟨cubicQuotient,fun v => ⟨_,exercise_6_3_3_direction v⟩,
    fun j => ⟨_,exercise_6_3_3_partial j⟩,exercise_6_3_3⟩

abbrev DirectionalAndPartialInsufficient := remark_6_3_6

end

end Tao.Analysis2.Chapter06
