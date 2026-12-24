import Tao.Analysis2.Chapter06.DerivativeField

/-! Theorem 6.7.2 (PDF 151). After normalization subtract the
identity. The derivative of the remainder vanishes at zero.
Keep the author's bounds 1/(2n²) for the partials and
‖v‖/(2n) for the full derivative in direction v. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Metric

variable {n : ℕ} [NeZero n] {E : Set (RowVector n)}
variable {f g : RowVector n → RowVector n} {A : RowVector n → RowVector n → RowVector n}

def subtractIdentity (f : RowVector n → RowVector n) (x : RowVector n) := f x - x

theorem p151_l13 (h : DerivativeField E f A) (hz : f 0 = 0)
    (hd : HasTotalDerivative E f 0 id) :
    DerivativeField E (subtractIdentity f) (fun x => A x - id) ∧
    subtractIdentity f 0 = 0 ∧ A 0 - id = 0 ∧
    HasTotalDerivative E (subtractIdentity f) 0 0 := by
  have he : A 0 - id = 0 := sub_eq_zero.mpr (lemma_6_2_4
    (by rw [h.domain.interior_eq]; exact hd.1) (h.derivative _ hd.1) hd)
  have hu : DerivativeField E (subtractIdentity f) (fun x => A x - id) := by
    refine ⟨h.domain,fun x hx => ?_,fun v => (h.continuous v).sub (show ContinuousOn (fun _ => v) E from continuousOn_const)⟩
    have ht : x ∈ interior E := by rwa [h.domain.interior_eq]
    have hA := (h.derivative x hx).2.2.1
    have hl : LinearTransformation (A x - id) := by
      constructor
      · intro u v
        simp only [Pi.sub_apply,id_eq,hA.1]
        abel
      · intro u c
        simp only [Pi.sub_apply,id_eq,hA.2,smul_sub]
    exact totalOfFDeriv ht hl ((interiorFDeriv ht (h.derivative x hx)).sub (hasFDerivAt_id x))
  exact ⟨hu,by simp [subtractIdentity,hz],he,he ▸ hu.derivative 0 hd.1⟩

abbrev NormalizedRemainder := @p151_l13

theorem p151_l17 (h : DerivativeField E g A) (hz : 0 ∈ E) (ha : A 0 = 0) :
    ∃ r > 0, ball 0 r ⊆ E ∧
      ∀ j x, x ∈ ball 0 r → ‖A x (basisRow j)‖ ≤ 1/(2*(n:ℝ)^2) := by
  have ht : (0 : RowVector n) ∈ interior E := by rwa [h.domain.interior_eq]
  obtain ⟨r,hr,hs,hb⟩ := p138_l25 (D := fun j y => A y (basisRow j))
    ht (fun j => h.continuous _ _ hz) (by norm_num : (0:ℝ) < 1/2)
  refine ⟨r,hr,hs,fun j x hx => ?_⟩
  have he : (1/2:ℝ)/((n:ℝ)*n) = 1/(2*(n:ℝ)^2) := by ring
  simpa only [ha,Pi.zero_apply,sub_zero,he] using hb j x hx

abbrev SmallDerivativeBall := @p151_l17

theorem p151_l29 {T : RowVector n → RowVector n} (hl : LinearTransformation T)
    (hs : ∀ j, ‖T (basisRow j)‖ ≤ 1/(2*(n:ℝ)^2)) (v : RowVector n) :
    ‖T v‖ ≤ ‖v‖/(2*(n:ℝ)) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [p130_l27 hl v]
  calc
    _ ≤ ∑ j, ‖v j • T (basisRow j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, ‖v‖ * (1/(2*(n:ℝ)^2)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (coordinateLeNorm v j) (hs j) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp

abbrev SmallDirectionalBound := @p151_l29

end

end Tao.Analysis2.Chapter06
