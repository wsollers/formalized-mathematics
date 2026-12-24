import Tao.Analysis2.Chapter07.CountableFailure
import Mathlib.Data.Fintype.EquivFin

/-! Proposition 7.3.3, PDF 170. Positive outer length of the
selected set permits a finite contradiction using 3n translates. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set Function
open scoped ENNReal

variable {s : RationalCosets → ℝ}

theorem lineCountableBound {J : Type} [Countable J] (A : J → Set ℝ) :
    outerLine (⋃ j, A j) ≤ ∑' j, outerLine (A j) := by
  unfold outerLine onLine
  rw [preimage_iUnion]
  exact lemma_7_2_5_x _

theorem p170_l42 (hs : selector s) : outerLine (transversal s) ≠ 0 := by
  intro hz
  have h := (p169_l53 hs).1.trans (lineCountableBound (shortTranslate s))
  simp_rw [p170_l03,hz,tsum_zero] at h
  exact one_ne_zero (le_antisymm h bot_le)

abbrev PositiveSelectedLength := @p170_l42

theorem p170_l44 (hs : selector s) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ≥0∞)⁻¹ < outerLine (transversal s) := by
  obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt (p170_l42 hs)
  refine ⟨n,Nat.pos_of_ne_zero ?_,hn⟩
  rintro rfl
  simp at hn

abbrev SelectedLengthExceedsReciprocal := @p170_l44

theorem p170_l45 (hs : selector s) {n : ℕ} (hn : 0 < n)
    (h : (n : ℝ≥0∞)⁻¹ < outerLine (transversal s))
    (e : Fin (3*n) ↪ ShortRational) :
    outerLine (⋃ i, shortTranslate s (e i)) ≤ 3 ∧
      3 < ∑ i, outerLine (shortTranslate s (e i)) := by
  constructor
  · have sub : (⋃ i, shortTranslate s (e i)) ⊆ selectedUnion s :=
      iUnion_subset fun i => subset_iUnion (shortTranslate s) (e i)
    exact (lemma_7_2_5_vii (preimage_mono sub)).trans (p169_l53 hs).2
  · simp_rw [p170_l03]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h₀ : (↑(3*n) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm := ENNReal.mul_lt_mul_right h₀ (ENNReal.natCast_ne_top _) h
    have eq : (↑(3*n) : ℝ≥0∞) * (n:ℝ≥0∞)⁻¹ = 3 := by
      rw [Nat.cast_mul,mul_assoc,ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hn.ne')
        (ENNReal.natCast_ne_top _),mul_one]
      norm_num
    exact eq.symm.trans_lt hm

abbrev FiniteTranslateExcess := @p170_l45

theorem proposition_7_3_3 :
    ∃ (J : Type) (inst : Fintype J) (A : J → Set ℝ), Pairwise (Disjoint on A) ∧
      outerLine (⋃ j, A j) ≠ ∑ j ∈ @Finset.univ J inst, outerLine (A j) := by
  obtain ⟨s,hs⟩ := p169_l29
  obtain ⟨n,hn,h⟩ := p170_l44 hs
  letI := p170_l10.2
  let e : Fin (3*n) ↪ ShortRational := Fin.valEmbedding.trans (Infinite.natEmbedding _)
  obtain ⟨hu,hl⟩ := p170_l45 hs hn h e
  refine ⟨Fin (3*n),inferInstance,fun i => shortTranslate s (e i),?_,(hu.trans_lt hl).ne⟩
  exact fun _ _ hij => shortDisjoint hs (e.injective.ne hij)

abbrev OuterFiniteAdditivityFails := proposition_7_3_3

end

end Tao.Analysis2.Chapter07
