import Tao.Analysis2.Chapter04.DiagonalSeries
import Tao.Analysis2.Chapter04.RecenteringBounds

/-! Multiplication of power series, Theorem 4.4.1 (PDF 89–92). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Tao.Analysis1.Chapter07

variable {a r x : ℝ} {c d : ℕ → ℝ} {f g : ℝ → ℝ} {E : Set ℝ}

theorem p092_l32 (a x : ℝ) (c d : ℕ → ℝ) :
    sequenceConvolution (terms a c x) (terms a d x) =
      terms a (sequenceConvolution c d) x := by
  funext n
  unfold sequenceConvolution remark_4_4_2 terms PowerTerm definition_4_1_1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le hmn]

abbrev CollectPowersOnDiagonals := p092_l32

theorem p090_l12 (hf : Expansion E f a r c) (hg : Expansion E g a r d)
    (hx : x ∈ centered a r) : Absolute (terms a c x) ∧ Absolute (terms a d x) :=
  ⟨theorem_4_1_6_b (hf.inside hx),theorem_4_1_6_b (hg.inside hx)⟩

abbrev AbsoluteInsideCommonInterval := @p090_l12

theorem theorem_4_4_1_series (hf : Expansion E f a r c) (hg : Expansion E g a r d)
    (hx : x ∈ centered a r) :
    Absolute (terms a (sequenceConvolution c d) x) ∧
    SumsTo (terms a (sequenceConvolution c d) x) (f x * g x) := by
  obtain ⟨ha,hb⟩ := p090_l12 hf hg hx
  rw [← p092_l32]
  exact p091_l66 ha hb (hf.2.2.2 x hx) (hg.2.2.2 x hx)

abbrev ProductPowerSeriesSum := @theorem_4_4_1_series

theorem theorem_4_4_1 (hf : Expansion (centered a r) f a r c)
    (hg : Expansion (centered a r) g a r d) :
    RealAnalyticOn (centered a r) (f*g) ∧ Expansion (centered a r) (f*g) a r
      (sequenceConvolution c d) := by
  have hh : Expansion (centered a r) (f*g) a r (sequenceConvolution c d) :=
    expansionOfSums hf.1 Subset.rfl (fun _ hx => (theorem_4_4_1_series hf hg hx).2)
  exact ⟨⟨isOpen_Ioo,fun _ hx => exercise_4_2_8_f hh hx⟩,hh⟩

abbrev AnalyticProductExpansion := @theorem_4_4_1

end

end Tao.Analysis2.Chapter04
