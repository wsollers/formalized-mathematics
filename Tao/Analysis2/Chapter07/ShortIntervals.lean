import Tao.Analysis2.Chapter07.OuterOnLine

/-! Remark 7.2.10, PDF 167. First use the infimum of cover prices,
then construct the intervals by hand from an enumeration of ℚ. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set
open scoped ENNReal

theorem remark_7_2_10 {ε : ℝ} (he : 0 < ε) :
    ∃ (J : Type), Countable J ∧ ∃ a b : J → ℝ,
      (∀ j, a j ≤ b j) ∧ rationalPoints ⊆ ⋃ j, Ioo (a j) (b j) ∧
      (∑' j, ENNReal.ofReal (b j - a j)) < ENNReal.ofReal ε := by
  have hz : outer (onLine rationalPoints) = 0 := example_7_2_9
  obtain ⟨J,hJ,B,hB,hv⟩ := chooseBoxCover
    (show outer (onLine rationalPoints) ≠ ∞ by rw [hz]; exact ENNReal.zero_ne_top)
    (ENNReal.ofReal_pos.mpr he)
  refine ⟨J,hJ,fun j => (B j).lo 0,fun j => (B j).hi 0,fun j => (B j).ordered 0,?_,?_⟩
  · intro x hx
    have hx' : (fun _ => x) ∈ onLine rationalPoints := hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hB hx')
    exact mem_iUnion.mpr ⟨j,hj 0⟩
  · rw [hz,zero_add] at hv
    simpa only [cost,boxVolume,definition_7_2_1_volume,Fin.prod_univ_one] using hv

abbrev ArbitrarilyShortRationalCover := @remark_7_2_10

theorem p167_l39 {ε : ℝ} (he : 0 < ε) :
    ∃ a b : ℕ → ℝ, (∀ j, a j < b j) ∧ rationalPoints ⊆ ⋃ j, Ioo (a j) (b j) ∧
      HasSum (fun j => b j - a j) (ε / 2) ∧ ε / 2 < ε := by
  obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
  let w (j : ℕ) := ε / 2 / 2 / 2 ^ j
  have hw (j) : 0 < w j := by unfold w; positivity
  let a (j : ℕ) := (q j : ℝ) - w j / 2
  let b (j : ℕ) := (q j : ℝ) + w j / 2
  have ha (j) : a j < q j := sub_lt_self _ (half_pos (hw j))
  have hb (j) : (q j : ℝ) < b j := lt_add_of_pos_right _ (half_pos (hw j))
  refine ⟨a,b,fun j => (ha j).trans (hb j),?_,?_,half_lt_self he⟩
  · rintro _ ⟨r,rfl⟩
    obtain ⟨j,rfl⟩ := hq r
    exact mem_iUnion.mpr ⟨j,ha j,hb j⟩
  · have eq : (fun j => b j - a j) = w := by funext j; unfold a b; ring
    rw [eq]
    exact hasSum_geometric_two' _

abbrev ExplicitRationalCover := @p167_l39

end

end Tao.Analysis2.Chapter07
