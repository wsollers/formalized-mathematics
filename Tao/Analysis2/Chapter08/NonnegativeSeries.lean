import Tao.Analysis2.Chapter08.NonnegativeAddition

/-! PDF 189. Induction proves the finite case. Increasing
partial sums then suffice, including when the answer is infinite. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} [NeZero n] {Ω : Set (Coordinates n)}
variable {f : ℕ → Coordinates n → ℝ≥0∞}

theorem p189_l46 {I : Type} (hΩ : Lebesgue Ω) {g : I → Coordinates n → ℝ≥0∞}
    (hg : ∀ i, NonnegativeMeasurable Ω (g i)) (S : Finset I) :
    NonnegativeMeasurable Ω (fun x => ∑ i ∈ S, g i x) ∧
    nonnegativeIntegral Ω (fun x => ∑ i ∈ S, g i x) =
      ∑ i ∈ S, nonnegativeIntegral Ω (g i) := by
  induction S using Finset.induction_on with
  | empty =>
    have hz := castSimpleMeasurable (zeroSimple hΩ) (fun _ _ => le_rfl)
    simp only [Finset.sum_empty]
    exact ⟨by simpa using hz,integralZero hΩ⟩
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨measurableAdd (hg i) ih.1,(lemma_8_2_10 (hg i) ih.1).trans
      (congrArg (nonnegativeIntegral Ω (g i) + ·) ih.2)⟩

abbrev FiniteNonnegativeSum := @p189_l46

theorem corollary_8_2_11 (hf : ∀ k, NonnegativeMeasurable Ω (f k)) :
    NonnegativeMeasurable Ω (fun x => ∑' k, f k x) ∧
    nonnegativeIntegral Ω (fun x => ∑' k, f k x) = ∑' k, nonnegativeIntegral Ω (f k) := by
  let F (k : ℕ) (x : Coordinates n) := ∑ j ∈ Finset.range k, f j x
  have h (k) := p189_l46 (nonnegativeDomain (hf 0)) hf (Finset.range k)
  have hm : ∀ k, NonnegativeMeasurable Ω (F k) := fun k => (h k).1
  have hmono (x) : Monotone (fun k => F k x) :=
    fun _ _ hij => Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hij)
  have he : (fun x => ∑' k, f k x) = fun x => ⨆ k, F k x := by
    funext x
    exact ENNReal.tsum_eq_iSup_nat
  rw [he]
  refine ⟨measurableSup hm,?_⟩
  rw [(theorem_8_2_9 hm (fun x _ => hmono x)).2.2,ENNReal.tsum_eq_iSup_nat]
  exact iSup_congr fun k => (h k).2

abbrev IntegralOfNonnegativeSeries := @corollary_8_2_11
abbrev exercise_8_2_3 := @corollary_8_2_11
abbrev VerifyNonnegativeSeries := @exercise_8_2_3

theorem remark_8_2_12 :
    ∃ f : ℕ → Coordinates 1 → ℝ≥0∞, (∀ k, NonnegativeMeasurable univ (f k)) ∧
      nonnegativeIntegral univ (fun x => ∑' k, f k x) = ∞ ∧
      (∑' k, nonnegativeIntegral univ (f k)) = ∞ := by
  obtain ⟨g,hg,he⟩ := (remark_8_2_5 (p171_l33 (n := 1)).2 (fun _ => 0)).2
  have h (k : ℕ) : NonnegativeMeasurable univ ((fun _ : ℕ => g) k) := hg
  have ht : (∑' _ : ℕ, nonnegativeIntegral univ g) = ∞ := by
    rw [he]
    exact top_unique (ENNReal.le_tsum (f := fun _ : ℕ => ∞) 0)
  exact ⟨fun _ => g,h,(corollary_8_2_11 h).2.trans ht,ht⟩

abbrev BothSeriesIntegralsCanDiverge := remark_8_2_12

end

end Tao.Analysis2.Chapter08
