import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.RiemannParts
import Mathlib.Data.Nat.Nth
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology

theorem theorem_3_54_sign_sets_infinite (a : ℕ → ℝ) (ha : remarks_3_46_conditional a) :
    {n | 0 ≤ a n}.Infinite ∧ {n | a n<0}.Infinite := by
  have hd := theorem_3_54_parts_diverge a ha
  constructor
  · by_contra h
    have hf := Set.not_infinite.mp h
    have hp : Function.HasFiniteSupport (theorem_3_54_positive a) := by
      apply hf.subset
      intro n hn
      by_contra hnn
      have hnneg : a n<0 := lt_of_not_ge hnn
      have he : theorem_3_54_positive a n=0 := by
        simp [theorem_3_54_positive,abs_of_neg hnneg]
      exact hn he
    exact hd.1 ((helper_nonnegative_series_iff _ (fun n => (theorem_3_54_parts a n).1)).mpr
      (summable_of_hasFiniteSupport hp))
  · by_contra h
    have hf := Set.not_infinite.mp h
    have hp : Function.HasFiniteSupport (theorem_3_54_negative a) := by
      apply hf.subset
      intro n hn
      by_contra hnn
      have hnpos : 0 ≤ a n := le_of_not_gt hnn
      have he : theorem_3_54_negative a n=0 := by
        simp [theorem_3_54_negative,abs_of_nonneg hnpos]
      exact hn he
    exact hd.2 ((helper_nonnegative_series_iff _ (fun n => (theorem_3_54_parts a n).2.1)).mpr
      (summable_of_hasFiniteSupport hp))
abbrev InfinitelyManyNonnegativeAndNegativeTerms := @theorem_3_54_sign_sets_infinite

noncomputable def theorem_3_54_positive_index (a : ℕ → ℝ) : ℕ → ℕ := Nat.nth (fun n => 0 ≤ a n)
noncomputable abbrev NonnegativeTermIndicesInSourceOrder := @theorem_3_54_positive_index
noncomputable def theorem_3_54_negative_index (a : ℕ → ℝ) : ℕ → ℕ := Nat.nth (fun n => a n<0)
noncomputable abbrev NegativeTermIndicesInSourceOrder := @theorem_3_54_negative_index

theorem theorem_3_54_index_properties (a : ℕ → ℝ) (ha : remarks_3_46_conditional a) :
    StrictMono (theorem_3_54_positive_index a) ∧ StrictMono (theorem_3_54_negative_index a) ∧
    Set.range (theorem_3_54_positive_index a)={n | 0 ≤ a n} ∧
    Set.range (theorem_3_54_negative_index a)={n | a n<0} := by
  have h := theorem_3_54_sign_sets_infinite a ha
  exact ⟨Nat.nth_strictMono h.1,Nat.nth_strictMono h.2,
    Nat.range_nth_of_infinite h.1,Nat.range_nth_of_infinite h.2⟩
abbrev PositiveNegativeEnumerationIsIncreasingAndExhaustive := @theorem_3_54_index_properties

theorem theorem_3_54_enumerated_unbounded (a : ℕ → ℝ) (ha : remarks_3_46_conditional a) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, a (theorem_3_54_positive_index a i)) atTop atTop ∧
    Tendsto (fun n => ∑ i ∈ Finset.range n, -a (theorem_3_54_negative_index a i)) atTop atTop := by
  have hi := theorem_3_54_index_properties a ha
  have hp (n : ℕ) : 0 ≤ a (theorem_3_54_positive_index a n) :=
    Nat.nth_mem_of_infinite (theorem_3_54_sign_sets_infinite a ha).1 n
  have hq (n : ℕ) : a (theorem_3_54_negative_index a n)<0 :=
    Nat.nth_mem_of_infinite (theorem_3_54_sign_sets_infinite a ha).2 n
  have hd := theorem_3_54_parts_diverge a ha
  constructor
  · apply (not_summable_iff_tendsto_nat_atTop_of_nonneg hp).mp
    intro h
    have hs : Summable (theorem_3_54_positive a) := by
      have hz : ∀ n ∉ Set.range (theorem_3_54_positive_index a), theorem_3_54_positive a n=0 := by
        intro n hn
        have hn' : a n<0 := by rw [hi.2.2.1] at hn; exact lt_of_not_ge hn
        simp [theorem_3_54_positive,abs_of_neg hn']
      apply (hi.1.injective.summable_iff hz).mp
      simpa only [Function.comp_def,theorem_3_54_positive,abs_of_nonneg (hp _),add_self_div_two] using h
    exact hd.1 ((helper_nonnegative_series_iff _ (fun n => (theorem_3_54_parts a n).1)).mpr hs)
  · apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => (neg_pos.mpr (hq n)).le)).mp
    intro h
    have hs : Summable (theorem_3_54_negative a) := by
      have hz : ∀ n ∉ Set.range (theorem_3_54_negative_index a), theorem_3_54_negative a n=0 := by
        intro n hn
        have hn' : 0 ≤ a n := by rw [hi.2.2.2] at hn; exact le_of_not_gt hn
        simp [theorem_3_54_negative,abs_of_nonneg hn']
      apply (hi.2.1.injective.summable_iff hz).mp
      have he (n : ℕ) : theorem_3_54_negative a (theorem_3_54_negative_index a n) =
            -a (theorem_3_54_negative_index a n) := by
          dsimp [theorem_3_54_negative]
          rw [abs_of_neg (hq n)]
          ring
      simpa only [Function.comp_def,he] using h
    exact hd.2 ((helper_nonnegative_series_iff _ (fun n => (theorem_3_54_parts a n).2.1)).mpr hs)
abbrev DeletingZeroTermsPreservesPositiveAndNegativeDivergence := @theorem_3_54_enumerated_unbounded

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
