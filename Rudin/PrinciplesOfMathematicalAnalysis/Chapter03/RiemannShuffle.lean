import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.RiemannEnumeration
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

noncomputable def helper_sign_shuffle (a : ℕ → ℝ) (σ : ℕ → Prop) (n : ℕ) : ℕ :=
  if σ n then theorem_3_54_positive_index a (Nat.count σ n)
  else theorem_3_54_negative_index a (Nat.count (fun k => ¬σ k) n)
noncomputable abbrev InterleavingOfOrderedPositiveAndNegativeTerms := @helper_sign_shuffle

theorem helper_sign_shuffle_injective (a : ℕ → ℝ) (ha : remarks_3_46_conditional a) (σ : ℕ → Prop) :
    Function.Injective (helper_sign_shuffle a σ) := by
  have hi := theorem_3_54_index_properties a ha
  have hp (n : ℕ) : 0 ≤ a (theorem_3_54_positive_index a n) := Nat.nth_mem_of_infinite (theorem_3_54_sign_sets_infinite a ha).1 n
  have hn (n : ℕ) : a (theorem_3_54_negative_index a n) < 0 := Nat.nth_mem_of_infinite (theorem_3_54_sign_sets_infinite a ha).2 n
  intro m n he
  by_cases hm : σ m <;> by_cases hn' : σ n
  · simp only [helper_sign_shuffle,if_pos hm,if_pos hn'] at he
    exact Nat.count_injective hm hn' (hi.1.injective he)
  · simp only [helper_sign_shuffle,if_pos hm,if_neg hn'] at he
    have h := hp (Nat.count σ m)
    rw [he] at h
    exact False.elim (not_le_of_gt (hn _) h)
  · simp only [helper_sign_shuffle,if_neg hm,if_pos hn'] at he
    have h := hp (Nat.count σ n)
    rw [← he] at h
    exact False.elim (not_le_of_gt (hn _) h)
  · simp only [helper_sign_shuffle,if_neg hm,if_neg hn'] at he
    exact Nat.count_injective hm hn' (hi.2.1.injective he)
abbrev OrderedSignInterleavingNeverRepeatsAnIndex := @helper_sign_shuffle_injective

theorem helper_sign_shuffle_surjective (a : ℕ → ℝ) (ha : remarks_3_46_conditional a) (σ : ℕ → Prop)
    (hp : {n | σ n}.Infinite) (hn : {n | ¬σ n}.Infinite) : Function.Surjective (helper_sign_shuffle a σ) := by
  intro j
  have hi := theorem_3_54_index_properties a ha
  by_cases hj : 0 ≤ a j
  · have hj' : j ∈ Set.range (theorem_3_54_positive_index a) := hi.2.2.1 ▸ hj
    obtain ⟨i,rfl⟩ := hj'
    refine ⟨Nat.nth σ i,?_⟩
    simp only [helper_sign_shuffle,if_pos (Nat.nth_mem_of_infinite hp i),Nat.count_nth_of_infinite hp]
  · have hj' : j ∈ Set.range (theorem_3_54_negative_index a) := hi.2.2.2 ▸ (lt_of_not_ge hj)
    obtain ⟨i,rfl⟩ := hj'
    refine ⟨Nat.nth (fun n => ¬σ n) i,?_⟩
    simp only [helper_sign_shuffle,if_neg (Nat.nth_mem_of_infinite hn i),Nat.count_nth_of_infinite hn]
abbrev InfiniteUseOfBothSignsMakesTheInterleavingSurjective := @helper_sign_shuffle_surjective

noncomputable def helper_sign_permutation (a : ℕ → ℝ) (ha : remarks_3_46_conditional a) (σ : ℕ → Prop)
    (hp : {n | σ n}.Infinite) (hn : {n | ¬σ n}.Infinite) : Equiv.Perm ℕ :=
  Equiv.ofBijective (helper_sign_shuffle a σ)
    ⟨helper_sign_shuffle_injective a ha σ,helper_sign_shuffle_surjective a ha σ hp hn⟩
noncomputable abbrev PermutationFromAnInfiniteInterleavingOfBothSigns := @helper_sign_permutation

theorem helper_sign_shuffle_sum (a : ℕ → ℝ) (σ : ℕ → Prop) (n : ℕ) :
    (∑ k ∈ Finset.range n,a (helper_sign_shuffle a σ k)) =
    (∑ k ∈ Finset.range (Nat.count σ n),a (theorem_3_54_positive_index a k)) +
    (∑ k ∈ Finset.range (Nat.count (fun j => ¬σ j) n),a (theorem_3_54_negative_index a k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    by_cases hn : σ n <;>
      simp [Nat.count_succ,helper_sign_shuffle,hn,Finset.sum_range_succ] <;> ring
abbrev InterleavedPartialSumEqualsTheTwoConsumedSignPrefixes := @helper_sign_shuffle_sum

theorem helper_infinite_count_tendsto (σ : ℕ → Prop) (hσ : {n | σ n}.Infinite) : Tendsto (Nat.count σ) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (Nat.nth σ k)] with n hn
  have h := Nat.count_monotone σ hn
  rwa [Nat.count_nth_of_infinite hσ] at h
abbrev CountOfAnInfiniteSignScheduleTendsToInfinity := @helper_infinite_count_tendsto
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
