import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.RiemannBlocks
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.RiemannEndpointLimits
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

theorem helper_prefix_increases_on (u : ℕ → ℝ) (m n : ℕ) (hmn : m ≤ n)
    (h : ∀ i,m ≤ i → i < n → 0 ≤ u i) : helper_prefix u m ≤ helper_prefix u n := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
  intro i hi hn
  exact h i (by simpa only [Finset.mem_range,not_lt] using hn) (Finset.mem_range.mp hi)
abbrev PartialSumsIncreaseAcrossNonnegativeTerms := @helper_prefix_increases_on

theorem helper_prefix_decreases_on (u : ℕ → ℝ) (m n : ℕ) (hmn : m ≤ n)
    (h : ∀ i,m ≤ i → i < n → u i ≤ 0) : helper_prefix u n ≤ helper_prefix u m := by
  have hh := helper_prefix_increases_on (fun i => -u i) m n hmn (fun i hi hj => neg_nonneg.mpr (h i hi hj))
  simpa only [helper_prefix,Finset.sum_neg_distrib,neg_le_neg_iff] using hh
abbrev PartialSumsDecreaseAcrossNonpositiveTerms := @helper_prefix_decreases_on

theorem helper_shuffle_term_sign (a : ℕ → ℝ) (ha : remarks_3_46_conditional a) (σ : ℕ → Prop) (n : ℕ) :
    (σ n → 0 ≤ a (helper_sign_shuffle a σ n)) ∧ (¬σ n → a (helper_sign_shuffle a σ n) ≤ 0) := by
  constructor
  · intro h
    rw [helper_sign_shuffle,if_pos h]
    exact Nat.nth_mem_of_infinite (theorem_3_54_sign_sets_infinite a ha).1 _
  · intro h
    rw [helper_sign_shuffle,if_neg h]
    exact (Nat.nth_mem_of_infinite (theorem_3_54_sign_sets_infinite a ha).2 _).le
abbrev InterleavedTermSignMatchesTheSchedule := @helper_shuffle_term_sign

theorem helper_shuffle_block_bounds (a : ℕ → ℝ) (ha : remarks_3_46_conditional a)
    (P Q : ℕ → ℕ) (hP : StrictMono P) (hQ : StrictMono Q) (k n : ℕ)
    (hlo : P k+Q k ≤ n) (hhi : n ≤ P (k+1)+Q (k+1)) :
    min (helper_prefix (fun i => a (helper_sign_shuffle a (helper_block_schedule P Q) i)) (P k+Q k))
      (helper_prefix (fun i => a (helper_sign_shuffle a (helper_block_schedule P Q) i)) (P (k+1)+Q (k+1))) ≤
      helper_prefix (fun i => a (helper_sign_shuffle a (helper_block_schedule P Q) i)) n ∧
    helper_prefix (fun i => a (helper_sign_shuffle a (helper_block_schedule P Q) i)) n ≤
      helper_prefix (fun i => a (helper_sign_shuffle a (helper_block_schedule P Q) i)) (P (k+1)+Q k) := by
  let u := fun i => a (helper_sign_shuffle a (helper_block_schedule P Q) i)
  have hpos (i : ℕ) (h1 : P k+Q k ≤ i) (h2 : i < P (k+1)+Q k) : 0 ≤ u i :=
    (helper_shuffle_term_sign a ha _ i).1 (helper_block_schedule_true P Q k i h1 h2)
  have hneg (i : ℕ) (h1 : P (k+1)+Q k ≤ i) (h2 : i < P (k+1)+Q (k+1)) : u i ≤ 0 :=
    (helper_shuffle_term_sign a ha _ i).2 (helper_block_schedule_false P Q hP.monotone hQ.monotone k i h1 h2)
  rcases le_total n (P (k+1)+Q k) with hn | hn
  · refine ⟨(min_le_left _ _).trans ?_,?_⟩
    · exact helper_prefix_increases_on u _ _ hlo (fun i h1 h2 => hpos i h1 (h2.trans_le hn))
    · exact helper_prefix_increases_on u _ _ hn (fun i h1 h2 => hpos i (hlo.trans h1) h2)
  · refine ⟨(min_le_right _ _).trans ?_,?_⟩
    · exact helper_prefix_decreases_on u _ _ hhi (fun i h1 h2 => hneg i (hn.trans h1) h2)
    · exact helper_prefix_decreases_on u _ _ hn (fun i h1 h2 => hneg i h1 (h2.trans_le hhi))
abbrev EveryIntermediatePartialSumLiesBetweenItsBlockEndpoints := @helper_shuffle_block_bounds

theorem helper_block_extrema (S : ℕ → ℝ) (T M : ℕ → ℕ) (hT : StrictMono T) (hM : StrictMono M)
    (h0 : T 0=0) (a b : EReal)
    (hlo : Tendsto (fun k => (S (T k):EReal)) atTop (𝓝 a))
    (hhi : Tendsto (fun k => (S (M k):EReal)) atTop (𝓝 b))
    (hbounds : ∀ k n,T k ≤ n → n < T (k+1) → min (S (T k)) (S (T (k+1))) ≤ S n ∧ S n ≤ S (M k)) :
    definition_3_16_lower S=a ∧ definition_3_16_upper S=b := by
  classical
  choose k hk using helper_block_locate T hT h0
  have hkt : Tendsto k atTop atTop := by
    apply tendsto_atTop.mpr
    intro K
    filter_upwards [eventually_ge_atTop (T K)] with n hn
    by_contra h
    have hle : k n+1 ≤ K := by omega
    have hh := hT.monotone hle
    have hh' := (hk n).2
    omega
  have hlow : Tendsto (fun n => (min (S (T (k n))) (S (T (k n+1))):EReal)) atTop (𝓝 a) := by
    have ht := (hlo.min (hlo.comp (tendsto_add_atTop_nat 1))).comp hkt
    simpa only [Function.comp_def,helper_ereal_coe_min,min_self] using ht
  have hupp : Tendsto (fun n => (S (M (k n)):EReal)) atTop (𝓝 b) := hhi.comp hkt
  have hbound (n : ℕ) := hbounds (k n) n (hk n).1 (hk n).2
  have hcluster : ∀ x ∈ definition_3_16 S,a ≤ x ∧ x ≤ b := by
    rintro x ⟨φ,hφ,hφx⟩
    constructor
    · exact le_of_tendsto_of_tendsto' (hlow.comp hφ.tendsto_atTop) hφx
        (fun n => EReal.coe_le_coe_iff.mpr (hbound (φ n)).1)
    · exact le_of_tendsto_of_tendsto' hφx (hupp.comp hφ.tendsto_atTop)
        (fun n => EReal.coe_le_coe_iff.mpr (hbound (φ n)).2)
  constructor
  · exact le_antisymm (sInf_le (show a ∈ definition_3_16 S from ⟨T,hT,hlo⟩))
      (le_sInf (fun x hx => (hcluster x hx).1))
  · exact le_antisymm (sSup_le (fun x hx => (hcluster x hx).2))
      (le_sSup (show b ∈ definition_3_16 S from ⟨M,hM,hhi⟩))
abbrev BlockEndpointLimitsDetermineAllPartialSumLowerAndUpperLimits := @helper_block_extrema
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
