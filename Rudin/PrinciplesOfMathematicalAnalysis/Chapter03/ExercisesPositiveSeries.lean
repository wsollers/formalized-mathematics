import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.ExercisesRadii
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology
attribute [local instance] Classical.propDecidable

theorem exercise_3_11a (a : ℕ → ℝ) (ha : ∀ n, 0<a n) (hd : definition_3_21_diverges a) :
    definition_3_21_diverges (fun n => a n/(1+a n)) := by
  intro hc
  have ht := (helper_limit_iff _ _).mp (theorem_3_23_terms _ hc)
  have he := ht.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  obtain ⟨s,hs⟩ := hc
  have hscaled : definition_3_21_converges (fun n => 2*(a n/(1+a n))) := by
    refine ⟨2*s,(helper_series_limit_iff _ _).mpr ?_⟩
    simpa only [← Finset.mul_sum] using ((helper_series_limit_iff _ _).mp hs).const_mul 2
  apply hd
  apply theorem_3_25a a _ hscaled
  filter_upwards [he] with n hn
  rw [Real.norm_eq_abs,abs_of_pos (ha n)]
  have hpos : 0<1+a n := by linarith [ha n]
  have hlt := (div_lt_iff₀ hpos).mp hn
  have heq : (a n/(1+a n))*(1+a n)=a n := div_mul_cancel₀ _ (ne_of_gt hpos)
  have hbpos : 0≤a n/(1+a n) := div_nonneg (ha n).le hpos.le
  have han : a n<1 := by nlinarith
  nlinarith
abbrev DivergentPositiveSeriesRemainsDivergentAfterBoundedTransform := @exercise_3_11a

noncomputable def exercise_3_11_prefix (a : ℕ → ℝ) (N : ℕ) : ℝ := ∑ i ∈ Finset.range N,a i
noncomputable abbrev PositiveSeriesExclusivePrefixSum := @exercise_3_11_prefix

theorem helper_positive_prefix_properties (a : ℕ → ℝ) (ha : ∀ n,0<a n) :
    Monotone (exercise_3_11_prefix a) ∧ ∀ N, 0<exercise_3_11_prefix a (N+1) := by
  constructor
  · apply monotone_nat_of_le_succ
    intro n
    simp only [exercise_3_11_prefix,Finset.sum_range_succ,le_add_iff_nonneg_right]
    exact (ha n).le
  · intro N
    apply Finset.sum_pos
    · intro i hi; exact ha i
    · exact ⟨0,Finset.mem_range.mpr (by omega)⟩
abbrev PositivePrefixSumsIncreaseAndAreNonzero := @helper_positive_prefix_properties

theorem exercise_3_11b_bound (a : ℕ → ℝ) (ha : ∀ n,0<a n) (N M : ℕ) (hNM : N<M) :
    1-exercise_3_11_prefix a N/exercise_3_11_prefix a M ≤
      ∑ i ∈ Finset.Ico N M,a i/exercise_3_11_prefix a (i+1) := by
  have hp := helper_positive_prefix_properties a ha
  have hM : 0<exercise_3_11_prefix a M := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show M ≠ 0 by omega)
    exact hp.2 k
  have hs : (∑ i ∈ Finset.Ico N M,a i)/exercise_3_11_prefix a M ≤
      ∑ i ∈ Finset.Ico N M,a i/exercise_3_11_prefix a (i+1) := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i hi
    exact div_le_div_of_nonneg_left (ha i).le (hp.2 i) (hp.1 (by have := (Finset.mem_Ico.mp hi).2; omega))
  have he : (∑ i ∈ Finset.Ico N M,a i)=exercise_3_11_prefix a M-exercise_3_11_prefix a N :=
    Finset.sum_Ico_eq_sub _ hNM.le
  rw [he] at hs
  have he' : (exercise_3_11_prefix a M-exercise_3_11_prefix a N)/exercise_3_11_prefix a M =
      1-exercise_3_11_prefix a N/exercise_3_11_prefix a M := by
    rw [sub_div,div_self (ne_of_gt hM)]
  rwa [he'] at hs
abbrev NormalizedPositiveBlockLowerBound := @exercise_3_11b_bound

theorem helper_positive_divergence_atTop (a : ℕ → ℝ) (ha : ∀ n,0<a n)
    (hd : definition_3_21_diverges a) : Tendsto (exercise_3_11_prefix a) atTop atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => (ha n).le)).mp
  intro h
  exact hd ((helper_nonnegative_series_iff _ (fun n => (ha n).le)).mpr h)
abbrev DivergentPositivePrefixSumsTendToInfinity := @helper_positive_divergence_atTop

theorem exercise_3_11b (a : ℕ → ℝ) (ha : ∀ n,0<a n) (hd : definition_3_21_diverges a) :
    definition_3_21_diverges (fun n => a n/exercise_3_11_prefix a (n+1)) := by
  intro hc
  obtain ⟨N,hN⟩ := (theorem_3_22 _).mp hc (1/2) (by norm_num)
  have ht := helper_positive_divergence_atTop a ha hd
  have hev := ht.eventually_gt_atTop (2*exercise_3_11_prefix a N)
  obtain ⟨M,hMN,hM⟩ := (eventually_ge_atTop (N+1) |>.and hev).exists
  have hNM : N<M := by omega
  have hb := exercise_3_11b_bound a ha N M hNM
  have hC := hN N M le_rfl hNM.le
  have hpos : 0<exercise_3_11_prefix a M := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show M ≠ 0 by omega)
    exact (helper_positive_prefix_properties a ha).2 k
  have hr : exercise_3_11_prefix a N/exercise_3_11_prefix a M < 1/2 :=
    (div_lt_iff₀ hpos).mpr (by linarith)
  have hle := le_abs_self (∑ i ∈ Finset.Ico N M,a i/exercise_3_11_prefix a (i+1))
  rw [Real.norm_eq_abs] at hC
  linarith
abbrev NormalizingByPartialSumsPreservesDivergence := @exercise_3_11b


theorem exercise_3_11c_bound (a : ℕ → ℝ) (ha : ∀ n,0<a n) (n : ℕ) :
    a (n+1)/(exercise_3_11_prefix a (n+2))^2 ≤
      1/exercise_3_11_prefix a (n+1)-1/exercise_3_11_prefix a (n+2) := by
  have hp := helper_positive_prefix_properties a ha
  have hprev := hp.2 n
  have hnext := hp.2 (n+1)
  have hle := hp.1 (show n+1≤n+2 by omega)
  have he : exercise_3_11_prefix a (n+2)=exercise_3_11_prefix a (n+1)+a (n+1) :=
    Finset.sum_range_succ _ _
  calc
    _ ≤ a (n+1)/(exercise_3_11_prefix a (n+1)*exercise_3_11_prefix a (n+2)) := by
      apply div_le_div_of_nonneg_left (ha _).le (mul_pos hprev hnext)
      nlinarith
    _ = _ := by
      field_simp
      nlinarith
abbrev SquaredPartialSumDenominatorTelescopingBound := @exercise_3_11c_bound

theorem exercise_3_11c (a : ℕ → ℝ) (ha : ∀ n,0<a n) (hd : definition_3_21_diverges a) :
    definition_3_21_converges (fun n => a n/(exercise_3_11_prefix a (n+1))^2) := by
  have ht : Tendsto (fun n : ℕ => 1/exercise_3_11_prefix a (n+1)) atTop (𝓝 0) := by
    have h := (helper_positive_divergence_atTop a ha hd).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp h
  have hdif : definition_3_21_converges (fun n =>
      1/exercise_3_11_prefix a (n+1)-1/exercise_3_11_prefix a (n+2)) := by
    refine ⟨1/exercise_3_11_prefix a 1,(helper_series_limit_iff _ _).mpr ?_⟩
    have he (n : ℕ) : (∑ i ∈ Finset.range n,
        (1/exercise_3_11_prefix a (i+1)-1/exercise_3_11_prefix a (i+2))) =
        1/exercise_3_11_prefix a 1-1/exercise_3_11_prefix a (n+1) := by
      have h := congrArg Neg.neg (Finset.sum_range_sub (fun i => 1/exercise_3_11_prefix a (i+1)) n)
      rw [← Finset.sum_neg_distrib] at h
      simpa only [neg_sub,zero_add,add_assoc,one_add_one_eq_two] using h
    simpa only [he,sub_zero] using tendsto_const_nhds.sub ht
  apply (helper_ordered_series_shift_iff _ 1).mp
  apply theorem_3_25a _ _ hdif
  apply Eventually.of_forall
  intro n
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (ha (n+1)).le (sq_nonneg _))]
  exact exercise_3_11c_bound a ha n
abbrev SquaredPartialSumNormalizationConverges := @exercise_3_11c


noncomputable def exercise_3_11d_sparse (n : ℕ) : ℝ :=
  if n ∈ Set.range (fun k : ℕ => 2^k) then 1 else 1/((n:ℝ)+1)^2
noncomputable abbrev SparsePositiveDivergentSequence := @exercise_3_11d_sparse

theorem exercise_3_11d_sparse_positive (n : ℕ) : 0<exercise_3_11d_sparse n := by
  unfold exercise_3_11d_sparse
  split_ifs <;> positivity
abbrev SparseCounterexampleHasStrictlyPositiveTerms := @exercise_3_11d_sparse_positive

theorem exercise_3_11d_sparse_diverges : definition_3_21_diverges exercise_3_11d_sparse := by
  intro h
  have ht := (helper_limit_iff _ _).mp (theorem_3_23_terms _ h)
  have hm : StrictMono (fun n : ℕ => 2^n) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [pow_succ]
    have hp : 0<2^n := by positivity
    omega
  have he (n : ℕ) : exercise_3_11d_sparse (2^n)=1 := by
    simp [exercise_3_11d_sparse,show 2^n ∈ Set.range (fun k : ℕ => 2^k) from ⟨n,rfl⟩]
  have hh : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,he] using ht.comp hm.tendsto_atTop
  have := tendsto_nhds_unique tendsto_const_nhds hh
  norm_num at this
abbrev SparsePositiveSeriesDiverges := @exercise_3_11d_sparse_diverges

theorem helper_reciprocal_squares_summable : Summable (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)^2) := by
  have h := (helper_nonnegative_series_iff _ (fun n => by positivity)).mp
    ((theorem_3_28 2).mpr (by norm_num))
  simpa only [Real.rpow_two] using h
abbrev PositiveIndexReciprocalSquaresAreSummable := @helper_reciprocal_squares_summable

theorem helper_sparse_reciprocal_summable :
    Summable (fun n : ℕ => if n ∈ Set.range (fun k : ℕ => 2^k) then (1:ℝ)/(n+1) else 0) := by
  classical
  let f : ℕ → ℝ := fun n => if n ∈ Set.range (fun k : ℕ => 2^k) then (1:ℝ)/(n+1) else 0
  have hz : ∀ n ∉ Set.range (fun k : ℕ => 2^k),f n=0 := fun n hn => by simp only [f,if_neg hn]
  apply ((Nat.pow_right_injective (by norm_num : 2≤2)).summable_iff hz).mp
  have he (k : ℕ) : f (2^k)=1/((2:ℝ)^k+1) := by
    simp only [f,if_pos (show 2^k ∈ Set.range (fun k : ℕ => 2^k) from ⟨k,rfl⟩),Nat.cast_pow,Nat.cast_ofNat]
  have hg : Summable (fun k : ℕ => (1/2:ℝ)^k) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hb : Summable (fun k : ℕ => (1:ℝ)/((2:ℝ)^k+1)) := by
    apply hg.of_nonneg_of_le (fun k => by positivity)
    intro k
    have h := one_div_le_one_div_of_le (show (0:ℝ)<2^k by positivity) (show (2:ℝ)^k≤2^k+1 by linarith)
    simpa only [div_pow,one_pow] using h
  simpa only [Function.comp_def,he] using hb
abbrev ReciprocalPowersOfTwoSupportIsSummable := @helper_sparse_reciprocal_summable

theorem exercise_3_11d_sparse_converges : definition_3_21_converges
    (fun n : ℕ => exercise_3_11d_sparse n/(1+((n:ℝ)+1)*exercise_3_11d_sparse n)) := by
  classical
  have hs := helper_sparse_reciprocal_summable.add helper_reciprocal_squares_summable
  have hconv : Summable (fun n : ℕ => exercise_3_11d_sparse n/(1+((n:ℝ)+1)*exercise_3_11d_sparse n)) := by
    apply hs.of_nonneg_of_le
    · intro n
      exact div_nonneg (exercise_3_11d_sparse_positive n).le (by have := exercise_3_11d_sparse_positive n; positivity)
    · intro n
      by_cases hn : n ∈ Set.range (fun k : ℕ => 2^k)
      · simp only [exercise_3_11d_sparse,if_pos hn,mul_one]
        have hh := one_div_le_one_div_of_le (show (0:ℝ)<n+1 by positivity) (show (n:ℝ)+1≤1+(n+1) by linarith)
        have hp : (0:ℝ)≤1/((n:ℝ)+1)^2 := by positivity
        linarith
      · simp only [exercise_3_11d_sparse,if_neg hn,zero_add]
        apply div_le_self (by positivity)
        have hp : (0:ℝ)≤((n:ℝ)+1)*(1/((n:ℝ)+1)^2) := by positivity
        linarith
  exact ⟨_,(helper_series_limit_iff _ _).mpr hconv.hasSum.tendsto_sum_nat⟩
abbrev LinearIndexNormalizationCanConverge := @exercise_3_11d_sparse_converges

theorem exercise_3_11d_quadratic (a : ℕ → ℝ) (ha : ∀ n,0<a n) :
    definition_3_21_converges (fun n : ℕ => a n/(1+((n:ℝ)+1)^2*a n)) := by
  have hs : Summable (fun n : ℕ => a n/(1+((n:ℝ)+1)^2*a n)) := by
    apply helper_reciprocal_squares_summable.of_nonneg_of_le
    · intro n
      exact div_nonneg (ha n).le (by have := ha n; positivity)
    · intro n
      apply (div_le_div_iff₀ (by have := ha n; positivity) (by positivity)).2
      nlinarith
  exact ⟨_,(helper_series_limit_iff _ _).mpr hs.hasSum.tendsto_sum_nat⟩
abbrev QuadraticIndexNormalizationAlwaysConverges := @exercise_3_11d_quadratic


theorem exercise_3_11d_constant_diverges :
    definition_3_21_diverges (fun _ : ℕ => (1:ℝ)) ∧
    definition_3_21_diverges (fun n : ℕ => (1:ℝ)/(1+((n:ℝ)+1))) := by
  constructor
  · intro h
    have ht := (helper_limit_iff _ _).mp (theorem_3_23_terms _ h)
    have he := tendsto_nhds_unique tendsto_const_nhds ht
    norm_num at he
  · intro h
    apply theorem_3_23_harmonic.2
    apply (helper_ordered_series_shift_iff (fun n : ℕ => (1:ℝ)/(n+1)) 1).mp
    convert h using 1
    ext n
    push_cast
    congr 1
    ring
abbrev LinearIndexNormalizationCanDiverge := @exercise_3_11d_constant_diverges

theorem exercise_3_11d :
    (∃ a : ℕ → ℝ, (∀ n,0<a n) ∧ definition_3_21_diverges a ∧
      definition_3_21_converges (fun n => a n/(1+((n:ℝ)+1)*a n))) ∧
    (∃ a : ℕ → ℝ, (∀ n,0<a n) ∧ definition_3_21_diverges a ∧
      definition_3_21_diverges (fun n => a n/(1+((n:ℝ)+1)*a n))) ∧
    (∀ a : ℕ → ℝ, (∀ n,0<a n) →
      definition_3_21_converges (fun n => a n/(1+((n:ℝ)+1)^2*a n))) := by
  refine ⟨⟨exercise_3_11d_sparse,exercise_3_11d_sparse_positive,exercise_3_11d_sparse_diverges,
    exercise_3_11d_sparse_converges⟩,⟨fun _ => 1,fun _ => by norm_num,
    exercise_3_11d_constant_diverges.1,?_⟩,exercise_3_11d_quadratic⟩
  simpa only [mul_one] using exercise_3_11d_constant_diverges.2
abbrev LinearNormalizationHasBothOutcomesQuadraticAlwaysConverges := @exercise_3_11d

theorem exercise_3_11 (a : ℕ → ℝ) (ha : ∀ n,0<a n) (hd : definition_3_21_diverges a) :
    definition_3_21_diverges (fun n => a n/(1+a n)) ∧
    definition_3_21_diverges (fun n => a n/exercise_3_11_prefix a (n+1)) ∧
    definition_3_21_converges (fun n => a n/(exercise_3_11_prefix a (n+1))^2) ∧
    definition_3_21_converges (fun n => a n/(1+((n:ℝ)+1)^2*a n)) :=
  ⟨exercise_3_11a a ha hd,exercise_3_11b a ha hd,exercise_3_11c a ha hd,
    exercise_3_11d_quadratic a ha⟩
abbrev PositiveDivergentSeriesTransformations := @exercise_3_11

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
