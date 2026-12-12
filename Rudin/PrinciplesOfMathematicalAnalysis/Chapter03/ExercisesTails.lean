import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.ExercisesPositiveSeries
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology

noncomputable def exercise_3_12_tail (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑' k,a (k+n)
noncomputable abbrev PositiveSeriesInclusiveTailSum := @exercise_3_12_tail

theorem exercise_3_12_tail_properties (a : ℕ → ℝ) (ha : ∀ n,0<a n)
    (hs : definition_3_21_converges a) :
    (∀ n,0<exercise_3_12_tail a n) ∧
    (∀ n,exercise_3_12_tail a n=a n+exercise_3_12_tail a (n+1)) ∧
    Antitone (exercise_3_12_tail a) ∧ Tendsto (exercise_3_12_tail a) atTop (𝓝 0) := by
  have hsum := (helper_nonnegative_series_iff _ (fun n => (ha n).le)).mp hs
  have hshift (n : ℕ) := (summable_nat_add_iff n).mpr hsum
  have hrec (n : ℕ) : exercise_3_12_tail a n=a n+exercise_3_12_tail a (n+1) := by
    have h := (hshift n).tsum_eq_zero_add
    simpa only [exercise_3_12_tail,Nat.zero_add,Nat.add_zero,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
  refine ⟨?_,hrec,?_,tendsto_sum_nat_add a⟩
  · intro n
    have h := (hshift n).le_tsum 0 (fun k hk => (ha _).le)
    exact (ha n).trans_le (by change a n ≤ ∑' i,a (i+n); simpa only [Nat.zero_add] using h)
  · apply antitone_nat_of_succ_le
    intro n
    rw [hrec n]
    linarith [ha n]
abbrev PositiveTailSumsArePositiveDecreaseAndVanish := @exercise_3_12_tail_properties

theorem exercise_3_12a_bound (a : ℕ → ℝ) (ha : ∀ n,0<a n)
    (hs : definition_3_21_converges a) (m n : ℕ) (hmn : m<n) :
    1-exercise_3_12_tail a n/exercise_3_12_tail a m <
      ∑ k ∈ Finset.Ico m (n+1),a k/exercise_3_12_tail a k := by
  have hp := exercise_3_12_tail_properties a ha hs
  have hsum := (helper_nonnegative_series_iff _ (fun n => (ha n).le)).mp hs
  have hprefix (N : ℕ) : exercise_3_11_prefix a N+exercise_3_12_tail a N=∑' i,a i :=
    hsum.sum_add_tsum_nat_add N
  have hfinite : (∑ k ∈ Finset.Ico m n,a k)=exercise_3_12_tail a m-exercise_3_12_tail a n := by
    rw [Finset.sum_Ico_eq_sub _ hmn.le]
    have h1 := hprefix m
    have h2 := hprefix n
    dsimp [exercise_3_11_prefix] at h1 h2
    linarith
  have hbound : (∑ k ∈ Finset.Ico m n,a k)/exercise_3_12_tail a m ≤
      ∑ k ∈ Finset.Ico m n,a k/exercise_3_12_tail a k := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro k hk
    exact div_le_div_of_nonneg_left (ha k).le (hp.1 k) (hp.2.2.1 (Finset.mem_Ico.mp hk).1)
  rw [hfinite,sub_div,div_self (ne_of_gt (hp.1 m))] at hbound
  rw [Finset.sum_Ico_succ_top hmn.le]
  have hpos := div_pos (ha n) (hp.1 n)
  linarith
abbrev NormalizedTailBlockStrictLowerBound := @exercise_3_12a_bound

theorem exercise_3_12a (a : ℕ → ℝ) (ha : ∀ n,0<a n) (hs : definition_3_21_converges a) :
    definition_3_21_diverges (fun n => a n/exercise_3_12_tail a n) := by
  intro hc
  obtain ⟨N,hN⟩ := (theorem_3_22 _).mp hc (1/2) (by norm_num)
  have hp := exercise_3_12_tail_properties a ha hs
  have he := hp.2.2.2.eventually (gt_mem_nhds (show (0:ℝ)<exercise_3_12_tail a N/2 by exact div_pos (hp.1 N) (by norm_num)))
  obtain ⟨n,hnN,hn⟩ := ((eventually_ge_atTop (N+1)).and he).exists
  have hb := exercise_3_12a_bound a ha hs N n (by omega)
  have hcauchy := hN N (n+1) le_rfl (by omega)
  have hr : exercise_3_12_tail a n/exercise_3_12_tail a N < 1/2 :=
    (div_lt_iff₀ (hp.1 N)).mpr (by linarith)
  have hab := le_abs_self (∑ k ∈ Finset.Ico N (n+1),a k/exercise_3_12_tail a k)
  rw [Real.norm_eq_abs] at hcauchy
  linarith
abbrev NormalizingPositiveTermsByTheirTailsDiverges := @exercise_3_12a

theorem exercise_3_12b_bound (a : ℕ → ℝ) (ha : ∀ n,0<a n)
    (hs : definition_3_21_converges a) (n : ℕ) :
    a n/Real.sqrt (exercise_3_12_tail a n) <
      2*(Real.sqrt (exercise_3_12_tail a n)-Real.sqrt (exercise_3_12_tail a (n+1))) := by
  have hp := exercise_3_12_tail_properties a ha hs
  have hrec := hp.2.1 n
  have hlt : exercise_3_12_tail a (n+1)<exercise_3_12_tail a n := by linarith [ha n]
  have hroot := Real.sqrt_lt_sqrt (hp.1 (n+1)).le hlt
  apply (div_lt_iff₀ (Real.sqrt_pos.2 (hp.1 n))).mpr
  have hsq := sq_pos_of_pos (sub_pos.mpr hroot)
  nlinarith [Real.sq_sqrt (hp.1 n).le,Real.sq_sqrt (hp.1 (n+1)).le]
abbrev SquareRootTailNormalizationStrictTelescopingBound := @exercise_3_12b_bound

theorem exercise_3_12b (a : ℕ → ℝ) (ha : ∀ n,0<a n) (hs : definition_3_21_converges a) :
    definition_3_21_converges (fun n => a n/Real.sqrt (exercise_3_12_tail a n)) := by
  have hp := exercise_3_12_tail_properties a ha hs
  have htel : definition_3_21_converges (fun n =>
      2*(Real.sqrt (exercise_3_12_tail a n)-Real.sqrt (exercise_3_12_tail a (n+1)))) := by
    refine ⟨2*Real.sqrt (exercise_3_12_tail a 0),(helper_series_limit_iff _ _).mpr ?_⟩
    have he (n : ℕ) : (∑ i ∈ Finset.range n,
        2*(Real.sqrt (exercise_3_12_tail a i)-Real.sqrt (exercise_3_12_tail a (i+1)))) =
        2*(Real.sqrt (exercise_3_12_tail a 0)-Real.sqrt (exercise_3_12_tail a n)) := by
      rw [← Finset.mul_sum]
      congr 1
      have h := congrArg Neg.neg (Finset.sum_range_sub (fun i => Real.sqrt (exercise_3_12_tail a i)) n)
      rw [← Finset.sum_neg_distrib] at h
      simpa only [neg_sub] using h
    have ht := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => Real.sqrt (exercise_3_12_tail a 0)) atTop
      (𝓝 (Real.sqrt (exercise_3_12_tail a 0)))).sub hp.2.2.2.sqrt).const_mul 2
    simpa only [he,Real.sqrt_zero,sub_zero] using ht
  apply theorem_3_25a _ _ htel
  apply Eventually.of_forall
  intro n
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (ha n).le (Real.sqrt_nonneg _))]
  exact (exercise_3_12b_bound a ha hs n).le
abbrev SquareRootTailNormalizationConverges := @exercise_3_12b

theorem exercise_3_12 (a : ℕ → ℝ) (ha : ∀ n,0<a n) (hs : definition_3_21_converges a) :
    definition_3_21_diverges (fun n => a n/exercise_3_12_tail a n) ∧
    definition_3_21_converges (fun n => a n/Real.sqrt (exercise_3_12_tail a n)) :=
  ⟨exercise_3_12a a ha hs,exercise_3_12b a ha hs⟩
abbrev PositiveConvergentSeriesTailTransformations := @exercise_3_12


theorem exercise_3_13 (a b : ℕ → ℂ) (ha : absolute_convergence a) (hb : absolute_convergence b) :
    absolute_convergence (definition_3_48 a b) := by
  apply (helper_nonnegative_series_iff _ (fun n => norm_nonneg _)).mpr
  exact summable_norm_sum_mul_range_of_summable_norm
    ((helper_nonnegative_series_iff _ (fun n => norm_nonneg _)).mp ha)
    ((helper_nonnegative_series_iff _ (fun n => norm_nonneg _)).mp hb)
abbrev AbsoluteCauchyProductsConvergeAbsolutely := @exercise_3_13

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
