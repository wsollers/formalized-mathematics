import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.ExercisesRadii
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
set_option autoImplicit false
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology
attribute [local instance] Classical.propDecidable

noncomputable def exercise_3_14_mean (s : ℕ → ℂ) (n : ℕ) : ℂ :=
  (∑ i ∈ Finset.range (n+1),s i)/((n:ℂ)+1)
noncomputable abbrev ArithmeticMeansOfComplexSequences := @exercise_3_14_mean

theorem exercise_3_14a (s : ℕ → ℂ) (l : ℂ) (hs : definition_3_1 s l) :
    definition_3_1 (exercise_3_14_mean s) l := by
  apply (helper_limit_iff _ _).mpr
  have h := (((helper_limit_iff _ _).mp hs).cesaro_smul).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun n => (∑ i ∈ Finset.range (n+1),s i)/((n:ℂ)+1)) atTop (𝓝 l)
  simpa only [Function.comp_def,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,
    Nat.cast_add,Nat.cast_one,div_eq_mul_inv,mul_comm] using h
abbrev ConvergenceImpliesConvergenceOfArithmeticMeans := @exercise_3_14a

theorem exercise_3_14b : diverges (fun n : ℕ => Complex.I^n) ∧
    definition_3_1 (exercise_3_14_mean (fun n : ℕ => Complex.I^n)) 0 := by
  refine ⟨example_3_1d.1,(helper_limit_iff _ _).mpr ?_⟩
  have hb (n : ℕ) : ‖exercise_3_14_mean (fun n : ℕ => Complex.I^n) n‖ ≤
      (2/‖Complex.I-1‖)/((n:ℝ)+1) := by
    unfold exercise_3_14_mean
    rw [norm_div]
    have hn : ‖((n:ℂ)+1)‖=(n:ℝ)+1 := by
      rw [← Nat.cast_add_one,Complex.norm_natCast]
      simp
    rw [hn]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact helper_unit_circle_geometric_bound Complex.I Complex.norm_I (by intro h; have := congrArg Complex.im h; norm_num at this) (n+1)
  have ht : Tendsto (fun n : ℕ => (2/‖Complex.I-1‖)/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (2/‖Complex.I-1‖)).comp (tendsto_add_atTop_nat 1)
  exact squeeze_zero_norm hb ht
abbrev DivergentSequenceWithMeansConvergingToZero := @exercise_3_14b

noncomputable def exercise_3_14_weighted_difference (s : ℕ → ℂ) (n : ℕ) : ℂ :=
  (n:ℂ)*(s n-s (n-1))
noncomputable abbrev IndexWeightedSuccessiveDifferences := @exercise_3_14_weighted_difference

theorem helper_weighted_difference_sum (s : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1),exercise_3_14_weighted_difference s i) =
      ((n:ℂ)+1)*s n-(∑ i ∈ Finset.range (n+1),s i) := by
  induction n with
  | zero => simp [exercise_3_14_weighted_difference]
  | succ n ih =>
    rw [Finset.sum_range_succ (exercise_3_14_weighted_difference s) (n+1),ih,Finset.sum_range_succ s (n+1)]
    simp only [exercise_3_14_weighted_difference,Nat.add_sub_cancel,Nat.cast_succ]
    ring
abbrev WeightedDifferenceFiniteSumIdentity := @helper_weighted_difference_sum

theorem exercise_3_14d_identity (s : ℕ → ℂ) (n : ℕ) :
    s n-exercise_3_14_mean s n = exercise_3_14_mean (exercise_3_14_weighted_difference s) n := by
  unfold exercise_3_14_mean
  rw [helper_weighted_difference_sum]
  have hn : (n:ℂ)+1 ≠ 0 := by
    exact_mod_cast (show (n:ℝ)+1 ≠ 0 by positivity)
  field_simp
abbrev DifferenceBetweenSequenceAndMeanIsWeightedDifferenceMean := @exercise_3_14d_identity

theorem exercise_3_14d (s : ℕ → ℂ) (l : ℂ)
    (hs : definition_3_1 (exercise_3_14_mean s) l)
    (hd : definition_3_1 (exercise_3_14_weighted_difference s) 0) : definition_3_1 s l := by
  have hw := exercise_3_14a _ _ hd
  apply (helper_limit_iff _ _).mpr
  have ht := ((helper_limit_iff _ _).mp hs).add ((helper_limit_iff _ _).mp hw)
  have he (n : ℕ) : exercise_3_14_mean s n+exercise_3_14_mean (exercise_3_14_weighted_difference s) n=s n := by
    rw [← exercise_3_14d_identity]
    ring
  simpa only [he,add_zero] using ht
abbrev CesaroTauberianConverseForVanishingWeightedDifferences := @exercise_3_14d


theorem helper_summable_weighted_means (b : ℕ → ℝ) (hb : ∀ i,0≤b i) (hs : Summable b) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range (n+1),(i:ℝ)*b i)/((n:ℝ)+1)) atTop (𝓝 0) := by
  let f : ℕ → ℕ → ℝ := fun n i => if i<n+1 then ((i:ℝ)/((n:ℝ)+1))*b i else 0
  have ht : Tendsto (fun n => ∑' i,f n i) atTop (𝓝 (∑' _ : ℕ,(0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence hs
    · intro i
      have hh : Tendsto (fun n : ℕ => ((i:ℝ)/((n:ℝ)+1))*b i) atTop (𝓝 0) := by
        have h := (tendsto_const_div_atTop_nhds_zero_nat (i:ℝ)).comp (tendsto_add_atTop_nat 1)
        simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,zero_mul] using h.mul_const (b i)
      apply hh.congr'
      filter_upwards [eventually_ge_atTop i] with n hn
      simp only [f,if_pos (show i<n+1 by omega)]
    · apply Eventually.of_forall
      intro n i
      dsimp only [f]
      split_ifs with hi
      · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (hb i))]
        have hr : (i:ℝ)/((n:ℝ)+1)≤1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (show i ≤ n+1 by omega))
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hr (hb i)
      · simpa only [norm_zero] using hb i
  have he (n : ℕ) : (∑' i,f n i)=(∑ i ∈ Finset.range (n+1),(i:ℝ)*b i)/((n:ℝ)+1) := by
    rw [tsum_eq_sum (s := Finset.range (n+1)) (fun i hi => by simp only [f,if_neg (show ¬i<n+1 by simpa only [Finset.mem_range] using hi)])]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [f,if_pos (Finset.mem_range.mp hi)]
    ring
  simpa only [he,tsum_zero] using ht
abbrev SummableWeightsHaveVanishingIndexWeightedMeans := @helper_summable_weighted_means


noncomputable def helper_cesaro_sparse_weight (n : ℕ) : ℝ :=
  if n ∈ Set.range (fun k : ℕ => 4^k) then 1/Real.sqrt ((n:ℝ)+1) else 0
noncomputable abbrev SummableWeightsOnPowersOfFour := @helper_cesaro_sparse_weight

theorem helper_sqrt_four_power (k : ℕ) : Real.sqrt ((4:ℝ)^k)=(2:ℝ)^k := by
  rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,mul_comm 2 k,pow_mul,Real.sqrt_sq (by positivity)]
abbrev SquareRootOfFourthPowerGeometricTerm := @helper_sqrt_four_power

theorem helper_cesaro_sparse_weight_summable : Summable helper_cesaro_sparse_weight := by
  have hz : ∀ n ∉ Set.range (fun k : ℕ => 4^k),helper_cesaro_sparse_weight n=0 :=
    fun n hn => by simp only [helper_cesaro_sparse_weight,if_neg hn]
  apply ((Nat.pow_right_injective (by norm_num : 2≤4)).summable_iff hz).mp
  have he (k : ℕ) : helper_cesaro_sparse_weight (4^k)=1/Real.sqrt ((4:ℝ)^k+1) := by
    simp only [helper_cesaro_sparse_weight,if_pos (show 4^k ∈ Set.range (fun k : ℕ => 4^k) from ⟨k,rfl⟩),Nat.cast_pow,Nat.cast_ofNat]
  have hg : Summable (fun k : ℕ => (1/2:ℝ)^k) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs : Summable (fun k : ℕ => (1:ℝ)/Real.sqrt ((4:ℝ)^k+1)) := by
    apply hg.of_nonneg_of_le (fun k => by positivity)
    intro k
    have h := one_div_le_one_div_of_le (show (0:ℝ)<2^k by positivity)
      (show (2:ℝ)^k ≤ Real.sqrt ((4:ℝ)^k+1) by
        rw [← helper_sqrt_four_power]
        exact Real.sqrt_le_sqrt (by linarith))
    simpa only [div_pow,one_pow] using h
  simpa only [Function.comp_def,he] using hs
abbrev SparseInverseSquareRootWeightsAreSummable := @helper_cesaro_sparse_weight_summable

noncomputable def exercise_3_14c_sequence (n : ℕ) : ℝ :=
  (n:ℝ)*helper_cesaro_sparse_weight n+1/((n:ℝ)+1)
noncomputable abbrev PositiveUnboundedSequenceWithVanishingMeans := @exercise_3_14c_sequence

theorem exercise_3_14c_positive (n : ℕ) : 0<exercise_3_14c_sequence n := by
  unfold exercise_3_14c_sequence helper_cesaro_sparse_weight
  split_ifs <;> positivity
abbrev UnboundedMeanCounterexampleIsStrictlyPositive := @exercise_3_14c_positive

theorem exercise_3_14c_means : Tendsto (fun n : ℕ =>
    (∑ i ∈ Finset.range (n+1),exercise_3_14c_sequence i)/((n:ℝ)+1)) atTop (𝓝 0) := by
  have hb (n : ℕ) : 0≤helper_cesaro_sparse_weight n := by
    unfold helper_cesaro_sparse_weight
    split_ifs <;> positivity
  have hw := helper_summable_weighted_means _ hb helper_cesaro_sparse_weight_summable
  have hrec := (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) atTop (𝓝 0)).cesaro
  have hr : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range (n+1),(1:ℝ)/(i+1))/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,div_eq_mul_inv,mul_comm] using hrec.comp (tendsto_add_atTop_nat 1)
  have ht := hw.add hr
  simpa only [exercise_3_14c_sequence,Finset.sum_add_distrib,add_div,zero_add] using ht
abbrev UnboundedPositiveSequenceMeansTendToZero := @exercise_3_14c_means

theorem exercise_3_14c_upper : definition_3_16_upper exercise_3_14c_sequence=⊤ := by
  have hm : StrictMono (fun n : ℕ => 4^n) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [pow_succ]
    have hp : 0<4^n := by positivity
    omega
  have hb (k : ℕ) : (2:ℝ)^k/2 ≤ exercise_3_14c_sequence (4^k) := by
    have he : (4:ℝ)^k=((2:ℝ)^k)^2 := by rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,mul_comm 2 k,pow_mul]
    have hge : (1:ℝ)≤(2:ℝ)^k := one_le_pow₀ (by norm_num)
    have hroot : Real.sqrt ((4:ℝ)^k+1) ≤ 2*(2:ℝ)^k := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      rw [he]
      nlinarith
    have hnorm : (2:ℝ)^k/2 ≤ (4:ℝ)^k/Real.sqrt ((4:ℝ)^k+1) := by
      apply (le_div_iff₀ (Real.sqrt_pos.2 (by positivity))).mpr
      rw [he] at hroot ⊢
      nlinarith [mul_le_mul_of_nonneg_left hroot (show (0:ℝ)≤2^k by positivity)]
    have hp : (0:ℝ)≤1/((4:ℝ)^k+1) := by positivity
    simp only [exercise_3_14c_sequence,helper_cesaro_sparse_weight,
      if_pos (show 4^k ∈ Set.range (fun k : ℕ => 4^k) from ⟨k,rfl⟩),Nat.cast_pow,Nat.cast_ofNat]
    simp only [div_eq_mul_inv,one_mul] at hnorm hp ⊢
    linarith
  have ht : Tendsto (fun k : ℕ => exercise_3_14c_sequence (4^k)) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).eventually_ge_atTop (2*B)] with k hk
    linarith [hb k]
  apply top_le_iff.mp
  apply le_sSup
  exact ⟨fun k => 4^k,hm,EReal.tendsto_coe_nhds_top_iff.mpr ht⟩
abbrev PositiveMeanCounterexampleHasInfiniteUpperLimit := @exercise_3_14c_upper

theorem exercise_3_14c : ∃ s : ℕ → ℝ, (∀ n,0<s n) ∧ definition_3_16_upper s=⊤ ∧
    definition_3_1 (fun n : ℕ => (∑ i ∈ Finset.range (n+1),s i)/((n:ℝ)+1)) 0 :=
  ⟨exercise_3_14c_sequence,exercise_3_14c_positive,exercise_3_14c_upper,
    (helper_limit_iff _ _).mpr exercise_3_14c_means⟩
abbrev StrictlyPositiveInfiniteLimsupWithZeroArithmeticMeanLimit := @exercise_3_14c


theorem exercise_3_14e_difference_bound (s : ℕ → ℂ) (M : ℝ)
    (hM : ∀ n,‖exercise_3_14_weighted_difference s n‖≤M) (i j : ℕ) (hij : i≤j) :
    ‖s j-s i‖ ≤ ((j-i:ℕ):ℝ)*M/((i:ℝ)+1) := by
  have hM0 : 0≤M := (norm_nonneg _).trans (hM 0)
  have hstep (k : ℕ) : ‖s (k+1)-s k‖≤M/((k:ℝ)+1) := by
    have h := hM (k+1)
    simp only [exercise_3_14_weighted_difference,Nat.add_sub_cancel,norm_mul,Nat.cast_add,Nat.cast_one] at h
    have hcast : ‖(k:ℂ)+1‖=(k:ℝ)+1 := by
      rw [← Nat.cast_add_one,Complex.norm_natCast]
      simp
    rw [hcast] at h
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  rw [← Finset.sum_Ico_sub s hij]
  calc
    _ ≤ ∑ k ∈ Finset.Ico i j,M/((i:ℝ)+1) := by
      apply norm_sum_le_of_le
      intro k hk
      exact (hstep k).trans (div_le_div_of_nonneg_left hM0 (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (Finset.mem_Ico.mp hk).1 1))
    _ = _ := by simp only [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]; ring
abbrev BoundedWeightedDifferencesControlFiniteBlocks := @exercise_3_14e_difference_bound

theorem exercise_3_14e_identity (s : ℕ → ℂ) (m n : ℕ) (hmn : m<n) :
    s n-exercise_3_14_mean s n =
      (((m:ℂ)+1)/((n:ℂ)-(m:ℂ)))*(exercise_3_14_mean s n-exercise_3_14_mean s m) +
      (1/((n:ℂ)-(m:ℂ)))*(∑ i ∈ Finset.Ico (m+1) (n+1),(s n-s i)) := by
  have hnm : (n:ℂ)-(m:ℂ) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast ne_of_gt hmn
  have hm : (m:ℂ)+1 ≠ 0 := by exact_mod_cast (show (m:ℝ)+1 ≠ 0 by positivity)
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (show (n:ℝ)+1 ≠ 0 by positivity)
  unfold exercise_3_14_mean
  rw [Finset.sum_sub_distrib,Finset.sum_const,Nat.card_Ico,
    Finset.sum_Ico_eq_sub _ (by omega : m+1≤n+1)]
  simp only [Nat.add_sub_add_right,nsmul_eq_mul,Nat.cast_sub hmn.le]
  field_simp
  ring
abbrev CesaroBlockComparisonIdentity := @exercise_3_14e_identity


theorem helper_cesaro_block_bound (s : ℕ → ℂ) (M : ℝ)
    (hM : ∀ n,‖exercise_3_14_weighted_difference s n‖≤M) (m n : ℕ) (hmn : m<n) :
    ‖s n-exercise_3_14_mean s n‖ ≤
      (((m:ℝ)+1)/((n:ℝ)-(m:ℝ)))*‖exercise_3_14_mean s n-exercise_3_14_mean s m‖ +
      (((n:ℝ)-(m:ℝ))*M)/((m:ℝ)+1) := by
  have hM0 : 0≤M := (norm_nonneg _).trans (hM 0)
  have hd : 0<(n:ℝ)-(m:ℝ) := by exact sub_pos.mpr (by exact_mod_cast hmn)
  have hnd : ‖(n:ℂ)-(m:ℂ)‖=(n:ℝ)-(m:ℝ) := by
    rw [← Complex.ofReal_natCast n,← Complex.ofReal_natCast m,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  have hnm : ‖(m:ℂ)+1‖=(m:ℝ)+1 := by
    rw [← Nat.cast_add_one,Complex.norm_natCast]
    simp
  have hsum : ‖∑ i ∈ Finset.Ico (m+1) (n+1),(s n-s i)‖ ≤
      ((n:ℝ)-(m:ℝ))*((((n:ℝ)-(m:ℝ))*M)/((m:ℝ)+1)) := by
    calc
      _ ≤ ∑ i ∈ Finset.Ico (m+1) (n+1),((((n:ℝ)-(m:ℝ))*M)/((m:ℝ)+1)) := by
        apply norm_sum_le_of_le
        intro i hi
        have hmi : m ≤ i := by have := (Finset.mem_Ico.mp hi).1; omega
        have hin : i ≤ n := by have := (Finset.mem_Ico.mp hi).2; omega
        have hb := exercise_3_14e_difference_bound s M hM i n hin
        have hnum : ((n-i:ℕ):ℝ)*M ≤ ((n:ℝ)-(m:ℝ))*M := by
          apply mul_le_mul_of_nonneg_right _ hM0
          rw [Nat.cast_sub hin]
          exact sub_le_sub_left (by exact_mod_cast hmi) _
        exact hb.trans ((div_le_div_of_nonneg_right hnum (by positivity)).trans
          (div_le_div_of_nonneg_left (mul_nonneg hd.le hM0) (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hmi 1)))
      _ = _ := by
        simp only [Finset.sum_const,Nat.card_Ico,Nat.add_sub_add_right,nsmul_eq_mul,Nat.cast_sub hmn.le]
  rw [exercise_3_14e_identity s m n hmn]
  calc
    _ ≤ ‖(((m:ℂ)+1)/((n:ℂ)-(m:ℂ)))*(exercise_3_14_mean s n-exercise_3_14_mean s m)‖ +
        ‖(1/((n:ℂ)-(m:ℂ)))*(∑ i ∈ Finset.Ico (m+1) (n+1),(s n-s i))‖ := norm_add_le _ _
    _ = (((m:ℝ)+1)/((n:ℝ)-(m:ℝ)))*‖exercise_3_14_mean s n-exercise_3_14_mean s m‖ +
        (1/((n:ℝ)-(m:ℝ)))*‖∑ i ∈ Finset.Ico (m+1) (n+1),(s n-s i)‖ := by
      rw [norm_mul,norm_mul,norm_div,norm_div,hnm,hnd,norm_one]
    _ ≤ (((m:ℝ)+1)/((n:ℝ)-(m:ℝ)))*‖exercise_3_14_mean s n-exercise_3_14_mean s m‖ +
        (1/((n:ℝ)-(m:ℝ)))*(((n:ℝ)-(m:ℝ))*((((n:ℝ)-(m:ℝ))*M)/((m:ℝ)+1))) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = _ := by field_simp
abbrev QuantitativeCesaroTauberianBlockBound := @helper_cesaro_block_bound


theorem exercise_3_14e (s : ℕ → ℂ) (l : ℂ) (M : ℝ)
    (hM : ∀ n,‖exercise_3_14_weighted_difference s n‖≤M)
    (hs : definition_3_1 (exercise_3_14_mean s) l) : definition_3_1 s l := by
  have hM0 : 0≤M := (norm_nonneg _).trans (hM 0)
  apply (helper_limit_iff _ _).mpr
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (2*M/ε+2)
  have hKr : (2:ℝ)<K := by
    have hp : 0≤2*M/ε := by positivity
    linarith
  have hKn : 2≤K := by exact_mod_cast hKr.le
  have hKpos : 0<K := by omega
  have hKm : (0:ℝ)<(K:ℝ)-1 := by linarith
  have hsmall : M/((K:ℝ)-1)<ε/2 := by
    apply (div_lt_iff₀ hKm).mpr
    have he := (div_lt_iff₀ hε).mp (show 2*M/ε<(K:ℝ)-2 by linarith)
    nlinarith
  let η : ℝ := ε/(2*(4*(K:ℝ)+1))
  have hη : 0<η := by dsimp [η]; positivity
  have hηeq : (4*(K:ℝ)+1)*η=ε/2 := by dsimp [η]; field_simp
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ((helper_limit_iff _ _).mp hs) η hη
  refine ⟨2*N+2*K,fun n hn => ?_⟩
  let d := (n+1)/K
  let m := n-d
  have hd0 : 0<d := Nat.div_pos (by omega) hKpos
  have hKd : K*d≤n+1 := Nat.mul_div_le (n+1) K
  have hnd : n+1<K*(d+1) := Nat.lt_mul_div_succ (n+1) hKpos
  have h2d : 2*d≤n+1 := by nlinarith
  have hdn : d≤n := by omega
  have hmd : m+d=n := Nat.sub_add_cancel hdn
  have hmn : m<n := by dsimp [m]; omega
  have hmN : N≤m := by dsimp [m]; omega
  have hnN : N≤n := by omega
  have hnd2 : n+1≤2*K*d := by nlinarith
  have hdr : (0:ℝ)<d := by exact_mod_cast hd0
  have hdrEq : (n:ℝ)-(m:ℝ)=(d:ℝ) := by
    have h : (m:ℝ)+(d:ℝ)=(n:ℝ) := by exact_mod_cast hmd
    linarith
  have hcoef : ((m:ℝ)+1)/(d:ℝ)≤2*(K:ℝ) := by
    apply (div_le_iff₀ hdr).mpr
    exact_mod_cast (show m+1≤2*K*d by omega)
  have hrem : ((d:ℝ)*M)/((m:ℝ)+1) ≤ M/((K:ℝ)-1) := by
    apply (div_le_div_iff₀ (by positivity) hKm).mpr
    have hKdR : (K:ℝ)*(d:ℝ)≤(n:ℝ)+1 := by exact_mod_cast hKd
    have hmdR : (m:ℝ)+(d:ℝ)=(n:ℝ) := by exact_mod_cast hmd
    have he : (d:ℝ)*((K:ℝ)-1)≤(m:ℝ)+1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right he hM0]
  have hnm := hN n hnN
  have hmm := hN m hmN
  have hdelta : ‖exercise_3_14_mean s n-exercise_3_14_mean s m‖<2*η := by
    have htri := dist_triangle (exercise_3_14_mean s n) l (exercise_3_14_mean s m)
    rw [dist_comm l (exercise_3_14_mean s m)] at htri
    rw [dist_eq_norm] at htri
    linarith
  have hb := helper_cesaro_block_bound s M hM m n hmn
  rw [hdrEq] at hb
  have hprod : (((m:ℝ)+1)/(d:ℝ))*‖exercise_3_14_mean s n-exercise_3_14_mean s m‖ <4*(K:ℝ)*η := by
    calc
      _ ≤ (2*(K:ℝ))*‖exercise_3_14_mean s n-exercise_3_14_mean s m‖ :=
        mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
      _ < (2*(K:ℝ))*(2*η) := mul_lt_mul_of_pos_left hdelta (by positivity)
      _ = _ := by ring
  have htri : ‖s n-l‖≤‖s n-exercise_3_14_mean s n‖+‖exercise_3_14_mean s n-l‖ := by
    have h := norm_add_le (s n-exercise_3_14_mean s n) (exercise_3_14_mean s n-l)
    simpa only [sub_add_sub_cancel] using h
  rw [dist_eq_norm] at hnm ⊢
  nlinarith
abbrev CesaroTauberianConverseForBoundedWeightedDifferences := @exercise_3_14e


theorem exercise_3_14e_floor_selection (ε : ℝ) (hε : 0<ε) (n : ℕ) (hn : ε≤(n:ℝ)) :
    ∃ m : ℕ, (m:ℝ)≤((n:ℝ)-ε)/(1+ε) ∧ ((n:ℝ)-ε)/(1+ε)<(m:ℝ)+1 ∧ m<n ∧
      ((m:ℝ)+1)/((n:ℝ)-(m:ℝ))≤1/ε ∧ (((n:ℝ)-(m:ℝ)-1)/((m:ℝ)+2))<ε := by
  let x := ((n:ℝ)-ε)/(1+ε)
  let m := Nat.floor x
  have hx0 : 0≤x := div_nonneg (sub_nonneg.mpr hn) (by positivity)
  have hlo : (m:ℝ)≤x := Nat.floor_le hx0
  have hhi : x<(m:ℝ)+1 := Nat.lt_floor_add_one x
  have hden : 0<1+ε := by linarith
  have hxn : x<(n:ℝ) := by
    apply (div_lt_iff₀ hden).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hmnR : (m:ℝ)<(n:ℝ) := hlo.trans_lt hxn
  have hmn : m<n := by exact_mod_cast hmnR
  have hd : 0<(n:ℝ)-(m:ℝ) := sub_pos.mpr hmnR
  refine ⟨m,hlo,hhi,hmn,?_,?_⟩
  · apply (div_le_div_iff₀ hd hε).mpr
    have h := (le_div_iff₀ hden).mp hlo
    nlinarith
  · apply (div_lt_iff₀ (by positivity)).mpr
    have h := (div_lt_iff₀ hden).mp hhi
    nlinarith
abbrev EventualIntegerSelectionForTauberianOutline := @exercise_3_14e_floor_selection


theorem exercise_3_14e_uniform_bound (s : ℕ → ℂ) (M : ℝ)
    (hM : ∀ n,‖exercise_3_14_weighted_difference s n‖≤M) (m n i : ℕ)
    (hmi : m < i) (hin : i ≤ n) :
    ‖s n-s i‖ ≤ ((n-m-1:ℕ):ℝ)*M/((m:ℝ)+2) := by
  have hM0 : 0≤M := (norm_nonneg _).trans (hM 0)
  have hb := exercise_3_14e_difference_bound s M hM i n hin
  have hnum : ((n-i:ℕ):ℝ)*M ≤ ((n-m-1:ℕ):ℝ)*M := by
    apply mul_le_mul_of_nonneg_right _ hM0
    exact_mod_cast (show n-i ≤ n-m-1 by omega)
  exact hb.trans ((div_le_div_of_nonneg_right hnum (by positivity)).trans
    (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hM0) (by positivity)
      (by exact_mod_cast (show m+2 ≤ i+1 by omega))))
abbrev UniformDifferenceBoundOverSourceBlock := @exercise_3_14e_uniform_bound

theorem exercise_3_14e_strict_corrected (s : ℕ → ℂ) (M : ℝ) (hMpos : 0<M)
    (hM : ∀ n,‖exercise_3_14_weighted_difference s n‖≤M)
    (ε : ℝ) (hε : 0<ε) (n : ℕ) (hn : ε≤(n:ℝ)) :
    ∃ m : ℕ,m<n ∧ ((m:ℝ)+1)/((n:ℝ)-(m:ℝ))≤1/ε ∧
      ∀ i : ℕ,m < i → i ≤ n → ‖s n-s i‖<M*ε := by
  obtain ⟨m,hlo,hhi,hmn,hcoef,hfrac⟩ := exercise_3_14e_floor_selection ε hε n hn
  refine ⟨m,hmn,hcoef,fun i hmi hin => ?_⟩
  have hb := exercise_3_14e_uniform_bound s M hM m n i hmi hin
  have he : ((n-m-1:ℕ):ℝ)=(n:ℝ)-(m:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1≤n-m),Nat.cast_sub hmn.le,Nat.cast_one]
  rw [he] at hb
  have hh := mul_lt_mul_of_pos_left hfrac hMpos
  have hrewrite : M*(((n:ℝ)-(m:ℝ)-1)/((m:ℝ)+2))=(((n:ℝ)-(m:ℝ)-1)*M)/((m:ℝ)+2) := by ring
  rw [hrewrite] at hh
  exact hb.trans_lt hh
abbrev PrintedStrictTauberianBlockEstimateWithPositiveBound := @exercise_3_14e_strict_corrected

theorem helper_tauber_zero_bound_counterexample :
    (∀ n : ℕ,‖exercise_3_14_weighted_difference (fun _ => (0:ℂ)) n‖≤0) ∧
    ¬(‖(0:ℂ)-0‖<(0:ℝ)*1) := by
  simp [exercise_3_14_weighted_difference]
abbrev ZeroBoundRefutesPrintedStrictTauberianEstimate := @helper_tauber_zero_bound_counterexample

theorem exercise_3_14 :
    (∀ s : ℕ → ℂ,∀ l,definition_3_1 s l → definition_3_1 (exercise_3_14_mean s) l) ∧
    (diverges (fun n : ℕ => Complex.I^n) ∧ definition_3_1 (exercise_3_14_mean (fun n : ℕ => Complex.I^n)) 0) ∧
    (∃ s : ℕ → ℝ,(∀ n,0<s n) ∧ definition_3_16_upper s=⊤ ∧
      definition_3_1 (fun n : ℕ => (∑ i ∈ Finset.range (n+1),s i)/((n:ℝ)+1)) 0) ∧
    (∀ s : ℕ → ℂ,∀ l,definition_3_1 (exercise_3_14_mean s) l →
      definition_3_1 (exercise_3_14_weighted_difference s) 0 → definition_3_1 s l) ∧
    (∀ s : ℕ → ℂ,∀ l M,(∀ n,‖exercise_3_14_weighted_difference s n‖≤M) →
      definition_3_1 (exercise_3_14_mean s) l → definition_3_1 s l) :=
  ⟨exercise_3_14a,exercise_3_14b,exercise_3_14c,exercise_3_14d,exercise_3_14e⟩
abbrev ArithmeticMeansAndTauberianConverseResults := @exercise_3_14

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
