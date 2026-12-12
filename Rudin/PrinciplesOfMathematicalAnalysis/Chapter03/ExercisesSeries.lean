import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.Exercises01
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology

theorem exercise_3_6a : definition_3_21_diverges
    (fun n : ℕ => Real.sqrt ((n:ℝ)+2)-Real.sqrt ((n:ℝ)+1)) := by
  have he (n : ℕ) : (∑ i ∈ Finset.range n, (Real.sqrt ((i:ℝ)+2)-Real.sqrt ((i:ℝ)+1))) =
      Real.sqrt ((n:ℝ)+1)-1 := by
    have h := Finset.sum_range_sub (fun i : ℕ => Real.sqrt ((i:ℝ)+1)) n
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add,Real.sqrt_one,add_assoc,one_add_one_eq_two] using h
  have hroot : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)+1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)+1)-1) atTop atTop := by
    simpa only [sub_eq_add_neg] using hroot.atTop_add
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (-1:ℝ)) atTop (𝓝 (-1)))
  rintro ⟨s,hs⟩
  have hh := (helper_series_limit_iff _ _).mp hs
  simp only [he] at hh
  exact not_tendsto_nhds_of_tendsto_atTop ht s hh
abbrev SquareRootDifferenceSeriesDiverges := @exercise_3_6a

theorem helper_sqrt_increment_bound (r : ℝ) (hr : 0<r) :
    0 ≤ Real.sqrt (r+1)-Real.sqrt r ∧ Real.sqrt (r+1)-Real.sqrt r ≤ 1/Real.sqrt r := by
  have hle : Real.sqrt r ≤ Real.sqrt (r+1) := Real.sqrt_le_sqrt (by linarith)
  refine ⟨sub_nonneg.mpr hle,?_⟩
  apply (le_div_iff₀ (Real.sqrt_pos.2 hr)).2
  have hprod := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg (r+1))
  nlinarith [Real.sq_sqrt hr.le,Real.sq_sqrt (show 0≤r+1 by positivity)]
abbrev SquareRootIncrementReciprocalBound := @helper_sqrt_increment_bound

theorem exercise_3_6b : definition_3_21_converges
    (fun n : ℕ => (Real.sqrt ((n:ℝ)+2)-Real.sqrt ((n:ℝ)+1))/((n:ℝ)+1)) := by
  apply theorem_3_25a _ (fun n : ℕ => 1/((n:ℝ)+1)^((3:ℝ)/2)) ((theorem_3_28 _).mpr (by norm_num))
  apply Eventually.of_forall
  intro n
  have hr : (0:ℝ)<n+1 := by positivity
  have h := helper_sqrt_increment_bound ((n:ℝ)+1) hr
  have he : ((n:ℝ)+1)^((3:ℝ)/2)=((n:ℝ)+1)*Real.sqrt ((n:ℝ)+1) := by
    rw [show (3:ℝ)/2=1+1/2 by norm_num,Real.rpow_add hr,Real.rpow_one,← Real.sqrt_eq_rpow]
  have hn : 0 ≤ (Real.sqrt ((n:ℝ)+2)-Real.sqrt ((n:ℝ)+1))/((n:ℝ)+1) := by
    apply div_nonneg _ hr.le
    simpa only [add_assoc,one_add_one_eq_two] using h.1
  rw [Real.norm_eq_abs,abs_of_nonneg hn,he]
  have hh := div_le_div_of_nonneg_right h.2 hr.le
  simpa only [add_assoc,one_add_one_eq_two,div_div,mul_comm] using hh
abbrev SquareRootDifferenceDividedByIndexConverges := @exercise_3_6b

theorem exercise_3_6c : definition_3_21_converges
    (fun n : ℕ => (((n:ℝ)+1)^(1/((n:ℝ)+1))-1)^(n+1)) := by
  let a : ℕ → ℝ := fun n => (((n:ℝ)+1)^(1/((n:ℝ)+1))-1)^(n+1)
  have he (n : ℕ) : theorem_3_33_roots a n=((n:ℝ)+1)^(1/((n:ℝ)+1))-1 := by
    have hb : 0 ≤ ((n:ℝ)+1)^(1/((n:ℝ)+1))-1 := by
      apply sub_nonneg.mpr
      exact Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    dsimp [theorem_3_33_roots,a]
    rw [abs_of_nonneg (pow_nonneg hb _)]
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_succ,one_div] using Real.pow_rpow_inv_natCast hb (Nat.succ_ne_zero n)
  have ht : definition_3_1 (theorem_3_33_roots a) 0 := by
    apply (helper_limit_iff _ _).mpr
    have hefun : theorem_3_33_roots a = fun n : ℕ => ((n:ℝ)+1)^(1/((n:ℝ)+1))-1 := funext he
    rw [hefun]
    simpa only [sub_self] using ((helper_limit_iff _ _).mp theorem_3_20c).sub_const 1
  have hu := ((examples_3_18c _ _).mp ht).1
  exact (theorem_3_33_converges a (by rw [hu]; norm_num)).1
abbrev PoweredRootDeviationSeriesConverges := @exercise_3_6c


def exercise_3_6d_valid (z : ℂ) : Prop := ∀ n : ℕ, 1+z^(n+1) ≠ 0
abbrev ReciprocalPowerSeriesDenominatorsDefined := @exercise_3_6d_valid

theorem exercise_3_6d_converges (z : ℂ) (hz : 1<‖z‖) :
    exercise_3_6d_valid z ∧ definition_3_21_converges (fun n : ℕ => 1/(1+z^(n+1))) := by
  have hpos : 0<‖z‖ := by linarith
  have hpow (n : ℕ) : 1<‖z‖^(n+1) := one_lt_pow₀ hz (by omega)
  constructor
  · intro n he
    have hn : ‖z^(n+1)‖=1 := by
      have he' : z^(n+1)=(-1:ℂ) := by linear_combination he
      rw [he',norm_neg,norm_one]
    rw [norm_pow] at hn
    linarith [hpow n]
  · have hg : Summable (fun n : ℕ => 2*(‖z‖⁻¹)^(n+1)) :=
      ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by positivity)
        ((inv_lt_one₀ hpos).mpr hz))).mul_left 2
    apply theorem_3_25a _ _ ⟨_,(helper_series_limit_iff _ _).mpr hg.hasSum.tendsto_sum_nat⟩
    have ht : Tendsto (fun n : ℕ => ‖z‖^(n+1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hz).comp (tendsto_add_atTop_nat 1)
    filter_upwards [ht.eventually_ge_atTop 2] with n hn
    have hden : ‖z‖^(n+1)-1 ≤ ‖1+z^(n+1)‖ := by
      simpa only [norm_pow,norm_neg,norm_one,sub_neg_eq_add,add_comm] using norm_sub_norm_le (z^(n+1)) (-1)
    have hdpos : 0<‖1+z^(n+1)‖ := by linarith
    rw [norm_div,norm_one]
    have hh : (1:ℝ)/‖1+z^(n+1)‖ ≤ 2/(‖z‖^(n+1)) := by
      apply (div_le_div_iff₀ hdpos (pow_pos hpos _)).2
      nlinarith
    simpa only [div_eq_mul_inv,inv_pow] using hh
abbrev ReciprocalPowerSeriesConvergesOutsideUnitDisk := @exercise_3_6d_converges

theorem exercise_3_6d_diverges (z : ℂ) (hz : ‖z‖≤1) (hv : exercise_3_6d_valid z) :
    definition_3_21_diverges (fun n : ℕ => 1/(1+z^(n+1))) := by
  intro hc
  have ht := ((helper_limit_iff _ _).mp (theorem_3_23_terms _ hc)).norm
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (show ‖(0:ℂ)‖<(1/2:ℝ) by norm_num))).exists
  have hden : ‖1+z^(n+1)‖ ≤ 2 := by
    have h := norm_add_le (1:ℂ) (z^(n+1))
    rw [norm_one,norm_pow] at h
    have hh := pow_le_one₀ (n := n+1) (norm_nonneg z) hz
    linarith
  have hpos : 0<‖1+z^(n+1)‖ := norm_pos_iff.mpr (hv n)
  have hl : (1/2:ℝ) ≤ ‖(1:ℂ)/(1+z^(n+1))‖ := by
    rw [norm_div,norm_one]
    exact one_div_le_one_div_of_le hpos hden
  linarith
abbrev DefinedReciprocalPowerSeriesDivergesOnClosedUnitDisk := @exercise_3_6d_diverges

theorem exercise_3_6d (z : ℂ) (hv : exercise_3_6d_valid z) :
    definition_3_21_converges (fun n : ℕ => 1/(1+z^(n+1))) ↔ 1<‖z‖ := by
  constructor
  · intro h
    by_contra hh
    exact exercise_3_6d_diverges z (le_of_not_gt hh) hv h
  · exact fun h => (exercise_3_6d_converges z h).2
abbrev ReciprocalPowerSeriesConvergenceClassification := @exercise_3_6d

theorem exercise_3_6d_undefined (z : ℂ) :
    ¬exercise_3_6d_valid z ↔ ∃ n : ℕ, z^(n+1)=(-1:ℂ) := by
  simp only [exercise_3_6d_valid,not_forall,ne_eq,not_not]
  constructor <;> rintro ⟨n,hn⟩ <;> refine ⟨n,?_⟩ <;> linear_combination hn
abbrev ReciprocalPowerSeriesUndefinedExactlyAtNegativeUnityRoots := @exercise_3_6d_undefined


theorem exercise_3_6 :
    definition_3_21_diverges (fun n : ℕ => Real.sqrt ((n:ℝ)+2)-Real.sqrt ((n:ℝ)+1)) ∧
    definition_3_21_converges (fun n : ℕ => (Real.sqrt ((n:ℝ)+2)-Real.sqrt ((n:ℝ)+1))/((n:ℝ)+1)) ∧
    definition_3_21_converges (fun n : ℕ => (((n:ℝ)+1)^(1/((n:ℝ)+1))-1)^(n+1)) ∧
    (∀ z : ℂ, exercise_3_6d_valid z →
      (definition_3_21_converges (fun n : ℕ => 1/(1+z^(n+1))) ↔ 1<‖z‖)) ∧
    (∀ z : ℂ, ¬exercise_3_6d_valid z ↔ ∃ n : ℕ, z^(n+1)=(-1:ℂ)) :=
  ⟨exercise_3_6a,exercise_3_6b,exercise_3_6c,exercise_3_6d,exercise_3_6d_undefined⟩
abbrev FourSeriesConvergenceClassifications := @exercise_3_6


theorem exercise_3_7 (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hs : definition_3_21_converges a) :
    definition_3_21_converges (fun n : ℕ => Real.sqrt (a n)/((n:ℝ)+1)) := by
  have hsa := (helper_nonnegative_series_iff _ ha).mp hs
  have hsp : Summable (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)^2) := by
    have h := (helper_nonnegative_series_iff _ (fun n => by positivity)).mp
      ((theorem_3_28 2).mpr (by norm_num))
    simpa only [Real.rpow_two] using h
  have hsum := hsa.add hsp
  have hc : Summable (fun n : ℕ => Real.sqrt (a n)/((n:ℝ)+1)) := by
    apply hsum.of_norm_bounded
    intro n
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have hsq := sq_nonneg (Real.sqrt (a n)-1/((n:ℝ)+1))
    have he := Real.sq_sqrt (ha n)
    have hrec : (1/((n:ℝ)+1))^2=1/((n:ℝ)+1)^2 := by rw [div_pow,one_pow]
    have hpos : 0 ≤ Real.sqrt (a n)/((n:ℝ)+1) := by positivity
    simp only [div_eq_mul_inv,one_mul] at hsq hrec hpos ⊢
    nlinarith [hrec]
  exact ⟨_,(helper_series_limit_iff _ _).mpr hc.hasSum.tendsto_sum_nat⟩
abbrev SummableNonnegativeTermsGiveWeightedSquareRootSeries := @exercise_3_7


theorem helper_abel_antitone (a : ℕ → ℂ) (b : ℕ → ℝ) (B : ℝ)
    (ha : definition_3_21_converges a) (hb : Antitone b) (hB : definition_3_1 b B) :
    definition_3_21_converges (fun n => a n*(b n:ℂ)) := by
  obtain ⟨A,hA⟩ := ha
  have hbounded := theorem_3_2c _ ⟨A,hA⟩
  have hdmono : Antitone (fun n => b n-B) := fun i j hij => sub_le_sub_right (hb hij) B
  have hd0 : definition_3_1 (fun n => b n-B) 0 := by
    apply (helper_limit_iff _ _).mpr
    simpa only [sub_self] using ((helper_limit_iff _ _).mp hB).sub_const B
  obtain ⟨D,hD⟩ := theorem_3_42 a (fun n => b n-B) hbounded hdmono hd0
  refine ⟨D+A*(B:ℂ),(helper_series_limit_iff _ _).mpr ?_⟩
  have he (n : ℕ) : (∑ i ∈ Finset.range n,a i*(b i:ℂ)) =
      (∑ i ∈ Finset.range n,a i*((b i-B:ℝ):ℂ))+(∑ i ∈ Finset.range n,a i)*(B:ℂ) := by
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    push_cast
    ring
  simpa only [he] using ((helper_series_limit_iff _ _).mp hD).add
    (((helper_series_limit_iff _ _).mp hA).mul_const (B:ℂ))
abbrev AbelTestForBoundedAntitoneWeights := @helper_abel_antitone

theorem exercise_3_8 (a : ℕ → ℂ) (b : ℕ → ℝ)
    (ha : definition_3_21_converges a) (hb : definition_3_13 b) (hbounded : sequence_bounded b) :
    definition_3_21_converges (fun n => a n*(b n:ℂ)) := by
  obtain ⟨B,hB⟩ := (theorem_3_14 b hb).mpr hbounded
  rcases hb with hinc | hdec
  · have hm : Antitone (fun n => -b n) := fun i j hij => neg_le_neg ((monotone_nat_of_le_succ hinc) hij)
    have hn : definition_3_1 (fun n => -b n) (-B) :=
      (helper_limit_iff _ _).mpr (((helper_limit_iff _ _).mp hB).neg)
    obtain ⟨s,hs⟩ := helper_abel_antitone a (fun n => -b n) (-B) ha hm hn
    refine ⟨-s,(helper_series_limit_iff _ _).mpr ?_⟩
    have ht := ((helper_series_limit_iff _ _).mp hs).neg
    simpa only [Complex.ofReal_neg,mul_neg,Finset.sum_neg_distrib,neg_neg] using ht
  · exact helper_abel_antitone a b B ha (antitone_nat_of_succ_le hdec) hB
abbrev AbelTestForBoundedMonotoneWeights := @exercise_3_8

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
