import Abbott.UnderstandingAnalysis.Chapter02.MonotoneAndSeries

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

noncomputable def ReciprocalSquareSum (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, 1/((k:ℝ)+1)^2
noncomputable def HarmonicSum (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, 1/((k:ℝ)+1)

theorem ReciprocalSquareSumStep (n : ℕ) : ReciprocalSquareSum (n+1)=ReciprocalSquareSum n+1/((n:ℝ)+1)^2 := by
  exact Finset.sum_range_succ _ _

theorem ReciprocalSquareImprovedBound (n : ℕ) :
    ReciprocalSquareSum (n+2) ≤ 7/4-1/((n:ℝ)+2) := by
  induction n with
  | zero => norm_num [ReciprocalSquareSum,Finset.sum_range_succ]
  | succ n ih =>
    rw [ReciprocalSquareSumStep]
    push_cast
    have hp : 0<(n:ℝ)+2 := by positivity
    have hq : 0<(n:ℝ)+3 := by positivity
    have hdiff : 1/((n:ℝ)+3)^2 ≤ 1/((n:ℝ)+2)-1/((n:ℝ)+3) := by
      field_simp
      nlinarith
    norm_num only [Nat.cast_add,Nat.cast_ofNat] at *
    rw [show (n:ℝ)+1+2=(n:ℝ)+3 by ring,show (n:ℝ)+2+1=(n:ℝ)+3 by ring]
    linarith

theorem ReciprocalSquareUniformBound (n : ℕ) : ReciprocalSquareSum n ≤ 7/4 := by
  rcases n with _ | (_ | n)
  · norm_num [ReciprocalSquareSum]
  · norm_num [ReciprocalSquareSum,Finset.sum_range_succ]
  · have hh := ReciprocalSquareImprovedBound n
    have hp : 0<1/((n:ℝ)+2) := by positivity
    linarith

theorem theorem_P070L063 : ∀ n : ℕ+, PositivePartialSum (fun k => 1/(k:ℝ)^2) n < 2 := by
  intro n
  have he : PositivePartialSum (fun k => 1/(k:ℝ)^2) n=ReciprocalSquareSum (n:ℕ) := by simp [PositivePartialSum,ReciprocalSquareSum,Nat.succPNat_coe]
  rw [he]
  have h := ReciprocalSquareUniformBound (n:ℕ)
  linarith
abbrev ReciprocalSquarePartialSumsAreBelowTwo := theorem_P070L063

theorem example_2_4_4 : ∃ L<2, OrderedSeriesSum (fun n : ℕ+ => 1/(n:ℝ)^2) L := by
  have hs : Summable (fun n : ℕ+ => 1/(n:ℝ)^2) := by
    have hh := (corollary_2_4_7 2).2 (by norm_num)
    simpa only [Real.rpow_two] using (NonnegativeSeriesSummable _ (fun n => by positivity)).1 hh
  have ht := (NonnegativeSeriesHasSum _ (fun n => by positivity) _).2 hs.hasSum
  have hb : ∀ᶠ n : ℕ+ in atTop, PositivePartialSum (fun k => 1/(k:ℝ)^2) n ≤ 7/4 :=
    Eventually.of_forall (fun n => by simpa [PositivePartialSum,ReciprocalSquareSum,Nat.succPNat_coe] using ReciprocalSquareUniformBound (n:ℕ))
  have hlim := le_of_tendsto ht hb
  exact ⟨_,by linarith,ht⟩
abbrev ReciprocalSquareSeriesConvergesBelowTwo := example_2_4_4

theorem theorem_P070L097 : 2 < HarmonicSum 4 ∧ 5/2 < HarmonicSum 8 := by
  norm_num [HarmonicSum,Finset.sum_range_succ]
abbrev FirstHarmonicPartialSumsExceedProposedBounds := theorem_P070L097

theorem HarmonicDoublingBound (n : ℕ) (hn : 0<n) : HarmonicSum n+1/2 ≤ HarmonicSum (2*n) := by
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have he : HarmonicSum (2*n) = HarmonicSum n + ∑ k ∈ Finset.range n, 1/((n:ℝ)+(k:ℝ)+1) := by
    rw [show 2*n=n+n by omega,HarmonicSum,Finset.sum_range_add]
    simp only [HarmonicSum,Nat.cast_add]
  rw [he]
  apply add_le_add_right
  have hsum : (∑ _k ∈ Finset.range n, 1/(2*(n:ℝ))) ≤ ∑ k ∈ Finset.range n, 1/((n:ℝ)+(k:ℝ)+1) := by
    apply Finset.sum_le_sum
    intro k hk
    apply one_div_le_one_div_of_le (by positivity)
    have hk' := Finset.mem_range.mp hk
    have hc : (k:ℝ)+1 ≤ n := by exact_mod_cast hk'
    linarith
  have hval : (∑ _k ∈ Finset.range n, (1:ℝ)/(2*(n:ℝ))) = 1/2 := by
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp
  rwa [hval] at hsum

theorem HarmonicPowerBound (k : ℕ) : 1+(k:ℝ)/2 ≤ HarmonicSum (2^k) := by
  induction k with
  | zero => norm_num [HarmonicSum,Finset.sum_range_succ]
  | succ k ih =>
    have h := HarmonicDoublingBound (2^k) (by positivity)
    rw [pow_succ,mul_comm (2^k) 2]
    push_cast
    linarith

theorem theorem_P070L178 (k : ℕ) (hk : 2≤k) : 1+(k:ℝ)/2 < HarmonicSum (2^k) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j with
  | zero => norm_num [HarmonicSum,Finset.sum_range_succ]
  | succ j ih =>
    have h := HarmonicDoublingBound (2^(2+j)) (by positivity)
    rw [show 2+(j+1)=(2+j)+1 by omega,pow_succ,mul_comm (2^(2+j)) 2]
    push_cast at *
    linarith
abbrev HarmonicPowerOfTwoSubsequenceLowerBound := theorem_P070L178

theorem example_2_4_5 : ¬ ∃ L, OrderedSeriesSum (fun n : ℕ+ => 1/(n:ℝ)) L := by
  have hh := (corollary_2_4_7 1).not
  simpa only [Real.rpow_one,not_lt,le_refl,iff_true] using hh
abbrev HarmonicSeriesDiverges := example_2_4_5

theorem theorem_P070L182 : Tendsto (PositivePartialSum (fun n : ℕ+ => 1/(n:ℝ))) atTop atTop := by
  have hn : ¬ Summable (fun n : ℕ+ => 1/(n:ℝ)) := by
    intro h
    exact example_2_4_5 ((NonnegativeSeriesSummable _ (fun n => by positivity)).2 h)
  have he := Equiv.summable_iff (f := fun n : ℕ+ => 1/(n:ℝ)) Equiv.pnatEquivNat.symm
  have hn' : ¬ Summable (fun k : ℕ => 1/(k.succPNat:ℝ)) := fun h => hn (he.1 h)
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k : ℕ => show (0:ℝ)≤1/(k.succPNat:ℝ) by positivity)).1 hn'
  exact ht.comp PositiveValTendsto
abbrev HarmonicPartialSumsEventuallyExceedEveryRealBound := theorem_P070L182

end Abbott.UnderstandingAnalysis.Chapter02
