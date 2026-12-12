import Abbott.UnderstandingAnalysis.Chapter02.Subsequences
import Abbott.UnderstandingAnalysis.Chapter02.Rearrangement
import Mathlib.Data.Nat.Pairing

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem theorem_P074L068 :
    IsSubsequence (fun n : ℕ+ => 1/(n:ℝ)) (fun n : ℕ+ => 1/(2*(n:ℝ))) := by
  refine ⟨fun n => 2*n,?_,?_⟩
  · intro i j hij; change 2*(i:ℕ)<2*(j:ℕ); have : (i:ℕ)<j := hij; omega
  · funext n; simp [Function.comp_def]
abbrev EvenReciprocalsFormASubsequence := theorem_P074L068

theorem theorem_P074L084 :
    IsSubsequence (fun n : ℕ+ => 1/(n:ℝ)) (fun n : ℕ+ => 1/(10:ℝ)^(n:ℕ)) := by
  refine ⟨fun n => ⟨10^(n:ℕ),by positivity⟩,?_,?_⟩
  · intro i j hij
    exact (pow_lt_pow_right₀ (by norm_num : 1 < (10:ℕ)) hij)
  · funext n; simp [Function.comp_def]
abbrev PowersOfTenReciprocalsFormASubsequence := theorem_P074L084

theorem theorem_P074L104 (b : ℕ+ → ℝ)
    (h : b 1 < b 2 ∨ b 1 = b 2) : ¬ IsSubsequence (fun n : ℕ+ => 1/(n:ℝ)) b := by
  rintro ⟨φ,hφ,rfl⟩
  have hlt : (φ 1:ℝ) < (φ 2:ℝ) := by exact_mod_cast hφ (by decide : (1:ℕ+)<2)
  have hp : (0:ℝ)<(φ 1:ℝ) := by positivity
  have hh := one_div_lt_one_div_of_lt hp hlt
  rcases h with h | h <;> change _ at h <;> dsimp only [Function.comp_def] at h <;> linarith
abbrev ReorderingOrRepeatingReciprocalsFailsSubsequenceCondition := theorem_P074L104

noncomputable def ZeroOneApproach : ℕ+ → ℝ :=
  ShuffledSequence (fun n => 1/((n:ℝ)+2)) (fun n => 1-1/((n:ℝ)+2))

theorem exercise_2_5_1_b : (∀ n, ZeroOneApproach n ≠ 0 ∧ ZeroOneApproach n ≠ 1) ∧
    SubsequentialLimit ZeroOneApproach 0 ∧ SubsequentialLimit ZeroOneApproach 1 := by
  have hbound (n : ℕ+) : 0 < 1/((n:ℝ)+2) ∧ 1/((n:ℝ)+2)<1 := by
    constructor
    · positivity
    · apply (div_lt_one (by positivity)).2
      have : (0:ℝ)<(n:ℝ) := by positivity
      linarith
  have hzero : Tendsto (fun n : ℕ+ => 1/((n:ℝ)+2)) atTop (𝓝 0) := by
    simpa only [one_mul,Function.comp_def,Nat.cast_add,Nat.cast_ofNat] using
      (ReciprocalAffineZero 1 2 (by norm_num)).comp PositiveValTendsto
  refine ⟨?_,?_,?_⟩
  · intro n
    unfold ZeroOneApproach ShuffledSequence
    split <;> obtain ⟨hp,hu⟩ := hbound (⟨n.natPred/2+1,by omega⟩:ℕ+) <;>
      constructor <;> linarith
  · refine ⟨PositiveOddIndex,?_,?_⟩
    · intro i j hij
      change 2*(i:ℕ)-1 < 2*(j:ℕ)-1
      have := i.pos; have : (i:ℕ)<j := hij; omega
    · simpa only [ZeroOneApproach,Function.comp_def,ShuffledOdd] using hzero
  · refine ⟨fun n => 2*n,?_,?_⟩
    · intro i j hij; change 2*(i:ℕ)<2*(j:ℕ); have : (i:ℕ)<j := hij; omega
    · simpa only [ZeroOneApproach,Function.comp_def,ShuffledEven,sub_zero] using
        tendsto_const_nhds.sub hzero
abbrev ZeroAndOneAreLimitsWithoutOccurringAsTerms := exercise_2_5_1_b

noncomputable def RepeatedReciprocals (n : ℕ+) : ℝ :=
  1 / (((Nat.unpair n.natPred).1:ℝ)+1)

theorem exercise_2_5_1_c : ∀ m : ℕ+, SubsequentialLimit RepeatedReciprocals (1/(m:ℝ)) := by
  intro m
  refine ⟨LiftSubsequenceIndex (Nat.pair m.natPred),
    LiftSubsequenceStrictMono _ (fun _ _ h => Nat.pair_lt_pair_right _ h),?_⟩
  have he : RepeatedReciprocals ∘ LiftSubsequenceIndex (Nat.pair m.natPred) =
      fun _ : ℕ+ => 1/(m:ℝ) := by
    funext n
    simp only [Function.comp_def,LiftSubsequenceIndex,RepeatedReciprocals,
      OrderIso.pnatIsoNat_symm_apply, PNat.natPred, Nat.succPNat_coe,
      Nat.add_sub_cancel, Nat.succ_sub_one, Nat.unpair_pair]
    have hm : (m.natPred:ℝ)+1=(m:ℝ) := by
      exact_mod_cast m.natPred_add_one
    change 1/((m.natPred:ℝ)+1)=1/(m:ℝ)
    rw [hm]
  rw [he]
  exact tendsto_const_nhds
abbrev EveryPositiveReciprocalOccursAsASubsequenceLimit := exercise_2_5_1_c

end Abbott.UnderstandingAnalysis.Chapter02
