import Tao.Analysis2.Chapter04.SummationByParts
import Tao.Analysis2.Chapter04.UniformPowerSeries
import Tao.Analysis1.Chapter08.Families

/-! Abel's theorem (PDF 87–89). Normalize at one and bound the remainder by
the series of absolute values. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07

variable {d : ℕ → ℝ} {D y ε : ℝ}

def remainder (d : ℕ → ℝ) (D : ℝ) (N : ℕ) := Prefix d N - D

theorem p087_l81 (hd : SumsTo d D) :
    remainder d D 0 = -D ∧ Approaches (remainder d D) 0 ∧
    ∀ n, d n = remainder d D (n+1) - remainder d D n := by
  refine ⟨by simp [remainder],?_,fun n => ?_⟩
  · have ht := hd.sub_const D
    rw [sub_self] at ht
    exact ht
  · rw [remainder,remainder,prefix_succ]
    ring

abbrev EndpointRemainders := @p087_l81

theorem abelInteriorSum (hd : SumsTo d D) (hy : |y| < 1) :
    SumsTo (terms 0 d y) (PowerSeriesSum 0 d y) := by
  obtain ⟨M,hM,hb⟩ := ConvergentMajorant _ ⟨0,exercise_7_2_3 ⟨D,hd⟩⟩
  have hg := proposition_7_2_14_b ((lemma_7_3_3 |y|).2 (by rwa [abs_abs])).2 M
  have hm (n) : |terms 0 d y n| ≤ M * |y|^n := by
    rw [terms,PowerTerm,definition_4_1_1,sub_zero,abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_right (hb n) (by positivity)
  obtain ⟨L,_,hL,_⟩ := exercise_7_3_1 hm hg
  rw [sumOfConvergentTerms hL]
  exact hL

theorem p088_l12 (hd : SumsTo d D) (hy : |y| < 1) :
    SumsTo (fun n => remainder d D (n+1) * (y^(n+1)-y^n))
      (D - PowerSeriesSum 0 d y) := by
  obtain ⟨hz,hr,he⟩ := p087_l81 hd
  have hs := abelInteriorSum hd hy
  have heq : terms 0 d y = fun n => (remainder d D (n+1) - remainder d D n) * y^n := by
    funext n
    rw [terms,PowerTerm,definition_4_1_1,sub_zero,← he]
  rw [heq] at hs
  have h := lemma_4_3_2 hr (tendsto_pow_atTop_nhds_zero_iff.mpr hy) hs
  simp only [hz, zero_mul, pow_zero, mul_one, zero_sub, neg_neg] at h
  exact h

abbrev AbelRemainderSeries := @p088_l12

def weight (y : ℝ) (n : ℕ) := y^n - y^(n+1)

def weightedError (d : ℕ → ℝ) (D y : ℝ) (n : ℕ) :=
  |remainder d D (n+1)| * weight y n

def errorTotal (d : ℕ → ℝ) (D y : ℝ) := ∑' n, weightedError d D y n

theorem weightNonneg (hy : y ∈ Ico (0:ℝ) 1) (n : ℕ) : 0 ≤ weight y n := by
  rw [weight,pow_succ]
  exact sub_nonneg.mpr (mul_le_of_le_one_right (pow_nonneg hy.1 n) hy.2.le)

theorem p088_l78 (hy : |y| < 1) (N : ℕ) :
    SumsTo (fun n => weight y (N+n)) (y^N) := by
  have h := (tendsto_pow_atTop_nhds_zero_iff.mpr hy).comp (tendsto_add_atTop_nat N)
  have ht := h.const_sub (y^N)
  rw [sub_zero] at ht
  apply ht.congr
  intro k
  change y^N - y^(k+N) = Prefix _ k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prefix_succ,← ih,weight,Nat.add_comm N k,show k+1+N = k+N+1 by omega]
    ring

abbrev TelescopingAbelWeights := @p088_l78

theorem p088_l32 (hd : SumsTo d D) (hy : y ∈ Ico (0:ℝ) 1) :
    SumsTo (weightedError d D y) (errorTotal d D y) ∧
      |PowerSeriesSum 0 d y - D| ≤ errorTotal d D y := by
  have ha : |y| < 1 := by rw [abs_of_nonneg hy.1]; exact hy.2
  obtain ⟨M,_,hb⟩ := ConvergentMajorant _ ⟨0,(p087_l81 hd).2.1⟩
  have ht := proposition_7_2_14_b (p088_l78 ha 0) M
  have hm (n) : |weightedError d D y n| ≤ M * weight y (0+n) := by
    rw [weightedError,zero_add,abs_of_nonneg (mul_nonneg (abs_nonneg _) (weightNonneg hy _))]
    exact mul_le_mul_of_nonneg_right (hb _) (weightNonneg hy _)
  have hsum : Summable (weightedError d D y) :=
    (corollary_7_3_2 hm ⟨_,ht⟩).choose_spec.choose |> fun h =>
      (Tao.Analysis1.Chapter08.AbsoluteSummabilityBridge _).mp h
  have hE : SumsTo (weightedError d D y) (errorTotal d D y) := hsum.hasSum.tendsto_sum_nat
  refine ⟨hE,?_⟩
  have he : weightedError d D y =
      fun n => |remainder d D (n+1) * (y^(n+1)-y^n)| := by
    funext n
    rw [weightedError,abs_mul,abs_sub_comm (y^(n+1)),abs_of_nonneg (show 0 ≤ y^n-y^(n+1) from weightNonneg hy n),weight]
  rw [he] at hE
  obtain ⟨L,hL,hl⟩ := exercise_7_2_4 hE
  rw [remark_7_2_3 hL (p088_l12 hd ha),abs_sub_comm] at hl
  exact hl

abbrev AbsoluteAbelEstimate := @p088_l32

end

end Tao.Analysis2.Chapter04
