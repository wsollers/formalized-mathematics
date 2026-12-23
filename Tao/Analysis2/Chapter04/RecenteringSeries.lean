import Tao.Analysis2.Chapter04.RecenteringBounds

/-! Exercise 4.2.8(e–f) (PDF 86). The double series is absolutely summable
by summing the absolute binomial rows at |b−a|+|x−b|. Volume I, Theorem 8.2.2
then identifies the two orders of summation. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter07 Tao.Analysis1.Chapter08

variable {a b r s x : ℝ} {E : Set ℝ} {f : ℝ → ℝ} {c : ℕ → ℝ}

def binomialArray (c : ℕ → ℝ) (a b x : ℝ) (p : ℕ × ℕ) :=
  if p.2 ≤ p.1 then c p.1 * translated a b p.1 p.2 * (x-b)^p.2 else 0

theorem binomialRowZero (c : ℕ → ℝ) (a b x : ℝ) (n m : ℕ) (hm : m ∉ Finset.range (n+1)) :
    binomialArray c a b x (n,m) = 0 := by
  rw [Finset.mem_range] at hm
  exact if_neg (show ¬ m ≤ n by omega)

theorem binomialRow (c : ℕ → ℝ) (a b x : ℝ) (n : ℕ) :
    (∑' m, binomialArray c a b x (n,m)) = terms a c x n := by
  rw [tsum_eq_sum (binomialRowZero c a b x n),terms,PowerTerm,definition_4_1_1,
    exercise_4_2_5 a b x,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [binomialArray,if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hm)),mul_assoc]

theorem absoluteBinomialRow (c : ℕ → ℝ) (a b x : ℝ) (n : ℕ) :
    (∑' m, |binomialArray c a b x (n,m)|) =
      |terms a c (a+(|b-a|+|x-b|)) n| := by
  rw [tsum_eq_sum (s := Finset.range (n+1)) (fun m hm => by
    rw [binomialRowZero c a b x n m hm,abs_zero])]
  rw [terms,PowerTerm,definition_4_1_1,add_sub_cancel_left,abs_mul,abs_pow,
    abs_of_nonneg (add_nonneg (abs_nonneg (b-a)) (abs_nonneg (x-b)))]
  have he := exercise_4_2_5 0 |b-a| (|b-a|+|x-b|) n
  rw [sub_zero] at he
  simp only [add_sub_cancel_left] at he
  rw [he,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [binomialArray,if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hm)),
    abs_mul,abs_mul,abs_pow,absTranslated,mul_assoc]

theorem binomialColumn (m : ℕ) (hc : Summable (fun n => binomialArray c a b x (n,m))) :
    (∑' n, binomialArray c a b x (n,m)) = terms b (shiftedCoefficients c a b) x m := by
  rw [← hc.sum_add_tsum_nat_add m]
  have he : (∑ n ∈ Finset.range m, binomialArray c a b x (n,m)) = 0 :=
    Finset.sum_eq_zero (fun n hn => if_neg (not_le.mpr (Finset.mem_range.mp hn)))
  rw [he,zero_add,terms,PowerTerm,definition_4_1_1,shiftedCoefficients,← tsum_mul_right]
  apply tsum_congr
  intro i
  rw [binomialArray,if_pos (show m ≤ i+m by omega),translatedSeries]

theorem exercise_4_2_8_e (h : Expansion E f a r c) (hs : centered b s ⊆ centered a r)
    (hx : x ∈ centered b s) :
    Absolute (terms b (shiftedCoefficients c a b) x) ∧
    SumsTo (terms b (shiftedCoefficients c a b) x) (f x) := by
  have hx' := memCentered.mp hx
  have hd := (exercise_4_2_8_a ((abs_nonneg _).trans_lt hx') hs).1
  rw [abs_sub_comm] at hd
  have hp : a+(|b-a|+|x-b|) ∈ centered a r := by
    rw [memCentered,add_sub_cancel_left,abs_of_nonneg (by positivity)]
    linarith
  have hsum : Summable (binomialArray c a b x) := by
    rw [← summable_abs_iff]
    refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr ⟨fun n => ?_,?_⟩
    · exact (summable_of_ne_finset_zero (binomialRowZero c a b x n)).abs
    · have hh := ((AbsoluteSummabilityBridge _).mp (theorem_4_1_6_b (h.inside hp))).abs
      exact hh.congr (fun n => (absoluteBinomialRow c a b x n).symm)
  obtain ⟨_,_,_,ha,h₁,_,h₂⟩ :=
    theorem_8_2_2 ((ListedSummability corollary_8_1_13).mpr hsum)
  have he : (fun m => ∑' n, binomialArray c a b x (n,m)) = terms b (shiftedCoefficients c a b) x :=
    funext fun m => binomialColumn m (hsum.prod_symm.prod_factor m)
  rw [he] at ha h₂
  have hrow : (fun n => ∑' m, binomialArray c a b x (n,m)) = terms a c x :=
    funext (binomialRow c a b x)
  rw [hrow] at h₁
  rw [remark_7_2_3 h₁ (h.2.2.2 x (hs hx))] at h₂
  exact ⟨ha,h₂⟩

abbrev RecenterPowerSeries := @exercise_4_2_8_e

theorem exercise_4_2_8_f (h : Expansion E f a r c) (hb : b ∈ centered a r) :
    RealAnalyticAt E f b := by
  have hpos := sub_pos.mpr (memCentered.mp hb)
  have hs : centered b (r-|b-a|) ⊆ centered a r := by
    intro x hx
    apply memCentered.mpr
    exact (abs_sub_le x b a).trans_lt (by linarith [memCentered.mp hx])
  exact ⟨_,shiftedCoefficients c a b,expansionOfSums hpos (hs.trans h.2.1)
    (fun x hx => (exercise_4_2_8_e h hs hx).2)⟩

abbrev AnalyticAtEveryInteriorCenter := @exercise_4_2_8_f

end

end Tao.Analysis2.Chapter04
