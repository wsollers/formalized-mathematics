import Tao.Analysis2.Chapter04.GeometricDerivatives
import Tao.Analysis2.Chapter04.TaylorCoefficients
import Tao.Analysis1.Chapter08.DoubleSums

/-! Exercise 4.2.8(a–d), PDF 85–86. The coefficient bounds use the
comparison series of Exercise 4.2.7 at the distance between centers. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter07 Tao.Analysis1.Chapter08
open scoped ENNReal

variable {a b r s ε R C : ℝ} {E : Set ℝ} {f : ℝ → ℝ} {c : ℕ → ℝ}

theorem exercise_4_2_8_a (hs : 0 < s) (h : centered b s ⊆ centered a r) :
    |a-b| ≤ r-s ∧ |a-b| < r := by
  obtain ⟨hl,hr⟩ := (Ioo_subset_Ioo_iff (by linarith : b-s < b+s)).mp h
  have hd : |a-b| ≤ r-s := abs_le.mpr ⟨by linarith,by linarith⟩
  exact ⟨hd,by linarith⟩

abbrev DistanceBetweenCenters := @exercise_4_2_8_a

theorem exercise_4_2_8_b (h : Expansion E f a r c) (hε : 0 < ε) (he : ε < r) :
    ∃ C > 0, ∀ n, |c n| ≤ C * (r-ε)⁻¹^n := by
  have hp := sub_pos.mpr he
  have hx : a+(r-ε) ∈ centered a r := by constructor <;> linarith [h.1]
  obtain ⟨C,hC,hb⟩ := Tao.Analysis1.Chapter06.ConvergentMajorant _
    (show Tao.Analysis1.Chapter06.Converges (terms a c (a+(r-ε))) from
      ⟨0,exercise_7_2_3 ⟨_,h.2.2.2 _ hx⟩⟩)
  refine ⟨C,hC,fun n => ?_⟩
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos hp _)]
  simpa [terms,PowerTerm,definition_4_1_1,abs_mul,abs_pow,abs_of_pos hp] using hb n

abbrev OriginalCoefficientBound := @exercise_4_2_8_b

def translatedSeries (c : ℕ → ℝ) (a b : ℝ) (m i : ℕ) :=
  c (i+m) * translated a b (i+m) m

def shiftedCoefficients (c : ℕ → ℝ) (a b : ℝ) (m : ℕ) :=
  ∑' i, translatedSeries c a b m i

theorem absTranslated (a b : ℝ) (n m : ℕ) :
    |translated a b n m| = translated 0 |b-a| n m := by
  unfold translated
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤
    n.factorial / ((m.factorial:ℝ) * ((n-m).factorial:ℝ))),abs_pow,sub_zero]

theorem translatedSeriesComparison (hr : |b-a| < R)
    (hb : ∀ n, |c n| ≤ C*R⁻¹^n) (m : ℕ) :
    Absolute (translatedSeries c a b m) ∧
    |shiftedCoefficients c a b m| ≤ C * (R / (R-|b-a|)^(m+1)) := by
  have hp := (abs_nonneg _).trans_lt hr
  have hx : |b-a| ∈ Ioo (-R) R := ⟨by linarith [abs_nonneg (b-a)],hr⟩
  have hs := proposition_7_2_14_b (exercise_4_2_7 hp hx m).1 C
  have ht (i) : |translatedSeries c a b m i| ≤ C * binomialSeries R |b-a| m i := by
    rw [translatedSeries,abs_mul,binomialSeries,← absTranslated]
    apply le_trans (mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _))
    exact le_of_eq (by ring)
  obtain ⟨L,M,hL,hM,h₁,h₂⟩ := exercise_7_3_1 ht hs
  have ha : Absolute (translatedSeries c a b m) := ⟨M,hM⟩
  have he : shiftedCoefficients c a b m = L :=
    remark_7_2_3 ((AbsoluteSummabilityBridge _).mp ha).hasSum.tendsto_sum_nat hL
  rw [he]
  exact ⟨ha,h₁.trans h₂⟩

theorem exercise_4_2_8_c (h : Expansion E f a r c) (hd : |b-a| < r) (m : ℕ) :
    Absolute (translatedSeries c a b m) ∧
    SumsTo (translatedSeries c a b m) (shiftedCoefficients c a b m) := by
  obtain ⟨R,h₁,h₂⟩ := exists_between hd
  obtain ⟨C,_,hb⟩ := exercise_4_2_8_b h (sub_pos.mpr h₂)
    (show r-R < r by linarith [abs_nonneg (b-a)])
  rw [sub_sub_cancel] at hb
  have ha := (translatedSeriesComparison h₁ hb m).1
  exact ⟨ha,((AbsoluteSummabilityBridge _).mp ha).hasSum.tendsto_sum_nat⟩

abbrev TranslatedCoefficientsExist := @exercise_4_2_8_c

theorem exercise_4_2_8_d (h : Expansion E f a r c) (hs : centered b s ⊆ centered a r)
    (hε : 0 < ε) (he : ε < s) :
    ∃ C > 0, ∀ m, |shiftedCoefficients c a b m| ≤ C * (s-ε)⁻¹^m := by
  have hd := (exercise_4_2_8_a (hε.trans he) hs).1
  rw [abs_sub_comm] at hd
  have her : ε < r := by linarith [abs_nonneg (b-a)]
  obtain ⟨C,hC,hb⟩ := exercise_4_2_8_b h hε her
  have h₁ := sub_pos.mpr her
  have h₂ := sub_pos.mpr he
  refine ⟨C*(r-ε)/(s-ε),by positivity,fun m => ?_⟩
  apply le_trans (translatedSeriesComparison (show |b-a| < r-ε by linarith) hb m).2
  calc
    _ ≤ C * ((r-ε) / (s-ε)^(m+1)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left h₁.le (by positivity)
        (pow_le_pow_left₀ h₂.le (by linarith) _)) hC.le
    _ = _ := by rw [pow_succ,inv_pow]; field_simp

abbrev TranslatedCoefficientBound := @exercise_4_2_8_d

end

end Tao.Analysis2.Chapter04
