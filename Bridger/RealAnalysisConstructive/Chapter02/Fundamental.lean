import Bridger.RealAnalysisConstructive.Chapter02.RationalPowers
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace Bridger.RealAnalysisConstructive.Chapter02
noncomputable section
open Set Filter Topology

variable {A c d x y : ℝ} {r s : ℚ}

theorem p102_l38 (a : 1 ≤ A) (m : ℕ) :
    (m:ℝ)*(A-1) ≤ A^m-1 ∧ A^m-1 ≤ m*A^(m-1)*(A-1) := by
  simpa [slope] using corollary_2_2_6 m zero_le_one le_rfl a le_rfl

lemma weakPowerBound (a : 1 ≤ A) (m : ℕ) : A^m-1 ≤ m*A^m*(A-1) :=
  (p102_l38 a m).2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a (Nat.sub_le m 1)) (Nat.cast_nonneg _))
    (sub_nonneg.mpr a))

theorem p103_l05 (a : 1 ≤ A) {n : ℕ} (p : 0 < n) :
    (1-A⁻¹)/n ≤ root n A-1 ∧ root n A-1 ≤ (A-1)/n := by
  have q := zero_lt_one.trans_le a
  have r : 1 ≤ root n A := Real.one_le_rpow a (by positivity)
  have e : root n A ^ n = A := Real.rpow_inv_natCast_pow q.le p.ne'
  have h := weakPowerBound r n
  have i := (p102_l38 r n).1
  rw [e] at h i
  constructor
  · rw [div_le_iff₀ (by positivity),show 1-A⁻¹ = (A-1)/A by field_simp <;> ring,div_le_iff₀ q]
    linarith
  · rw [le_div_iff₀ (by positivity)]; linarith

theorem p103_l23 (a : 1 ≤ A) (m : ℕ) {n : ℕ} (p : 0 < n) :
    (m:ℝ)/n*(1-A⁻¹) ≤ root n A ^ m-1 ∧
    root n A ^ m-1 ≤ (m:ℝ)/n*root n A^m*(A-1) := by
  have r : 1 ≤ root n A := Real.one_le_rpow a (by positivity)
  obtain ⟨h,i⟩ := p103_l05 a p
  constructor
  · refine le_trans ?_ (p102_l38 r m).1
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  · refine (weakPowerBound r m).trans ?_
    have z : 0 ≤ root n A := zero_le_one.trans r
    calc
      _ ≤ m*root n A^m*((A-1)/n) := mul_le_mul_of_nonneg_left i (by positivity)
      _ = _ := by ring

lemma fractionBound (a : 1 ≤ A) (s : ℚ) (t : 0 ≤ s) :
    (s:ℝ)*(1-A⁻¹) ≤ A^(s:ℝ)-1 ∧ A^(s:ℝ)-1 ≤ (s:ℝ)*A^(s:ℝ)*(A-1) := by
  let m := s.num.toNat
  have u : (s:ℝ) = (m:ℝ)/s.den := by
    have j : (m:ℤ) = s.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr t)
    rw [Rat.cast_def,← j,Int.cast_natCast]
  have e : A^(s:ℝ) = root s.den A ^ m := by
    rw [u,div_eq_inv_mul,Real.rpow_mul_natCast (zero_le_one.trans a)]
    rfl
  rw [e,u]; exact p103_l23 a m s.den_pos

theorem lemma_2_3_10 (a : 1 ≤ A) (t : r ≤ s) :
    A^(r:ℝ)*(1-A⁻¹)*(s-r:ℝ) ≤ A^(s:ℝ)-A^(r:ℝ) ∧
    A^(s:ℝ)-A^(r:ℝ) ≤ A^(s:ℝ)*(A-1)*(s-r:ℝ) := by
  obtain ⟨l,h⟩ := fractionBound a (s-r) (sub_nonneg.mpr t)
  rw [Rat.cast_sub] at l h
  have p := zero_lt_one.trans_le a
  have e : A^(s:ℝ) = A^(r:ℝ)*A^((s:ℝ)-r) := by rw [← Real.rpow_add p]; ring_nf
  rw [e]
  have u := (Real.rpow_pos_of_pos p (r:ℝ)).le
  constructor
  · linarith [mul_le_mul_of_nonneg_left l u]
  · linarith [mul_le_mul_of_nonneg_left h u]

theorem p105_l10 (p : 0 < A) (a : A ≤ 1) (t : r ≤ s) :
    0 ≤ A^(r:ℝ)-A^(s:ℝ) ∧
    A^(r:ℝ)-A^(s:ℝ) ≤ A^((r:ℝ)-1)*(1-A)*(s-r:ℝ) := by
  have h := (lemma_2_3_10 (A := A⁻¹) (one_le_inv₀ p |>.mpr a) t).2
  rw [Real.inv_rpow p.le,Real.inv_rpow p.le] at h
  have R := Real.rpow_pos_of_pos p (r:ℝ)
  have S := Real.rpow_pos_of_pos p (s:ℝ)
  refine ⟨sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_ge p a (by exact_mod_cast t)),?_⟩
  rw [Real.rpow_sub_one p.ne']
  field_simp at h ⊢
  linarith

def lowerExp (A c : ℝ) := A^c*(1-A⁻¹)
def upperExp (A d : ℝ) := A^d*(A-1)

lemma increasingCoefficients (p : 0 < A) (t : x ≤ y) :
    lowerExp A x ≤ lowerExp A y ∧ upperExp A x ≤ upperExp A y := by
  unfold lowerExp upperExp
  rcases le_total 1 A with a|a
  · have h := Real.rpow_le_rpow_of_exponent_le a t
    exact ⟨mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ((inv_le_one₀ p).mpr a)),
      mul_le_mul_of_nonneg_right h (sub_nonneg.mpr a)⟩
  · have h := Real.rpow_le_rpow_of_exponent_ge p a t
    exact ⟨mul_le_mul_of_nonpos_right h (sub_nonpos.mpr ((one_le_inv₀ p).mpr a)),
      mul_le_mul_of_nonpos_right h (sub_nonpos.mpr a)⟩

theorem p104_l03 (a : 1 ≤ A) (l : c ≤ r) (t : r ≤ s) (h : (s:ℝ) ≤ d) :
    lowerExp A c*(s-r:ℝ) ≤ A^(s:ℝ)-A^(r:ℝ) ∧
    A^(s:ℝ)-A^(r:ℝ) ≤ upperExp A d*(s-r:ℝ) := by
  have p := zero_lt_one.trans_le a
  have w := sub_nonneg.mpr (show (r:ℝ) ≤ s by exact_mod_cast t)
  exact ⟨(mul_le_mul_of_nonneg_right (increasingCoefficients p l).1 w).trans (lemma_2_3_10 a t).1,
    (lemma_2_3_10 a t).2.trans (mul_le_mul_of_nonneg_right (increasingCoefficients p h).2 w)⟩

theorem p105_l17 (p : 0 < A) (l : c ≤ r) (t : r ≤ s) (h : (s:ℝ) ≤ d) :
    |A^(s:ℝ)-A^(r:ℝ)| ≤ ((s:ℝ)-r)*max (A^d) (A^(c-1))*|A-1| := by
  have w := sub_nonneg.mpr (show (r:ℝ) ≤ s by exact_mod_cast t)
  have z : 0 ≤ (s:ℝ)-r := w
  rcases le_total 1 A with a|a
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le a
      (show (r:ℝ) ≤ s by exact_mod_cast t))),abs_of_nonneg (sub_nonneg.mpr a)]
    refine (p104_l03 a l t h).2.trans ?_
    unfold upperExp
    linarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left (A^d) (A^(c-1))) w) (sub_nonneg.mpr a)]
  · obtain ⟨u,v⟩ := p105_l10 p a t
    rw [abs_sub_comm,abs_of_nonneg u,abs_sub_comm A,abs_of_nonneg (sub_nonneg.mpr a)]
    have k := Real.rpow_le_rpow_of_exponent_ge p a (sub_le_sub_right l 1)
    exact v.trans (by linarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (k.trans (le_max_right (A^d) _)) w) (sub_nonneg.mpr a)])

abbrev FundamentalExponential := @lemma_2_3_10
abbrev FourPowerBounds := @p102_l38
abbrev RootIncrement := @p103_l05
abbrev FractionIncrement := @p103_l23
abbrev FixedEndpointSlopes := @p104_l03
abbrev SmallBaseWidth := @p105_l10
abbrev UnifiedWidth := @p105_l17

end
end Bridger.RealAnalysisConstructive.Chapter02
