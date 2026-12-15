import Bridger.RealAnalysisConstructive.Chapter07.Periodic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Filter Set Topology Real Chapter04 Chapter06
variable {x y : ℝ}

theorem p281_l09 (i : x ∈ Icc (0:ℝ) 2) : x-x^3/6 ≤ sin x ∧ sin x ≤ x := by
  have h := (trigBrackets (d := 1) (n := 0) (Chapter03.ofSum (Real.hasSum_sin x))
    (by norm_num; nlinarith [i.1,i.2])).1
  norm_num [trigPoly,sums,Chapter03.pref,Finset.sum_range_succ,trigRow,Nat.factorial,mem_uIcc] at h
  rcases h with h|h <;> constructor <;> nlinarith [h.1,h.2,pow_nonneg i.1 3]

theorem p281_l16 (i : x ∈ Icc (0:ℝ) 1) : 1-x^2/2 ≤ cos x ∧ cos x ≤ 1 := by
  have h := (trigBrackets (d := 0) (n := 0) (Chapter03.ofSum (Real.hasSum_cos x))
    (by norm_num; nlinarith [i.1,i.2])).1
  norm_num [trigPoly,sums,Chapter03.pref,Finset.sum_range_succ,trigRow,Nat.factorial,mem_uIcc] at h
  rcases h with h|h <;> constructor <;> nlinarith [h.1,h.2]

theorem lemma_7_5_8_1 (i : x ∈ Icc (0:ℝ) 2) : 0 ≤ sin x ∧ (0 < x → 0 < sin x) := by
  have h : x/3 ≤ sin x := by
    nlinarith [(p281_l09 i).1,mul_nonneg i.1 (show 0 ≤ 4-x^2 by nlinarith [i.1,i.2])]
  constructor <;> linarith [i.1]
theorem lemma_7_5_8_2 (i : x ∈ Icc (0:ℝ) 1) : 1/2 ≤ cos x ∧ cos x ≤ 1 :=
  ⟨by nlinarith [(p281_l16 i).1,i.1,i.2],(p281_l16 i).2⟩
theorem lemma_7_5_8_3 (i : x ∈ Icc (0:ℝ) 1) : 1/2 ≤ sin x+cos x := by
  linarith [(lemma_7_5_8_1 (x := x) ⟨i.1,by linarith [i.2]⟩).1,(lemma_7_5_8_2 i).1]
theorem p281_l33 : 13/24-1/720 ≤ cos 1 ∧ cos 1 ≤ 13/24 ∧ 7/24 ≤ sin 1-cos 1 := by
  have h := (trigBrackets (d := 0) (n := 2) (Chapter03.ofSum (Real.hasSum_cos 1)) (by norm_num)).1
  norm_num [trigPoly,sums,Chapter03.pref,Finset.sum_range_succ,trigRow,Nat.factorial,mem_uIcc] at h
  have j := (p281_l09 (x := 1) (by constructor <;> norm_num)).1
  rcases h with h|h <;> constructor <;> try constructor
  all_goals linarith [h.1,h.2]
theorem lemma_7_5_8_4 : sin 0-cos 0 < 0 ∧ 0 < sin 1-cos 1 :=
  ⟨by simp,by linarith [p281_l33.2.2]⟩

def cross (x : ℝ) := sin x-cos x
lemma crossD : UD cross (fun t => sin t+cos t) (Icc 0 1) := by
  simpa [cross,add_comm] using restrictD (subD summary_6_2_11_1 summary_6_2_11_2)
    (subset_univ (Icc (0:ℝ) 1))

theorem p281_l50 : ∃ g, Chapter02.Mutual cross g 0 1 ∧ UC g (Icc (cross 0) (cross 1)) ∧
    UD g (fun x => 1/(sin (g x)+cos (g x))) (Icc (cross 0) (cross 1)) :=
  corollary_6_3_15 zero_le_one crossD (by norm_num : (0:ℝ)<1/2) (fun _ => lemma_7_5_8_3)

theorem definition_7_5_9 : π/4 ∈ Icc (0:ℝ) 1 ∧ sin (π/4) = cos (π/4) ∧
    ∀ x ∈ Icc (0:ℝ) 1, sin x = cos x → x = π/4 := by
  have i : π/4 ∈ Icc (0:ℝ) 1 := ⟨by positivity,by linarith [pi_lt_four]⟩
  have E : sin (π/4) = cos (π/4) := by rw [sin_pi_div_four,cos_pi_div_four]
  obtain ⟨g,h,_⟩ := p281_l50
  exact ⟨i,E,fun x j l => h.2.2.injOn j i (by simp [cross,E,l])⟩

theorem lemma_7_5_10_1 : 0 < π/2 ∧ π/2 < 2 := ⟨pi_div_two_pos,by linarith [pi_lt_four]⟩
theorem lemma_7_5_10_2 : IsLeast {x : ℝ | 0 < x ∧ cos x = 0} (π/2) := by
  refine ⟨⟨pi_div_two_pos,cos_pi_div_two⟩,fun x i => ?_⟩
  rcases le_total 2 x with q|q
  · exact lemma_7_5_10_1.2.le.trans q
  have j : x/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [i.1],by linarith⟩
  have h := i.2
  rw [show x = x/2+x/2 by ring,cos_add] at h
  have e : sin (x/2) = cos (x/2) := sub_eq_zero.mp (by
    apply (mul_eq_zero.mp (show (sin (x/2)-cos (x/2))*(sin (x/2)+cos (x/2)) = 0 by nlinarith)).resolve_right
    linarith [lemma_7_5_8_3 j])
  linarith [definition_7_5_9.2.2 _ j e]
theorem lemma_7_5_10_3 : sin (π/2) = 1 := by
  have H := proposition_7_5_5 (π/2)
  rw [cos_pi_div_two] at H
  nlinarith [(lemma_7_5_8_1 (x := π/2) ⟨pi_div_two_pos.le,lemma_7_5_10_1.2.le⟩).1]
theorem lemma_7_5_10_4 : cos 0 = 1 ∧ cos (π/2) = 0 ∧ StrictAntiOn cos (Icc 0 (π/2)) :=
  ⟨cos_zero,cos_pi_div_two,strictAntiOn_cos.mono (Icc_subset_Icc_right (half_le_self pi_pos.le))⟩
theorem p282_l24 (x : ℝ) : cos x = sin (π/2-x) ∧ cos (π/2+x) = -sin x ∧
    -sin x = -cos (π/2-x) := by simp [sin_sub,cos_add,cos_sub]

theorem exercise_7_5_4 : 3 < π ∧ π < 4 := by
  have i : (3/4:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have A := (trigBrackets (d := 1) (n := 0) (Chapter03.ofSum (Real.hasSum_sin (3/4))) (by norm_num)).1
  have B := (trigBrackets (d := 0) (n := 1) (Chapter03.ofSum (Real.hasSum_cos (3/4))) (by norm_num)).1
  norm_num [trigPoly,sums,Chapter03.pref,Finset.sum_range_succ,trigRow,Nat.factorial,mem_uIcc] at A B
  have t := (corollary_6_3_8 ordConnected_Icc crossD (fun _ => lemma_7_5_8_3)).1 (by norm_num)
  have h : cross (3/4) < cross (π/4) := by
    unfold cross; rw [definition_7_5_9.2.1]; rcases A with A|A <;> rcases B with B|B <;> linarith
  have q := (t.lt_iff_lt i definition_7_5_9.1).mp h
  have u := (t.lt_iff_lt definition_7_5_9.1 (right_mem_Icc.mpr zero_le_one)).mp
    (show cross (π/4) < cross 1 by unfold cross; rw [definition_7_5_9.2.1]; linarith [lemma_7_5_8_4.2])
  constructor <;> linarith

def p284_l17 (x y : ℝ) := x^2+y^2 = 1
def coords (x y t : ℝ) := cos t = x ∧ sin t = y
theorem exercise_7_5_6_a (h : p284_l17 x y) (p : 0 < y) :
    ∃! t, t ∈ Ioo 0 π ∧ coords x y t := by
  unfold p284_l17 at h
  have l : -1 < x := by nlinarith
  have r : x < 1 := by nlinarith
  have i : arccos x ∈ Ioo 0 π := ⟨arccos_pos.mpr r,arccos_lt_pi.mpr l⟩
  have E := cos_arccos l.le r.le
  exact ⟨_,⟨i,E,by rw [sin_arccos,show 1-x^2 = y^2 by linarith,sqrt_sq p.le]⟩,
    fun t j => strictAntiOn_cos.injOn (Ioo_subset_Icc_self j.1) (Ioo_subset_Icc_self i) (j.2.1.trans E.symm)⟩
theorem exercise_7_5_6_b (h : p284_l17 x y) (p : y < 0) :
    ∃! t, t ∈ Ioo π (2*π) ∧ coords x y t := by
  obtain ⟨t,⟨i,k,l⟩,w⟩ := exercise_7_5_6_a (x := x) (by simpa [p284_l17] using h) (neg_pos.mpr p)
  refine ⟨2*π-t,⟨⟨by linarith [i.2],by linarith [i.1]⟩,by simp [coords,cos_sub,sin_sub,k,l]⟩,
    fun u j => ?_⟩
  have E := w (2*π-u) ⟨⟨by linarith [j.1.2],by linarith [j.1.1]⟩,by simp [coords,cos_sub,sin_sub,j.2.1,j.2.2]⟩
  linarith
theorem exercise_7_5_6_c (x y : ℝ) :
    p284_l17 x y ↔ ∃! t, t ∈ Ico 0 (2*π) ∧ coords x y t := by
  constructor
  · intro h
    have A : ∃ t, t ∈ Ico 0 (2*π) ∧ coords x y t := by
      rcases lt_trichotomy y 0 with p|rfl|p
      · obtain ⟨t,⟨i,w⟩,_⟩ := exercise_7_5_6_b h p; exact ⟨t,⟨pi_pos.le.trans i.1.le,i.2⟩,w⟩
      · unfold p284_l17 at h
        rcases (show x = 1 ∨ x = -1 by exact or_iff_not_imp_left.mpr fun k => by
          exact sub_eq_zero.mp ((mul_eq_zero.mp (show (x-1)*(x- -1) = 0 by nlinarith)).resolve_left (sub_ne_zero.mpr k))) with rfl|rfl
        · exact ⟨0,⟨le_rfl,by positivity⟩,by simp [coords]⟩
        exact ⟨π,⟨pi_pos.le,by linarith [pi_pos]⟩,by simp [coords]⟩
      obtain ⟨t,⟨i,w⟩,_⟩ := exercise_7_5_6_a h p; exact ⟨t,⟨i.1.le,by linarith [i.2,pi_pos]⟩,w⟩
    obtain ⟨t,i,k,l⟩ := A
    refine ⟨t,⟨i,k,l⟩,fun u j => sub_eq_zero.mp ?_⟩
    rw [← cos_eq_one_iff_of_lt_of_lt (by linarith [i.2,j.1.1]) (by linarith [i.1,j.1.2]),
      cos_sub,k,l,j.2.1,j.2.2]; unfold p284_l17 at h; nlinarith
  rintro ⟨t,⟨_,rfl,rfl⟩,_⟩; exact cos_sq_add_sin_sq _

abbrev ShortSinePanel := @p281_l09
abbrev ShortCosinePanel := @p281_l16
abbrev SinePositiveToTwo := @lemma_7_5_8_1
abbrev CosineHalfBound := @lemma_7_5_8_2
abbrev CrossingSlope := @lemma_7_5_8_3
abbrev EndpointArithmetic := @p281_l33
abbrev CrossingSigns := @lemma_7_5_8_4
abbrev QuarterInverse := @p281_l50
abbrev QuarterRoot := @definition_7_5_9
abbrev HalfPiLocation := @lemma_7_5_10_1
abbrev LeastCosineZero := @lemma_7_5_10_2
abbrev SineAtHalfPi := @lemma_7_5_10_3
abbrev FirstCosineQuadrant := @lemma_7_5_10_4
abbrev QuadrantSymmetries := @p282_l24
abbrev ElementaryPiBounds := @exercise_7_5_4
abbrev CircleEquation := @p284_l17
abbrev UpperCircle := @exercise_7_5_6_a
abbrev LowerCircle := @exercise_7_5_6_b
abbrev WholeCircle := @exercise_7_5_6_c

end
end Bridger.RealAnalysisConstructive.Chapter07
