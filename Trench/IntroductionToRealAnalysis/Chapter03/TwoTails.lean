import Trench.IntroductionToRealAnalysis.Chapter03.Changes
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter Real
open scoped Topology
variable {f g : ℝ → ℝ} {a b c : ℝ}

theorem shift_tail {s : Set ℝ} (H : LocalOn f s) (A : a ∈ s) (B : b ∈ s)
    (M : s ∈ (atTop : Filter ℝ)) : Conv f a atTop ↔ Conv f b atTop := by
  exact ⟨fun ⟨_,t⟩ => ⟨_,(p215_l24 H A B M).1.mp t⟩,
    fun ⟨_,t⟩ => ⟨_,(p215_l24 H B A M).1.mp t⟩⟩

theorem scale_iff (H : LocalOn f (Ici a)) (e : c ≠ 0) :
    Conv (fun t => c*f t) a atTop ↔ Conv f a atTop := by
  refine ⟨fun t => ?_,fun t => scaled (infEnd a) H t c⟩
  have T := scaled (infEnd a) (fun _ X _ Y l => ((H _ X _ Y l).scale c).1) t c⁻¹
  simpa only [inv_mul_cancel_left₀ e] using T

theorem tail_congr (H : LocalOn f (Ici a)) (e : EqOn f g (Ici a)) :
    Conv f a atTop ↔ Conv g a atTop := by
  apply exists_congr
  intro L
  apply tendsto_congr'
  filter_upwards [eventually_ge_atTop a] with x hx
  exact (p188_l43 (H _ (mem_Ici.mpr le_rfl) _ (mem_Ici.mpr hx) hx) (e.mono Icc_subset_Ici_self)).2.symm

theorem whole_line (h : Continuous f) :
    (∃ L, SplitLimit f univ atBot atTop 0 L) ↔
      Conv f 1 atTop ∧ Conv (fun t => f (-t)) 1 atTop := by
  have i := local_cont ordConnected_univ h.continuousOn
  have j : LocalOn (fun t => f (-t)) univ := local_cont ordConnected_univ (h.comp continuous_id.neg).continuousOn
  have W (x : ℝ) (hx : 0 ≤ x) : area (fun t => f (-t)) 0 x = area f (-x) 0 := by
    have k := theorem_3_3_17 (G := fun t => -t) (g := fun _ => -1)
      (fun t _ => (hasDerivAt_id' t).neg.hasDerivWithinAt) (example_5_1_11 hx _).1
      (a := -x) (b := 0) (fun _ ht => ⟨neg_le_neg ht.2,neg_nonpos.mpr ht.1⟩)
      h.continuousOn
    have r := k.2
    simp only [neg_zero,mul_neg_one] at r
    rw [(exercise_5_2_1 (j 0 (mem_univ _) x (mem_univ _) hx)).2,
      (p188_l49 f 0 (-x)).1] at r
    exact neg_injective r
  rw [← shift_tail i (mem_univ 0) (mem_univ 1) univ_mem,
      ← shift_tail j (mem_univ 0) (mem_univ 1) univ_mem]
  constructor
  · rintro ⟨_,_,_,L,K,l,k,_⟩
    refine ⟨⟨K,k⟩,L,(l.comp tendsto_neg_atTop_atBot).congr' ?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx using (W x hx).symm
  rintro ⟨⟨K,k⟩,L,l⟩
  refine ⟨_,mem_univ _,i,L,K,(l.comp tendsto_neg_atBot_atTop).congr' ?_,k,rfl⟩
  filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
  simpa using W (-x) (neg_nonneg.mpr hx)

theorem exercise_3_4_8_b :
    ∃ L, SplitLimit (fun x : ℝ => (x^2+3)^((3:ℝ)/2)/(x^4+1)^((3:ℝ)/2)*sin x^2)
      univ atBot atTop 0 L := by
  let f := fun x : ℝ => (x^2+3)^((3:ℝ)/2)/(x^4+1)^((3:ℝ)/2)*sin x^2
  have C : Continuous f := by unfold f; fun_prop (disch := first | positivity | intro x; positivity)
  have E : (fun t => f (-t)) = f := by ext; simp [f,show ∀ x : ℝ, (-x)^4=x^4 by intro x; ring]
  rw [whole_line C,E,and_self]
  have H := (example_3_4_3 3).1
  refine theorem_3_4_6_a (infEnd 1) (local_cont ordConnected_Ici C.continuousOn)
    (g := fun t => 2^((3:ℝ)/2)*kernel 3 t)
    (fun _ X _ Y e => ((H _ X _ Y e).scale _).1) ?_
    (scaled (infEnd 1) H ((conv_power _).mpr (by norm_num)) _)
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  have e : 0 < x := by linarith
  unfold f
  refine ⟨by positivity,(mul_le_of_le_one_right (by positivity)
    (by nlinarith [sin_le_one x,neg_one_le_sin x])).trans ?_⟩
  rw [← div_rpow (by positivity) (by positivity),kernel,one_div,
    show (3:ℝ) = 2*(3/2) by norm_num, rpow_mul e.le,rpow_two,← inv_rpow (by positivity)]
  norm_num
  rw [← mul_rpow (by positivity) (by positivity)]
  apply rpow_le_rpow (by positivity) _ (by norm_num)
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (show 0 ≤ x^2-3 by nlinarith) (sq_nonneg x)]
abbrev EvenAlgebraicEnvelopeWithCubicDecay := exercise_3_4_8_b -- 176:110-114

open Polynomial
private theorem polynomial_limit (P : Polynomial ℝ) (h : P ≠ 0) :
    Tendsto (fun x : ℝ => P.eval x/x^P.natDegree) atTop (𝓝 P.leadingCoeff) := by
  have n := leadingCoeff_ne_zero.mpr h
  have T := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact mul_ne_zero n (pow_ne_zero _ hx.ne'))).mp P.isEquivalent_atTop_lead
  simpa only [Pi.div_apply,div_mul_eq_div_div,div_mul_cancel₀ _ n,one_mul,
    mul_comm P.leadingCoeff] using T.mul_const P.leadingCoeff

private theorem rational_tail (P Q : Polynomial ℝ) (h : P ≠ 0)
    (k : ∀ x, Q.eval x ≠ 0) :
    Conv (fun x => P.eval x/Q.eval x) 1 atTop ↔ P.natDegree+2 ≤ Q.natDegree := by
  have n : Q ≠ 0 := by intro w; simpa [w] using k 0
  have i := leadingCoeff_ne_zero.mpr h
  have j := leadingCoeff_ne_zero.mpr n
  have H : LocalOn (fun x => P.eval x/Q.eval x) (Ici 1) := local_cont ordConnected_Ici (P.continuous.div Q.continuous k).continuousOn
  rw [← scale_iff H (div_ne_zero j i)]
  have M : P.natDegree+2 ≤ Q.natDegree ↔ 1 < (Q.natDegree:ℝ)-P.natDegree := by
    rw [lt_sub_iff_add_lt]
    norm_cast; omega
  rw [M]
  apply at_infinity (fun _ X _ Y e => ((H _ X _ Y e).scale _).1) zero_lt_one
  have t := ((polynomial_limit P h).div (polynomial_limit Q n) j).const_mul
    (Q.leadingCoeff/P.leadingCoeff)
  rw [show Q.leadingCoeff/P.leadingCoeff*(P.leadingCoeff/Q.leadingCoeff) = 1 by field_simp] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [Pi.div_apply]
  rw [kernel,rpow_sub hx,rpow_natCast,rpow_natCast]; field_simp [k x]

theorem exercise_3_4_12 (P Q : Polynomial ℝ) (k : ∀ x, Q.eval x ≠ 0) :
    (∃ L, SplitLimit (fun x => P.eval x/Q.eval x) univ atBot atTop 0 L) ↔
      P = 0 ∨ P.natDegree+2 ≤ Q.natDegree := by
  rw [whole_line (f := fun x => P.eval x/Q.eval x) (P.continuous.div Q.continuous k)]
  by_cases h : P = 0
  · have Z : Conv (fun _ => 0) 1 atTop := by
      refine ⟨0,tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      simpa using (example_5_1_11 hx 0).2.symm
    simp [h,Z]
  have H : P.comp (-X) ≠ 0 := by
    intro t
    have w := congrArg (fun R : Polynomial ℝ => R.comp (-X)) t
    simp [comp_assoc] at w
    exact h w
  have K (x : ℝ) : (Q.comp (-X)).eval x ≠ 0 := by simpa [eval_comp] using k (-x)
  have R := rational_tail _ _ H K
  simp only [eval_comp,eval_neg,eval_X,natDegree_comp,natDegree_neg,natDegree_X,mul_one] at R
  rw [rational_tail P Q h k,R,and_self,or_iff_right h]
abbrev RationalTailsRequireTwoDegreeStepsOrZero := exercise_3_4_12 -- 177:83-89

end Trench.IntroductionToRealAnalysis.Chapter03
