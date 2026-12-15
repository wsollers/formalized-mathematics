import Zorich.MathematicalAnalysis1.Chapter06.CalculusProblems
import Zorich.MathematicalAnalysis1.Chapter03.Bases
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Real MeasureTheory intervalIntegral Asymptotics

def sliding (x : ℝ) := ∫ t in x..(x+1), sin (t^2)
def edgeTerm (x : ℝ) := cos (x^2)/(2*x)-cos ((x+1)^2)/(2*(x+1))
def differenceWave (x : ℝ) := (cos (x^2)-cos ((x+1)^2))/2

lemma sliding_bound (x : ℝ) (H : 2 < |x|) : |sliding x-edgeTerm x| ≤ 2/x^2 := by
  let k := fun t : ℝ => cos (t^2)/(2*t^2)
  let F := fun t : ℝ => -cos (t^2)/(2*t)
  have h : x ≤ x+1 := by linarith
  have N (t) (ht : t ∈ uIcc x (x+1)) : x^2 ≤ 4*t^2 ∧ t ≠ 0 := by
    rw [uIcc_of_le h] at ht
    rcases lt_abs.mp H with l|l
    · exact ⟨by nlinarith [ht.1],by linarith [ht.1]⟩
    have prod := mul_nonneg (show 0 ≤ x-2*t by linarith [ht.2]) (show 0 ≤ -x-2*t by linarith [ht.2])
    exact ⟨by nlinarith,by linarith [ht.2]⟩
  have I : IntervalIntegrable k volume x (x+1) :=
    (show ContinuousOn k (uIcc x (x+1)) from
      (by apply ContinuousOn.div (by fun_prop) (by fun_prop)
          intro t ht; exact mul_ne_zero (by norm_num) (pow_ne_zero _ (N t ht).2))).intervalIntegrable
  have C : Continuous (fun t : ℝ => sin (t^2)) := by fun_prop
  have D (t) (ht : t ∈ uIcc x (x+1)) : HasDerivAt F (sin (t^2)+k t) t := by
    have T := hasDerivAt_id' t
    convert! (T.pow 2).cos.neg.div (T.const_mul 2)
      (mul_ne_zero (by norm_num) (N t ht).2) using 1
    simp only [Pi.pow_apply,Pi.neg_apply]; unfold k; field_simp [(N t ht).2]; ring
  have A := integral_eq_sub_of_hasDerivAt D ((C.intervalIntegrable _ _).add I)
  rw [integral_add (C.intervalIntegrable _ _) I] at A
  have E : sliding x-edgeTerm x = -(∫ t in x..(x+1), k t) := by
    unfold sliding edgeTerm; unfold F at A; simp only [neg_div] at A; linarith
  rw [E,abs_neg,← Real.norm_eq_abs]
  have n : x ≠ 0 := abs_pos.mp (by linarith)
  have B (t) (ht : t ∈ uIoc x (x+1)) : ‖k t‖ ≤ 2/x^2 := by
    obtain ⟨q,w⟩ := N t (uIoc_subset_uIcc ht)
    unfold k
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < 2*t^2)]
    apply (div_le_div_of_nonneg_right (abs_cos_le_one _) (by positivity)).trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  simpa using norm_integral_le_of_norm_le_const B

lemma far_enough (d : ℝ) : ∀ᶠ x in Chapter03.infinityBase, d < |x| := by
  rw [Chapter03.infinityBase,eventually_sup]
  exact ⟨(eventually_gt_atTop d).mono fun _ h => h.trans_le (le_abs_self _),
    (eventually_lt_atBot (-d)).mono fun _ h => (lt_neg.mp h).trans_le (neg_le_abs _)⟩

-- 392:38-53 exercise SlidingFresnel | The interval has length one, so the first integration by parts already gives a two-sided quadratic error bound.
theorem exercise_6_3_6_a :
    (fun x => sliding x-edgeTerm x) =O[Chapter03.infinityBase] (fun x => 1/x^2) := by
  refine isBigO_iff.mpr ⟨2,?_⟩
  filter_upwards [far_enough 2] with x hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 1/x^2)]
  simpa [div_eq_mul_inv] using sliding_bound x hx

lemma phase_error (ε : ℝ) (h : 0 < ε) :
    ∀ᶠ x in Chapter03.infinityBase, |x*sliding x-differenceWave x| < ε := by
  filter_upwards [far_enough 2,far_enough (3/ε)] with x hx l
  have X : 0 < |x| := by linarith
  have n := abs_pos.mp X
  have U : |x| ≤ 2*|x+1| := by
    have := abs_sub_abs_le_abs_sub x (x+1)
    rw [show x-(x+1) = -1 by ring,abs_neg,abs_one] at this; linarith
  have p : 0 < |x+1| := by linarith
  have A : x*sliding x-differenceWave x =
      x*(sliding x-edgeTerm x)+cos ((x+1)^2)/(2*(x+1)) := by
    unfold differenceWave edgeTerm
    field_simp [n,abs_pos.mp p]; ring
  rw [A]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have D := mul_le_mul_of_nonneg_left (sliding_bound x hx) X.le
  have B : |x| * (2/x^2) = 2/|x| := by rw [← sq_abs x]; field_simp
  rw [B] at D
  have K := div_le_div₀ zero_le_one (abs_cos_le_one ((x+1)^2)) X U
  apply (add_le_add D K).trans_lt
  rw [← add_div,div_lt_iff₀ X]; linarith [(div_lt_iff₀ h).mp l]

lemma realize_phase (p B ε : ℝ) (h : 0 < ε) :
    ∃ x > B, |differenceWave x-cos p| < ε := by
  obtain ⟨n,N⟩ := exists_nat_gt ((max (max B (|p|+1)) (2*π/ε)+1)/π)
  let r := (n:ℝ)*π+(π-1)/2
  have Z : max (max B (|p|+1)) (2*π/ε) < r := by
    unfold r; linarith [(div_lt_iff₀ pi_pos).mp N,pi_pos]
  obtain ⟨q,s⟩ := max_lt_iff.mp Z
  obtain ⟨b,v⟩ := max_lt_iff.mp q
  have R : 0 < r := by linarith [abs_nonneg p]
  have J : 0 < 2*π := by positivity
  let m := ⌈(r^2-p)/(2*π)⌉₊
  have A := (div_le_iff₀ J).mp (Nat.le_ceil ((r^2-p)/(2*π)))
  have K := (lt_div_iff₀ J).mp (show (m:ℝ)-1 < (r^2-p)/(2*π) by
    linarith [Nat.ceil_lt_add_one (div_nonneg (show 0 ≤ r^2-p by
      nlinarith [le_abs_self p,abs_nonneg p]) J.le)])
  let x := √(p+m*(2*π))
  have L : r ≤ x := by
    apply (le_sqrt R.le (by unfold m; nlinarith)).mpr; unfold m; linarith
  have M : x^2 = p+m*(2*π) := sq_sqrt (by unfold m; nlinarith)
  have D : x-r < ε := by
    apply lt_of_mul_lt_mul_right _ R.le
    nlinarith [(div_lt_iff₀ h).mp s,sq_nonneg (x-r)]
  have E : (x+1)^2 = (p+π+2*(x-r))+(m+n:ℕ)*(2*π) := by
    push_cast; unfold r; linarith
  refine ⟨x,b.trans_le L,?_⟩
  unfold differenceWave
  rw [E,M,cos_add_nat_mul_two_pi,cos_add_nat_mul_two_pi]
  have C := abs_cos_sub_cos_le (p+π+2*(x-r)) (p+π)
  rw [add_sub_cancel_left,abs_of_nonneg (by linarith : 0 ≤ 2*(x-r)),cos_add_pi] at C
  exact abs_lt.mpr ⟨by linarith [(abs_le.mp C).2],by linarith [(abs_le.mp C).1]⟩

-- 392:54-54 exercise SlidingExtremes | Force x² modulo 2π by rounding upward near a point where 2x+1 is an odd multiple of π. Both limiting bounds are attained cofinally.
theorem exercise_6_3_6_b :
    liminf (fun x => x*sliding x) Chapter03.infinityBase = -1 ∧
    limsup (fun x => x*sliding x) Chapter03.infinityBase = 1 := by
  let L := {y : ℝ | ∀ᶠ x in Chapter03.infinityBase, y ≤ x*sliding x}
  let U := {y : ℝ | ∀ᶠ x in Chapter03.infinityBase, x*sliding x ≤ y}
  have near (p ε : ℝ) (h : 0 < ε) (B : ℝ) : ∃ x > B, |x*sliding x-cos p| < ε := by
    obtain ⟨b,k⟩ := eventually_atTop.1 (eventually_sup.mp (phase_error _ (half_pos h))).1
    obtain ⟨x,l,r⟩ := realize_phase p (max B b) _ (half_pos h)
    obtain ⟨q,s⟩ := max_lt_iff.mp l
    refine ⟨x,q,?_⟩
    linarith [(abs_sub_le (x*sliding x) (differenceWave x) (cos p)),k x s.le,r]
  have A (y : ℝ) (h : y < -1) : y ∈ L := by
    filter_upwards [phase_error (-1-y) (by linarith)] with x hx
    have := (abs_lt.mp hx).1; unfold differenceWave at this
    linarith [neg_one_le_cos (x^2),cos_le_one ((x+1)^2)]
  have B (y : ℝ) (h : 1 < y) : y ∈ U := by
    filter_upwards [phase_error (y-1) (by linarith)] with x hx
    have := (abs_lt.mp hx).2; unfold differenceWave at this
    linarith [cos_le_one (x^2),neg_one_le_cos ((x+1)^2)]
  have T : IsLUB L (-1) := by
    constructor
    · intro y hy; by_contra! H
      obtain ⟨b,k⟩ := eventually_atTop.mp (eventually_sup.mp hy).1
      obtain ⟨x,l,r⟩ := near π (y+1) (by linarith) b
      rw [cos_pi] at r; linarith [(abs_lt.mp r).2,k x l.le]
    intro y hy; by_contra! H
    obtain ⟨t,u,v⟩ := exists_between H
    exact u.not_ge (hy (A t v))
  have V : IsGLB U 1 := by
    constructor
    · intro y hy; by_contra! H
      obtain ⟨b,k⟩ := eventually_atTop.mp (eventually_sup.mp hy).1
      obtain ⟨x,l,r⟩ := near 0 (1-y) (by linarith) b
      rw [cos_zero] at r; linarith [(abs_lt.mp r).1,k x l.le]
    intro y hy; by_contra! H
    obtain ⟨t,u,v⟩ := exists_between H
    exact v.not_ge (hy (B t u))
  rw [liminf_eq,limsup_eq]
  exact ⟨T.csSup_eq ⟨-2,A _ (by norm_num)⟩,V.csInf_eq ⟨2,B _ (by norm_num)⟩⟩

abbrev SlidingFresnel := @exercise_6_3_6_a
abbrev SlidingExtremes := @exercise_6_3_6_b
end
end Zorich.MathematicalAnalysis1.Chapter06
