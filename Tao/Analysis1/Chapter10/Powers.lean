import Tao.Analysis1.Chapter10.Inverse
import Tao.Analysis1.Chapter05.Bridges
import Mathlib.Tactic.Lift

noncomputable section
namespace Tao.Analysis1.Chapter10
open Set Filter Chapter09
open scoped Topology

variable {x : ℝ}

-- 281:13-17. Normalize the integer power rule to m * (x^m / x).
theorem exercise_10_4_2_a_hint (m : ℤ) (p : 0 < x) :
    HasSlope (Ioi 0) (fun t => t^m) x ((m:ℝ)*(x^m/x)) := by
  have v : x ∈ Ioi (0:ℝ) := p
  by_cases h : m < 0
  · have k := (exercise_10_1_6_corrected m h).2 x ⟨mem_univ _,p.ne'⟩
    rw [zpow_sub₀ p.ne',zpow_one] at k
    exact exercise_10_1_1 k (fun _ u => ⟨mem_univ _,ne_of_gt u⟩) v (positiveCluster p)
  · lift m to ℕ using le_of_not_gt h
    have k := exercise_10_1_1 (exercise_10_1_5_hint m x) (subset_univ _) v (positiveCluster p)
    simp only [zpow_natCast,Int.cast_natCast]
    rcases eq_or_ne m 0 with e|e
    · simpa [e] using k
    · rwa [← (eq_div_iff p.ne').mpr (pow_sub_one_mul e x)]
abbrev PositiveBaseIntegerSlope := @exercise_10_4_2_a_hint

theorem exercise_10_4_2_a (q : ℚ) :
    DomainDifferentiable (Ioi 0) (fun t => t^(q:ℝ)) ∧
      ∀ x > 0, HasSlope (Ioi 0) (fun t => t^(q:ℝ)) x ((q:ℝ)*x^((q:ℝ)-1)) := by
  suffices d : ∀ x > 0, HasSlope (Ioi 0) (fun t => t^(q:ℝ)) x ((q:ℝ)*x^((q:ℝ)-1)) from
    ⟨fun t m _ => ⟨_,d t m⟩,d⟩
  intro t p
  let n := q.den
  let m := q.num
  let r := fun z : ℝ => z^((n:ℝ)⁻¹)
  have hn : 1 ≤ n := q.den_pos
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have e : (q:ℝ) = (n:ℝ)⁻¹*(m:ℝ) := by rw [Rat.cast_def]; dsimp [n,m]; ring
  have w (z : ℝ) (v : 0 < z) : z^(q:ℝ) = (r z)^m := by
    rw [e,Real.rpow_mul_intCast v.le]
  have b : 0 < r t := Real.rpow_pos_of_pos p _
  have k := theorem_10_1_15 (exercise_10_4_1_a n hn).1 rfl
    ((exercise_10_4_1_b n hn).2 t p) (exercise_10_4_2_a_hint m b)
  rw [Real.rpow_sub p,Real.rpow_one] at k
  rw [Real.rpow_sub p,Real.rpow_one,w t p]
  have s : (q:ℝ)*(r t^m/t) = ((m:ℝ)*(r t^m/r t))*((1/(n:ℝ))*(r t/t)) := by
    rw [e]
    have u := b.ne'
    have v := p.ne'
    field_simp <;> ring
  rw [s]
  exact remark_10_1_4 k (fun {z} v => w z v)
abbrev RationalExponentSlope := exercise_10_4_2_a

theorem exercise_10_4_2_b_hint (q : ℚ) :
    HasSlope (Ioi 0) (fun t => t^(q:ℝ)) 1 (q:ℝ) := by
  simpa using (exercise_10_4_2_a q).2 1 one_pos
abbrev RationalSlopeAtOne := exercise_10_4_2_b_hint

theorem exercise_10_4_2_b_corrected (q : ℚ) :
    HasValue (Ioi 0 \ {1}) (fun t => (t^(q:ℝ)-1)/(t-1)) 1 (q:ℝ) := by
  simpa using (exercise_10_4_2_b_hint q).2
abbrev RationalSecantLimit := exercise_10_4_2_b_corrected

theorem exercise_10_4_2_b_counterexample :
    ¬HasValue (Ioi 0) (fun t => (t^((1:ℚ):ℝ)-1)/(t-1)) 1 ((1:ℚ):ℝ) := by
  intro h
  obtain ⟨d,p,k⟩ := (p238_l35 h.1).mp h (1/2) (by norm_num)
  have n := k 1 (show (0:ℝ) < 1 from one_pos) (by simpa using p)
  norm_num at n
abbrev UnpuncturedRationalObstruction := exercise_10_4_2_b_counterexample

-- 281:24-31. Below one both the numerator comparison and the sign
-- of the denominator reverse, leaving the secant increasing in the exponent.
theorem exercise_10_4_3_a_hint (p : 0 < x) {u v : ℝ} (h : u ≤ v) :
    (x^u-1)/(x-1) ≤ (x^v-1)/(x-1) := by
  rcases le_total 1 x with l|l
  · exact div_le_div_of_nonneg_right
      (sub_le_sub (Real.rpow_le_rpow_of_exponent_le l h) le_rfl) (sub_nonneg.mpr l)
  · rw [← neg_div_neg_eq (x^u-1) (x-1),← neg_div_neg_eq (x^v-1) (x-1)]
    exact div_le_div_of_nonneg_right
      (neg_le_neg (sub_le_sub (Real.rpow_le_rpow_of_exponent_ge p l h) le_rfl))
      (neg_nonneg.mpr (sub_nonpos.mpr l))
abbrev PowerSecantOrder := @exercise_10_4_3_a_hint

theorem exercise_10_4_3_a (α : ℝ) :
    HasValue (Ioi 0 \ {1}) (fun t => (t^α-(1:ℝ)^α)/(t-1)) 1 α := by
  rw [Real.one_rpow]
  apply (p238_l35 (positiveCluster one_pos)).mpr
  intro e p
  have q := half_pos p
  obtain ⟨u,l,u'⟩ := Chapter05.proposition_5_4_14 (α-e/2) α (by linarith)
  obtain ⟨v,v',r⟩ := Chapter05.proposition_5_4_14 α (α+e/2) (by linarith)
  obtain ⟨d,a,k⟩ := (p238_l35 (positiveCluster one_pos)).mp (exercise_10_4_2_b_corrected u) _ q
  obtain ⟨s,b,w⟩ := (p238_l35 (positiveCluster one_pos)).mp (exercise_10_4_2_b_corrected v) _ q
  refine ⟨min d s,lt_min a b,fun t m h => ?_⟩
  have low := (abs_le.mp (k t m (lt_min_iff.mp h).1)).1
  have high := (abs_le.mp (w t m (lt_min_iff.mp h).2)).2
  exact abs_le.mpr ⟨by linarith [exercise_10_4_3_a_hint (x := t) m.1 u'.le],
    by linarith [exercise_10_4_3_a_hint (x := t) m.1 v'.le]⟩
abbrev RealSecantLimit := exercise_10_4_3_a

theorem exercise_10_4_3_b_hint (α : ℝ) (p : 0 < x) (y : ℝ) (h : 0 < y) :
    (y^α-x^α)/(y-x) = x^(α-1) * (((y/x)^α-1)/(y/x-1)) := by
  rw [Real.rpow_sub p,Real.rpow_one,Real.div_rpow h.le p.le]
  by_cases e : y = x
  · simp [e,div_self p.ne']
  have n := p.ne'
  have k := (Real.rpow_pos_of_pos p α).ne'
  have m := sub_ne_zero.mpr e
  have r : y/x-1 ≠ 0 := sub_ne_zero.mpr fun w => e ((div_eq_one_iff_eq n).mp w)
  field_simp <;> ring
abbrev PowerSecantRescaling := @exercise_10_4_3_b_hint

theorem exercise_10_4_3_b (α : ℝ) :
    DomainDifferentiable (Ioi 0) (fun t => t^α) ∧
      ∀ x > 0, HasSlope (Ioi 0) (fun t => t^α) x (α*x^(α-1)) := by
  suffices d : ∀ x > 0, HasSlope (Ioi 0) (fun t => t^α) x (α*x^(α-1)) from
    ⟨fun t m _ => ⟨_,d t m⟩,d⟩
  intro t p
  have k : Tendsto (fun y => y/t) (𝓝[Ioi 0 \ {t}] t) (𝓝[Ioi 0 \ {1}] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [Pi.div_def, div_self p.ne'] using
        ((show Tendsto (fun y => y) (𝓝[Ioi 0 \ {t}] t) (𝓝 t) from continuousWithinAt_id.tendsto).div
          (tendsto_const_nhds (x := t)) p.ne')
    · filter_upwards [eventually_mem_nhdsWithin] with y m
      exact ⟨div_pos m.1 p,fun e => m.2 ((div_eq_one_iff_eq p.ne').mp e)⟩
  have r := (tendsto_const_nhds (x := t^(α-1))).mul ((valueT (exercise_10_4_3_a α)).comp k)
  rw [mul_comm α]
  refine ⟨p,(definition_9_3_6_iff (positiveCluster p)).mpr ?_⟩
  apply r.congr'
  filter_upwards [eventually_mem_nhdsWithin] with y m
  simpa only [Function.comp_apply,Real.one_rpow] using (exercise_10_4_3_b_hint α p y m.1).symm
abbrev RealExponentSlope := exercise_10_4_3_b

end Tao.Analysis1.Chapter10
