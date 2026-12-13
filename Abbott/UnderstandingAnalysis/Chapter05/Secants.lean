import Abbott.UnderstandingAnalysis.Chapter05.Grid

namespace Abbott.UnderstandingAnalysis.Chapter05
open Set Filter Metric
open scoped Topology

variable {f g D G : ℝ → ℝ} {a b c d e L : ℝ} {A B : Set ℝ}

theorem exercise_5_4_7_a (h : HasDerivAt f d a) (u v : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto v atTop (𝓝 a)) (hs : ∀ n, u n < a ∧ a < v n) :
    Tendsto (fun n => (f (v n)-f (u n))/(v n-u n)) atTop (𝓝 d) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hδ,ht⟩ := linearError h (by positivity : 0 < ε/2)
  filter_upwards [Metric.tendsto_nhds.mp hu δ hδ,Metric.tendsto_nhds.mp hv δ hδ] with n hn hm
  rw [Real.dist_eq] at hn hm ⊢
  obtain ⟨p,q⟩ := hs n
  have h1 := ht _ hn
  have h2 := ht _ hm
  rw [abs_of_neg (sub_neg.mpr p),abs_le] at h1
  rw [abs_of_pos (sub_pos.mpr q),abs_le] at h2
  have hp := sub_pos.mpr (p.trans q)
  rw [abs_lt]
  constructor <;> field_simp <;> nlinarith [mul_pos he hp]
abbrev BracketingSlopes := @exercise_5_4_7_a

theorem binaryEven (x : ℝ) : takagi (-x) = takagi x := by
  apply tsum_congr
  intro n
  rw [mul_neg]
  obtain ⟨k,h⟩ := tentIndex (2^n*x)
  have e : -(2^n*x)-2*((↑(-k:ℤ)):ℝ) = -(2^n*x-2*k) := by push_cast; ring
  rw [tentCell (-k) (by rw [e,abs_neg]; exact h),e,abs_neg,tentCell k h]

theorem exercise_5_4_5 (m : ℕ) : (takagi (1/2^m)-takagi 0)/(1/2^m) = m+1 := by
  have h (n : ℕ) : takagi (1/2^n) = (n+1:ℝ)*(1/2^n) := by
    induction n with
    | zero =>
      have e := binaryValues (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) 1
      norm_num [takagi,tentRamp zero_le_one le_rfl] at *
      exact e
    | succ n ih =>
      have st : ∀ z, takagi z = tent z + 1/2 * takagi (2*z) :=
        fun z => waveStep _ _ (by norm_num) (by norm_num)
      have ht : 1/(2:ℝ)^(n+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr
        (by rw [one_mul]; exact one_le_pow₀ (by norm_num))
      rw [st,tentRamp (by positivity) ht,show 2*(1/(2:ℝ)^(n+1))=1/2^n by rw [pow_succ]; field_simp,ih]
      push_cast; rw [pow_succ]; field_simp; ring
  rw [h,show takagi 0 = 0 from waveZero _ _,sub_zero,mul_div_cancel_right₀ _ (by positivity)]
abbrev PositiveDyadicSlope := @exercise_5_4_5

theorem theorem_P176L023 (m : ℕ) : (takagi (-(1/2^m))-takagi 0)/(-(1/2^m)) = -((m:ℝ)+1) := by
  rw [binaryEven,div_neg,exercise_5_4_5]
abbrev OppositeDyadicSlope := @theorem_P176L023

theorem theorem_P176L014 : ¬ DifferentiableAt ℝ takagi 0 := by
  intro h
  have t : Tendsto (fun n : ℕ => 1/(2:ℝ)^n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => show 1/(2:ℝ)^n ≠ 0 by positivity⟩
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  have k := (theorem_P156L012.mp h.hasDerivAt).comp t
  simp only [Function.comp_def,sub_zero,exercise_5_4_5] at k
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop) _ k
abbrev OriginCorner := @theorem_P176L014

end Abbott.UnderstandingAnalysis.Chapter05
