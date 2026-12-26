import Tao.Analysis2.Chapter04.TrigonometricLaws
import Tao.Analysis2.Chapter04.ExponentialSeries
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Lemma 4.7.3 (PDF 103). In the absence of a positive sine zero
both functions would stay positive. Integrate the cotangent derivative
bound to contradict this. Exercise 4.7.2 uses the same slope argument. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter09 Tao.Analysis1.Chapter11

theorem exercise_4_7_2_general {f : ℝ → ℝ} {x L : ℝ} (hd : HasDerivAt f L x)
    (hx : f x = 0) (hL : L ≠ 0) :
    ∃ c > 0, ∀ y : ℝ, 0 < |x-y| → |x-y| < c → f y ≠ 0 := by
  have he := hd.tendsto_slope.eventually (isOpen_ne.mem_nhds hL)
  obtain ⟨c,hc,h⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨c,hc,fun y hy hy' hf => ?_⟩
  have hn : y ≠ x := (sub_ne_zero.mp (abs_pos.mp hy)).symm
  have ht : slope f x y ≠ 0 := h ⟨by rwa [Metric.mem_ball,dist_comm,Real.dist_eq],hn⟩
  exact ht (by rw [slope_def_field,hx,hf,sub_zero,zero_div])

abbrev NonzeroDerivativeIsolatesZero := @exercise_4_7_2_general

theorem exercise_4_7_2 : ∃ c > 0, ∀ y ∈ Ioo (0:ℝ) c, Real.sin y ≠ 0 := by
  obtain ⟨c,hc,h⟩ := exercise_4_7_2_general (theorem_4_7_2_b 0).1 theorem_4_7_2_e.1
    (by rw [theorem_4_7_2_e.2]; norm_num)
  exact ⟨c,hc,fun y hy => h y (by simpa [abs_of_pos hy.1] using hy.1)
    (by simpa [abs_of_pos hy.1] using hy.2)⟩

abbrev FirstSineZeroSeparated := exercise_4_7_2

theorem p103_l36 : ∃ c > 0, ∀ y ∈ Ioo (0:ℝ) c, 0 < Real.sin y := by
  have hd := (theorem_4_7_2_b 0).1
  rw [theorem_4_7_2_e.2] at hd
  obtain ⟨c,hc,h⟩ := Metric.mem_nhdsWithin_iff.mp
    (hd.tendsto_slope.eventually (lt_mem_nhds zero_lt_one))
  refine ⟨c,hc,fun y hy => ?_⟩
  have ht : 0 < slope Real.sin 0 y := h
    ⟨by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hy.1]; exact hy.2,hy.1.ne'⟩
  rwa [slope_def_field,theorem_4_7_2_e.1,sub_zero,sub_zero,lt_div_iff₀ hy.1,zero_mul] at ht

abbrev SinePositiveNearZero := p103_l36

theorem p103_l37 {x : ℝ} (hx : 0 < x) (hn : ∀ t ∈ Ioc (0:ℝ) x, Real.sin t ≠ 0) :
    0 < Real.sin x := by
  obtain ⟨c,hc,h⟩ := p103_l36
  obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hc hx)
  by_contra! hneg
  obtain ⟨z,hz,he⟩ := theorem_9_7_1 (lt_min_iff.mp hy').2 p103_l16.1.continuousOn
    (.inr ⟨hneg,(h y ⟨hy,(lt_min_iff.mp hy').1⟩).le⟩)
  exact hn z ⟨hy.trans_le hz.1,hz.2⟩ he

abbrev PositiveBeforeFirstSineZero := @p103_l37

theorem p103_l33 (hn : ∀ t : ℝ, 0 < t → Real.sin t ≠ 0) (x : ℝ) (hx : 0 < x) :
    0 < Real.cos x := by
  by_contra! hneg
  obtain ⟨z,hz,he⟩ := theorem_9_7_1 hx p103_l16.2.1.continuousOn
    (.inr ⟨hneg,by rw [theorem_4_7_2_e.2]; norm_num⟩)
  have hp : 0 < z := hz.1.lt_of_ne (fun heq => by
    rw [← heq,theorem_4_7_2_e.2] at he
    exact one_ne_zero he)
  apply hn (z+z) (add_pos hp hp)
  rw [(theorem_4_7_2_d z z).2,he,mul_zero,zero_mul,zero_add]

abbrev PositiveCosineWithoutSineZeros := p103_l33

def cotangent (x : ℝ) := Real.cos x / Real.sin x

theorem p103_l41 {x : ℝ} (hn : Real.sin x ≠ 0) :
    HasDerivAt cotangent (-1 / Real.sin x ^ 2) x ∧ -1 / Real.sin x ^ 2 ≤ -1 := by
  have h := (theorem_4_7_2_a x).1
  constructor
  · apply ((theorem_4_7_2_b x).2.fun_div (theorem_4_7_2_b x).1 hn).congr_deriv
    congr 1
    linarith
  · rw [div_le_iff₀ (sq_pos_of_ne_zero hn)]
    nlinarith [sq_nonneg (Real.cos x)]

abbrev CotangentDerivativeBound := @p103_l41

theorem p103_l43 (hn : ∀ t : ℝ, 0 < t → Real.sin t ≠ 0)
    {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    cotangent (x+s) ≤ cotangent x - s := by
  have h : x ≤ x+s := by linarith
  have hu (t : ℝ) (ht : t ∈ Icc x (x+s)) := hn t (hx.trans_le ht.1)
  have hc : ContinuousOn (fun t => -1 / Real.sin t ^ 2) (Icc x (x+s)) :=
    continuousOn_const.div (p103_l16.1.continuousOn.pow 2) (fun t ht => pow_ne_zero _ (hu t ht))
  have hI := primitiveIntegral h hc (fun t ht => (p103_l41 (hu t ht)).1)
  have hJ : RI (Icc x (x+s)) (fun _ => -1) (-(x+s) - -x) :=
    primitiveIntegral (F := fun t => -t) h continuousOn_const (fun t _ => (hasDerivAt_id' t).neg)
  linarith [hI.mono hJ (fun t ht => (p103_l41 (hu t ht)).2)]

abbrev IntegratedCotangentBound := @p103_l43

theorem lemma_4_7_3 : ∃ x : ℝ, 0 < x ∧ Real.sin x = 0 := by
  by_contra! hn
  have hp (x : ℝ) (hx : 0 < x) : 0 < cotangent x :=
    div_pos (p103_l33 hn x hx) (p103_l37 hx (fun t ht => hn t ht.1))
  have h := p103_l43 hn zero_lt_one (hp 1 zero_lt_one)
  exact (hp _ (add_pos zero_lt_one (hp 1 zero_lt_one))).not_ge (h.trans_eq (sub_self _))

abbrev PositiveSineZeroExists := lemma_4_7_3

end

end Tao.Analysis2.Chapter04
