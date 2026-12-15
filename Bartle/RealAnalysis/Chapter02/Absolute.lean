import Bartle.RealAnalysis.Chapter02.Order

/-! §2.2. Absolute value, distance and open balls on the line. -/
namespace Bartle.RealAnalysis.Chapter02
noncomputable section
open Set Metric

theorem p043_l09 (x : ℝ) (h : x ≠ 0) : (0 < x ∨ 0 < -x) ∧ ¬ (0 < x ∧ 0 < -x) := by
  have t := property_2_1_5_iii x
  grind

theorem definition_2_2_1 (a : ℝ) : |a| = if 0 < a then a else if a = 0 then 0 else -a := by
  split
  · exact abs_of_pos ‹_›
  · split
    · simp_all
    · exact abs_of_nonpos (by linarith)

theorem p043_l18 : |(5 : ℝ)| = 5 ∧ |(-8 : ℝ)| = 8 := by norm_num

theorem p043_l19 (a : ℝ) : 0 ≤ |a| ∧ (|a| = 0 ↔ a = 0) ∧ |-a| = |a| :=
  ⟨abs_nonneg _,abs_eq_zero,abs_neg _⟩

theorem theorem_2_2_2_a (a b : ℝ) : |a*b| = |a| * |b| := abs_mul _ _

theorem theorem_2_2_2_b (a : ℝ) : |a|^2 = a^2 := sq_abs _

theorem theorem_2_2_2_c (a c : ℝ) (_hc : 0 ≤ c) : |a| ≤ c ↔ -c ≤ a ∧ a ≤ c := abs_le

theorem theorem_2_2_2_d (a : ℝ) : -|a| ≤ a ∧ a ≤ |a| := abs_le.mp le_rfl

theorem theorem_2_2_3 (a b : ℝ) : |a+b| ≤ |a|+|b| := abs_add_le _ _

theorem p043_l49_counterexample : ∃ a b : ℝ, |a+b| = |a|+|b| ∧ ¬ 0 < a*b :=
  ⟨0,1,by norm_num⟩

theorem corollary_2_2_4_a (a b : ℝ) : abs (|a| - |b|) ≤ |a-b| := by
  have ha := theorem_2_2_3 (a-b) b
  have hb := theorem_2_2_3 (b-a) a
  rw [sub_add_cancel] at ha
  rw [sub_add_cancel,abs_sub_comm b a] at hb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem corollary_2_2_4_b (a b : ℝ) : |a-b| ≤ |a|+|b| := by
  simpa [sub_eq_add_neg] using theorem_2_2_3 a (-b)

theorem corollary_2_2_5 (a : ℕ → ℝ) (n : ℕ) :
    |∑ i ∈ Finset.range n, a (i+1)| ≤ ∑ i ∈ Finset.range n, |a (i+1)| :=
  Finset.abs_sum_le_sum_abs _ _

theorem example_2_2_6_a (x : ℝ) : |2*x+3| < 7 ↔ -5 < x ∧ x < 2 := by
  rw [abs_lt]; constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem example_2_2_6_b (x : ℝ) : |x-1| < |x| ↔ 1/2 < x := by
  rw [abs_eq_max_neg,abs_eq_max_neg]
  simp only [max_lt_iff,lt_max_iff]
  grind

theorem p044_l40 (x : ℝ) : |x-1| < |x| ↔ x^2-2*x+1 < x^2 := by
  rw [← sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _),sq_abs,sq_abs]
  ring_nf

theorem example_2_2_6_c (x : ℝ) (hx : x ∈ Icc (2 : ℝ) 3) :
    |2*x^2+3*x+1| ≤ 28 ∧ 3 ≤ |2*x-1| ∧ 1/|2*x-1| ≤ 1/3 ∧
    |(2*x^2+3*x+1)/(2*x-1)| ≤ 28/3 := by
  obtain ⟨h,k⟩ := hx
  have hd : 0 < 2*x-1 := by linarith
  have hp : 0 < 2*x^2+3*x+1 := by nlinarith
  rw [abs_div,abs_of_pos hd,abs_of_pos hp]
  refine ⟨by nlinarith,by linarith,(div_le_iff₀ hd).mpr ?_,(div_le_iff₀ hd).mpr ?_⟩ <;> nlinarith

theorem p045_l03 (x : ℝ) (hx : x ∈ Icc (2 : ℝ) 3) :
    |(2*x^2+3*x+1)/(2*x-1)| ≤ 6 ∧
    ∀ H : ℝ, 28/3 < H → |(2*x^2+3*x+1)/(2*x-1)| < H := by
  refine ⟨?_,fun _ h => (example_2_2_6_c x hx).2.2.2.trans_lt h⟩
  obtain ⟨h,k⟩ := hx
  have hd : 0 < 2*x-1 := by linarith
  rw [abs_div,abs_of_pos hd,abs_of_pos (by nlinarith : 0 < 2*x^2+3*x+1),div_le_iff₀ hd]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]

theorem p045_l10 (a b : ℝ) : dist a 0 = |a| ∧ dist a b = |a-b| := by simp [Real.dist_eq]

theorem figure_2_2_1 : dist (-2 : ℝ) 3 = 5 := by norm_num [Real.dist_eq]

abbrev definition_2_2_7 (a ε : ℝ) := ball a ε

theorem p045_l27 (x a ε : ℝ) : (x ∈ definition_2_2_7 a ε ↔ |x-a| < ε) ∧
    (x ∈ definition_2_2_7 a ε ↔ -ε < x-a ∧ x-a < ε) := by
  simp [definition_2_2_7,mem_ball,Real.dist_eq,abs_lt]

theorem figure_2_2_2 (a ε : ℝ) (h : 0 < ε) :
    definition_2_2_7 a ε = Ioo (a-ε) (a+ε) ∧ a ∈ definition_2_2_7 a ε := by
  refine ⟨?_,mem_ball_self h⟩
  ext x
  rw [(p045_l27 _ _ _).2, mem_Ioo]; grind

theorem theorem_2_2_8 (x a : ℝ) (h : ∀ ε > 0, x ∈ definition_2_2_7 a ε) : x = a :=
  dist_eq_zero.mp (theorem_2_1_9 _ dist_nonneg (fun ε he => mem_ball.mp (h ε he)))

theorem example_2_2_9_a (a : ℝ) (h : a ∈ Ioo (0 : ℝ) 1) :
    0 < min a (1-a) ∧ ball a (min a (1-a)) ⊆ Ioo (0 : ℝ) 1 := by
  refine ⟨lt_min h.1 (sub_pos.mpr h.2),?_⟩
  intro x hx
  rw [mem_ball,Real.dist_eq,lt_min_iff,abs_lt,abs_lt] at hx
  exact ⟨by linarith [hx.1.1],by linarith [hx.2.2]⟩

theorem example_2_2_9_b (ε : ℝ) (h : 0 < ε) : -ε/2 ∈ ball 0 ε ∧ -ε/2 ∉ Icc (0 : ℝ) 1 := by
  rw [mem_ball,Real.dist_eq,abs_lt,mem_Icc]; grind

theorem example_2_2_9_c (x y a b ε : ℝ) (hx : x ∈ ball a ε) (hy : y ∈ ball b ε) :
    x+y ∈ ball (a+b) (2*ε) := by
  rw [mem_ball,Real.dist_eq] at *
  rw [show x+y-(a+b) = x-a+(y-b) by ring]
  exact (theorem_2_2_3 _ _).trans_lt (by linarith)

theorem example_2_2_9_c_counterexample :
    ∃ x y : ℝ, x ∈ ball 0 1 ∧ y ∈ ball 0 1 ∧ x+y ∉ ball (0+0) 1 :=
  ⟨3/4,3/4,by norm_num [mem_ball,Real.dist_eq]⟩

abbrev UniquePositiveSign := @p043_l09
abbrev AbsoluteCases := @definition_2_2_1
abbrev AbsoluteExamples := @p043_l18
abbrev AbsoluteBasics := @p043_l19
abbrev AbsoluteProduct := @theorem_2_2_2_a
abbrev AbsoluteSquare := @theorem_2_2_2_b
abbrev AbsoluteBound := @theorem_2_2_2_c
abbrev AbsoluteSandwich := @theorem_2_2_2_d
abbrev TriangleInequality := @theorem_2_2_3
abbrev TriangleZeroFactor := @p043_l49_counterexample
abbrev ReverseTriangle := @corollary_2_2_4_a
abbrev DifferenceTriangle := @corollary_2_2_4_b
abbrev FiniteTriangle := @corollary_2_2_5
abbrev OpenAbsoluteBand := @example_2_2_6_a
abbrev NearerOne := @example_2_2_6_b
abbrev SquaredComparison := @p044_l40
abbrev BoundedFraction := @example_2_2_6_c
abbrev ImprovedUniformBound := @p045_l03
abbrev LineDistance := @p045_l10
abbrev FiveUnitSegment := @figure_2_2_1
abbrev EpsilonNeighborhood := @definition_2_2_7
abbrev NeighborhoodTests := @p045_l27
abbrev OpenBallDiagram := @figure_2_2_2
abbrev AllNeighborhoods := @theorem_2_2_8
abbrev UnitInterior := @example_2_2_9_a
abbrev EndpointEscape := @example_2_2_9_b
abbrev SumBall := @example_2_2_9_c
abbrev SumRadiusObstruction := @example_2_2_9_c_counterexample

end

end Bartle.RealAnalysis.Chapter02
