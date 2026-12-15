import Zorich.MathematicalAnalysis1.Chapter07.Approach
import Mathlib.Tactic.FinCases

namespace Zorich.MathematicalAnalysis1.Chapter07
noncomputable section
open Filter Topology Set
abbrev puncture := 𝓝[≠] (0 : ℝ)
def plane (g : ℝ → ℝ → ℝ) (z : Point 2) := g (z 0) (z 1)
def iterated (g : ℝ → ℝ → ℝ) (a : ℝ) :=
  ∃ u : ℝ → ℝ, (∀ᶠ x in puncture, Tendsto (g x) puncture (𝓝 (u x))) ∧
    Tendsto u puncture (𝓝 a)

lemma alongPlane {g : ℝ → ℝ → ℝ} {a : ℝ}
    (t : Tendsto (plane g) (𝓝[≠] 0) (𝓝 a)) {x y : ℝ → ℝ}
    (hx : Tendsto x puncture (𝓝 0)) (hy : Tendsto y puncture (𝓝 0))
    (hne : ∀ r : ℝ, r ≠ 0 → x r ≠ 0 ∨ y r ≠ 0) :
    Tendsto (fun r => g (x r) (y r)) puncture (𝓝 a) := by
  let p (r : ℝ) : Point 2 := WithLp.toLp 2 ![x r,y r]
  have h : Tendsto p puncture (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨p437_l29.mpr fun i => ?_,?_⟩
    · fin_cases i
      · exact hx
      · exact hy
    filter_upwards [self_mem_nhdsWithin] with r hr
    intro e
    change p r = 0 at e
    rcases hne r hr with h|h
    · exact h (congrArg (fun z : Point 2 => z 0) e)
    · exact h (congrArg (fun z : Point 2 => z 1) e)
  exact t.comp h

lemma punctureId : Tendsto (fun x : ℝ => x) puncture (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private lemma horizontalZero {g : ℝ → ℝ → ℝ} (h : ∀ x, g x 0 = 0)
    {a : ℝ} (t : Tendsto (plane g) (𝓝[≠] 0) (𝓝 a)) : a = 0 := by
  have H := alongPlane t punctureId (tendsto_const_nhds (x := (0 : ℝ)))
    (fun _ p => Or.inl p)
  exact tendsto_nhds_unique H (tendsto_const_nhds.congr fun x => (h x).symm)

def mixed (x y : ℝ) := x*y/(x^2+y^2)

lemma mixedSections (x : ℝ) : Continuous (mixed x) ∧ Continuous (fun y => mixed y x) := by
  by_cases e : x = 0
  · subst x
    change Continuous (fun y => mixed 0 y) ∧ _
    simp [mixed,continuous_const]
  have d (y : ℝ) : x^2 + y^2 ≠ 0 := by positivity
  constructor
  · exact (continuous_const.mul continuous_id).div
      (continuous_const.add (continuous_id.pow 2)) d
  · exact (continuous_id.mul continuous_const).div
      ((continuous_id.pow 2).add continuous_const) (fun y => by rw [add_comm]; exact d y)

-- 439:77-440:6 example MixedQuotient | The mixed quotient is zero on the axes and one half on the punctured diagonal, ruling out every joint limit.
theorem example_7_2_2 : (∀ x, mixed 0 x = 0 ∧ mixed x 0 = 0) ∧
    (∀ x, x ≠ 0 → mixed x x = 1/2) ∧ ¬∃ a, Tendsto (plane mixed) (𝓝[≠] 0) (𝓝 a) := by
  have d (x : ℝ) (h : x ≠ 0) : mixed x x = 1/2 := by
    rw [mixed, div_eq_div_iff (by positivity) (by norm_num)]
    ring
  refine ⟨by simp [mixed],d,?_⟩
  rintro ⟨a,t⟩
  have z := horizontalZero (g := mixed) (by intro; simp [mixed]) t
  have u := alongPlane t punctureId punctureId (fun _ h => .inl h)
  have v : ∀ᶠ x in puncture, x ≠ 0 := self_mem_nhdsWithin
  have b : a = 1/2 := tendsto_nhds_unique u (tendsto_const_nhds.congr'
    (v.mono fun x h => (d x h).symm))
  linarith

-- 440:7-23 example EqualIteratedLimits | In both orders the inner limits are zero, so both iterated limits exist and agree.
theorem example_7_2_2_iterated : iterated mixed 0 ∧ iterated (flip mixed) 0 := by
  refine ⟨⟨fun _ => 0,Eventually.of_forall fun x => ?_,tendsto_const_nhds⟩,
    ⟨fun _ => 0,Eventually.of_forall fun x => ?_,tendsto_const_nhds⟩⟩
  · simpa [mixed] using ((mixedSections x).1.tendsto 0).mono_left
      (show puncture ≤ 𝓝 0 from nhdsWithin_le_nhds)
  · change Tendsto (fun y => mixed y x) puncture (𝓝 0)
    simpa [mixed,flip] using ((mixedSections x).2.tendsto 0).mono_left
      (show puncture ≤ 𝓝 0 from nhdsWithin_le_nhds)

def contrast (x y : ℝ) := (x^2-y^2)/(x^2+y^2)

-- 440:24-59 example OppositeIteratedLimits | Taking y first gives one, taking x first gives minus one; the axes exclude joint convergence.
theorem example_7_2_3 : iterated contrast 1 ∧ iterated (flip contrast) (-1) ∧
    ¬∃ a, Tendsto (plane contrast) (𝓝[≠] 0) (𝓝 a) := by
  have v : ∀ᶠ x in puncture, x ≠ 0 := self_mem_nhdsWithin
  refine ⟨⟨fun _ => 1,?_,tendsto_const_nhds⟩,⟨fun _ => -1,?_,tendsto_const_nhds⟩,?_⟩
  · filter_upwards [v] with x hx
    have c : ContinuousAt (contrast x) 0 :=
      (continuousAt_const.sub (continuousAt_id.pow 2)).div
        (continuousAt_const.add (continuousAt_id.pow 2)) (by simp [hx])
    simpa [contrast,hx] using c.tendsto.mono_left (show puncture ≤ 𝓝 0 from nhdsWithin_le_nhds)
  · filter_upwards [v] with y hy
    have c : ContinuousAt (flip contrast y) 0 :=
      ((continuousAt_id.pow 2).sub continuousAt_const).div
        ((continuousAt_id.pow 2).add continuousAt_const) (by simp [hy])
    simpa [flip,contrast,hy,neg_div] using c.tendsto.mono_left
      (show puncture ≤ 𝓝 0 from nhdsWithin_le_nhds)
  rintro ⟨a,t⟩
  have h : a = 1 := tendsto_nhds_unique
    (alongPlane t punctureId tendsto_const_nhds (fun _ p => .inl p))
    (tendsto_const_nhds.congr' (v.mono fun x e => by simp [contrast,e]))
  have k : a = -1 := tendsto_nhds_unique
    (alongPlane t tendsto_const_nhds punctureId (fun _ p => .inr p))
    (tendsto_const_nhds.congr' (v.mono fun x e => by simp [contrast,e,neg_div]))
  linarith

def ripple (x y : ℝ) := if x = 0 then 0 else x + y * Chapter03.wave x

-- 440:60-70 example RippleJointLimit | The absolute value of the oscillatory example is at most the sum of the absolute coordinates.
theorem example_7_2_4 : Tendsto (plane ripple) (𝓝[≠] 0) (𝓝 0) := by
  have h : Tendsto (fun z : Point 2 => |z 0| + |z 1|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (example_7_2_1 (0 : Fin 2) 0).abs.add (example_7_2_1 (1 : Fin 2) 0).abs
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => dist_nonneg) fun z => ?_
  simp only [Real.dist_eq,sub_zero,plane,ripple]
  split
  · simp only [abs_zero]; positivity
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

-- 440:71-77 example RippleFirstOrder | Taking y to zero first gives x, hence the outer limit zero.
theorem example_7_2_4_y : iterated ripple 0 := by
  refine ⟨id,?_,punctureId⟩
  filter_upwards [show ∀ᶠ x in puncture, x ≠ 0 from self_mem_nhdsWithin] with x hx
  have h : Tendsto (fun y => x + y * Chapter03.wave x) puncture (𝓝 (x + 0 * Chapter03.wave x)) :=
    tendsto_const_nhds.add (punctureId.mul tendsto_const_nhds)
  change Tendsto (fun y => ripple x y) puncture (𝓝 x)
  simpa [ripple,hx] using h

-- 440:78-85 example RippleSecondOrder | For every nonzero y the x-limit would imply convergence of sin(1/x), so the other iteration fails.
theorem example_7_2_4_x :
    (∀ y ≠ 0, ¬∃ a, Tendsto (fun x => ripple x y) puncture (𝓝 a)) ∧
    ¬∃ b, iterated (flip ripple) b := by
  have v : ∀ᶠ x in puncture, x ≠ 0 := self_mem_nhdsWithin
  have fail (y : ℝ) (hy : y ≠ 0) : ¬∃ a, Tendsto (fun x => ripple x y) puncture (𝓝 a) := by
    rintro ⟨a,h⟩
    apply Chapter03.example_3_2_5
    refine ⟨(a-0)/y,((h.sub punctureId).div tendsto_const_nhds hy).congr' ?_⟩
    filter_upwards [v] with x hx
    simp [ripple,hx,hy]
  refine ⟨fail,?_⟩
  rintro ⟨_,g,h,_⟩
  obtain ⟨y,hy,t⟩ := (v.and h).exists
  exact fail y hy ⟨g y,t⟩

def curved (x y : ℝ) := x^2*y/(x^4+y^2)

-- 440:86-94 example EveryRay | The parabolic quotient tends to zero along every line through the origin, including both axes.
theorem example_7_2_5 (a b : ℝ) :
    Tendsto (fun t => curved (a*t) (b*t)) puncture (𝓝 0) := by
  by_cases h : b = 0
  · simpa [curved,h] using (tendsto_const_nhds (x := (0 : ℝ)) (f := puncture))
  have t : Tendsto (fun t => a^2*b*t/(a^4*t^2+b^2)) puncture (𝓝 0) := by
    have c : ContinuousAt (fun t => a^2*b*t/(a^4*t^2+b^2)) 0 := by
      apply ContinuousAt.div
      · fun_prop
      · fun_prop
      · simp [h]
    simpa using c.tendsto.mono_left (show puncture ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply t.congr'
  filter_upwards [show ∀ᶠ x in puncture, x ≠ 0 from self_mem_nhdsWithin] with x hx
  rw [curved,div_eq_div_iff (by positivity) (by positivity)]
  ring

-- 440:95-97 example ParabolicApproach | Along the punctured parabola the value is one half, inconsistent with the horizontal axis.
theorem example_7_2_5_parabola :
    (∀ x ≠ 0, curved x (x^2) = 1/2) ∧ ¬∃ a, Tendsto (plane curved) (𝓝[≠] 0) (𝓝 a) := by
  have d (x : ℝ) (h : x ≠ 0) : curved x (x^2) = 1/2 := by
    rw [curved,div_eq_div_iff (by positivity) (by norm_num)]
    ring
  refine ⟨d,?_⟩
  rintro ⟨a,t⟩
  have z := horizontalZero (g := curved) (by intro; simp [curved]) t
  have u := alongPlane t punctureId
    (show Tendsto (fun x => x^2) puncture (𝓝 0) by simpa using punctureId.pow 2)
    (fun _ h => .inl h)
  have v : ∀ᶠ x in puncture, x ≠ 0 := self_mem_nhdsWithin
  have b : a = 1/2 := tendsto_nhds_unique u (tendsto_const_nhds.congr'
    (v.mono fun x h => (d x h).symm))
  linarith

abbrev MixedQuotient := @example_7_2_2
abbrev EqualIteratedLimits := @example_7_2_2_iterated
abbrev OppositeIteratedLimits := @example_7_2_3
abbrev RippleJointLimit := @example_7_2_4
abbrev RippleFirstOrder := @example_7_2_4_y
abbrev RippleSecondOrder := @example_7_2_4_x
abbrev EveryRay := @example_7_2_5
abbrev ParabolicApproach := @example_7_2_5_parabola

end
end Zorich.MathematicalAnalysis1.Chapter07
