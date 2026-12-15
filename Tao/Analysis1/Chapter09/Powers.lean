import Tao.Analysis1.Chapter09.Continuity

noncomputable section
namespace Tao.Analysis1.Chapter09
open Filter Set Chapter06
open scoped Topology

theorem betweenPowers {a p t q : ℝ} (ha : 0 < a) (l : p ≤ t) (u : t ≤ q) :
    min (a^p) (a^q) ≤ a^t ∧ a^t ≤ max (a^p) (a^q) := by
  rcases le_total 1 a with h|h
  · exact ⟨min_le_of_left_le (Real.rpow_le_rpow_of_exponent_le h l),
      le_max_of_le_right (Real.rpow_le_rpow_of_exponent_le h u)⟩
  · exact ⟨min_le_of_right_le (Real.rpow_le_rpow_of_exponent_ge ha h u),
      le_max_of_le_left (Real.rpow_le_rpow_of_exponent_ge ha h l)⟩

-- 248:14-15 Squeeze near exponent zero between a root and its reciprocal.
theorem exercise_9_4_3_hint (a : ℝ) (ha : 0 < a) :
    Tendsto (fun t : ℝ => a^t) (𝓝 0) (𝓝 1) := by
  rw [← nhdsWithin_univ (0:ℝ),← definition_9_3_6_iff (adheres (mem_univ _)),
    p238_l35 (adheres (mem_univ _))]
  intro e p
  obtain ⟨i,k⟩ := TwoRootBudgets a ha e p
  obtain ⟨r,s⟩ := k i le_rfl
  rw [← RationalPowerAgreement,AnalyticPowerBridge] at r s
  rw [Rat.cast_neg] at s
  refine ⟨qMesh i,by exact_mod_cast meshPositive i,fun y _ m => ?_⟩
  rw [sub_zero] at m
  obtain ⟨l,u⟩ := betweenPowers ha (abs_le.mp m.le).1 (abs_le.mp m.le).2
  have b : 1-e ≤ min (a^(-(qMesh i:ℝ))) (a^(qMesh i:ℝ)) :=
    le_min (by linarith [(abs_le.mp s).1]) (by linarith [(abs_le.mp r).1])
  have c : max (a^(-(qMesh i:ℝ))) (a^(qMesh i:ℝ)) ≤ 1+e :=
    max_le (by linarith [(abs_le.mp s).2]) (by linarith [(abs_le.mp r).2])
  exact abs_le.mpr ⟨by linarith,by linarith⟩
abbrev RootSqueezeAtZero := exercise_9_4_3_hint

-- 248:14-15 Translate the exponent and use addition of exponents.
theorem exercise_9_4_3 (a : ℝ) (ha : 0 < a) : Continuous (fun y : ℝ => a^y) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have t : Tendsto (fun y : ℝ => y-x) (𝓝 x) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 x)).sub (tendsto_const_nhds (x := x))
  have k := ((RootSqueezeAtZero a ha).comp t).mul (tendsto_const_nhds (x := a^x))
  rw [one_mul] at k
  exact k.congr' (Eventually.of_forall fun y => by
    change a^(y-x) * a^x = a^y
    rw [← Real.rpow_add ha,sub_add_cancel])
abbrev ExponentialProof := exercise_9_4_3

-- 247:5-8 The sequence-constructed power function of a positive base is continuous.
theorem proposition_9_4_10 (a : ℝ) (ha : 0 < a) : Continuous (RealPower a ha) := by
  rw [show RealPower a ha = fun x : ℝ => a^x from funext (AnalyticPowerBridge a ha)]
  exact ExponentialProof a ha
abbrev FixedBaseContinuous := proposition_9_4_10

-- 248:16-17 Integer powers tend to one at one, including negative powers.
theorem exercise_9_4_4_hint_integer (n : ℤ) :
    Tendsto (fun y : ℝ => y^(n:ℝ)) (𝓝 1) (𝓝 1) := by
  simpa [Real.rpow_intCast] using (tendsto_id (x := 𝓝 (1:ℝ))).zpow₀ n (.inl one_ne_zero)
abbrev IntegerPowerAtOne := exercise_9_4_4_hint_integer

-- 248:17-19 Bound the real exponent by two integers; the order reverses below one.
theorem exercise_9_4_4_hint_squeeze (p : ℝ) :
    Tendsto (fun y : ℝ => y^p) (𝓝 1) (𝓝 1) := by
  have l := IntegerPowerAtOne ⌊p⌋
  have r := IntegerPowerAtOne ⌈p⌉
  have k : ∀ᶠ y : ℝ in 𝓝 1, min (y^(⌊p⌋:ℝ)) (y^(⌈p⌉:ℝ)) ≤ y^p ∧
      y^p ≤ max (y^(⌊p⌋:ℝ)) (y^(⌈p⌉:ℝ)) :=
    (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)).mono fun y m =>
      betweenPowers m (Int.floor_le p) (Int.le_ceil p)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using l.min r)
    (by simpa using l.max r) (k.mono fun _ m => m.1) (k.mono fun _ m => m.2)
abbrev RealPowerAtOne := exercise_9_4_4_hint_squeeze

-- 248:16-19 Reduce continuity at a positive base to the ratio tending to one.
theorem exercise_9_4_4 (p : ℝ) : ContinuousOn (fun y : ℝ => y^p) (Ioi 0) := by
  intro x hx
  change 0 < x at hx
  have t : Tendsto (fun y : ℝ => y/x) (𝓝 x) (𝓝 1) := by
    simpa [div_self hx.ne'] using (tendsto_id (x := 𝓝 x)).div_const x
  have k := ((RealPowerAtOne p).comp t).mul (tendsto_const_nhds (x := x^p))
  rw [one_mul] at k
  apply ContinuousAt.continuousWithinAt
  apply k.congr'
  filter_upwards [lt_mem_nhds hx] with y hy
  change (y/x)^p * x^p = y^p
  rw [Real.div_rpow hy.le hx.le,div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx p).ne']
abbrev PowerFunctionProof := exercise_9_4_4

-- 247:9-12 Hold the exponent fixed and vary the positive base.
abbrev proposition_9_4_11 := PowerFunctionProof
abbrev FixedExponentContinuous := proposition_9_4_11

-- 247:13-15 Joint continuity holds on the positive-base product domain.
theorem p247_l13 :
    ContinuousOn (fun z : ℝ × ℝ => z.1^z.2) (Ioi 0 ×ˢ univ) :=
  continuous_fst.continuousOn.rpow continuous_snd.continuousOn
    fun _ m => .inl (ne_of_gt m.1)
abbrev JointPowerContinuous := p247_l13

-- 247:28-30 Compose an affine map with the base-five exponential.
theorem example_9_4_14_affine :
    Continuous (fun y : ℝ => 3*y+1) ∧ Continuous (fun y : ℝ => (5:ℝ)^y) ∧
    Continuous (fun y : ℝ => (5:ℝ)^(3*y+1)) :=
  ⟨by fun_prop,ExponentialProof 5 (by norm_num),(ExponentialProof 5 (by norm_num)).comp
    (show Continuous (fun y : ℝ => 3*y+1) by fun_prop)⟩
abbrev AffineExponential := example_9_4_14_affine

-- 247:31-35 Positive square-root exponent also allows the two zero bases.
theorem example_9_4_14_quotient :
    Continuous (fun y : ℝ => |y^2-8*y+7| ^ Real.sqrt 2 / (y^2+1)) :=
  ((show Continuous (fun y : ℝ => |y^2-8*y+7|) by fun_prop).rpow_const
    fun _ => .inr (Real.sqrt_nonneg _)).div (by fun_prop) fun _ => by positivity
abbrev RadicalQuotient := example_9_4_14_quotient

-- 247:35-38 The diagonal power is continuous on its positive-base domain.
theorem example_9_4_14_self : ContinuousOn (fun y : ℝ => y^y) (Ioi 0) :=
  continuousOn_id.rpow continuousOn_id fun _ m => .inl (ne_of_gt m)
abbrev DiagonalRealPower := example_9_4_14_self

end Tao.Analysis1.Chapter09
