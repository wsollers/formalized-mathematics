import Zorich.MathematicalAnalysis1.Chapter04.Continuity
import Zorich.MathematicalAnalysis1.Chapter03.Powers
import Mathlib.Topology.Instances.PNat
import Mathlib.Topology.Piecewise

namespace Zorich.MathematicalAnalysis1.Chapter04
noncomputable section
open Filter Topology Set Chapter03 Real
variable {E : Set ℝ} {a b x y ε : ℝ} {f : ℝ → ℝ}

-- 173:29-30 example ConstantOnDomain | The image lies in the singleton even on an empty domain.
theorem example_4_1_1 (E : Set ℝ) (c : ℝ) :
    ContinuousOn (fun _ => c) E ∧ (fun _ => c) '' E ⊆ {c} :=
  ⟨continuousOn_const,by rintro _ ⟨_,_,rfl⟩; rfl⟩

-- 173:30-30 counterexample EmptyConstantImage | Equality with a singleton fails on the empty set.
theorem p173_l30_obstruction : (fun _ : ℝ => (1:ℝ)) '' ∅ ≠ {1} := by simp

-- 173:30-30 correction InhabitedConstantImage | A point in the domain supplies the missing reverse inclusion.
theorem p173_l30_corrected (h : E.Nonempty) (c : ℝ) : (fun _ => c) '' E = {c} :=
  Subset.antisymm (example_4_1_1 E c).2 (singleton_subset_iff.mpr ⟨h.choose,h.choose_spec,rfl⟩)

-- 173:31-32 example IdentityRadius | For the identity the tolerance itself is a valid radius.
theorem example_4_1_2 : Continuous (id : ℝ → ℝ) ∧
    ∀ x y ε : ℝ, |x-y| < ε → |id x-id y| < ε := ⟨continuous_id,fun _ _ _ h => h⟩

-- 173:33-51 example SineRadius | The half-angle difference bounds give a radius independent of the center.
theorem example_4_1_3 : Continuous sin ∧ ∀ x y : ℝ,
    sin x - sin y = 2 * cos ((x+y)/2) * sin ((x-y)/2) ∧
    |sin x - sin y| ≤ 2 * |sin ((x-y)/2)| ∧ 2 * |sin ((x-y)/2)| ≤ |x-y| := by
  refine ⟨continuous_sin,fun x y => ⟨by rw [sin_sub_sin]; ring,?_,?_⟩⟩
  · rw [sin_sub_sin,abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  have h := (example_3_2_9_b ((x-y)/2)).1
  rw [abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)] at h
  linarith

-- 173:52-174:15 example CosineRadius | The same choice works for cosine.
theorem example_4_1_4 : Continuous cos ∧ ∀ x y : ℝ,
    cos x - cos y = -2 * sin ((x+y)/2) * sin ((x-y)/2) ∧
    |cos x - cos y| ≤ 2 * |sin ((x-y)/2)| ∧ 2 * |sin ((x-y)/2)| ≤ |x-y| := by
  refine ⟨continuous_cos,fun x y => ⟨cos_sub_cos x y,?_,(example_4_1_3.2 x y).2.2⟩⟩
  rw [cos_sub_cos,abs_mul,abs_mul,abs_neg,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by norm_num) (abs_sin_le_one _)) (abs_nonneg _)

-- 174:16-22 example ExponentialContinuity | The deleted exponential limit gives continuity on the whole line.
theorem example_4_1_5 (ha : 0 < a) : Continuous (fun x : ℝ => a^x) :=
  continuous_iff_continuousAt.mpr fun x =>
    continuousWithinAt_compl_self.mp (example_3_2_10_a12 ha x)

-- 174:23-30 example PositiveLogContinuity | Use the logarithm only on positive arguments and with an admissible base.
theorem example_4_1_6 (ha : 0 < a) (h : a ≠ 1) : ContinuousOn (logb a) (Ioi 0) :=
  fun _ hx => continuousWithinAt_sdiff_self.mp (example_3_2_10_b3 a hx)

-- 174:31-39 claim LogRatioTest | Replace the difference by the logarithm of the ratio.
theorem p174_l31 (hx : 0 < x) (hy : 0 < y) :
    |logb a x-logb a y| < ε ↔ -ε < logb a (x/y) ∧ logb a (x/y) < ε := by
  rw [logb_div hx.ne' hy.ne',abs_lt]

-- 174:40-44 claim LogInterval | For increasing base the exact preimage interval scales with the center.
theorem p174_l40 (ha : 1 < a) (hy : 0 < y) (p : 0 < ε) :
    Ioo (y*a^(-ε)) (y*a^ε) ∈ 𝓝 y ∧
    ∀ x : ℝ, x ∈ Ioo (y*a^(-ε)) (y*a^ε) ↔ 0 < x ∧ |logb a x-logb a y| < ε := by
  have eq (x : ℝ) (hx : 0 < x) : |logb a x-logb a y| < ε ↔
      x ∈ Ioo (y*a^(-ε)) (y*a^ε) := by
    rw [p174_l31 hx hy,lt_logb_iff_rpow_lt ha (div_pos hx hy),
      logb_lt_iff_lt_rpow ha (div_pos hx hy),lt_div_iff₀ hy,div_lt_iff₀ hy,
      mul_comm _ y,mul_comm (a^ε) y,mem_Ioo]
  have h := (eq y hy).mp (by simpa using p)
  refine ⟨Ioo_mem_nhds h.1 h.2,fun x => ⟨fun t => ?_,fun t => (eq x t.1).mp t.2⟩⟩
  have hx := (mul_pos hy (rpow_pos_of_pos (zero_lt_one.trans ha) (-ε))).trans t.1
  exact ⟨hx,(eq x hx).mpr t⟩

-- 175:4-5 example DiscreteSequences | Every map from the positive integers is continuous.
theorem example_4_1_7 (u : ℕ+ → ℝ) : Continuous u := continuous_of_discreteTopology

-- 175:9-10 definition Discontinuity | Discontinuities are points of the domain.
def definition_4_1_4 (f : ℝ → ℝ) (E : Set ℝ) (a : ℝ) := a ∈ E ∧ ¬ ContinuousWithinAt f E a

-- 175:11-31 claim FailedTarget | A single neighborhood fails for all source neighborhoods.
theorem p175_l11 (ha : a ∈ E) : definition_4_1_4 f E a ↔
    ∃ V ∈ 𝓝 (f a), ∀ U ∈ 𝓝 a, ∃ x ∈ U ∩ E, f x ∉ V := by
  rw [definition_4_1_4,and_iff_right ha,definition_4_1_1 ha]
  simp only [image_subset_iff,subset_def,mem_preimage]
  push Not
  simp only [exists_mem_image]

-- 175:32-39 claim FailedTolerance | In the negation the output inequality is weak.
theorem p175_l32 (ha : a ∈ E) : definition_4_1_4 f E a ↔
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ x ∈ E, |x-a| < δ ∧ ε ≤ |f x-f a| := by
  rw [definition_4_1_4,and_iff_right ha,p171_l46 ha]
  push Not
  simp only [exists_mem_image]

-- 175:41-43 example LocallyConstantSign | Away from zero the sign is locally constant.
theorem example_4_1_8 (ha : a ≠ 0) :
    (∀ᶠ x in 𝓝 a, Real.sign x = Real.sign a) ∧ ContinuousAt Real.sign a := by
  have t : ∀ᶠ x in 𝓝 a, Real.sign x = Real.sign a := by
    rcases ha.lt_or_gt with h|h
    · filter_upwards [gt_mem_nhds h] with x hx using (sign_of_neg hx).trans (sign_of_neg h).symm
    filter_upwards [lt_mem_nhds h] with x hx using (sign_of_pos hx).trans (sign_of_pos h).symm
  exact ⟨t,tendsto_const_nhds.congr' (EventuallyEq.symm t)⟩

-- 175:42-48 claim SignJump | Every neighborhood sees the full jump; both side limits differ from the central value.
theorem p175_l42 : (∀ U ∈ 𝓝 (0:ℝ), osc Real.sign U = 2) ∧
    Tendsto Real.sign (𝓝[<] 0) (𝓝 (-1)) ∧ Tendsto Real.sign (𝓝[>] 0) (𝓝 1) ∧
    Real.sign 0 = 0 ∧ ¬ ContinuousAt Real.sign 0 := by
  refine ⟨?_,example_3_2_4.1,example_3_2_4.2,Real.sign_zero,
    fun h => example_3_2_2.1 ⟨_,h.continuousWithinAt⟩⟩
  intro U u
  obtain ⟨l,hl,lt⟩ := (show ∀ᶠ x in 𝓝[<] (0:ℝ), x ∈ U ∧ x < 0 from
    inter_mem (mem_nhdsWithin_of_mem_nhds u) self_mem_nhdsWithin).exists
  obtain ⟨r,hr,rt⟩ := (show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ U ∧ 0 < x from
    inter_mem (mem_nhdsWithin_of_mem_nhds u) self_mem_nhdsWithin).exists
  have k : MapsTo Real.sign U (Icc (-1) 1) := by
    intro x _; rcases sign_apply_eq x with h|h|h <;> norm_num [h]
  rw [attainedWidth k ⟨l,hl,sign_of_neg lt⟩ ⟨r,hr,sign_of_pos rt⟩]
  norm_num

-- 175:49-54 example RepairAbsoluteSign | Changing only the central value to one gives a continuous constant.
theorem example_4_1_9 : Tendsto (fun x => |Real.sign x|) (𝓝[≠] 0) (𝓝 1) ∧
    |Real.sign 0| = 0 ∧ ¬ ContinuousAt (fun x => |Real.sign x|) 0 ∧
    Continuous (Function.update (fun x => |Real.sign x|) 0 1) := by
  refine ⟨example_3_2_3.1,example_3_2_3.2,fun h => ?_,?_⟩
  · have k := tendsto_nhds_unique example_3_2_3.1 (continuousWithinAt_compl_self.mpr h).tendsto
    norm_num [Real.sign_zero] at k
  have e : Function.update (fun x => |Real.sign x|) 0 1 = fun _ => 1 := by
    funext x; by_cases h : x = 0
    · simp [h]
    rcases sign_apply_eq_of_ne_zero x h with i|i <;> simp [Function.update_of_ne h,i]
  rw [e]; exact continuous_const

abbrev ConstantOnDomain := @example_4_1_1
abbrev EmptyConstantImage := @p173_l30_obstruction
abbrev InhabitedConstantImage := @p173_l30_corrected
abbrev IdentityRadius := @example_4_1_2
abbrev SineRadius := @example_4_1_3
abbrev CosineRadius := @example_4_1_4
abbrev ExponentialContinuity := @example_4_1_5
abbrev PositiveLogContinuity := @example_4_1_6
abbrev LogRatioTest := @p174_l31
abbrev LogInterval := @p174_l40
abbrev DiscreteSequences := @example_4_1_7
abbrev Discontinuity := @definition_4_1_4
abbrev FailedTarget := @p175_l11
abbrev FailedTolerance := @p175_l32
abbrev LocallyConstantSign := @example_4_1_8
abbrev SignJump := @p175_l42
abbrev RepairAbsoluteSign := @example_4_1_9

end
end Zorich.MathematicalAnalysis1.Chapter04
