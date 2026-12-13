import Bruckner.ElementaryRealAnalysis.Chapter05.OscillatingIVP
import Bruckner.ElementaryRealAnalysis.Chapter07.Derivative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp

/-! §7.2, Exercises 1–7. Difference quotients at interior points and corners. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Real Topology

noncomputable section

-- The change of variable also works for either infinite limit.
theorem note_161 (f : ℝ → ℝ) (x : ℝ) (L : Filter ℝ) :
    Tendsto (fun y => (f y - f x) / (y - x)) (𝓝[≠] x) L ↔
      Tendsto (fun h => (f (x + h) - f x) / h) (𝓝[≠] 0) L := by
  have shift : Filter.map (fun h : ℝ => x + h) (𝓝[≠] 0) = 𝓝[≠] x := by simp
  rw [← shift, tendsto_map'_iff]
  simp only [Function.comp_def, add_sub_cancel_left]

abbrev TranslateDeletedDifferenceQuotient := note_161

theorem exercise_7_2_1 {I : Set ℝ} {x : ℝ} (hx : x ∈ interior I) (f : ℝ → ℝ) (d : ℝ) :
    (∀ᶠ h in 𝓝 (0 : ℝ), x + h ∈ I) ∧
    (∀ D : EReal, HasExtendedDerivativeWithin f D I x ↔
      Tendsto (fun h : ℝ => (((f (x + h) - f x) / h : ℝ) : EReal)) (𝓝[≠] 0) (𝓝 D)) ∧
    (HasDerivWithinAt f d I x ↔
      Tendsto (fun h => (f (x + h) - f x) / h) (𝓝[≠] 0) (𝓝 d)) := by
  have hI := mem_interior_iff_mem_nhds.mp hx
  have ht : Tendsto (fun h : ℝ => x + h) (𝓝 0) (𝓝 (x + 0)) :=
    tendsto_const_nhds.add tendsto_id
  rw [add_zero] at ht
  have hdeleted : 𝓝[I \ {x}] x = 𝓝[≠] x := by
    rw [sdiff_eq]
    exact nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hI)
  refine ⟨ht.eventually_mem hI, ?_, ?_⟩
  · intro D
    have hq := note_161 f x (Filter.comap (fun y : ℝ => (y : EReal)) (𝓝 D))
    simp only [tendsto_comap_iff, Function.comp_def] at hq
    unfold HasExtendedDerivativeWithin definition_7_1
    rw [hdeleted]
    simp only [slope_def_field]
    exact ⟨fun h => hq.mp h.2.2, fun h => ⟨interior_subset hx, inferInstance, hq.mpr h⟩⟩
  · rw [← note_161, ← Chapter05.p287_l14]
    exact ⟨fun h => h.hasDerivAt hI, fun h => h.hasDerivWithinAt⟩

abbrev InteriorDerivativeByIncrements := @exercise_7_2_1

theorem exercise_7_2_1_square (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
  rw [Chapter05.p287_l14, note_161]
  have ht : Tendsto (fun h : ℝ => 2 * x + h) (𝓝[≠] 0) (𝓝 (2 * x + 0)) :=
    tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  change h ≠ 0 at hh
  exact (eq_div_iff hh).mpr (by ring)

abbrev SquareDerivativeByIncrements := exercise_7_2_1_square

private theorem equalSideDerivatives {f : ℝ → ℝ} {x r l : ℝ}
    (hd : DifferentiableAt ℝ f x) (hr : HasDerivWithinAt f r (Ioi x) x)
    (hl : HasDerivWithinAt f l (Iio x) x) : r = l :=
  ((uniqueDiffWithinAt_Ioi x).eq_deriv _ hr hd.hasDerivAt.hasDerivWithinAt).trans
    ((uniqueDiffWithinAt_Iio x).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hl)

theorem exercise_7_2_1_abs :
    HasDerivWithinAt (abs : ℝ → ℝ) 1 (Ioi 0) 0 ∧
    HasDerivWithinAt (abs : ℝ → ℝ) (-1) (Iio 0) 0 ∧
    ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  have hq (h : ℝ) : slope (abs : ℝ → ℝ) 0 h = (|0 + h| - |(0 : ℝ)|) / h := by
    simp [slope_def_field]
  have hr : HasDerivWithinAt (abs : ℝ → ℝ) 1 (Ioi 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi 0 by simp)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    simp [hq h, abs_of_pos hh, hh.ne']
  have hl : HasDerivWithinAt (abs : ℝ → ℝ) (-1) (Iio 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Iio 0 by simp)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    change h < 0 at hh
    simp [hq h, abs_of_neg hh, neg_div, hh.ne]
  exact ⟨hr, hl, fun hd => (by norm_num : (1 : ℝ) ≠ -1) (equalSideDerivatives hd hr hl)⟩

abbrev AbsoluteValueCornerByIncrements := exercise_7_2_1_abs

theorem exercise_7_2_2 (c x : ℝ) :
    HasDerivAt (fun _ : ℝ => c) 0 x ∧ HasDerivAt (fun y : ℝ => y) 1 x := by
  constructor
  · rw [Chapter05.p287_l14]
    simp only [sub_self, zero_div]
    exact tendsto_const_nhds
  · rw [Chapter05.p287_l14]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (div_self (sub_ne_zero.mpr (show y ≠ x from hy))).symm

abbrev ConstantAndIdentityDerivativesByDefinition := exercise_7_2_2

theorem exercise_7_2_3_a : HasDerivAt (fun x : ℝ => x * |x|) 0 0 := by
  refine (example_7_5 ?_).2
  exact Eventually.of_forall fun x => le_of_eq (by rw [abs_mul, abs_abs, ← sq, sq_abs])

abbrev DerivativeOfArgumentTimesAbsoluteValueAtZero := exercise_7_2_3_a

theorem exercise_7_2_3_b :
    ¬ DifferentiableAt ℝ (fun x : ℝ => x * Real.sin x⁻¹) 0 := by
  intro hd
  refine Chapter05.p329_l05.2.1 ⟨_, ((Chapter05.p287_l14 _ _ _).mp hd.hasDerivAt).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  change x ≠ 0 at hx
  rw [Chapter05.example_5_28.2.1 x hx]
  simp [hx]

abbrev LinearReciprocalSineNotDifferentiableAtZero := exercise_7_2_3_b

theorem exercise_7_2_3_c : HasDerivAt (fun x : ℝ => x ^ 2 * Real.sin x⁻¹) 0 0 := by
  refine (example_7_5 ?_).2
  refine Eventually.of_forall fun x => ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
  exact mul_le_of_le_one_right (sq_nonneg x) (Real.abs_sin_le_one _)

abbrev QuadraticReciprocalSineDerivativeAtZero := exercise_7_2_3_c

theorem exercise_7_2_3_d :
    HasDerivAt (Chapter04.RationalPoints.indicator (fun x : ℝ => x ^ 2)) 0 0 := by
  refine (example_7_5 ?_).2
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ Chapter04.RationalPoints
  · exact le_of_eq (by rw [indicator_of_mem hx, abs_of_nonneg (sq_nonneg x)])
  · rw [indicator_of_notMem hx, abs_zero]
    exact sq_nonneg x

abbrev RationallySupportedSquareDerivativeAtZero := exercise_7_2_3_d

def exercise_7_2_4_f (a x : ℝ) : ℝ := if 0 ≤ x then x ^ 2 else a * x

abbrev QuadraticLinearJoin := exercise_7_2_4_f

private theorem joinSides (a : ℝ) :
    HasDerivWithinAt (QuadraticLinearJoin a) 0 (Ioi 0) 0 ∧
    HasDerivWithinAt (QuadraticLinearJoin a) a (Iio 0) 0 := by
  have hs : HasDerivAt (fun x : ℝ => x ^ 2) 0 0 := by
    simpa using exercise_7_2_1_square 0
  constructor
  · refine hs.hasDerivWithinAt.congr ?_ (by simp [QuadraticLinearJoin, exercise_7_2_4_f])
    intro x hx
    simp [QuadraticLinearJoin, exercise_7_2_4_f, (show 0 < x from hx).le]
  · refine (hasDerivAt_const_mul a).hasDerivWithinAt.congr ?_ ?_
    · intro x hx
      simp [QuadraticLinearJoin, exercise_7_2_4_f, not_le_of_gt (show x < 0 from hx)]
    · simp [QuadraticLinearJoin, exercise_7_2_4_f]

theorem exercise_7_2_4_a (a : ℝ) :
    DifferentiableAt ℝ (QuadraticLinearJoin a) 0 ↔ a = 0 := by
  obtain ⟨hr, hl⟩ := joinSides a
  refine ⟨fun hd => (equalSideDerivatives hd hr hl).symm, ?_⟩
  intro ha
  subst a
  refine ((hl.Iic_of_Iio.union hr.Ici_of_Ioi).hasDerivAt ?_).differentiableAt
  rw [Iic_union_Ici]
  exact univ_mem

abbrev QuadraticLinearJoinDifferentiability := exercise_7_2_4_a

theorem exercise_7_2_4_b (a : ℝ) : ContinuousAt (QuadraticLinearJoin a) 0 := by
  obtain ⟨hr, hl⟩ := joinSides a
  exact continuousAt_iff_continuous_left'_right'.mpr
    ⟨hl.continuousWithinAt, hr.continuousWithinAt⟩

abbrev QuadraticLinearJoinContinuity := exercise_7_2_4_b

theorem exercise_7_2_4_c {a : ℝ} (hd : DifferentiableAt ℝ (QuadraticLinearJoin a) 0) :
    ¬ DifferentiableAt ℝ (deriv (QuadraticLinearJoin a)) 0 := by
  have ha := (exercise_7_2_4_a a).mp hd
  subst a
  have h₀ : deriv (QuadraticLinearJoin 0) 0 = 0 :=
    (uniqueDiffWithinAt_Ioi 0).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt (joinSides 0).1
  have hr : HasDerivWithinAt (deriv (QuadraticLinearJoin 0)) 2 (Ioi 0) 0 := by
    refine (hasDerivAt_const_mul (2 : ℝ)).hasDerivWithinAt.congr ?_ (by simpa using h₀)
    intro x hx
    change 0 < x at hx
    refine HasDerivAt.deriv ((exercise_7_2_1_square x).congr_of_eventuallyEq ?_)
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp [QuadraticLinearJoin, exercise_7_2_4_f, (show 0 < y from hy).le]
  have hl : HasDerivWithinAt (deriv (QuadraticLinearJoin 0)) 0 (Iio 0) 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr ?_ h₀
    intro x hx
    change x < 0 at hx
    refine HasDerivAt.deriv ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp [QuadraticLinearJoin, exercise_7_2_4_f, not_le_of_gt (show y < 0 from hy)]
  exact fun h => (by norm_num : (2 : ℝ) ≠ 0) (equalSideDerivatives h hr hl)

abbrev QuadraticLinearJoinHasNoSecondDerivative := @exercise_7_2_4_c

theorem exercise_7_2_5 {p : ℝ} (hp : 0 < p) :
    DifferentiableAt ℝ (fun x : ℝ => |x| ^ p) 0 ↔ 1 < p := by
  constructor
  · intro hd
    by_contra! hp₁
    let d := deriv (fun x : ℝ => |x| ^ p) 0
    have hq : Tendsto (fun x : ℝ => |x| ^ p / x) (𝓝[≠] 0) (𝓝 d) := by
      simpa only [abs_zero, Real.zero_rpow hp.ne', sub_zero] using
        (Chapter05.p287_l14 _ _ _).mp hd.hasDerivAt
    have hr : 1 ≤ d := by
      refine ge_of_tendsto (hq.mono_left (nhdsGT_le_nhdsNE 0)) ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with x hx hx₁
      change 0 < x at hx
      rw [le_div_iff₀ hx, one_mul, abs_of_pos hx]
      exact Real.self_le_rpow_of_le_one hx.le (show x < 1 from hx₁).le hp₁
    have hl : d ≤ -1 := by
      refine le_of_tendsto (hq.mono_left (nhdsLT_le_nhdsNE 0)) ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with x hx hx₁
      change x < 0 at hx
      change -1 < x at hx₁
      rw [div_le_iff_of_neg hx, neg_one_mul, abs_of_neg hx]
      exact Real.self_le_rpow_of_le_one (neg_nonneg.mpr hx.le) (by linarith) hp₁
    linarith
  · intro hp₁
    suffices HasDerivAt (fun x : ℝ => |x| ^ p) 0 0 from this.differentiableAt
    rw [Chapter05.p287_l14, tendsto_zero_iff_norm_tendsto_zero]
    have ht : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have ha := ht.abs
    rw [abs_zero] at ha
    refine (ha.rpow_const_nhds_zero (sub_pos.mpr hp₁)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    change x ≠ 0 at hx
    simp only [Real.norm_eq_abs, abs_zero, Real.zero_rpow hp.ne', sub_zero, abs_div,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p), Real.rpow_sub_one (abs_pos.mpr hx).ne']

abbrev AbsolutePowerDifferentiabilityAtZero := @exercise_7_2_5

def exercise_7_2_6_symmetric (f : ℝ → ℝ) (d x : ℝ) : Prop :=
  Tendsto (fun h : ℝ => (f (x + h) - f (x - h)) / (2 * h)) (𝓝[≠] 0) (𝓝 d)

abbrev HasSymmetricDerivative := exercise_7_2_6_symmetric

theorem note_162 (f : ℝ → ℝ) (x h : ℝ) :
    f (x + h) - f (x - h) = (f (x + h) - f x) + (f x - f (x - h)) := by ring

abbrev SplitSymmetricIncrementAtCenter := note_162

theorem exercise_7_2_6 {f : ℝ → ℝ} {d x : ℝ} (hd : HasDerivAt f d x) :
    HasSymmetricDerivative f d x := by
  have hp := (note_161 f x (𝓝 d)).mp ((Chapter05.p287_l14 f x d).mp hd)
  have hn : Tendsto (fun h : ℝ => -h) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [neg_zero] using ht.neg
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact neg_ne_zero.mpr (show h ≠ 0 from hh)
  have havg := (hp.add (hp.comp hn)).div_const 2
  rw [show (d + d) / 2 = d by ring] at havg
  change Tendsto (fun h : ℝ => (f (x + h) - f (x - h)) / (2 * h)) (𝓝[≠] 0) (𝓝 d)
  refine havg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  change h ≠ 0 at hh
  change ((f (x + h) - f x) / h + (f (x + -h) - f x) / -h) / 2 =
    (f (x + h) - f (x - h)) / (2 * h)
  rw [note_162 f x h, ← sub_eq_add_neg]
  field_simp
  <;> ring

abbrev OrdinaryDerivativeGivesSymmetricDerivative := @exercise_7_2_6

theorem exercise_7_2_6_abs :
    HasSymmetricDerivative (abs : ℝ → ℝ) 0 0 ∧ ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  refine ⟨?_, exercise_7_2_1_abs.2.2⟩
  unfold HasSymmetricDerivative exercise_7_2_6_symmetric
  simp only [zero_add, zero_sub, abs_neg, sub_self, zero_div]
  exact tendsto_const_nhds

abbrev AbsoluteValueSymmetricButNotDifferentiable := exercise_7_2_6_abs

theorem note_163 (x : ℝ) :
    1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 ∧
    √(1 - Real.cos x) = √2 * |Real.sin (x / 2)| := by
  have hc := Real.cos_two_mul_eq_one_sub (x / 2)
  rw [show 2 * (x / 2) = x by ring] at hc
  have he : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by rw [hc]; ring
  exact ⟨he, by rw [he, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq_eq_abs]⟩

abbrev SquareRootCosineHalfAngleIdentity := note_163

theorem exercise_7_2_7_sides {x : ℝ} (hx : ∃ n : ℤ, (n : ℝ) * (2 * π) = x) :
    HasDerivWithinAt (fun y => √(1 - Real.cos y)) (√2 / 2) (Ioi x) x ∧
    HasDerivWithinAt (fun y => √(1 - Real.cos y)) (-(√2 / 2)) (Iio x) x := by
  have hf (y : ℝ) : √(1 - Real.cos y) = √2 * |Real.sin ((y - x) / 2)| := by
    obtain ⟨n, hn⟩ := hx
    rw [← (note_163 (y - x)).2, ← hn, Real.cos_sub_int_mul_two_pi]
  have hg : HasDerivAt (fun y : ℝ => √2 * Real.sin ((y - x) / 2)) (√2 / 2) x := by
    simpa only [sub_self, zero_div, Real.cos_zero, one_mul, ← mul_div_assoc, mul_one] using
      (((hasDerivAt_id' x).sub_const x).div_const 2).sin.const_mul (√2)
  constructor
  · refine hg.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [hf x]; simp)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show x < x + π by linarith [Real.pi_pos]))] with y hy hyπ
    change x < y at hy
    change y < x + π at hyπ
    have hs : 0 ≤ Real.sin ((y - x) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    rw [hf y, abs_of_nonneg hs]
  · refine hg.neg.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (show x - π < x by linarith [Real.pi_pos]))] with y hy hyπ
      change y < x at hy
      change x - π < y at hyπ
      have hs : Real.sin ((y - x) / 2) ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [Real.pi_pos])
      change √(1 - Real.cos y) = -(√2 * Real.sin ((y - x) / 2))
      rw [hf y, abs_of_nonpos hs, mul_neg]
    · simp [hf x]

abbrev SquareRootCosineOneSidedDerivatives := @exercise_7_2_7_sides

theorem exercise_7_2_7 (x : ℝ) :
    ¬ DifferentiableAt ℝ (fun y => √(1 - Real.cos y)) x ↔
      ∃ n : ℤ, (n : ℝ) * (2 * π) = x := by
  constructor
  · intro h
    rw [← Real.cos_eq_one_iff]
    by_contra hn
    have hd : DifferentiableAt ℝ (fun y => 1 - Real.cos y) x :=
      (differentiableAt_const (1 : ℝ)).sub Real.differentiableAt_cos
    exact h (hd.sqrt (sub_ne_zero.mpr (Ne.symm hn)))
  · intro hx hd
    obtain ⟨hr, hl⟩ := exercise_7_2_7_sides hx
    have h := equalSideDerivatives hd hr hl
    linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]

abbrev SquareRootCosineCorners := exercise_7_2_7

end

end Bruckner.ElementaryRealAnalysis.Chapter07
