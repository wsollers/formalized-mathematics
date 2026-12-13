import Bruckner.ElementaryRealAnalysis.Chapter11.Limits
import Bruckner.ElementaryRealAnalysis.Chapter11.Sequences
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Examples 11.31–33 and their alternative sequential proofs.
The two opposite diagonals, not just one diagonal and an axis, give
the full obstruction for tolerances below one in Example 11.32. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Set Filter
open scoped Topology Classical Real

def p691_l23 (z : Rn 2) : ℝ :=
  if z = 0 then 7 else z 0 * z 1 * ((z 0 ^ 2 - z 1 ^ 2) / (z 0 ^ 2 + z 1 ^ 2))

abbrev QuadraticQuotientWithExceptionalSeven := p691_l23

theorem p692_l04 (z : Rn 2) : |z 0 * z 1| ≤ ‖z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg (z 0 + z 1), sq_nonneg (z 0), sq_nonneg (z 1)]
  · nlinarith [sq_nonneg (z 0 - z 1), sq_nonneg (z 0), sq_nonneg (z 1)]

abbrev ProductOfCoordinatesBoundedBySquaredRadius := p692_l04

theorem p691_l32 (z : Rn 2) (hz : z ≠ 0) :
    |p691_l23 z| ≤ |z 0 * z 1| := by
  have he : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hp : 0 < z 0 ^ 2 + z 1 ^ 2 := he ▸ sq_pos_of_pos (norm_pos_iff.mpr hz)
  rw [p691_l23, if_neg hz, abs_mul (z 0 * z 1), abs_div, abs_of_pos hp]
  apply mul_le_of_le_one_right (abs_nonneg _)
  apply (div_le_one hp).mpr
  exact abs_le.mpr ⟨by linarith [sq_nonneg (z 0)], by linarith [sq_nonneg (z 1)]⟩

abbrev ExceptionalQuotientBoundedByProduct := p691_l32

theorem example_11_31 :
    p691_l23 0 = 7 ∧ Tendsto p691_l23 (𝓝[≠] 0) (𝓝 0) := by
  refine ⟨by simp [p691_l23], Metric.tendsto_nhdsWithin_nhds.mpr ?_⟩
  intro ε hε
  refine ⟨√ε, Real.sqrt_pos.2 hε, ?_⟩
  intro z hz hd
  rw [dist_zero_right] at hd
  rw [Real.dist_eq, sub_zero]
  apply ((p691_l32 z hz).trans (p692_l04 z)).trans_lt
  exact ((sq_lt_sq₀ (norm_nonneg z) (Real.sqrt_nonneg _)).mpr hd).trans_eq
    (Real.sq_sqrt hε.le)

abbrev QuadraticQuotientTendsToZeroDespiteSeven := example_11_31

def p692_l14 (z : Rn 2) : ℝ := 2 * z 0 * z 1 / (z 0 ^ 2 + z 1 ^ 2)

abbrev TwiceProductOverSquaredRadius := p692_l14

private theorem axesValues (t : ℝ) :
    p692_l14 !₂[0, t] = 0 ∧ p692_l14 !₂[t, 0] = 0 := by
  change 2 * (0 : ℝ) * t / (0 ^ 2 + t ^ 2) = 0 ∧ 2 * t * 0 / (t ^ 2 + 0 ^ 2) = 0
  simp

theorem p692_l21 (t : ℝ) (ht : t ≠ 0) :
    p692_l14 !₂[t, t] = 1 ∧ p692_l14 !₂[t, -t] = -1 := by
  change 2 * t * t / (t ^ 2 + t ^ 2) = 1 ∧ 2 * t * -t / (t ^ 2 + (-t) ^ 2) = -1
  rw [neg_sq]
  have hn : t ^ 2 + t ^ 2 ≠ 0 := (add_pos (sq_pos_iff.mpr ht) (sq_pos_iff.mpr ht)).ne'
  constructor <;> apply (div_eq_iff hn).mpr <;> ring

abbrev OppositeDiagonalsAttainOppositeExtremes := p692_l21

theorem p692_l18 :
    Tendsto (fun t : ℝ => p692_l14 !₂[0, t]) (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun t : ℝ => p692_l14 !₂[t, 0]) (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun t : ℝ => p692_l14 !₂[t, t]) (𝓝[≠] 0) (𝓝 1) := by
  refine ⟨tendsto_const_nhds.congr (fun t => (axesValues t).1.symm),
    tendsto_const_nhds.congr (fun t => (axesValues t).2.symm), ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (p692_l21 t ht).1.symm

abbrev AxisAndDiagonalLimitsDisagree := p692_l18

theorem p692_l27 {ε : ℝ} (_hε : 0 < ε) (hε : ε < 1) :
    ¬ ∃ y : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ z : Rn 2, 0 < ‖z‖ → ‖z‖ < δ → |p692_l14 z - y| < ε := by
  rintro ⟨y, δ, hδ, h⟩
  let t := δ / 2
  have ht : 0 < t := half_pos hδ
  have near (s : ℝ) (hs : s ^ 2 = t ^ 2) :
      |p692_l14 !₂[t, s] - y| < ε := by
    have he : ‖(!₂[t, s] : Rn 2)‖ ^ 2 = t ^ 2 + t ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change t ^ 2 + s ^ 2 = _
      rw [hs]
    apply h
    · apply norm_pos_iff.mpr
      intro hz
      exact ht.ne' (congrArg (fun v : Rn 2 => v 0) hz)
    · have hlt : t ^ 2 + t ^ 2 < δ ^ 2 := by
        dsimp [t]
        nlinarith [sq_pos_of_pos hδ]
      exact (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp (he.trans_lt hlt)
  have h₁ := near t rfl
  have h₂ := near (-t) (neg_sq t)
  rw [(p692_l21 t ht.ne').1] at h₁
  rw [(p692_l21 t ht.ne').2] at h₂
  linarith [(abs_lt.mp h₁).2, (abs_lt.mp h₂).1]

abbrev NoCommonStripOfRadiusBelowOne := @p692_l27

theorem example_11_32 :
    p692_l14 0 = 0 ∧ ¬ ∃ y : ℝ, Tendsto p692_l14 (𝓝[≠] 0) (𝓝 y) := by
  constructor
  · change 2 * (0 : ℝ) * 0 / (0 ^ 2 + 0 ^ 2) = 0
    norm_num
  · rintro ⟨y, hy⟩
    obtain ⟨δ, hδ, hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hy (1 / 2) (by norm_num)
    apply p692_l27 (ε := 1 / 2) (by norm_num) (by norm_num)
    refine ⟨y, δ, hδ, fun z hz hb => ?_⟩
    rw [← Real.dist_eq]
    exact hd (norm_pos_iff.mp hz) (by rwa [dist_zero_right])

abbrev TwiceProductQuotientHasNoJointLimit := example_11_32

def p692_l32 (z : Rn 2) : Rn 2 := !₂[z 0 * Real.cos (z 1), z 0 * Real.sin (z 1)]

abbrev PolarToCartesianMap := p692_l32

theorem p692_l36 (z : Rn 2) : ‖p692_l32 z‖ = |z 0| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]
  change (z 0 * Real.cos (z 1)) ^ 2 + (z 0 * Real.sin (z 1)) ^ 2 = z 0 ^ 2
  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

abbrev PolarRadiusIsIndependentOfAngle := p692_l36

theorem p692_l39 {ε r : ℝ} (hr : |r| < ε) (θ : ℝ) : ‖p692_l32 !₂[r, θ]‖ < ε := by
  rw [p692_l36]
  exact hr

abbrev PolarSmallnessIsUniformInTheAngle := @p692_l39

theorem example_11_33 : Tendsto p692_l32 (𝓝[≠] 0) (𝓝 0) := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro z _ hd
  rw [dist_zero_right] at hd
  rw [dist_zero_right, p692_l36, ← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le z 0).trans_lt hd

abbrev PolarMapTendsToTheOrigin := example_11_33

private theorem originPlaneAcc : AccPt (0 : Rn 2) (Filter.principal univ) := by
  rw [accPt_principal_iff_nhdsWithin, ← compl_eq_univ_sdiff]
  infer_instance

theorem exercise_11_6_1_a : Tendsto p691_l23 (𝓝[≠] 0) (𝓝 0) := by
  have hs := lemma_11_30 originPlaneAcc p691_l23 0
  rw [← compl_eq_univ_sdiff] at hs
  apply hs.mpr
  intro u _ hne hu
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hb : Tendsto (fun k => ‖u k‖ ^ 2) atTop (𝓝 0) := by
    simpa using hu.norm.pow 2
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hb
  rw [Real.norm_eq_abs]
  exact (p691_l32 (u k) (hne k)).trans (p692_l04 (u k))

abbrev ExceptionalQuotientLimitBySequences := exercise_11_6_1_a

theorem exercise_11_6_1_b : ¬ ∃ y : ℝ, Tendsto p692_l14 (𝓝[≠] 0) (𝓝 y) := by
  rintro ⟨y, hy⟩
  have hs := lemma_11_30 originPlaneAcc p692_l14 y
  rw [← compl_eq_univ_sdiff] at hs
  let t (k : ℕ) := 1 / ((k : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hn (k : ℕ) : t k ≠ 0 := by dsimp [t]; positivity
  have along (s : ℕ → ℝ) (hs' : Tendsto s atTop (𝓝 0)) :
      Tendsto (fun k => p692_l14 !₂[t k, s k]) atTop (𝓝 y) := by
    apply hs.mp hy (fun k => !₂[t k, s k]) (fun _ => mem_univ _)
    · intro k hk
      exact hn k (congrArg (fun v : Rn 2 => v 0) hk)
    · apply theorem_11_15.mpr
      intro i
      fin_cases i
      · exact ht
      · exact hs'
  have ha : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 y) :=
    (along (fun _ => 0) tendsto_const_nhds).congr (fun k => (axesValues (t k)).2)
  have hd : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 y) :=
    (along t ht).congr (fun k => (p692_l21 _ (hn k)).1)
  have ha' : y = 0 := tendsto_nhds_unique ha tendsto_const_nhds
  have hd' : y = 1 := tendsto_nhds_unique hd tendsto_const_nhds
  exact zero_ne_one (ha'.symm.trans hd')

abbrev TwiceProductQuotientFailsBySequences := exercise_11_6_1_b

theorem exercise_11_6_1 :
    Tendsto p691_l23 (𝓝[≠] 0) (𝓝 0) ∧ ¬ ∃ y : ℝ, Tendsto p692_l14 (𝓝[≠] 0) (𝓝 y) :=
  ⟨exercise_11_6_1_a, exercise_11_6_1_b⟩

abbrev TwoPlanarLimitExamplesByPuncturedSequences := exercise_11_6_1

end Bruckner.ElementaryRealAnalysis.Chapter11
