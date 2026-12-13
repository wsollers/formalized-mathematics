import Bruckner.ElementaryRealAnalysis.Chapter13.MetricConvergence
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Topology.ContinuousMap.Compact

/-! §13.4, Exercises 3–4 and 15. The index of a coordinate is also
shifted by one. The cube is a subtype with the induced ℓ² metric. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Filter Set
open scoped Topology ENNReal

abbrev SequenceLp13 (p : ℝ≥0∞) := lp (fun _ : ℕ => ℝ) p

theorem exercise_13_4_3 {u : ℕ → SequenceLp13 2} {y : SequenceLp13 2}
    (h : Tendsto u atTop (𝓝 y)) (i : ℕ) :
    Tendsto (fun k => u k i) atTop (𝓝 (y i)) :=
  ((lp.lipschitzWith_one_eval (E := fun _ : ℕ => ℝ) 2 i).continuous.tendsto y).comp h

abbrev HilbertSequenceLimitForcesCoordinateLimits := @exercise_13_4_3

theorem note_297 :
    ∃ u : ℕ → SequenceLp13 2, (∀ i, Tendsto (fun k => u k i) atTop (𝓝 0)) ∧
      (∀ k, ‖u k‖ = 1) ∧ ¬ ∃ y, Tendsto u atTop (𝓝 y) := by
  let u : ℕ → SequenceLp13 2 := fun k => lp.single (E := fun _ : ℕ => ℝ) 2 k 1
  have hcoord (i : ℕ) : Tendsto (fun k => u k i) atTop (𝓝 0) := by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop i] with k hk
    exact lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 k 1 hk.ne
  have hone (k : ℕ) : ‖u k‖ = 1 := by
    exact (lp.norm_single (E := fun _ : ℕ => ℝ) (p := 2) (by norm_num) k 1).trans norm_one
  refine ⟨u, hcoord, hone, ?_⟩
  rintro ⟨y, hy⟩
  have he : y = 0 := lp.ext (funext fun i =>
    tendsto_nhds_unique (exercise_13_4_3 hy i) (hcoord i))
  have hlim : Tendsto (fun k => ‖u k‖) atTop (𝓝 0) := by
    simpa only [he, norm_zero] using hy.norm
  have hlim' : Tendsto (fun k => ‖u k‖) atTop (𝓝 1) :=
    tendsto_nhds_of_eventually_eq (Eventually.of_forall hone)
  exact zero_ne_one (tendsto_nhds_unique hlim hlim')

abbrev MovingUnitVectorsHaveNoHilbertLimit := note_297

theorem exercise_13_4_3_converse :
    ¬ ∀ (u : ℕ → SequenceLp13 2) (y : SequenceLp13 2),
      (∀ i, Tendsto (fun k => u k i) atTop (𝓝 (y i))) → Tendsto u atTop (𝓝 y) := by
  obtain ⟨u, hu, -, hn⟩ := note_297
  exact fun h => hn ⟨0, h u 0 hu⟩

abbrev CoordinateLimitsDoNotEnsureHilbertConvergence := exercise_13_4_3_converse

def p834_l63 := {x : SequenceLp13 2 | ∀ i, |x i| ≤ unitFraction13 i}

abbrev HilbertCube13 := p834_l63

private theorem fractionSquares13 : Summable fun i => (unitFraction13 i) ^ 2 := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (show 1 < (2 : ℕ) by decide))
  simpa [unitFraction13, div_pow] using h

private theorem fractionMem13 : Memℓp unitFraction13 2 := by
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using fractionSquares13

private theorem lpSquared13 (z : SequenceLp13 2) :
    ‖z‖ ^ 2 = ∑' i, ‖z i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) z)

private theorem cubeLimit13 (u : ℕ → HilbertCube13) (y : HilbertCube13)
    (h : ∀ i, Tendsto (fun k => (u k).val i) atTop (𝓝 (y.val i))) :
    Tendsto u atTop (𝓝 y) := by
  let F (k i : ℕ) := ‖((u k).val - y.val) i‖ ^ 2
  have hlim (i : ℕ) : Tendsto (fun k => F k i) atTop (𝓝 0) := by
    simpa [F] using ((h i).sub (tendsto_const_nhds (x := y.val i))).norm.pow 2
  have hb (k i : ℕ) : ‖F k i‖ ≤ 4 * unitFraction13 i ^ 2 := by
    have h₁ : ‖(u k).val i‖ ≤ unitFraction13 i := by
      rw [Real.norm_eq_abs]
      exact (u k).property i
    have h₂ : ‖y.val i‖ ≤ unitFraction13 i := by
      rw [Real.norm_eq_abs]
      exact y.property i
    have h₃ : ‖((u k).val - y.val) i‖ ≤ 2 * unitFraction13 i := by
      change ‖(u k).val i - y.val i‖ ≤ _
      linarith [norm_sub_le ((u k).val i) (y.val i)]
    unfold F
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (2 * unitFraction13 i) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h₃ _
      _ = _ := by ring
  have hs := tendsto_tsum_of_dominated_convergence (f := F) (g := fun _ => (0 : ℝ))
    (fractionSquares13.mul_left 4) hlim (Eventually.of_forall hb)
  have ht : Tendsto (fun k => ‖(u k).val - y.val‖ ^ 2) atTop (𝓝 0) := by
    simpa only [F, ← lpSquared13, tsum_zero] using hs
  apply tendsto_subtype_rng.mpr
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, dist_eq_norm] using ht.sqrt

theorem exercise_13_4_4 (u : ℕ → HilbertCube13) :
    (∃ y, Tendsto u atTop (𝓝 y)) ↔
      ∀ i, ∃ t : ℝ, Tendsto (fun k => (u k).val i) atTop (𝓝 t) := by
  constructor
  · rintro ⟨y, hy⟩ i
    exact ⟨y.val i, exercise_13_4_3 (tendsto_subtype_rng.mp hy) i⟩
  · intro h
    choose y hy using h
    have hb (i : ℕ) : |y i| ≤ unitFraction13 i :=
      le_of_tendsto (hy i).abs (Eventually.of_forall fun k => (u k).property i)
    have hm : Memℓp y 2 :=
      fractionMem13.mono (fun i => by rw [Real.norm_eq_abs]; exact hb i)
    let z : HilbertCube13 := ⟨⟨y, hm⟩, hb⟩
    exact ⟨z, cubeLimit13 u z hy⟩

abbrev HilbertCubeConvergenceIffEveryCoordinateConverges := exercise_13_4_4

theorem p837_l23 {u v : ℕ → ℝ} {x y : ℝ}
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun k => u k + v k) atTop (𝓝 (x + y)) :=
  hu.add hv

abbrev AdditionPreservesRealLimits := @p837_l23

private theorem lpAdd13 (p : ℝ≥0∞) [Fact (1 ≤ p)] (u v : ℕ → SequenceLp13 p)
    (x y : SequenceLp13 p) (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    (∀ i, (x + y) i = x i + y i) ∧ Tendsto (fun k => u k + v k) atTop (𝓝 (x + y)) :=
  ⟨fun _ => rfl, hu.add hv⟩

theorem exercise_13_4_15_a (u v : ℕ → SequenceLp13 1) (x y : SequenceLp13 1)
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    (∀ i, (x + y) i = x i + y i) ∧ Tendsto (fun k => u k + v k) atTop (𝓝 (x + y)) :=
  lpAdd13 1 u v x y hu hv

abbrev PointwiseAdditionPreservesSummableSequenceLimits := exercise_13_4_15_a

theorem exercise_13_4_15_b (u v : ℕ → SequenceLp13 2) (x y : SequenceLp13 2)
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    (∀ i, (x + y) i = x i + y i) ∧ Tendsto (fun k => u k + v k) atTop (𝓝 (x + y)) :=
  lpAdd13 2 u v x y hu hv

abbrev PointwiseAdditionPreservesHilbertLimits := exercise_13_4_15_b

theorem exercise_13_4_15_c (u v : ℕ → SequenceLp13 ∞) (x y : SequenceLp13 ∞)
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    (∀ i, (x + y) i = x i + y i) ∧ Tendsto (fun k => u k + v k) atTop (𝓝 (x + y)) :=
  lpAdd13 ∞ u v x y hu hv

abbrev PointwiseAdditionPreservesBoundedSequenceLimits := exercise_13_4_15_c

theorem exercise_13_4_15_d {a b : ℝ} (u v : ℕ → C(Icc a b, ℝ)) (x y : C(Icc a b, ℝ))
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    (∀ t, (x + y) t = x t + y t) ∧ Tendsto (fun k => u k + v k) atTop (𝓝 (x + y)) :=
  ⟨fun _ => rfl, hu.add hv⟩

abbrev PointwiseAdditionPreservesContinuousFunctionLimits := @exercise_13_4_15_d

end Bruckner.ElementaryRealAnalysis.Chapter13
