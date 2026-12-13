import Bruckner.ElementaryRealAnalysis.Chapter11.Continuity
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.GroupWithZero

/-! §11.7, Example 11.42, Exercise 11.7.12 and Note 270. In both examples
real division gives the stipulated value zero at the origin. Only at that
point can the denominator vanish. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Filter Set Topology

abbrev p699_l14 (f : Rn 2 → ℝ) : Prop :=
  (∀ x : ℝ, Continuous (fun y : ℝ => f !₂[x, y])) ∧
  (∀ y : ℝ, Continuous (fun x : ℝ => f !₂[x, y]))

abbrev SeparatelyContinuousOnPlane := p699_l14

abbrev example_11_42_map (z : Rn 2) : ℝ := 2 * z 0 * z 1 / ((z 0) ^ 2 + (z 1) ^ 2)

abbrev DiagonalRatio := example_11_42_map

abbrev exercise_11_7_12_map (z : Rn 2) : ℝ :=
  2 * (z 0) ^ 2 * z 1 / ((z 0) ^ 4 + (z 1) ^ 2)

abbrev ParabolicRatio := exercise_11_7_12_map

private theorem continuousRatioSlice (a : ℝ) :
    Continuous (fun t : ℝ => 2 * a * t / (a ^ 2 + t ^ 2)) := by
  by_cases ha : a = 0
  · simpa [ha] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  have hn : Continuous (fun t : ℝ => 2 * a * t) := continuous_const.mul continuous_id
  have hd : Continuous (fun t : ℝ => a ^ 2 + t ^ 2) :=
    continuous_const.add (continuous_id.pow 2)
  exact hn.div hd fun t => (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg t)).ne'

private theorem diagonalSlices : SeparatelyContinuousOnPlane DiagonalRatio := by
  refine ⟨fun x => continuousRatioSlice x, ?_⟩
  intro y
  change Continuous (fun x : ℝ => 2 * x * y / (x ^ 2 + y ^ 2))
  refine (continuousRatioSlice y).congr ?_
  intro x
  rw [mul_right_comm (2 : ℝ) y x, add_comm (y ^ 2) (x ^ 2)]

private theorem diagonalValue (t : ℝ) (ht : t ≠ 0) : DiagonalRatio !₂[t, t] = 1 := by
  change 2 * t * t / (t ^ 2 + t ^ 2) = 1
  rw [div_eq_iff (add_pos (sq_pos_of_ne_zero ht) (sq_pos_of_ne_zero ht)).ne']
  ring

private theorem graphApproachesOrigin {g : ℝ → ℝ} (hg : Continuous g) (h0 : g 0 = 0) :
    Tendsto (fun t : ℝ => (!₂[t, g t] : Rn 2)) (𝓝[≠] 0) (𝓝[≠] 0) := by
  have hc : Continuous (fun t : ℝ => ![t, g t]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_id
    · exact hg
  have hp : ContinuousWithinAt (fun t : ℝ => (!₂[t, g t] : Rn 2)) {0}ᶜ 0 :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp hc).continuousWithinAt
  have hz : (!₂[0, g 0] : Rn 2) = 0 := by
    rw [h0]
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun t : ℝ => (!₂[t, g t] : Rn 2)) (𝓝[≠] 0)
        (𝓝 (!₂[0, g 0] : Rn 2)) := hp.tendsto
    rwa [hz] at h
  · refine eventually_nhdsWithin_of_forall ?_
    intro t ht
    change (!₂[t, g t] : Rn 2) ≠ 0
    intro hzero
    exact ht (congrArg (fun z : Rn 2 => z 0) hzero)

private theorem axisVersusGraph {f : Rn 2 → ℝ} {g : ℝ → ℝ}
    (ha : ∀ t : ℝ, f !₂[t, 0] = 0) (hg : Continuous g) (h0 : g 0 = 0)
    (ht : Tendsto (fun t : ℝ => f !₂[t, g t]) (𝓝[≠] 0) (𝓝 1)) :
    (¬ ContinuousAt f 0) ∧ ¬ ∃ L, Tendsto f (𝓝[≠] 0) (𝓝 L) := by
  have hnone : ¬ ∃ L, Tendsto f (𝓝[≠] 0) (𝓝 L) := by
    rintro ⟨L, hL⟩
    have haxis : Tendsto (fun t : ℝ => f !₂[t, 0]) (𝓝[≠] 0) (𝓝 0) := by
      exact tendsto_const_nhds.congr (fun t => (ha t).symm)
    have hL0 : L = 0 := tendsto_nhds_unique
      (hL.comp (graphApproachesOrigin (g := fun _ => 0) continuous_const rfl)) haxis
    have hL1 : L = 1 := tendsto_nhds_unique (hL.comp (graphApproachesOrigin hg h0)) ht
    exact zero_ne_one (hL0.symm.trans hL1)
  exact ⟨fun h => hnone ⟨f 0, h.tendsto.mono_left nhdsWithin_le_nhds⟩, hnone⟩

theorem example_11_42 :
    DiagonalRatio 0 = 0 ∧ SeparatelyContinuousOnPlane DiagonalRatio ∧
    (¬ ContinuousAt DiagonalRatio 0) ∧ ¬ ∃ L, Tendsto DiagonalRatio (𝓝[≠] 0) (𝓝 L) := by
  refine ⟨by simp [DiagonalRatio, example_11_42_map], diagonalSlices, ?_⟩
  refine axisVersusGraph (g := id) ?_ continuous_id rfl ?_
  · intro t
    change 2 * t * 0 / (t ^ 2 + 0 ^ 2) = 0
    simp
  · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall ?_)
    intro t ht
    exact (diagonalValue t ht).symm

abbrev ContinuousSlicesButNoLimitAlongAllPaths := example_11_42

theorem p699_l15 : ∃ f : Rn 2 → ℝ, SeparatelyContinuousOnPlane f ∧ ¬ Continuous f :=
  ⟨DiagonalRatio, example_11_42.2.1, fun h => example_11_42.2.2.1 h.continuousAt⟩

abbrev SeparateContinuityDoesNotImplyJointContinuity := p699_l15

private theorem squareSubstitution (x y : ℝ) :
    ParabolicRatio !₂[x, y] = DiagonalRatio !₂[x ^ 2, y] := by
  change 2 * x ^ 2 * y / (x ^ 4 + y ^ 2) = 2 * x ^ 2 * y / ((x ^ 2) ^ 2 + y ^ 2)
  rw [show (x ^ 2) ^ 2 = x ^ 4 by ring]

theorem exercise_11_7_12_separate :
    ParabolicRatio 0 = 0 ∧ SeparatelyContinuousOnPlane ParabolicRatio := by
  refine ⟨by simp [ParabolicRatio, exercise_11_7_12_map], ?_, ?_⟩
  · intro x
    simp only [squareSubstitution]
    exact diagonalSlices.1 (x ^ 2)
  · intro y
    simp only [squareSubstitution]
    exact (diagonalSlices.2 y).comp (continuous_id.pow 2)

abbrev ParabolicRatioHasContinuousSlices := exercise_11_7_12_separate

theorem exercise_11_7_12_a_param (v : Rn 2) :
    Tendsto (fun t : ℝ => ParabolicRatio (t • v)) (𝓝[≠] 0) (𝓝 (ParabolicRatio 0)) := by
  rw [exercise_11_7_12_separate.1]
  let a := v 0
  let b := v 1
  change Tendsto (fun t : ℝ => 2 * (t * a) ^ 2 * (t * b) / ((t * a) ^ 4 + (t * b) ^ 2))
    (𝓝[≠] 0) (𝓝 0)
  by_cases hb : b = 0
  · simpa only [hb, mul_zero, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[≠] 0) (𝓝 0))
  have hn : Continuous (fun t : ℝ => 2 * t * a ^ 2 * b) :=
    ((continuous_const.mul continuous_id).mul continuous_const).mul continuous_const
  have hd : Continuous (fun t : ℝ => t ^ 2 * a ^ 4 + b ^ 2) :=
    ((continuous_id.pow 2).mul continuous_const).add continuous_const
  have hc : ContinuousWithinAt (fun t : ℝ => 2 * t * a ^ 2 * b / (t ^ 2 * a ^ 4 + b ^ 2))
      {0}ᶜ 0 :=
    hn.continuousWithinAt.div hd.continuousWithinAt (by simpa using pow_ne_zero 2 hb)
  have ht : Tendsto (fun t : ℝ => 2 * t * a ^ 2 * b / (t ^ 2 * a ^ 4 + b ^ 2))
      (𝓝[≠] 0) (𝓝 0) := by simpa using hc.tendsto
  refine ht.congr' (eventually_nhdsWithin_of_forall ?_)
  intro t hne
  have ht0 : t ≠ 0 := hne
  have hp : 0 < t ^ 2 * a ^ 4 + b ^ 2 :=
    add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero hb)
  have hq : 0 < (t * a) ^ 4 + (t * b) ^ 2 :=
    add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero (mul_ne_zero ht0 hb))
  apply (div_eq_div_iff hp.ne' hq.ne').mpr
  ring

abbrev ParabolicRatioAlongEveryParametrizedLine := exercise_11_7_12_a_param

theorem exercise_11_7_12_a (v : Rn 2) (hv : v ≠ 0) :
    Tendsto ParabolicRatio (𝓝[range (fun t : ℝ => t • v) \ {0}] 0) (𝓝 (ParabolicRatio 0)) := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    apply hv
    apply PiLp.ext
    intro i
    by_contra hne
    exact h ⟨i, hne⟩
  have hc : ContinuousWithinAt (fun z : Rn 2 => z i / v i)
      (range (fun t : ℝ => t • v) \ {0}) 0 :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).div_const (v i)).continuousWithinAt
  have ht : Tendsto (fun z : Rn 2 => z i / v i)
      (𝓝[range (fun t : ℝ => t • v) \ {0}] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hc.tendsto, ?_⟩
    refine eventually_nhdsWithin_of_forall ?_
    rintro _ ⟨⟨t, rfl⟩, hne⟩
    change t * v i / v i ≠ 0
    rw [mul_div_cancel_right₀ _ hi]
    intro h
    exact hne (show t • v = 0 by rw [h, zero_smul])
  refine ((exercise_11_7_12_a_param v).comp ht).congr' (eventually_nhdsWithin_of_forall ?_)
  rintro _ ⟨⟨t, rfl⟩, _⟩
  change ParabolicRatio ((t * v i / v i) • v) = ParabolicRatio (t • v)
  rw [mul_div_cancel_right₀ _ hi]

abbrev ParabolicRatioHasZeroLimitOnEveryLineThroughZero := exercise_11_7_12_a

theorem note_270_value {t : ℝ} (ht : t ≠ 0) : ParabolicRatio !₂[t, t ^ 2] = 1 := by
  rw [squareSubstitution]
  exact diagonalValue _ (pow_ne_zero 2 ht)

abbrev ParabolicRatioIsOneOffTheVertex := @note_270_value

theorem note_270 :
    Tendsto (fun t : ℝ => ParabolicRatio !₂[t, t ^ 2]) (𝓝[≠] 0) (𝓝 1) := by
  refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall ?_)
  intro t ht
  exact (note_270_value (t := t) ht).symm

abbrev ParabolicPathHasLimitOne := note_270

theorem exercise_11_7_12_b :
    (¬ ContinuousAt ParabolicRatio 0) ∧ ¬ ∃ L, Tendsto ParabolicRatio (𝓝[≠] 0) (𝓝 L) := by
  refine axisVersusGraph (g := fun t => t ^ 2) ?_ (continuous_id.pow 2) (by norm_num) note_270
  intro t
  change 2 * t ^ 2 * 0 / (t ^ 4 + 0 ^ 2) = 0
  simp

abbrev LineLimitsDoNotGiveContinuityOrAJointLimit := exercise_11_7_12_b

end Bruckner.ElementaryRealAnalysis.Chapter11
