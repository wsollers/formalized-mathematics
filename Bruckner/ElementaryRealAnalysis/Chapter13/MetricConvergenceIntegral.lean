import Bruckner.ElementaryRealAnalysis.Chapter13.MetricConvergenceComparison
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricConvergenceUniform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.ProjIcc

/-! Exercises 13.4.5, 12 (Note 302), and 13. The maps are defined only
on the closed interval. Projection provides a continuous representative
on the line for the notation `∫ t in 0..1, ...`. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Filter Set MeasureTheory
open scoped Topology

abbrev UnitMaps13 := C(Icc (0 : ℝ) 1, ℝ)

def unitDifference13 (f g : UnitMaps13) (t : ℝ) :=
  |f (projIcc 0 1 zero_le_one t) - g (projIcc 0 1 zero_le_one t)|

def unitIntegral13 (f g : UnitMaps13) := ∫ t in (0 : ℝ)..1, unitDifference13 f g t

private theorem differenceContinuous13 (f g : UnitMaps13) :
    Continuous (unitDifference13 f g) :=
  ((f.continuous.comp continuous_projIcc).sub (g.continuous.comp continuous_projIcc)).abs

theorem p836_l32 : MetricLaws unitIntegral13 := by
  refine ⟨fun _ _ => intervalIntegral.integral_nonneg zero_le_one (fun _ _ => abs_nonneg _),
    ?_, ?_, ?_⟩
  · intro f g
    constructor
    · intro h
      ext x
      by_contra hne
      have hx : 0 < unitDifference13 f g x.val := by
        rw [unitDifference13, projIcc_val]
        exact abs_pos.mpr (sub_ne_zero.mpr hne)
      have hp := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (show (0 : ℝ) < 1 by norm_num) (f := fun _ => 0) continuousOn_const
        (differenceContinuous13 f g).continuousOn (fun _ _ => abs_nonneg _)
        ⟨x.val, x.property, hx⟩
      rw [intervalIntegral.integral_zero] at hp
      exact hp.ne' h
    · rintro rfl
      simp [unitIntegral13, unitDifference13]
  · intro f g
    unfold unitIntegral13
    apply intervalIntegral.integral_congr
    intro t _
    exact abs_sub_comm _ _
  · intro f g z
    have hf := (differenceContinuous13 f z).intervalIntegrable (0 : ℝ) 1 (μ := volume)
    have hg := (differenceContinuous13 z g).intervalIntegrable (0 : ℝ) 1 (μ := volume)
    unfold unitIntegral13
    rw [← intervalIntegral.integral_add hf hg]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((differenceContinuous13 f g).intervalIntegrable _ _) (hf.add hg) ?_
    intro t _
    exact abs_sub_le _ _ _

abbrev IntegralAbsoluteDifferenceIsAMetric := p836_l32

theorem p836_l29 (f g : UnitMaps13) :
    IsGreatest (range fun t => |f t - g t|) (dist f g) ∧ unitIntegral13 f g ≤ dist f g := by
  have hle (t : Icc (0 : ℝ) 1) : |f t - g t| ≤ dist f g := by
    rw [← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist t
  constructor
  · have hne : (Set.univ : Set (Icc (0 : ℝ) 1)).Nonempty :=
      ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, mem_univ _⟩
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn hne
      (f.continuous.sub g.continuous).abs.continuousOn
    refine ⟨⟨x, le_antisymm (hle x) ?_⟩, ?_⟩
    · apply (ContinuousMap.dist_le (abs_nonneg _)).mpr
      intro y
      rw [Real.dist_eq]
      exact hx (mem_univ y)
    · rintro _ ⟨t, rfl⟩
      exact hle t
  · calc
      unitIntegral13 f g ≤ ∫ _t in (0 : ℝ)..1, dist f g :=
        intervalIntegral.integral_mono_on zero_le_one
          ((differenceContinuous13 f g).intervalIntegrable _ _) intervalIntegrable_const
          (fun t _ => hle (projIcc 0 1 zero_le_one t))
      _ = _ := by simp

abbrev IntegralDistanceBoundedByAttainedMaximum := p836_l29

def unitPowers13 (k : ℕ) : UnitMaps13 :=
  ⟨fun t => t.val ^ (k + 1), by fun_prop⟩

theorem note_298 :
    Tendsto (fun k => unitIntegral13 (unitPowers13 k) 0) atTop (𝓝 0) ∧
      ¬ Tendsto (fun k => unitPowers13 k ⟨1, right_mem_Icc.mpr zero_le_one⟩) atTop (𝓝 0) := by
  constructor
  · have h : Tendsto (fun k => unitFraction13 (k + 1)) atTop (𝓝 0) :=
      unitFraction13_tendsto.comp (tendsto_add_atTop_nat 1)
    apply h.congr'
    refine Eventually.of_forall fun k => ?_
    symm
    calc
      unitIntegral13 (unitPowers13 k) 0 = ∫ t in (0 : ℝ)..1, t ^ (k + 1) := by
        unfold unitIntegral13
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le zero_le_one]
        intro t ht
        rw [unitDifference13, projIcc_of_mem zero_le_one ht]
        change |t ^ (k + 1) - 0| = _
        rw [sub_zero, abs_of_nonneg (pow_nonneg ht.1 _)]
      _ = unitFraction13 (k + 1) := by
        rw [integral_pow]
        simp [unitFraction13]
  · intro h
    have hh : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
      simpa [unitPowers13] using h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hh)

abbrev PowerSequenceHasVanishingAreaButFixedEndpoint := note_298

theorem exercise_13_4_5 :
    ∃ u : ℕ → UnitMaps13, Tendsto (fun k => unitIntegral13 (u k) 0) atTop (𝓝 0) ∧
      ¬ ∀ x, Tendsto (fun k => u k x) atTop (𝓝 (0 : ℝ)) :=
  ⟨unitPowers13, note_298.1, fun h => note_298.2 (h _)⟩

abbrev IntegralLimitNeedNotBePointwise := exercise_13_4_5

private theorem integralUnique13 {u : ℕ → UnitMaps13} {f g : UnitMaps13}
    (hf : Tendsto (fun k => unitIntegral13 (u k) f) atTop (𝓝 0))
    (hg : Tendsto (fun k => unitIntegral13 (u k) g) atTop (𝓝 0)) : f = g := by
  have h : unitIntegral13 f g ≤ 0 + 0 := by
    refine ge_of_tendsto (hf.add hg) (Eventually.of_forall fun k => ?_)
    rw [p836_l32.2.2.1 (u k) f]
    exact p836_l32.2.2.2 f g (u k)
  exact (p836_l32.2.1 f g).mp (le_antisymm (by simpa using h) (p836_l32.1 f g))

theorem exercise_13_4_13_a {u : ℕ → UnitMaps13} {f : UnitMaps13}
    (hf : Tendsto u atTop (𝓝 f)) :
    Tendsto (fun k => unitIntegral13 (u k) f) atTop (𝓝 0) ∧
      ∀ g, Tendsto (fun k => unitIntegral13 (u k) g) atTop (𝓝 0) → f = g := by
  have hi := squeeze_zero (fun k => p836_l32.1 (u k) f)
    (fun k => (p836_l29 (u k) f).2) (tendsto_iff_dist_tendsto_zero.mp hf)
  exact ⟨hi, fun _ => integralUnique13 hi⟩

abbrev UniformConvergenceForcesSameIntegralLimit := @exercise_13_4_13_a

theorem exercise_13_4_13_b :
    (∃ u : ℕ → UnitMaps13, Tendsto (fun k => unitIntegral13 (u k) 0) atTop (𝓝 0) ∧
      ¬ ∃ f, Tendsto u atTop (𝓝 f)) ∧
    (∀ (u : ℕ → UnitMaps13) f g, Tendsto (fun k => unitIntegral13 (u k) f) atTop (𝓝 0) →
      Tendsto u atTop (𝓝 g) → f = g) := by
  refine ⟨⟨unitPowers13, note_298.1, ?_⟩, fun _ _ _ hf hg =>
    ((exercise_13_4_13_a hg).2 _ hf).symm⟩
  rintro ⟨f, hf⟩
  have he := (exercise_13_4_13_a hf).2 0 note_298.1
  rw [he] at hf
  exact note_298.2 (((continuousUniform13 _ _).mp hf).tendsto_at _)

abbrev IntegralLimitDoesNotImplyUniformConvergence := exercise_13_4_13_b

theorem note_302 :
    ∃ (d₁ d₂ : UnitMaps13 → UnitMaps13 → ℝ) (u : ℕ → UnitMaps13),
      MetricLaws d₁ ∧ MetricLaws d₂ ∧
      (∀ f g, d₁ f g ≤ 1 * d₂ f g ∧ 1 * d₁ f g ≤ d₂ f g) ∧
      Tendsto (fun k => d₁ (u k) 0) atTop (𝓝 0) ∧
      ¬ ∃ f, Tendsto (fun k => d₂ (u k) f) atTop (𝓝 0) := by
  obtain ⟨u, hu, hnu⟩ := exercise_13_4_13_b.1
  refine ⟨unitIntegral13, dist, u, p836_l32, p819_l09, fun f g => ?_, hu, ?_⟩
  · simpa only [one_mul, and_self] using (p836_l29 f g).2
  · rintro ⟨f, hf⟩
    exact hnu ⟨f, tendsto_iff_dist_tendsto_zero.mpr hf⟩

abbrev NeitherOneSidedMetricComparisonReverses := note_302

end Bruckner.ElementaryRealAnalysis.Chapter13
