import Bruckner.ElementaryRealAnalysis.Chapter13.MetricConvergenceHilbert
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Sequences

/-! Exercises 13.12.7–8. Coordinate `i` has bound `1 / (i + 1)`.
The displayed “unit sphere” is the closed unit ball in the sup metric. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter
open scoped Topology

theorem note_358 (a : ℕ → HilbertCube13) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∃ t : ℝ,
      Tendsto (fun k => (a (φ k)).val i) atTop (𝓝 t) := by
  let B (i : ℕ) := Icc (-unitFraction13 i) (unitFraction13 i)
  let v (k i : ℕ) := (a k).val i
  have hc : IsCompact {x : ℕ → ℝ | ∀ i, x i ∈ B i} :=
    isCompact_pi_infinite (s := B) (fun _ => isCompact_Icc)
  have hv (k : ℕ) : v k ∈ {x : ℕ → ℝ | ∀ i, x i ∈ B i} :=
    fun i => abs_le.mp ((a k).property i)
  obtain ⟨x, _, φ, hφ, hlim⟩ := hc.tendsto_subseq hv
  exact ⟨φ, hφ, fun i => ⟨x i, tendsto_pi_nhds.mp hlim i⟩⟩

abbrev HilbertCubeSubsequenceWithAllCoordinateLimits := note_358

theorem exercise_13_12_7 : IsCompact (HilbertCube13 : Set (lp (fun _ : ℕ => ℝ) 2)) := by
  apply isCompact_iff_isCompact_univ.mpr
  apply isCompact_iff_isSeqCompact.mpr
  intro a _
  obtain ⟨φ, hφ, hcoord⟩ := note_358 a
  obtain ⟨x, hx⟩ := (exercise_13_4_4 (a ∘ φ)).mpr hcoord
  exact ⟨x, mem_univ x, φ, hφ, hx⟩

abbrev HilbertCubeIsCompactInSquareSummableSequences := exercise_13_12_7

/- Uniform continuity of joint evaluation on a compact family forbids
ramps from 0 to 1 on arbitrarily short intervals. -/
theorem exercise_13_12_8_nondegenerate {a b : ℝ} (hab : a < b) :
    ¬ IsCompact {f : C(Icc a b, ℝ) | ∀ x, |f x| ≤ 1} := by
  intro hc
  let ev : C(Icc a b, ℝ) × Icc a b → ℝ := fun p => p.1 p.2
  have he : Continuous ev := continuous_eval
  have hu := (hc.prod (isCompact_univ (X := Icc a b))).uniformContinuousOn_of_continuous
    he.continuousOn
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hu 1 zero_lt_one
  obtain ⟨t, hat, ht⟩ := exists_between (lt_min hab (lt_add_of_pos_right a hδ))
  have htb := (lt_min_iff.mp ht).1
  have htδ := (lt_min_iff.mp ht).2
  let x : Icc a b := ⟨a, le_rfl, hab.le⟩
  let y : Icc a b := ⟨t, hat.le, htb.le⟩
  have hxy : dist y x < δ := by
    change dist t a < δ
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hat)]
    linarith
  let f : C(Icc a b, ℝ) :=
    ⟨fun z => min 1 (((z : ℝ) - a) / (t - a)),
      continuous_const.min ((continuous_subtype_val.sub continuous_const).div_const _)⟩
  have hf (z : Icc a b) : |f z| ≤ 1 := by
    have hp : 0 ≤ ((z : ℝ) - a) / (t - a) :=
      div_nonneg (sub_nonneg.mpr z.property.1) (sub_nonneg.mpr hat.le)
    change |min 1 (((z : ℝ) - a) / (t - a))| ≤ 1
    rw [abs_of_nonneg (le_min zero_le_one hp)]
    exact min_le_left _ _
  have hx : f x = 0 := by simp [f, x, min_eq_right (zero_le_one : (0 : ℝ) ≤ 1)]
  have hy : f y = 1 := by simp [f, y, div_self (sub_pos.mpr hat).ne']
  have h := hd (f, y) ⟨hf, mem_univ y⟩ (f, x) ⟨hf, mem_univ x⟩
    (by simpa only [dist_prod_same_left] using hxy)
  change dist (f y) (f x) < 1 at h
  norm_num [hy, hx, Real.dist_eq] at h

abbrev ContinuousIntervalUnitBallNoncompactOnPositiveLength := @exercise_13_12_8_nondegenerate

theorem exercise_13_12_8_counterexample (a : ℝ) :
    IsCompact {f : C(Icc a a, ℝ) | ∀ x, |f x| ≤ 1} := by
  have he : {f : C(Icc a a, ℝ) | ∀ x, |f x| ≤ 1} =
      ContinuousMap.const (Icc a a) '' Icc (-1 : ℝ) 1 := by
    ext f
    constructor
    · intro hf
      let x : Icc a a := ⟨a, le_rfl, le_rfl⟩
      refine ⟨f x, abs_le.mp (hf x), ?_⟩
      apply ContinuousMap.ext
      intro y
      have heq : x = y := Subtype.ext (le_antisymm y.property.1 y.property.2)
      exact congrArg f heq
    · rintro ⟨c, hc, rfl⟩ x
      exact abs_le.mpr hc
  rw [he]
  exact isCompact_Icc.image ContinuousMap.continuous_const'

abbrev SingletonIntervalUnitBallIsCompact := exercise_13_12_8_counterexample

end Bruckner.ElementaryRealAnalysis.Chapter13
