import Laures.ABasicCourseInTopology.Chapter01.Metrics
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter01
open Filter Set Topology MeasureTheory
open scoped unitInterval

abbrev Paths := C(I, ℝ)

theorem exercise_1_1_8_sup (f g : Paths) :
    dist f g = ⨆ t : I, |f t - g t| := by
  simp [ContinuousMap.dist_eq_iSup, Real.dist_eq]
abbrev UniformPathDistance := exercise_1_1_8_sup

def realize₂ : Paths →L[ℝ] Lp ℝ 2 (volume : Measure I) := ContinuousMap.toLp 2 volume ℝ

def pathL2 (f g : Paths) : ℝ := √(∫ t : I, (f t - g t)^2)

private theorem realizes (f g : Paths) : pathL2 f g = dist (realize₂ f) (realize₂ g) := by
  rw [dist_eq_norm, ← map_sub, norm_eq_sqrt_real_inner, realize₂,
    MeasureTheory.ContinuousMap.inner_toLp]
  simp [pathL2, sq]

theorem exercise_1_1_8_integral : definition_1_1_1 pathL2 := by
  letI : (volume : Measure I).IsOpenPosMeasure := by
    constructor
    intro U hU hne
    obtain ⟨a,b,hab,hsub⟩ := hU.exists_Ioo_subset hne
    apply ne_of_gt
    apply lt_of_lt_of_le _ (measure_mono hsub)
    rw [unitInterval.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.mpr hab
  rw [show pathL2 = fun f g => dist (realize₂ f) (realize₂ g) from
    funext fun f => funext fun g => realizes f g]
  exact pulledMetric (f := realize₂) (ContinuousMap.toLp_injective volume)
abbrev IntegralPathDistance := exercise_1_1_8_integral

def continuousFor {X Y : Type*} (d : X → X → ℝ) (e : Y → Y → ℝ) (f : X → Y) : Prop :=
  ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ y, d y x < δ → e (f y) (f x) < ε

theorem exercise_1_1_8_a : continuousFor dist pathL2 id := by
  intro x ε hε
  simpa only [id_eq, realizes] using Metric.continuous_iff.mp realize₂.continuous x ε hε
abbrev UniformToIntegral := exercise_1_1_8_a

theorem exercise_1_1_8_c : continuousFor dist dist (fun f : Paths => f 0) := by
  intro f ε hε
  exact ⟨ε, hε, fun g hg => lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := g) (g := f) 0) hg⟩
abbrev UniformEvaluation := exercise_1_1_8_c

private def peak (n : ℕ) : Paths := ⟨fun t => (1 - t.val)^n, by fun_prop⟩

private theorem peak_limit : Tendsto (fun n => pathL2 (peak n) 0) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => ∫ t : I, (peak n t)^2) atTop (𝓝 (∫ _ : I, (0 : ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · exact fun n => ((peak n).continuous.pow 2).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      apply ae_of_all
      intro t
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (pow_nonneg (sub_nonneg.mpr t.property.2) n)
        (pow_le_one₀ (sub_nonneg.mpr t.property.2) (sub_le_self _ t.property.1))
    · have ha : ∀ᵐ t : I, t ≠ 0 := by
        rw [ae_iff]
        simp
      filter_upwards [ha] with t hne
      have hp : 0 < t.val := lt_of_le_of_ne t.property.1 (fun h => hne (Subtype.ext h.symm))
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr t.property.2)
        (sub_lt_self (1 : ℝ) hp)
      simpa [peak] using h.pow 2
  simpa [pathL2] using ht.sqrt

theorem exercise_1_1_8_d : ¬ continuousFor pathL2 dist (fun f : Paths => f 0) := by
  intro h
  obtain ⟨δ, hδ, he⟩ := h 0 1 one_pos
  obtain ⟨n,hn⟩ := (peak_limit.eventually (gt_mem_nhds hδ)).exists
  have hlt := he (peak n) hn
  norm_num [peak, Real.dist_eq] at hlt
abbrev IntegralEvaluationFails := exercise_1_1_8_d

theorem exercise_1_1_8_b : ¬ continuousFor pathL2 dist id := by
  intro h
  apply exercise_1_1_8_d
  intro f ε hε
  obtain ⟨δ, hδ, hd⟩ := h f ε hε
  exact ⟨δ, hδ, fun g hg =>
    lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := g) (g := f) 0) (hd g hg)⟩
abbrev IntegralToUniformFails := exercise_1_1_8_b

end Laures.ABasicCourseInTopology.Chapter01
