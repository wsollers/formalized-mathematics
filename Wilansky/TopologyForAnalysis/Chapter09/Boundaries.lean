import Wilansky.TopologyForAnalysis.Chapter09.Cauchy
import Wilansky.TopologyForAnalysis.Chapter07.TotalBoundedness
import Wilansky.TopologyForAnalysis.Chapter02.NaturalSpaces
import Mathlib.Topology.Instances.ENNReal.Lemmas

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Filter Topology Chapter02 Chapter03

abbrev SymmetricInterval := Ioo (-1 : ℝ) 1

private theorem denominatorPositive (point : SymmetricInterval) :
    0 < 1 - |point.val| := sub_pos.mpr (abs_lt.mpr point.property)

def example_9_1_1_chart : SymmetricInterval ≃ₜ ℝ where
  toFun point := point.val / (1 - |point.val|)
  invFun x := ⟨x / (1 + |x|), by
    apply abs_lt.mp
    rw [abs_div, abs_of_pos (show 0 < 1 + |x| by positivity), div_lt_iff₀ (by positivity)]
    linarith⟩
  left_inv point := by
    apply Subtype.ext
    dsimp
    have positive := denominatorPositive point
    rw [abs_div, abs_of_pos positive,
      show 1 + |point.val| / (1 - |point.val|) = 1 / (1 - |point.val|) by field_simp; ring]
    field_simp
  right_inv x := by
    have positive : 0 < 1 + |x| := by positivity
    dsimp
    rw [abs_div, abs_of_pos positive,
      show 1 - |x| / (1 + |x|) = 1 / (1 + |x|) by field_simp; ring]
    field_simp
  continuous_toFun := continuous_subtype_val.div
    (continuous_const.sub continuous_subtype_val.abs) fun point => (denominatorPositive point).ne'
  continuous_invFun := by
    have identity : Continuous (id : ℝ → ℝ) := continuous_id
    exact (identity.div ((continuous_const (y := (1 : ℝ))).add identity.abs)
      (fun x => (show 0 < 1 + |x| by positivity).ne')).subtype_mk _
abbrev IntervalEscapeChart := example_9_1_1_chart

def cut (n : ℕ) : ℝ := (n + 1 : ℝ) / (n + 2)
def strip (n : ℕ) := {point : SymmetricInterval | cut n < point.val}

private theorem cutBounds (n : ℕ) : 0 < cut n ∧ cut n < 1 :=
  ⟨by unfold cut; positivity, (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 2)).mpr (by linarith)⟩

-- The list starts at 1 because of Errata Wilansky-050.
theorem example_9_1_1_image (n : ℕ) :
    IntervalEscapeChart '' strip n = Ioi (n + 1 : ℝ) := by
  ext y
  obtain ⟨point, rfl⟩ := IntervalEscapeChart.surjective y
  have chartValue : IntervalEscapeChart point = point.val / (1 - |point.val|) := rfl
  rw [IntervalEscapeChart.injective.mem_set_image, strip, mem_setOf_eq, mem_Ioi,
    chartValue, lt_div_iff₀ (denominatorPositive point)]
  by_cases positive : 0 ≤ point.val
  · rw [abs_of_nonneg positive, cut, div_lt_iff₀ (by positivity)]
    constructor <;> intro inequality <;> nlinarith
  · exact iff_of_false (not_lt_of_ge ((le_of_not_ge positive).trans (cutBounds n).1.le))
      (not_lt_of_ge ((le_of_not_ge positive).trans (mul_nonneg (by positivity)
        (denominatorPositive point).le)))
abbrev StripImageIsUpperRay := example_9_1_1_image

-- The index is shifted by one because of Errata Wilansky-049.
theorem example_9_1_1_diameter (n : ℕ) :
    Metric.ediam (strip n) = ENNReal.ofReal (1 / (n + 2 : ℝ)) := by
  have inclusion : Isometry ((↑) : SymmetricInterval → ℝ) := isometry_iff_dist_eq.mpr fun _ _ => rfl
  have projects : Subtype.val '' strip n = Ioo (cut n) 1 := by
    ext x
    constructor
    · rintro ⟨point, selected, rfl⟩
      exact ⟨selected, point.property.2⟩
    · rintro ⟨above, below⟩
      exact ⟨⟨x, by linarith [(cutBounds n).1], below⟩, above, rfl⟩
  rw [← inclusion.ediam_image, projects, Real.ediam_Ioo]
  congr 1
  unfold cut
  field_simp
  ring
abbrev CorrectStripDiameter := example_9_1_1_diameter

theorem example_9_1_1_diameter_counterexample : Metric.ediam (strip 0) ≠ ENNReal.ofReal 1 := by
  rw [example_9_1_1_diameter]
  exact ne_of_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
abbrev FirstStripShorterThanClaimed := example_9_1_1_diameter_counterexample

theorem example_9_1_1_image_counterexample :
    IntervalEscapeChart '' strip 0 ∉ range (fun n : ℕ => Ioi (n + 2 : ℝ)) := by
  rw [example_9_1_1_image]
  rintro ⟨n, equal⟩
  change Ioi (n + 2 : ℝ) = Ioi (↑(0 : ℕ) + 1 : ℝ) at equal
  have belongs : (3 / 2 : ℝ) ∈ Ioi (n + 2 : ℝ) := by rw [equal]; norm_num
  exact absurd (show (n + 2 : ℝ) < 3 / 2 from belongs) (by linarith [Nat.cast_nonneg (α := ℝ) n])
abbrev MissingInitialUpperRay := example_9_1_1_image_counterexample

theorem example_9_1_1_base : IsFilterBase (range strip) := by
  have test (n : ℕ) (point : SymmetricInterval) :
      point ∈ strip n ↔ (n + 1 : ℝ) < IntervalEscapeChart point := by
    rw [← IntervalEscapeChart.injective.mem_set_image, example_9_1_1_image]
    rfl
  refine ⟨range_nonempty _, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    obtain ⟨point, equal⟩ := IntervalEscapeChart.surjective (n + 2 : ℝ)
    exact ⟨point, (test n point).mpr (by linarith)⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    refine ⟨_, mem_range_self (m + n), fun point inside => ?_⟩
    have beyond := (test (m + n) point).mp inside
    rw [Nat.cast_add] at beyond
    exact ⟨(test m point).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]),
      (test n point).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])⟩
abbrev EndpointStripBase := example_9_1_1_base

theorem example_9_1_1_cauchy : CauchyBase example_9_1_1_base := by
  intro ε positive
  obtain ⟨n, small⟩ := exists_nat_one_div_lt positive
  refine ⟨_, mem_range_self n, ?_⟩
  rw [example_9_1_1_diameter]
  exact ENNReal.ofReal_le_ofReal ((one_div_le_one_div_of_le (by positivity)
    (by linarith : (n : ℝ) + 1 ≤ n + 2)).trans small.le)
abbrev EndpointStripsCauchy := example_9_1_1_cauchy

theorem example_9_1_1_unbounded (n : ℕ) :
    Metric.ediam (IntervalEscapeChart '' strip n) = ⊤ := by
  rw [example_9_1_1_image]
  by_contra finite
  let radius := Metric.diam (Ioi (n + 1 : ℝ))
  have nonnegative : 0 ≤ radius := Metric.diam_nonneg
  have bound := Metric.dist_le_diam_of_mem' finite
    (show (n + 2 : ℝ) ∈ Ioi (n + 1 : ℝ) from by simp)
    (show (n + 3 : ℝ) + radius ∈ Ioi (n + 1 : ℝ) from by rw [mem_Ioi]; linarith)
  rw [Real.dist_eq] at bound
  change |(n + 2 : ℝ) - (n + 3 + radius)| ≤ radius at bound
  linarith [(abs_le.mp bound).1]
abbrev UpperRaysInfiniteDiameter := example_9_1_1_unbounded

theorem example_9_1_1_failure :
    ¬ CauchyBase (problem_3_2_5_a IntervalEscapeChart example_9_1_1_base) := by
  intro small
  obtain ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, bound⟩ := small 1 zero_lt_one
  rw [example_9_1_1_unbounded] at bound
  exact ENNReal.ofReal_ne_top (top_unique bound)
abbrev HomeomorphismCanDestroyCauchyProperty := example_9_1_1_failure

theorem example_9_1_1_no_cluster (point : SymmetricInterval) :
    ¬ ClusterPt point (BaseFilter example_9_1_1_base) := by
  intro cluster
  have limit := lemma_9_1_1 example_9_1_1_base example_9_1_1_cauchy cluster
  apply example_9_1_1_failure
  apply theorem_9_1_1 (problem_3_2_5_a IntervalEscapeChart example_9_1_1_base)
    (x := IntervalEscapeChart point)
  unfold BaseLimit p052_l53
  rw [imageBaseFilter IntervalEscapeChart example_9_1_1_base]
  exact (IntervalEscapeChart.continuous.tendsto point).mono_left limit
abbrev EndpointStripsHaveNoCluster := example_9_1_1_no_cluster

theorem p188_l50 : ¬ CompleteSpace SymmetricInterval := by
  intro complete
  obtain ⟨x, limit⟩ := complete.complete
    ((problem_9_1_1_generated example_9_1_1_base).mp example_9_1_1_cauchy)
  letI := baseProper example_9_1_1_base
  exact example_9_1_1_no_cluster x (neBot_of_le (le_inf limit le_rfl))
abbrev OpenIntervalIncomplete := p188_l50

theorem p190_l14 :
    TotallyBounded (univ : Set SymmetricInterval) ∧ ¬ TotallyBounded (univ : Set ℝ) ∧
    CompleteSpace ℝ ∧ ¬ CompleteSpace SymmetricInterval := by
  refine ⟨(totallyBounded_image_iff isUniformEmbedding_subtype_val.isUniformInducing).mp ?_,
    Chapter07.problem_7_2_2, inferInstance, p188_l50⟩
  rw [image_univ, Subtype.range_coe]
  exact totallyBounded_Ioo _ _
abbrev HomeomorphicSpacesOppositeBoundednessAndCompleteness := p190_l14

theorem problem_9_1_101 : LocallyCompactSpace SymmetricInterval ∧ ¬ CompleteSpace SymmetricInterval :=
  ⟨isOpen_Ioo.locallyCompactSpace, p188_l50⟩
abbrev LocalCompactnessWithoutCompleteness := problem_9_1_101

end Wilansky.TopologyForAnalysis.Chapter09
