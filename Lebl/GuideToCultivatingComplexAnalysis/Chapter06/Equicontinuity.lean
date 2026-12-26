import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Equicontinuity

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06

variable {ι X : Type*} [MetricSpace X] {F : ι → X → ℂ}

abbrev definition_6_1_3 (F : ι → X → ℂ) (x : X) := EquicontinuousAt F x
abbrev CommonModulusAt := @definition_6_1_3
abbrev p150_l11 (F : ι → X → ℂ) := Equicontinuous F
abbrev Equicontinuity := @p150_l11
abbrev p150_l12 (F : ι → X → ℂ) := UniformEquicontinuous F
abbrev GlobalModulus := @p150_l12

theorem p150_l07 (x : X) : CommonModulusAt F x ↔
    ∀ ε > 0, ∃ δ > 0, ∀ y, dist x y < δ → ∀ i, ‖F i x-F i y‖ < ε := by
  simp only [CommonModulusAt,definition_6_1_3,Metric.equicontinuousAt_iff,
    dist_comm x,dist_eq_norm (F _ _)]
abbrev CommonRadiusTest := @p150_l07

/-- In the uniform condition one radius works for all base points and
all members of the family. The range metric is the complex modulus. -/
theorem p150_l13 : GlobalModulus F ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x y, dist x y < δ → ∀ i, ‖F i x-F i y‖ < ε := by
  unfold GlobalModulus p150_l12
  rw [Metric.uniformEquicontinuous_iff]
  simp only [dist_eq_norm (F _ _)]
abbrev UniformRadiusTest := @p150_l13

open Filter

/-- Lebl's proof of Proposition 6.1.4 by contraposition. Choose
closer and closer pairs whose images remain a fixed distance apart.
A convergent subsequence of the first points forces the corresponding
second points to approach the same limit. -/
theorem proposition_6_1_4 {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    [CompactSpace Y] {G : ι → Y → Z} (h : Equicontinuous G) :
    UniformEquicontinuous G := by
  rw [Metric.uniformEquicontinuous_iff]
  by_contra! failure
  obtain ⟨ε, pos, separated⟩ := failure
  choose x y close i apart using fun k : ℕ =>
    separated (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨p, _, σ, inc, limit⟩ := isCompact_univ.tendsto_subseq
    (x := x) (fun _ => Set.mem_univ _)
  obtain ⟨δ, radius, small⟩ := Metric.equicontinuousAt_iff.mp (h p) (ε / 2) (half_pos pos)
  have shrink := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp inc.tendsto_atTop
  obtain ⟨k, first, short⟩ := ((Metric.tendsto_nhds.mp limit (δ / 2) (half_pos radius)).and
    (shrink.eventually (gt_mem_nhds (half_pos radius)))).exists
  have second : dist (y (σ k)) p < δ := by
    apply (dist_triangle_left _ _ (x (σ k))).trans_lt
    exact (add_lt_add ((close _).trans short) first).trans_eq (add_halves δ)
  have left := small _ (first.trans (half_lt_self radius)) (i (σ k))
  have right := small _ second (i (σ k))
  refine (apart (σ k)).not_gt ?_
  exact (dist_triangle_left _ _ (G (i (σ k)) p)).trans_lt
    ((add_lt_add left right).trans_eq (add_halves ε))

abbrev CompactEquicontinuity := @proposition_6_1_4

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06
