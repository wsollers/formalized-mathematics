import Laures.ABasicCourseInTopology.Chapter01.Metrics

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter01
open Set Topology

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev Disk := {x : E2 // ‖x‖ ≤ 1}

def radial (x y : E2) : Prop := y = 0 ∨ ∃ c : ℝ, x = c • y

private theorem radial_symm {x y : E2} (h : radial x y) : radial y x := by
  rcases h with rfl | ⟨c, rfl⟩
  · exact .inr ⟨0, (zero_smul _ _).symm⟩
  by_cases hc : c = 0
  · exact .inl (by simp [hc])
  exact .inr ⟨c⁻¹, (inv_smul_smul₀ hc y).symm⟩

private theorem radial_trans {x y z : E2} (hy : y ≠ 0) (h : radial x y)
    (k : radial y z) : radial x z := by
  obtain ⟨a, rfl⟩ := h.resolve_left hy
  rcases k with hz | ⟨b, rfl⟩
  · exact .inl hz
  exact .inr ⟨a*b, (mul_smul a b z).symm⟩

open Classical in
def rail (x y : E2) : ℝ := if radial x y then ‖x - y‖ else ‖x‖ + ‖y‖

private theorem rail_comm (x y : E2) : rail x y = rail y x := by
  classical
  have eq : radial x y ↔ radial y x := ⟨radial_symm, radial_symm⟩
  simp only [rail, eq, norm_sub_rev x y, add_comm ‖x‖ ‖y‖]

private theorem rail_ge (x y : E2) : ‖x - y‖ ≤ rail x y := by
  unfold rail; split
  · exact le_rfl
  · exact norm_sub_le _ _

private theorem rail_triangle (x y z : E2) : rail x z ≤ rail x y + rail y z := by
  classical
  by_cases h : radial x z
  · rw [rail, if_pos h]
    exact (norm_sub_le_norm_sub_add_norm_sub x y z).trans (add_le_add (rail_ge x y) (rail_ge y z))
  rw [rail, if_neg h]
  by_cases hy : y = 0
  · subst y
    simpa using add_le_add (rail_ge x 0) (rail_ge 0 z)
  by_cases k : radial x y
  · have hn : ¬ radial y z := fun l => h (radial_trans hy k l)
    rw [show rail y z = ‖y‖ + ‖z‖ by simp [rail, hn]]
    linarith [norm_sub_norm_le x y, rail_ge x y]
  rw [show rail x y = ‖x‖ + ‖y‖ by simp [rail, k]]
  linarith [norm_sub_norm_le z y, rail_ge z y, rail_comm z y]

theorem exercise_1_1_4_metric : definition_1_1_1 (fun x y : Disk => rail x.val y.val) := by
  classical
  refine ⟨fun x y => (norm_nonneg _).trans (rail_ge _ _), fun x y => ⟨?_, ?_⟩,
    fun x y => rail_comm _ _, fun x y z => rail_triangle _ _ _⟩
  · intro h
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm ((rail_ge _ _).trans h.le) (norm_nonneg _))))
  · rintro rfl
    have h : radial x.val x.val := .inr ⟨1, (one_smul _ _).symm⟩
    simp [rail, h]
abbrev RailwayMetric := exercise_1_1_4_metric

-- The distance is 2, not 1, because of Errata Laures-001.
theorem exercise_1_1_4_circle_corrected (x y : E2) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hne : x ≠ y) : rail x y = 2 := by
  classical
  unfold rail
  split
  next h =>
    obtain ⟨a, ha⟩ := h.resolve_left (by rintro rfl; simp at hy)
    rw [ha, norm_smul, Real.norm_eq_abs, hy, mul_one] at hx
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hx with hp | hn
    · exact (hne (by simpa [hp] using ha)).elim
    rw [ha, hn, neg_one_smul, sub_eq_add_neg, ← neg_add, norm_neg,
      ← two_smul ℝ, norm_smul, hy]
    norm_num
  next => rw [hx, hy]; norm_num
abbrev DoubleDiscreteCircle := @exercise_1_1_4_circle_corrected

def east : E2 := !₂[1, 0]

private theorem east_norm : ‖east‖ = 1 := by
  norm_num [east, EuclideanSpace.norm_eq, Fin.sum_univ_two]

theorem exercise_1_1_4_circle_counterexample :
    ∃ x y : E2, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ rail x y ≠ zeroOne x y := by
  classical
  have h : east ≠ -east := by
    intro he
    have := congrArg (fun v : E2 => v 0) he
    norm_num [east] at this
  have h' : ‖-east‖ = 1 := by rw [norm_neg, east_norm]
  exact ⟨east, -east, east_norm, h', by
    rw [exercise_1_1_4_circle_corrected _ _ east_norm h' h]
    norm_num [zeroOne, h]⟩
abbrev RailwayNotUnitDiscrete := exercise_1_1_4_circle_counterexample

abbrev Rim := {x : Disk // ‖x.val‖ = 1}

private abbrev railwayTopology :=
  (metricOf exercise_1_1_4_metric).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private theorem separatedSubsetDiscrete {X : Type*} [MetricSpace X] (P : X → Prop)
    (separated : ∀ x y, P x → P y → x ≠ y → dist x y = 2) :
    DiscreteTopology (Subtype P) := by
  refine discreteTopology_iff_forall_isOpen.mpr fun S =>
    Metric.isOpen_iff.mpr fun x hx => ⟨1,one_pos,fun y hy => ?_⟩
  by_cases h : y = x
  · exact h.symm ▸ hx
  change dist y.val x.val < 1 at hy
  rw [separated _ _ y.property x.property (fun he => h (Subtype.ext he))] at hy
  norm_num at hy

theorem exercise_1_1_4_circle_topology :
    letI := railwayTopology
    DiscreteTopology Rim :=
  @separatedSubsetDiscrete Disk (metricOf exercise_1_1_4_metric) (fun x => ‖x.val‖ = 1)
    fun x y hx hy h => exercise_1_1_4_circle_corrected _ _ hx hy (fun he => h (Subtype.ext he))
abbrev RailwayCircleIsDiscrete := exercise_1_1_4_circle_topology

def center : Disk := ⟨0, by simp⟩
def halfway : Disk := ⟨(1/2 : ℝ) • east, by rw [norm_smul, east_norm]; norm_num⟩

private theorem railwayNeighborhood (x : Disk) (U : Set Disk) :
    letI := railwayTopology
    U ∈ 𝓝 x ↔ ∃ r > (0 : ℝ), {y : Disk | rail y.val x.val < r} ⊆ U :=
  @Metric.mem_nhds_iff Disk (metricOf exercise_1_1_4_metric).toPseudoMetricSpace x U

theorem exercise_1_1_4_origin (U : Set Disk) :
    letI := railwayTopology
    U ∈ 𝓝 center ↔ ∃ r > (0 : ℝ), {y : Disk | ‖y.val‖ < r} ⊆ U := by
  letI := railwayTopology
  simpa [center, rail, radial] using railwayNeighborhood center U
abbrev RailwayAtCentre := exercise_1_1_4_origin

theorem exercise_1_1_4_half (U : Set Disk) :
    letI := railwayTopology
    U ∈ 𝓝 halfway ↔ ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧
      {y : Disk | radial y.val halfway.val ∧ ‖y.val - halfway.val‖ < r} ⊆ U := by
  letI := railwayTopology
  rw [railwayNeighborhood]
  have hv : ‖halfway.val‖ = (1/2 : ℝ) := by
    change ‖(1/2 : ℝ) • east‖ = _
    rw [norm_smul, east_norm]; norm_num
  constructor
  · rintro ⟨r, hr, h⟩
    refine ⟨min r (1/2), by positivity, min_le_right _ _, ?_⟩
    rintro y ⟨hy, hd⟩
    apply h
    change rail y.val halfway.val < r
    rw [rail, if_pos hy]
    exact (lt_min_iff.mp hd).1
  · rintro ⟨r, hr, hr', h⟩
    refine ⟨r, hr, fun y hy => h ?_⟩
    change rail y.val halfway.val < r at hy
    unfold rail at hy
    split at hy
    next hrad => exact ⟨hrad, hy⟩
    next => linarith [norm_nonneg y.val]
abbrev RailwayAtHalfway := exercise_1_1_4_half

end Laures.ABasicCourseInTopology.Chapter01
