import Vasudeva.MetricSpaces.Chapter06.FiniteTopology
import Mathlib.Topology.UniformSpace.Pi

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter06
open Chapter01 Set Filter Metric Topology
open scoped Uniformity

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)]

def UnitDiameters (X : ℕ → Type*) [∀ i, MetricSpace (X i)] :=
  ∀ i (a b : X i), dist a b ≤ 1

def equation_6_1 (x y : ∀ i, X i) :=
  weighted geometric (fun i (a b : ∀ j, X j) => dist (a i) (b i)) x y
abbrev GeometricProductDistance := @equation_6_1

variable [∀ i, Nonempty (X i)] (bounded : UnitDiameters X)

include bounded in
lemma coordinateFamily : Components geometric
    (fun i (x y : ∀ j, X j) => dist (x i) (y i)) := by
  refine ⟨fun i => by unfold geometric; positivity, geometricSummable, fun i => ?_,
    fun i x y => bounded i (x i) (y i), fun x y same =>
      funext fun i => dist_eq_zero.mp (same i)⟩
  exact ⟨inferInstance, fun _ _ => dist_nonneg, fun _ => dist_self _,
    fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩

include bounded in
theorem p215_l37 (x y : ∀ i, X i) :
    (∀ i, geometric i * dist (x i) (y i) ≤ geometric i) ∧
      Summable (fun i => geometric i * dist (x i) (y i)) :=
  ⟨(coordinateFamily bounded).bound x y, (coordinateFamily bounded).summable x y⟩
abbrev SummableProductDistanceTerms := @p215_l37

include bounded in
theorem proposition_6_3_1 : definition_1_2_1 (equation_6_1 (X := X)) :=
  (coordinateFamily bounded).metric
abbrev GeometricProductMetricLaws := @proposition_6_3_1

include bounded in
theorem p216_l04 (x y z : ∀ i, X i) (k : ℕ) :
    ∑ i ∈ Finset.range k, geometric i * dist (x i) (z i) ≤
      equation_6_1 x y + equation_6_1 y z :=
  ((coordinateFamily bounded).summable x z).sum_le_tsum _
    (fun i _ => (coordinateFamily bounded).nonnegative x z i) |>.trans
    ((proposition_6_3_1 bounded).triangle x y z)
abbrev FiniteHeadTriangleBound := @p216_l04

-- Retain the product uniformity definitionally. Its entourages control the
-- series by domination, while each positive summand controls a projection.
def productMetric : MetricSpace (∀ i, X i) :=
  (proposition_6_3_1 bounded).space.replaceUniformity (by
    let productFilter := 𝓤 (∀ i, X i)
    have project (i : ℕ) : Tendsto
        (fun pair : (∀ j, X j) × (∀ j, X j) => (pair.1 i, pair.2 i))
          productFilter (𝓤 (X i)) := Pi.uniformContinuous_proj X i
    have decompose : productFilter = ⨅ i, Filter.comap
        (fun pair : (∀ j, X j) × (∀ j, X j) => (pair.1 i, pair.2 i)) (𝓤 (X i)) :=
      Pi.uniformity X
    letI seriesMetric := (proposition_6_3_1 bounded).space
    letI : UniformSpace (∀ i, X i) := seriesMetric.toUniformSpace
    change productFilter = 𝓤 (∀ i, X i)
    apply le_antisymm
    · suffices Tendsto id productFilter (𝓤 (∀ i, X i)) from tendsto_id'.mp this
      apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
      let terms := fun (pair : (∀ j, X j) × (∀ j, X j)) (i : ℕ) =>
        geometric i * dist (pair.1 i) (pair.2 i)
      have tends (i : ℕ) : Tendsto (fun pair => terms pair i) productFilter (𝓝 0) := by
        simpa [terms] using
          (tendsto_uniformity_iff_dist_tendsto_zero.mp (project i)).const_mul (geometric i)
      have limit := tendsto_tsum_of_dominated_convergence
        (f := terms) (g := fun _ => 0) geometricSummable tends
        (Eventually.of_forall fun pair i => by
          unfold terms
          rw [Real.norm_eq_abs, abs_of_nonneg ((coordinateFamily bounded).nonnegative pair.1 pair.2 i)]
          exact (coordinateFamily bounded).bound pair.1 pair.2 i)
      rw [tsum_zero] at limit
      exact limit
    · rw [decompose]
      refine le_iInf fun i => Filter.map_le_iff_le_comap.mp ?_
      change Tendsto (fun pair : (∀ j, X j) × (∀ j, X j) => (pair.1 i, pair.2 i))
        (𝓤 (∀ j, X j)) (𝓤 (X i))
      change UniformContinuous (fun x : ∀ j, X j => x i)
      apply Metric.uniformContinuous_iff.mpr
      intro ε positive
      have weight := (coordinateFamily bounded).positive i
      exact ⟨geometric i * ε, mul_pos weight positive, fun {x y} near =>
        lt_of_mul_lt_mul_left (((coordinateFamily bounded).component_le x y i).trans_lt near)
          weight.le⟩)

theorem p216_l32 (x : ∀ i, X i) (r : ℝ) :
    letI := productMetric bounded
    ball x r = {y | equation_6_1 x y < r} := by
  letI := productMetric bounded
  ext y
  rw [mem_ball, dist_comm] <;> rfl
abbrev SeriesBallFormula := @p216_l32

include bounded in
theorem p216_l50 (x y : ∀ i, X i) (i : ℕ) :
    dist (y i) (x i) ≤ 2 ^ (i+1) * equation_6_1 y x := by
  have term : geometric i * dist (y i) (x i) ≤ equation_6_1 y x :=
    (coordinateFamily bounded).component_le y x i
  rw [geometric, one_div, inv_pow, inv_mul_le_iff₀ (by positivity)] at term
  exact term
abbrev ProjectionDistanceBound := @p216_l50

theorem p216_l41 (x : ∀ i, X i) {r : ℝ} (positive : 0 < r) (small : 2*r ≤ 1) :
    letI := productMetric bounded
    ∃ m : ℕ, 0 < m ∧ r ≤ geometric (m-1) ∧
      (∀ i ≥ m, ∀ y : X i, geometric i * dist y (x i) < r) ∧
      ball x r ⊆ (Iio m).pi (fun i => ball (x i) (2 ^ (i+1) * r)) := by
  classical
  letI := productMetric bounded
  have existsSmall : ∃ i, geometric i < r :=
    (geometricSummable.tendsto_atTop_zero.eventually (gt_mem_nhds positive)).exists
  let m := Nat.find existsSmall
  have first : geometric m < r := Nat.find_spec existsSmall
  have nonzero : 0 < m := by
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero, geometric] at first
    norm_num at first
    linarith
  refine ⟨m, nonzero, not_lt.mp (Nat.find_min existsSmall (show m-1 < m by omega)),
    fun i later y => ?_, fun y near i _ => ?_⟩
  · have decrease : geometric i ≤ geometric m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ later)
    exact (mul_le_of_le_one_right ((coordinateFamily bounded).positive i).le
      (bounded i y (x i))).trans_lt (decrease.trans_lt first)
  · exact (p216_l50 bounded x y i).trans_lt
      (mul_lt_mul_of_pos_left (mem_ball.mp near) (by positivity))
abbrev LastConstrainedCoordinate := @p216_l41

theorem p218_l42 (base : ∀ i, X i) (j : ℕ) (a b : X j) :
    equation_6_1 (Function.update base j a) (Function.update base j b) =
      geometric j * dist a b := by
  unfold equation_6_1 weighted
  rw [tsum_eq_single j]
  · simp
  · intro i different
    simp [Function.update_of_ne different]
abbrev SingleCoordinateScaling := @p218_l42

end Vasudeva.MetricSpaces.Chapter06
