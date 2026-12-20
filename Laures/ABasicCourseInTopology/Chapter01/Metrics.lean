import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter01
open Set Topology

variable {X Y : Type*}

/-- Keep the distance explicit to compare several metrics on one carrier. -/
def definition_1_1_1 (d : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
  (∀ x y, d x y = d y x) ∧ ∀ x y z, d x z ≤ d x y + d y z
abbrev MetricLaws := @definition_1_1_1

def metricOf {d : X → X → ℝ} (h : definition_1_1_1 d) : MetricSpace X where
  dist := d
  dist_self x := (h.2.1 x x).mpr rfl
  dist_comm := h.2.2.1
  dist_triangle := h.2.2.2
  eq_of_dist_eq_zero := fun {x y} => (h.2.1 x y).mp

theorem pulledMetric [MetricSpace Y] {f : X → Y} (hf : Function.Injective f) :
    definition_1_1_1 (fun x y => dist (f x) (f y)) :=
  ⟨fun _ _ => dist_nonneg, fun _ _ => dist_eq_zero.trans hf.eq_iff,
    fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩

theorem example_1_1_2_euclidean (n : ℕ) :
    definition_1_1_1 (dist : EuclideanSpace ℝ (Fin n) → _ → _) ∧
    ∀ x y : EuclideanSpace ℝ (Fin n), dist x y = √(∑ i, (x i - y i) ^ 2) := by
  refine ⟨pulledMetric Function.injective_id, fun x y => ?_⟩
  simp [dist_eq_norm, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
abbrev EuclideanDistance := example_1_1_2_euclidean

theorem example_1_1_2_subspace [MetricSpace X] (S : Set X) :
    definition_1_1_1 (fun x y : S => dist (x : X) (y : X)) :=
  pulledMetric Subtype.val_injective
abbrev RestrictedDistance := @example_1_1_2_subspace

open Classical in
def zeroOne (x y : X) : ℝ := if x = y then 0 else 1

theorem example_1_1_2_discrete (X : Type*) :
    definition_1_1_1 (zeroOne : X → X → ℝ) := by
  classical
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
  · unfold zeroOne; split <;> norm_num
  · simp [zeroOne]
  · simp [zeroOne, eq_comm]
  · by_cases h : x = y
    · subst y; simp [zeroOne]
    by_cases k : y = z
    · subst z; simp [zeroOne]
    simp only [zeroOne, if_neg h, if_neg k]
    split <;> norm_num
abbrev DiscreteDistance := example_1_1_2_discrete

section
variable [MetricSpace X] [MetricSpace Y] (f : X → Y) (x : X)

theorem definition_1_1_3 :
    (ContinuousAt f x ↔ ∀ ε > 0, ∃ δ > 0, ∀ ⦃y⦄,
      dist x y < δ → dist (f x) (f y) < ε) ∧
    (Continuous f ↔ ∀ y, ContinuousAt f y) := by
  refine ⟨?_, continuous_iff_continuousAt⟩
  simp only [Metric.continuousAt_iff, dist_comm x, dist_comm (f x)]
abbrev MetricContinuity := @definition_1_1_3

theorem example_1_1_4_basic (y : Y) :
    Continuous (fun _ : X => y) ∧ Continuous (id : X → X) :=
  ⟨continuous_const, continuous_id⟩
abbrev ConstantsAndIdentity := @example_1_1_4_basic

theorem example_1_1_4_arithmetic {R : Type*} [TopologicalSpace R] [Ring R]
    [IsTopologicalRing R] {g h : X → R} (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun z => g z + h z) ∧ Continuous (fun z => g z * h z) :=
  ⟨hg.add hh, hg.mul hh⟩
abbrev SumsAndProducts := @example_1_1_4_arithmetic

theorem example_1_1_4_functions (p : Polynomial ℝ) :
    Continuous (fun t : ℝ => p.eval t) ∧ Continuous Real.exp :=
  ⟨p.continuous, Real.continuous_exp⟩
abbrev PolynomialsAndExponential := example_1_1_4_functions

theorem example_1_1_4_discrete (h : ∀ a b : X, dist a b = zeroOne a b) :
    Continuous f := by
  classical
  refine Metric.continuous_iff.mpr fun a ε hε => ⟨1, one_pos, fun b hb => ?_⟩
  have : b = a := by
    by_contra hn
    simp [h, zeroOne, hn] at hb
  simpa [this] using hε
abbrev DiscreteDomainContinuity := @example_1_1_4_discrete

theorem definition_1_1_5 (U : Set X) :
    U ∈ 𝓝 x ↔ ∃ ε > 0, Metric.ball x ε ⊆ U := Metric.mem_nhds_iff
abbrev BallNeighbourhood := @definition_1_1_5

theorem remark_1_1_6 :
    ContinuousAt f x ↔ ∀ ε > 0, ∃ δ > 0,
      MapsTo f (Metric.ball x δ) (Metric.ball (f x) ε) :=
  Metric.continuousAt_iff
abbrev BallsMappedIntoBalls := @remark_1_1_6

theorem figure_1_1 {S : Set X} (hx : x ∈ frontier S) : S ∉ 𝓝 x :=
  fun h => hx.2 (mem_interior_iff_mem_nhds.mpr h)
abbrev BoundaryPointObstruction := @figure_1_1

theorem remark_1_1_7 :
    ContinuousAt f x ↔ ∀ ε > 0, ∃ δ > 0,
      Metric.ball x δ ⊆ f ⁻¹' Metric.ball (f x) ε :=
  remark_1_1_6 f x
abbrev InverseImageOfBall := @remark_1_1_7

theorem theorem_1_1_8 : ContinuousAt f x ↔ ∀ V ∈ 𝓝 (f x), f ⁻¹' V ∈ 𝓝 x :=
  continuousAt_def
abbrev InverseImageOfNeighbourhood := @theorem_1_1_8

theorem definition_1_1_9 (S : Set X) :
    IsOpen S ↔ ∀ y ∈ S, ∃ δ > 0, Metric.ball y δ ⊆ S := Metric.isOpen_iff
abbrev MetricOpenness := @definition_1_1_9

theorem example_1_1_10 (ε : ℝ) : IsOpen (∅ : Set X) ∧ IsOpen (univ : Set X) ∧
    IsOpen (Metric.ball x ε) := ⟨isOpen_empty, isOpen_univ, Metric.isOpen_ball⟩
abbrev BasicMetricOpens := @example_1_1_10

theorem figure_1_2 {ε : ℝ} {y : X} (hy : y ∈ Metric.ball x ε) :
    0 < ε - dist x y ∧ Metric.ball y (ε - dist x y) ⊆ Metric.ball x ε := by
  rw [Metric.mem_ball, dist_comm] at hy
  refine ⟨sub_pos.mpr hy, fun z hz => ?_⟩
  rw [Metric.mem_ball] at hz ⊢
  linarith [dist_triangle z y x, dist_comm x y]
abbrev RadiusLeftOver := @figure_1_2

theorem theorem_1_1_11 : Continuous f ↔ ∀ V, IsOpen V → IsOpen (f ⁻¹' V) :=
  continuous_def
abbrev MetricOpenPreimages := @theorem_1_1_11

end

theorem p015_l14 (t t' : TopologicalSpace X) (s s' : TopologicalSpace Y)
    (hX : ∀ U, t.IsOpen U ↔ t'.IsOpen U) (hY : ∀ V, s.IsOpen V ↔ s'.IsOpen V)
    (f : X → Y) : @Continuous X Y t s f ↔ @Continuous X Y t' s' f := by
  rw [continuous_def, continuous_def]
  exact forall_congr' fun V => imp_congr (hY V) (hX _)
abbrev OpensDetermineContinuity := @p015_l14

end Laures.ABasicCourseInTopology.Chapter01
