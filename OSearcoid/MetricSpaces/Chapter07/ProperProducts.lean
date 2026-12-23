import OSearcoid.MetricSpaces.Chapter07.Subspaces
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter07

open Set Filter Bornology Metric Chapter01 Chapter02 Chapter04 Chapter06
open scoped Topology

def nearestFor {X : Type*} (space : MetricSpace X) : Prop :=
  letI := space
  definition_7_11_2 X

theorem theorem_7_13_1 {ι : Type*} [Fintype ι] [Nonempty ι] {E : ι → Type*}
    [∀ i, MetricSpace (E i)] [∀ i, Nonempty (E i)]
    {d : (∀ i, E i) → (∀ i, E i) → ℝ} (conserving : definition_1_6_2 d) :
    nearestFor conserving.1.toSpace ↔ ∀ i, definition_7_11_2 (E i) := by
  have criterion : nearestFor conserving.1.toSpace ↔ completeFor conserving.1.toSpace ∧
      ∀ S, boundedFor conserving.1.toSpace S → totalFor conserving.1.toSpace S := by
    letI := conserving.1.toSpace
    exact theorem_7_11_1_v
  rw [criterion, p139_l10 conserving, corollary_7_10_3 conserving]
  simp only [theorem_7_11_1_v, forall_and]
abbrev UniversalNearestPointsArePreservedAndReflectedByConservingProducts := @theorem_7_13_1

def productConclusions {X : Type*} (space : MetricSpace X) : Prop :=
  letI := space
  definition_7_11_2 X ∧ accumulationCriterion X ∧
    ∀ S : Set X, IsClosed S → definition_7_11_2 S ∧ accumulationCriterion S

theorem nearestConsequences {X : Type*} {space : MetricSpace X}
    (property : nearestFor space) : productConclusions space := by
  letI := space
  refine ⟨property, theorem_7_11_1_iii.mp property, fun S closed => ?_⟩
  have inherited := (theorem_7_12_1 property S).mpr closed
  exact ⟨inherited, theorem_7_11_1_iii.mp inherited⟩

theorem example_7_13_2_real {n : ℕ} [NeZero n]
    {d : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (conserving : definition_1_6_2 (X := fun _ : Fin n => ℝ) d) :
    productConclusions conserving.1.toSpace :=
  nearestConsequences ((theorem_7_13_1 conserving).mpr fun _ => example_7_11_3)
abbrev RealTuplesAndTheirClosedSubspacesSatisfyBolzanoWeierstrass := @example_7_13_2_real

theorem example_7_13_2_complex {n : ℕ} [NeZero n]
    {d : (Fin n → ℂ) → (Fin n → ℂ) → ℝ}
    (conserving : definition_1_6_2 (X := fun _ : Fin n => ℂ) d) :
    productConclusions conserving.1.toSpace :=
  nearestConsequences ((theorem_7_13_1 conserving).mpr fun _ =>
    theorem_7_11_1_i.mpr inferInstance)
abbrev ComplexTuplesAndTheirClosedSubspacesSatisfyBolzanoWeierstrass := @example_7_13_2_complex

def exponentialMetric : MetricSpace ℝ :=
  MetricSpace.induced Real.exp Real.exp_injective (inferInstance : MetricSpace ℝ)

def negativeIntegers (n : ℕ) := -((n : ℝ) + 1)

theorem example_7_13_4_topology :
    TopologicallyEquivalent exponentialMetric (inferInstance : MetricSpace ℝ) ∧
    (∀ x y, exponentialMetric.dist x y = |Real.exp y - Real.exp x|) := by
  constructor
  · have same : underlyingTopology exponentialMetric = (inferInstance : TopologicalSpace ℝ) :=
      Real.isOpenEmbedding_exp.isInducing.eq_induced.symm
    change {S | @IsOpen ℝ (underlyingTopology exponentialMetric) S} = {S | IsOpen S}
    rw [same]
  intro x y
  change dist (Real.exp x) (Real.exp y) = _
  rw [Real.dist_eq, abs_sub_comm]
abbrev ExponentialDistancePreservesTheRealLineTopology := example_7_13_4_topology

theorem example_7_13_4_bounded : boundedFor exponentialMetric (range negativeIntegers) := by
  apply (boundedForPairs _ _).mpr
  have limits (n : ℕ) : Real.exp (negativeIntegers n) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by unfold negativeIntegers; linarith [Nat.cast_nonneg (α := ℝ) n])
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
  rw [example_7_13_4_topology.2, abs_le]
  constructor <;> linarith [limits n, limits m, Real.exp_pos (negativeIntegers n),
    Real.exp_pos (negativeIntegers m)]
abbrev ExponentialMetricBoundsAllNegativeIntegers := example_7_13_4_bounded

theorem example_7_13_4_selection :
    letI := exponentialMetric
    ¬ ∃ z, subsequenceLimit negativeIntegers z := by
  rintro ⟨z, selection, increasing, limit⟩
  have usual : Tendsto (negativeIntegers ∘ selection) atTop (𝓝 z) :=
    (theorem_6_2_3 example_7_13_4_topology.1 _ z).mp limit
  obtain ⟨n, large⟩ := exists_nat_gt (-z)
  obtain ⟨m, later, near⟩ := ((eventually_ge_atTop n).and
    (usual.eventually (lt_mem_nhds (sub_one_lt z)))).exists
  have lower : (n : ℝ) ≤ selection m := by exact_mod_cast later.trans (increasing.id_le m)
  change z - 1 < -((selection m : ℝ) + 1) at near
  linarith
abbrev NegativeIntegersHaveNoExponentialMetricClusterLimit := example_7_13_4_selection

theorem example_7_13_4 :
    letI := exponentialMetric
    ¬ definition_7_11_2 ℝ ∧ IsClosed (range negativeIntegers) ∧
      IsolatedPoints (range negativeIntegers) = range negativeIntegers := by
  letI := exponentialMetric
  have absent : AccumulationPoints (range negativeIntegers) = ∅ :=
    eq_empty_of_forall_notMem fun z near => example_7_13_4_selection
      ⟨z, theorem_6_7_2_v.mpr (.inr near)⟩
  refine ⟨fun property => example_7_13_4_selection
    (theorem_7_11_1_iv.mp property _ example_7_13_4_bounded), ?_, ?_⟩
  · have closureFormula := @Chapter03.theorem_3_6_8_i ℝ exponentialMetric (range negativeIntegers)
    rw [absent, union_empty] at closureFormula
    exact (p071_l24 example_7_13_4_topology.1
      (fun topology => @IsClosed ℝ topology (range negativeIntegers))).mp
      ((@closure_eq_iff_isClosed ℝ (underlyingTopology exponentialMetric)
        (range negativeIntegers)).mp closureFormula)
  change range negativeIntegers \ AccumulationPoints (range negativeIntegers) = range negativeIntegers
  rw [absent, sdiff_empty]
abbrev ClosedIsolatedBoundedNegativeIntegersDisproveUniversalNearestPoints :=
  example_7_13_4

end OSearcoid.MetricSpaces.Chapter07
