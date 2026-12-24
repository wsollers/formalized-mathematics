import Zorich.MathematicalAnalysis2.Chapter09.Completeness
import Zorich.MathematicalAnalysis2.Chapter10.VectorSpaces

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter Topology
open Zorich.MathematicalAnalysis2.Chapter09

-- PDF 59:21–28. Nonnegativity will follow from the three axioms.
structure definition_10_1_1 (K : Type*) [NormedField K] {X : Type*} [AddCommGroup X]
    [Module K X] (N : X → ℝ) : Prop where
  zero : ∀ x, N x = 0 ↔ x = 0
  homogeneous : ∀ (c : K) x, N (c • x) = ‖c‖ * N x
  triangle : ∀ x y, N (x+y) ≤ N x + N y

-- PDF 59:29–32. Keep the norm explicit so that two different norms
-- can be considered on the very same vector space.
structure definition_10_1_2 (K X : Type*) [NormedField K] [AddCommGroup X] [Module K X] where
  size : X → ℝ
  laws : definition_10_1_1 K size

variable {K : Type*} [NormedField K] {X : Type*} [AddCommGroup X] [Module K X]
  {N : X → ℝ}

def definition_10_1_3 (space : definition_10_1_2 K X) (x : X) := space.size x

theorem definition_10_1_1.ofNormedSpace (K : Type*) [NormedField K]
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace K Y] :
    definition_10_1_1 K (fun y : Y => ‖y‖) :=
  ⟨fun _ => norm_eq_zero, norm_smul, norm_add_le⟩

-- PDF 59:33–36. Apply the triangle inequality to x and its opposite.
theorem p059_l35 (laws : definition_10_1_1 K N) (x : X) : N (-x) = N x := by
  simpa using laws.homogeneous (-1) x

theorem p059_l33 (laws : definition_10_1_1 K N) (x : X) :
    0 ≤ N x ∧ (N x = 0 ↔ x = 0) := by
  have bound := laws.triangle x (-x)
  rw [add_neg_cancel, (laws.zero 0).mpr rfl, p059_l35 laws] at bound
  exact ⟨by linarith, laws.zero x⟩

-- PDF 59:37–39. Add one summand at a time.
theorem formula_10_1 (laws : definition_10_1_1 K N) {ι : Type*} (s : Finset ι) (x : ι → X) :
    N (∑ i ∈ s, x i) ≤ ∑ i ∈ s, N (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(laws.zero 0).mpr rfl]
  | @insert i s outside previous =>
    rw [Finset.sum_insert outside, Finset.sum_insert outside]
    exact (laws.triangle _ _).trans (add_le_add le_rfl previous)

-- PDF 60:3–6. Exchange x and y to get the second inequality.
theorem formula_10_2 (laws : definition_10_1_1 K N) (x y : X) :
    |N x - N y| ≤ N (x-y) := by
  have oneSide (u v : X) : N u - N v ≤ N (u-v) := by
    have bound := laws.triangle (u-v) v
    rw [sub_add_cancel] at bound
    exact sub_le_iff_le_add.mpr bound
  have swapped := oneSide y x
  rw [← neg_sub x y, p059_l35 laws] at swapped
  exact abs_le.mpr ⟨by linarith, oneSide x y⟩

-- PDF 60:7–16. Define the distance by the norm of a difference.
def formula_10_3 (N : X → ℝ) (x y : X) := N (x-y)

theorem p060_l12 (laws : definition_10_1_1 K N) : definition_9_1_1 (formula_10_3 N) := by
  refine ⟨fun x y => (laws.zero _).trans sub_eq_zero, ?_, ?_⟩
  · intro x y
    exact (p059_l35 laws (x-y)).symm.trans (congrArg N (neg_sub x y))
  intro x y z
  have bound := laws.triangle (x-y) (y-z)
  rw [sub_add_sub_cancel] at bound
  exact bound

-- PDF 60:17–24. Translation cancels and scalar multiplication
-- factors through the difference.
theorem p060_l17 (N : X → ℝ) (x y t : X) :
    formula_10_3 N (x+t) (y+t) = formula_10_3 N x y := by
  simp [formula_10_3]

theorem p060_l20 (laws : definition_10_1_1 K N) (c : K) (x y : X) :
    formula_10_3 N (c • x) (c • y) = ‖c‖ * formula_10_3 N x y := by
  unfold formula_10_3
  rw [← smul_sub, laws.homogeneous]

-- PDF 60:25–27. Completeness refers to (10.3). The criterion below
-- uses only N and therefore also works when X has some other metric.
def definition_10_1_4 (laws : definition_10_1_1 K N) : Prop :=
  letI := (p060_l12 laws).toMetricSpace
  CompleteSpace X

theorem banachCriterion (laws : definition_10_1_1 K N) :
    definition_10_1_4 laws ↔ ∀ u : ℕ → X,
      (∀ ε > 0, ∃ k, ∀ m > k, ∀ n > k, N (u m - u n) < ε) →
      ∃ x, Tendsto (fun n => N (x - u n)) atTop (𝓝 0) := by
  letI := (p060_l12 laws).toMetricSpace
  change CompleteSpace X ↔ _
  rw [definition_9_5_3]
  apply forall_congr'
  intro u
  exact imp_congr (definition_9_5_1 u) (exists_congr fun x => definition_9_5_2 u x)

abbrev NormAxioms := definition_10_1_1
abbrev NormedVectorSpace := definition_10_1_2
abbrev NormOfVector := @definition_10_1_3
abbrev NormOfOpposite := @p059_l35
abbrev NonnegativeNorm := @p059_l33
abbrev NormOfFiniteSum := @formula_10_1
abbrev ReverseTriangleForNorm := @formula_10_2
abbrev NormDistance := @formula_10_3
abbrev MetricFromNorm := @p060_l12
abbrev TranslationPreservesNormDistance := @p060_l17
abbrev HomogeneousNormDistance := @p060_l20
abbrev BanachSpace := @definition_10_1_4

end
end Zorich.MathematicalAnalysis2.Chapter10
