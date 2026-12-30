import Zorich.MathematicalAnalysis2.Chapter10.ImplicitBallFixedPoint
import Zorich.MathematicalAnalysis2.Chapter10.ImplicitTranslation

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set Metric Topology

variable {K : Type*} [RCLike K] {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z] [CompleteSpace Y]
variable {p : X × Y} {α β : ℝ} {F : X × Y → Z} {D : X × Y → (X × Y) →L[K] Z}

-- PDF 116:12–17. Fix the two neighborhoods once. In their
-- product the solutions of F(x,y) = 0 coincide with the fixed
-- points of gₓ by (10.94), so uniqueness gives the graph.
theorem implicitGraphAtOriginOfContinuousPartial (data : ImplicitIterationData α β F D) :
    ImplicitGraph 0 α β F := by
  obtain ⟨γ, positive, smaller, fixedPoints⟩ := p116_l03 data
  obtain ⟨first, second⟩ := lt_min_iff.mp smaller
  obtain ⟨ε, radius, narrow⟩ := exists_between positive
  obtain ⟨δ, range, solutions⟩ := fixedPoints ε ⟨radius, narrow⟩
  choose! f inside fixed unique using solutions
  have inFirst : ball (0 : X) δ ⊆ ball 0 α := ball_subset_ball (range.2.trans first).le
  have inSecond : ball (0 : Y) ε ⊆ ball 0 β := ball_subset_ball (narrow.trans second).le
  have graph (x : X) (hx : x ∈ ball (0 : X) δ) (y : Y) (hy : y ∈ ball (0 : Y) ε) :
      F (x,y) = 0 ↔ y = f x := by
    rw [← formula_10_94 data (inFirst hx) (inSecond hy)]
    exact ⟨unique x hx y (ball_subset_closedBall hy), fun same => same.symm ▸ fixed x hx⟩
  have center : (0 : Y) = f 0 :=
    (graph 0 (mem_ball_self range.1) 0 (mem_ball_self radius)).mp data.vanishes
  refine ⟨ball 0 δ, ball_mem_nhds _ range.1, ball 0 ε, ball_mem_nhds _ radius, f,
    fun x hx => inside x hx, fun z hz => ⟨inFirst hz.1, inSecond hz.2⟩, graph, center, ?_⟩
  -- PDF 116:18–24. Repeat the construction in a ball of radius
  -- at most the requested tolerance. On the intersection of the
  -- parameter neighborhoods its fixed point is the original f(x).
  change ContinuousAt f 0
  apply Metric.continuousAt_iff.mpr
  intro tolerance pos
  let r := min ε tolerance
  have admissible : r ∈ Ioo (0 : ℝ) γ :=
    ⟨lt_min radius pos, (min_le_left _ _).trans_lt narrow⟩
  obtain ⟨s, small, localSolutions⟩ := fixedPoints r admissible
  refine ⟨min δ s, lt_min range.1 small.1, ?_⟩
  intro x near
  obtain ⟨original, localPoint⟩ := lt_min_iff.mp near
  obtain ⟨y, close, isFixed, _⟩ := localSolutions x localPoint
  have member : y ∈ ball (0 : Y) ε := ball_subset_ball (min_le_left _ _) close
  have same := unique x original y (ball_subset_closedBall member) isFixed
  rw [← center, ← same]
  exact lt_of_lt_of_le close (min_le_right _ _)

-- The original hypotheses supply these data by the restriction
-- estimate used in (10.96).
omit [CompleteSpace Y] in
theorem ImplicitHypotheses.iterationData (data : ImplicitHypotheses 0 α β F D) :
    ImplicitIterationData α β F D :=
  ⟨data.firstRadius, data.secondRadius, data.vanishes, data.continuous,
    data.derivative, data.secondPartialContinuous, data.invertible⟩

theorem implicitGraphAtOrigin (data : ImplicitHypotheses 0 α β F D) :
    ImplicitGraph 0 α β F :=
  implicitGraphAtOriginOfContinuousPartial data.iterationData

-- PDF 113:37–116:24. Step 1 translates the data and restores
-- both neighborhoods, the graph, its value and continuity.
theorem theorem_10_7 (data : ImplicitHypotheses p α β F D) :
    ImplicitGraph p α β F := by
  obtain ⟨centered, restore⟩ := p114_l25 data
  exact restore.mp (implicitGraphAtOrigin centered)

abbrev GeneralImplicitFunctionTheorem := @theorem_10_7

end Zorich.MathematicalAnalysis2.Chapter10
