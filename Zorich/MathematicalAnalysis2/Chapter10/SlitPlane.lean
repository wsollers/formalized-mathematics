import Zorich.MathematicalAnalysis2.Chapter10.VerticalSections
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.IntermediateValue

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Set Topology
open scoped ContDiff

-- Remove the nonnegative horizontal half-axis. The left half-plane
-- joins the upper and lower half-planes, so this is a domain.
def slitPlane : Set (ℝ × ℝ) :=
  Iio 0 ×ˢ univ ∪ univ ×ˢ Iio 0 ∪ univ ×ˢ Ioi 0

def slitFunction (p : ℝ × ℝ) : ℝ :=
  if 0 < p.2 then expNegInvGlue p.1 else 0

theorem slitPlaneDomain : IsOpen slitPlane ∧ IsPreconnected slitPlane := by
  refine ⟨((isOpen_Iio.prod isOpen_univ).union (isOpen_univ.prod isOpen_Iio)).union
    (isOpen_univ.prod isOpen_Ioi), ?_⟩
  have lower : IsPreconnected ((Iio (0 : ℝ) ×ˢ (univ : Set ℝ)) ∪ univ ×ˢ Iio 0) :=
    (isPreconnected_Iio.prod isPreconnected_univ).union (-1,-1)
      ⟨by norm_num, trivial⟩ ⟨trivial, by norm_num⟩
      (isPreconnected_univ.prod isPreconnected_Iio)
  exact lower.union (-1,1) (Or.inl ⟨by norm_num, trivial⟩) ⟨trivial, by norm_num⟩
    (isPreconnected_univ.prod isPreconnected_Ioi)

-- Near each point this is a smooth function of the first variable
-- alone. On the left both expressions agree identically.
private theorem localSlitFormula {p : ℝ × ℝ} (member : p ∈ slitPlane) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ slitFunction =ᶠ[𝓝 p] (u ∘ Prod.fst) := by
  rcases member with (left | below) | above
  · refine ⟨fun _ => 0, contDiff_const, ?_⟩
    filter_upwards [continuous_fst.continuousAt.eventually (Iio_mem_nhds left.1)] with q negative
    simp [slitFunction, expNegInvGlue.zero_of_nonpos (le_of_lt negative)]
  · refine ⟨fun _ => 0, contDiff_const, ?_⟩
    filter_upwards [continuous_snd.continuousAt.eventually (Iio_mem_nhds below.2)] with q negative
    simp [slitFunction, not_lt_of_ge (le_of_lt negative)]
  refine ⟨expNegInvGlue, expNegInvGlue.contDiff, ?_⟩
  filter_upwards [continuous_snd.continuousAt.eventually (Ioi_mem_nhds above.2)] with q positive
  change 0 < q.2 at positive
  simp [slitFunction, positive]

-- PDF 96:48–50. Supplied counterexample. The points (1,1) and
-- (1,−1) have the same abscissa but unequal function values.
theorem exercise_10_4_4_c :
    IsOpen slitPlane ∧ IsPreconnected slitPlane ∧ ContDiffOn ℝ ∞ slitFunction slitPlane ∧
    vanishingVerticalPartial slitPlane slitFunction ∧
    ¬independentOfSecondVariable slitPlane slitFunction := by
  refine ⟨slitPlaneDomain.1, slitPlaneDomain.2, ?_, ?_, ?_⟩
  · intro p member
    obtain ⟨u, regular, agrees⟩ := localSlitFormula member
    exact ((regular.contDiffAt.comp p contDiffAt_fst).congr_of_eventuallyEq agrees).contDiffWithinAt
  · intro x y member
    obtain ⟨u, _, agrees⟩ := localSlitFormula member
    have line : Tendsto (fun t => (x,t)) (𝓝 y) (𝓝 (x,y)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact (hasDerivAt_const y (u x)).congr_of_eventuallyEq (line.eventually agrees)
  intro independent
  have same := independent 1 1 (-1) (Or.inr ⟨trivial, by norm_num⟩)
    (Or.inl (Or.inr ⟨trivial, by norm_num⟩))
  norm_num [slitFunction] at same

abbrev SlitPlaneCounterexample := @exercise_10_4_4_c

end
end Zorich.MathematicalAnalysis2.Chapter10
