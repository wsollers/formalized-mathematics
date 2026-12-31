import Zorich.MathematicalAnalysis2.Chapter10.LocalInverseFromImplicit
import Mathlib.Topology.SeparatedMap
import Mathlib.Analysis.Calculus.MeanValue

namespace Zorich.MathematicalAnalysis2.Chapter10.GlobalInverse
noncomputable section
open Set Metric Filter Topology

variable {E : Type*} [NormedAddCommGroup E]
  {f : E → E} {C : ℝ}

-- A chart with a common bound on the change of its inverse.
structure Chart (f : E → E) (C : ℝ) (x : E) where
  source : Set E
  target : Set E
  back : E → E
  neighborhood : source ∈ 𝓝 x
  range : target ∈ 𝓝 (f x)
  openTarget : IsOpen target
  left : ∀ y ∈ source, back (f y) = y
  right : ∀ t ∈ target, f (back t) = t
  continuous : ContinuousOn back target
  estimate : ∀ t ∈ target, ∀ s ∈ target, dist (back t) (back s) ≤ C * dist t s

-- Specify a lift by the equation and the length estimate, so that
-- different charts on the same compact set choose the same short step.
def shortStep (f : E → E) (C : ℝ) (p : E × E) (y : E) : Prop :=
  f y = f p.1 + p.2 ∧ dist y p.1 ≤ C * ‖p.2‖

def advance (f : E → E) (C : ℝ) (p : E × E) : E := by
  classical
  exact if h : ∃ y, shortStep f C p y then h.choose else p.1

theorem localStep (continuous : Continuous f) (x : E) (chart : Chart f C x) :
    ∀ᶠ p in 𝓝 (x,0), shortStep f C p (advance f C p) ∧ ContinuousAt (advance f C) p := by
  let first := fun p : E × E => f p.1
  let last := fun p : E × E => f p.1 + p.2
  have start : Continuous first := continuous.comp continuous_fst
  have finish : Continuous last := start.add continuous_snd
  obtain ⟨r, radius, inside⟩ := Metric.mem_nhds_iff.mp chart.neighborhood
  have nearby : ∀ᶠ p in 𝓝 (x,0), first p ∈ chart.target ∧ last p ∈ chart.target ∧
      C * ‖p.2‖ + dist p.1 x < r := by
    have endNear : chart.target ∈ 𝓝 (last (x,0)) := by simpa [last] using chart.range
    have size : Continuous (fun p : E × E => C * ‖p.2‖ + dist p.1 x) := by fun_prop
    exact (start.continuousAt.eventually (eventually_mem_set.mpr chart.range)).and
      ((finish.continuousAt.eventually (eventually_mem_set.mpr endNear)).and
        (size.continuousAt.eventually (gt_mem_nhds (by simpa using radius))))
  have lift : ∀ᶠ p in 𝓝 (x,0), shortStep f C p (advance f C p) ∧
      advance f C p = chart.back (last p) := by
    filter_upwards [nearby] with p hp
    obtain ⟨beginning,ending,small⟩ := hp
    have bound := chart.estimate _ ending _ beginning
    have size : dist (last p) (first p) = ‖p.2‖ := by
      simp [dist_eq_norm, first, last]
    rw [size] at bound
    have center : p.1 ∈ chart.source := inside (lt_of_le_of_lt
      (le_add_of_nonneg_left (dist_nonneg.trans bound)) small)
    rw [show chart.back (first p) = p.1 from chart.left _ center] at bound
    have existsStep : ∃ y, shortStep f C p y :=
      ⟨chart.back (last p), chart.right _ ending, bound⟩
    have step : shortStep f C p (advance f C p) := by
      rw [advance, dif_pos existsStep]
      exact existsStep.choose_spec
    have member : advance f C p ∈ chart.source := inside
      ((dist_triangle _ p.1 x).trans_lt ((add_le_add_left step.2 _).trans_lt small))
    exact ⟨step, (chart.left _ member).symm.trans (congrArg chart.back step.1)⟩
  have agreement : advance f C =ᶠ[𝓝 (x,0)] chart.back ∘ last := lift.mono fun _ h => h.2
  filter_upwards [nearby, lift, eventually_eventually_nhds.mpr agreement] with p hp step same
  exact ⟨step.1, ((chart.continuous.continuousAt (chart.openTarget.mem_nhds hp.2.1)).comp
    finish.continuousAt).congr_of_eventuallyEq same⟩

-- Compactness produces one allowable increment size for all the
-- starting points in a given closed ball.
theorem uniformStep (continuous : Continuous f) (charts : ∀ x, Chart f C x)
    {K : Set E} (compact : IsCompact K) :
    ∃ δ > 0, ∀ x ∈ K, ∀ h : E, ‖h‖ < δ →
      shortStep f C (x,h) (advance f C (x,h)) ∧ ContinuousAt (advance f C) (x,h) := by
  let good := {p | shortStep f C p (advance f C p) ∧ ContinuousAt (advance f C) p}
  have around : K ×ˢ ({0} : Set E) ⊆ interior good := by
    rintro ⟨x,h⟩ ⟨_,hh⟩
    change h = 0 at hh
    subst h
    exact mem_interior_iff_mem_nhds.mpr (localStep continuous x (charts x))
  obtain ⟨U,V,_,openV,first,second,box⟩ :=
    generalized_tube_lemma compact isCompact_singleton isOpen_interior around
  obtain ⟨δ,pos,small⟩ := Metric.mem_nhds_iff.mp (openV.mem_nhds (second (mem_singleton 0)))
  refine ⟨δ,pos,?_⟩
  intro x hx h bound
  change (x,h) ∈ good
  apply interior_subset
  apply box
  exact ⟨first hx, small (by rwa [mem_ball, dist_zero_right])⟩

variable [NormedSpace ℝ E] [CompleteSpace E]

-- Use part (a) at every point. On the image ball the derivative
-- of the inverse has norm at most C, so apply the mean value estimate.
theorem chartExists (smooth : ContDiff ℝ 1 f)
    (regular : ∀ x, fderiv ℝ f x ∈ invertibleOperators ℝ E E)
    (bound : ∀ x, ‖operatorInverse (fderiv ℝ f x)‖ ≤ C)
    (x : E) : Nonempty (Chart f C x) := by
  have tangent := smooth.differentiable (by simp)
  have field := smooth.continuous_fderiv (by simp)
  have derivatives (y : E) (_ : y ∈ (univ : Set E)) :
      definition_10_3_2 univ f y (textbookOperator (fderiv ℝ f y)) :=
    ⟨by simp, fun h => f (y+h) - f y - fderiv ℝ f y h,
      fun _ _ => (add_sub_cancel _ _).symm,
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp (tangent y).hasFDerivAt).mono nhdsWithin_le_nhds⟩
  obtain ⟨V, nearV, _, _, U, nearU, openU, g, _, _, inverse, cg, _⟩ :=
    exercise_10_7_5_a univ_mem derivatives field.continuousAt (regular x)
  have derivative (t : E) (ht : t ∈ U) :
      HasFDerivAt g (operatorInverse (fderiv ℝ f (g t))) t := by
    obtain ⟨A, nearA, _, _, B, _, _, k, _, _, other, _, dk⟩ :=
      exercise_10_7_5_a univ_mem derivatives field.continuousAt (regular (g t))
    have equal : g =ᶠ[𝓝 t] k := by
      filter_upwards [openU.mem_nhds ht, (cg.continuousAt (openU.mem_nhds ht)).preimage_mem_nhds nearA]
        with s hs member
      exact ((congrArg k (inverse.2 hs)).symm.trans (other.1 member)).symm
    rw [inverse.2 ht] at dk
    exact (operatorDerivativeOfExpansion dk).congr_of_eventuallyEq equal
  obtain ⟨r, positive, inside⟩ := Metric.mem_nhds_iff.mp nearU
  refine ⟨⟨V, ball (f x) r, g, nearV, ball_mem_nhds _ positive, isOpen_ball,
    fun _ h => inverse.1 h, fun _ h => inverse.2 (inside h), cg.mono inside, ?_⟩⟩
  intro t ht s hs
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_ball (f x) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := g) (f' := fun t => operatorInverse (fderiv ℝ f (g t)))
    (fun t h => (derivative t (inside h)).hasFDerivWithinAt) (fun t _ => bound (g t)) hs ht

end
end Zorich.MathematicalAnalysis2.Chapter10.GlobalInverse
