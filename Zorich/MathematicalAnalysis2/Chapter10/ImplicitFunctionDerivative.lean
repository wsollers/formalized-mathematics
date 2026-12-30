import Zorich.MathematicalAnalysis2.Chapter10.ImplicitRemainderEstimate

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set Filter Metric Topology

variable {K : Type*} [RCLike K] {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z]
variable {U : Set X} {f : X → Y} {F : X × Y → Z}

-- PDF 117:3–35. In translated coordinates h is the increment of
-- x and k(h) that of f. Use the remainder ratio of (10.31)
-- along the graph before solving the estimate for the error.
theorem implicitDerivativeOfExpansion {W : Set (X × Y)} {x : X} {A : (X × Y) →L[K] Z}
    (inside : U ∈ 𝓝 x) (continuous : ContinuousAt f x)
    (graph : ∀ t ∈ U, (t,f t) ∈ W ∧ F (t,f t) = 0)
    (expansion : definition_10_3_2 W F (x,f x) (textbookOperator A))
    (regular : secondPartialOperator A ∈ invertibleOperators K Y Z) :
    definition_10_3_2 U f x (textbookOperator (implicitDifferential A)) := by
  let L := implicitDifferential A
  let b := ‖operatorInverse (secondPartialOperator A)‖
  let k := fun h => f (x + h) - f x
  let pair := fun h => (h,k h)
  let source := 𝓝[admissibleIncrements U x] (0 : X)
  obtain ⟨_, R, equation, small⟩ := expansion
  have shift (h : X) : (x,f x) + pair h = (x + h, f (x + h)) := by
    simp [pair, k]
  have allowed (h : X) (member : h ∈ admissibleIncrements U x) :
      pair h ∈ admissibleIncrements W (x, f x) := by
    refine ⟨fun zero => member.1 (congrArg Prod.fst zero), ?_⟩
    rw [shift]
    exact (graph _ member.2).1
  -- Continuity suffices for the two increments to tend to zero together.
  have parameter : Tendsto (fun h : X => h) source (𝓝 0) := nhdsWithin_le_nhds
  have translated := parameter.const_add x
  rw [add_zero] at translated
  have dependent : Tendsto k source (𝓝 0) := by
    have limit := (continuous.tendsto.comp translated).sub_const (f x)
    rw [sub_self] at limit
    exact limit
  have approach : Tendsto pair source (𝓝[admissibleIncrements W (x, f x)] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨parameter.prodMk_nhds dependent,
      by filter_upwards [self_mem_nhdsWithin] with h member using allowed h member⟩
  let η := fun h => ‖R (pair h)‖ * ‖pair h‖⁻¹
  have ratio : Tendsto η source (𝓝 0) :=
    ((p078_l49 W (x, f x) R).mp small).comp approach
  have scaled : Tendsto (fun h => b * η h) source (𝓝 0) := by
    simpa only [mul_zero] using ratio.const_mul b
  let coefficient := fun h => (‖L‖ + 1) * b / (1 - b * η h) * η h
  have vanishing : Tendsto coefficient source (𝓝 0) := by
    have denominator := scaled.const_sub 1
    have quotient := (tendsto_const_nhds (x := (‖L‖ + 1) * b)).div denominator (by norm_num)
    have limit := quotient.mul ratio
    rw [mul_zero] at limit
    exact limit
  refine ⟨mem_interior_iff_mem_nhds.mpr inside, fun h => k h - L h, ?_, ?_⟩
  · intro h _
    change k h = L h + (k h - L h)
    rw [add_sub_cancel]
  apply Asymptotics.IsLittleO.of_bound
  intro ε positive
  filter_upwards [self_mem_nhdsWithin, scaled.eventually (gt_mem_nhds zero_lt_one),
    vanishing.eventually (gt_mem_nhds positive)] with h member absorb bound
  have valid := allowed h member
  have split := equation (pair h) valid.2
  rw [shift, (graph _ member.2).2, (graph x (mem_of_mem_nhds inside)).2, sub_self] at split
  have nonnegative : 0 ≤ η h := mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))
  have error : ‖R (pair h)‖ ≤ η h * (‖h‖ + ‖k h‖) := by
    have size : ‖pair h‖ ≤ ‖h‖ + ‖k h‖ := by
      rw [show ‖pair h‖ = max ‖h‖ ‖k h‖ from Prod.norm_def _]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    calc
      _ = η h * ‖pair h‖ := by
        simp only [η, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr valid.1), mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left size nonnegative
  have preliminary := implicitRemainderBound regular h (k h) (R (pair h)) split error
  have estimate := absorbImplicitRemainder L h (k h) (b := b) (η := η h)
    (mul_nonneg (norm_nonneg _) nonnegative) absorb preliminary
  exact estimate.trans (mul_le_mul_of_nonneg_right bound.le (norm_nonneg h))

variable {p : X × Y} {α β : ℝ} {D : X × Y → (X × Y) →L[K] Z}

-- PDF 116:47–51. Hypothesis 3 of the theorem already supplies
-- the additional first partial and its continuity at the center.
-- Restrict each expansion to the first axis (h,0).
theorem ImplicitHypotheses.firstPartialData (data : ImplicitHypotheses p α β F D) :
    (∀ x ∈ ball p.1 α, ∀ y ∈ ball p.2 β,
      definition_10_3_2 (ball p.1 α) (fun u => F (u,y)) x
        (textbookOperator (firstPartialOperator (D (x,y))))) ∧
    ContinuousAt (fun q => firstPartialOperator (D q)) p := by
  constructor
  · intro x first y second
    obtain ⟨inside, R, expansion⟩ := data.derivative (x,y) ⟨first, second⟩
    refine ⟨by rwa [isOpen_ball.interior_eq], fun h => R (h,0), ?_, ?_⟩
    · intro h member
      have shift : (x,y) + (h,0) = (x + h, y) := by simp
      have admissible : (x,y) + (h,0) ∈ implicitRectangle p α β := by
        rw [shift]
        exact ⟨member, second⟩
      have equation := expansion.1 (h,0) admissible
      rw [shift] at equation
      exact equation
    · have axis : Tendsto (fun h : X => (h,(0 : Y))) (𝓝 0) (𝓝 0) :=
        (show Continuous (fun h : X => (h,(0 : Y))) from continuous_id.prodMk continuous_const).tendsto 0
      have small := (remainderLittleONhds inside expansion).comp_tendsto axis
      apply Asymptotics.IsLittleO.of_bound
      intro ε positive
      filter_upwards [mem_nhdsWithin_of_mem_nhds (small.bound positive)] with h bound
      simpa [Prod.norm_def] using bound
  · apply Metric.continuousAt_iff.mpr
    intro ε positive
    obtain ⟨δ, radius, near⟩ := Metric.continuousAt_iff.mp data.derivativeContinuous ε positive
    refine ⟨δ, radius, fun {q} close => ?_⟩
    have bound := near close
    rw [dist_eq_norm] at bound ⊢
    apply lt_of_le_of_lt _ bound
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro h
    have restriction := (D q - D p).le_opNorm (h,0)
    rw [show ‖(h, (0 : Y))‖ = ‖h‖ by simp [Prod.norm_def]] at restriction
    exact restriction

-- PDF 116:47–117:35. Apply the calculation to the function
-- constructed by the theorem. The proposed derivative is a
-- continuous linear operator on X with values in Y.
theorem extension_10_7_2 (data : ImplicitHypotheses p α β F D)
    {V : Set Y} (first : U ∈ 𝓝 p.1) (maps : MapsTo f U V)
    (subset : U ×ˢ V ⊆ implicitRectangle p α β)
    (graph : ∀ x ∈ U, ∀ y ∈ V, F (x,y) = 0 ↔ y = f x)
    (value : p.2 = f p.1) (atCenter : ContinuousAt f p.1) :
    definition_10_3_2 U f p.1 (textbookOperator
      (-((operatorInverse (secondPartialOperator (D p))).comp (firstPartialOperator (D p))))) := by
  have zeroGraph (x : X) (hx : x ∈ U) : (x,f x) ∈ implicitRectangle p α β ∧ F (x,f x) = 0 :=
    ⟨subset ⟨hx, maps hx⟩, (graph x hx _ (maps hx)).mpr rfl⟩
  have derivative := data.derivative p
    ⟨mem_ball_self data.firstRadius, mem_ball_self data.secondRadius⟩
  have center : (p.1, f p.1) = p := by rw [← value]
  exact implicitDerivativeOfExpansion first atCenter zeroGraph
    (A := D p) (by rw [center]; exact derivative) data.invertible

abbrev DifferentiabilityOfImplicitFunction := @extension_10_7_2
abbrev formula_10_100 := @extension_10_7_2
abbrev ImplicitFunctionDifferential := @formula_10_100

end Zorich.MathematicalAnalysis2.Chapter10
