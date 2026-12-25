import Tao.Analysis2.Chapter03.ConvolutionLinearity
import Tao.Analysis2.Chapter03.ContinuousIntervalArea
import Tao.Analysis2.Chapter03.OrientedIntegrals
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Remark 4.3.3 (PDF 87). Establish the product rule for Riemann
integrals before taking limits of the boundary and integral terms. -/

namespace Tao.Analysis2.Chapter04

open Chapter03 Set Filter Topology

variable {a b A B L : ℝ} {f g F : ℝ → ℝ}

private lemma mapStep (step : StepArea f a b A) (φ : ℝ → ℝ) :
    ∃ u, StepArea (fun x => φ (f x)) a b u := by
  induction step with
  | constant ordered value =>
    exact ⟨_, .constant ordered (fun x hx => congrArg φ (value x hx))⟩
  | join _ _ left right =>
    exact ⟨_, left.choose_spec.join right.choose_spec⟩

private lemma mulStep (first : StepArea f a b A) (second : StepArea g a b B) :
    ∃ u, StepArea (fun x => f x * g x) a b u := by
  induction first generalizing B with
  | @constant a b c _ value =>
    exact ⟨_, (second.scale c).congrOpen (fun x hx => by rw [value x hx])⟩
  | join left right start finish =>
    obtain ⟨u, v, l, r, _⟩ := second.cut ⟨left.ordered, right.ordered⟩
    exact ⟨_, (start l).choose_spec.join (finish r).choose_spec⟩

/-- Approximate f by a lower step. The difference between the
upper and lower steps majorizes the error with arbitrarily small area. -/
private lemma stepError (area : RiemannArea f a b A) {δ : ℝ} (positive : 0 < δ) :
    ∃ p q P Q, StepArea p a b P ∧ StepArea q a b Q ∧ Q < δ ∧
      ∀ x ∈ Icc a b, p x ≤ f x ∧ |f x - p x| ≤ q x := by
  obtain ⟨P, ⟨p, hp, below⟩, closeLeft⟩ :=
    (lt_isLUB_iff area.lower).mp (show A - δ/2 < A by linarith)
  obtain ⟨U, ⟨u, hu, above⟩, closeRight⟩ :=
    (isGLB_lt_iff area.upper).mp (show A < A + δ/2 by linarith)
  refine ⟨p, _, P, _, hp, hu.add (hp.scale (-1)), by linarith, ?_⟩
  intro x hx
  refine ⟨below x hx, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (below x hx))]
  linarith [above x hx]

/-- Riemann integrability of a product. Clip one approximant at the
bound of its target so that the error estimate uses fixed constants. -/
private lemma productAreaExists (hf : RiemannArea f a b A) (hg : RiemannArea g a b B) :
    ∃ C, RiemannArea (f*g) a b C := by
  obtain ⟨M, boundF⟩ := hf.bounded
  obtain ⟨N, boundG⟩ := hg.bounded
  have positiveM := (abs_nonneg _).trans (boundF a ⟨le_rfl, hf.ordered⟩)
  have positiveN := (abs_nonneg _).trans (boundG a ⟨le_rfl, hg.ordered⟩)
  have bounded : ∃ K, ∀ x ∈ Icc a b, |(f*g) x| ≤ K := by
    refine ⟨M*N, fun x hx => ?_⟩
    rw [Pi.mul_apply, abs_mul]
    exact mul_le_mul (boundF x hx) (boundG x hx) (abs_nonneg _) positiveM
  obtain ⟨lower, upper, order⟩ := darbouxBounds hf.ordered bounded
  have equal : upperDarboux (f*g) a b = lowerDarboux (f*g) a b := by
    refine le_antisymm ?_ order
    by_contra! gap
    obtain ⟨δ, positive, small⟩ := exists_pos_mul_lt (sub_pos.mpr gap) (2 * (M+N))
    obtain ⟨p, q, P, Q, hp, hq, smallQ, errorF⟩ := stepError hf positive
    obtain ⟨u, v, U, V, hu, hv, smallV, errorG⟩ := stepError hg positive
    let w := fun x => max (u x) (-N)
    obtain ⟨W, hw⟩ := mapStep hu (fun y => max y (-N))
    obtain ⟨S, hs⟩ := mulStep hp hw
    have error := (hv.scale M).add (hq.scale N)
    have close (x : ℝ) (hx : x ∈ Icc a b) :
        |f x * g x - p x * w x| ≤ M * v x + N * q x := by
      have below : w x ≤ g x :=
        max_le (errorG x hx).1 (abs_le.mp (boundG x hx)).1
      have bw : |w x| ≤ N := abs_le.mpr
        ⟨le_max_right _ _, below.trans (abs_le.mp (boundG x hx)).2⟩
      have near : |g x - w x| ≤ v x := by
        rw [abs_of_nonneg (sub_nonneg.mpr below)]
        exact (sub_le_sub_left (le_max_left _ _) _).trans
          ((le_abs_self _).trans (errorG x hx).2)
      rw [show f x * g x - p x * w x =
          f x * (g x - w x) + w x * (f x - p x) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul (boundF x hx) near (abs_nonneg _) positiveM)
        (mul_le_mul bw (errorF x hx).2 (abs_nonneg _) positiveN)
    have below := lower.1 (show S + -1 * (M * V + N * Q) ∈ minorantAreas (f*g) a b from
      ⟨_, hs.add (error.scale (-1)), fun x hx => by
        change p x * w x + -1 * (M * v x + N * q x) ≤ f x * g x
        linarith [(abs_le.mp (close x hx)).1]⟩)
    have above := upper.1 (show S + (M * V + N * Q) ∈ majorantAreas (f*g) a b from
      ⟨_, hs.add error, fun x hx => by
        change f x * g x ≤ p x * w x + (M * v x + N * q x)
        linarith [(abs_le.mp (close x hx)).2]⟩)
    linarith only [below, above, small, mul_le_mul_of_nonneg_left smallQ.le positiveN,
      mul_le_mul_of_nonneg_left smallV.le positiveM]
  rw [equal] at upper
  exact ⟨_, hf.ordered, bounded, lower, upper⟩

/-- Compare a lower step with the primitive's increment. On each open
cell apply the mean value theorem, then telescope over the subdivision. -/
private lemma belowIncrement (step : StepArea g a b B)
    (slope : ∀ x ∈ Icc a b, HasDerivWithinAt F (f x) (Icc a b) x)
    (below : ∀ x ∈ Icc a b, g x ≤ f x) : B ≤ F b - F a := by
  induction step with
  | @constant a b c ordered value =>
    rcases ordered.eq_or_lt with rfl | proper
    · simp
    obtain ⟨x, inside, ratio⟩ := exists_hasDerivAt_eq_slope F f proper
      (fun y hy => (slope y hy).continuousWithinAt)
      (fun y hy => (slope y ⟨hy.1.le, hy.2.le⟩).hasDerivAt (Icc_mem_nhds hy.1 hy.2))
    rw [← le_div_iff₀ (sub_pos.mpr proper), ← ratio, ← value x inside]
    exact below x ⟨inside.1.le, inside.2.le⟩
  | @join a b m l r first second start finish =>
    have left := Icc_subset_Icc (le_refl a) second.ordered
    have right := Icc_subset_Icc first.ordered (le_refl b)
    have h₁ := start (fun x hx => (slope x (left hx)).mono left) (fun x hx => below x (left hx))
    have h₂ := finish (fun x hx => (slope x (right hx)).mono right) (fun x hx => below x (right hx))
    linarith only [h₁, h₂]

private lemma areaOfIntegrableDerivative (area : RiemannArea f a b A)
    (slope : ∀ x ∈ Icc a b, HasDerivWithinAt F (f x) (Icc a b) x) :
    A = F b - F a := by
  apply le_antisymm
  · apply area.lower.2
    rintro _ ⟨_, step, below⟩
    exact belowIncrement step slope below
  · apply area.upper.2
    rintro _ ⟨_, step, above⟩
    have estimate := belowIncrement (f := fun x => -f x) (F := fun x => -F x) (step.scale (-1))
      (fun x hx => (slope x hx).neg) (fun x hx => by simpa using neg_le_neg (above x hx))
    linarith only [estimate]

lemma finiteIntegrationByParts {G : ℝ → ℝ}
    (dF : ∀ x ∈ Icc a b, HasDerivWithinAt F (f x) (Icc a b) x)
    (dG : ∀ x ∈ Icc a b, HasDerivWithinAt G (g x) (Icc a b) x)
    (areaG : RiemannArea g a b B) (first : RiemannArea (f*G) a b A) :
    RiemannArea (F*g) a b (F b*G b - F a*G a - A) := by
  obtain ⟨C, primitive⟩ := continuousIntervalArea
    (show ContinuousOn F (Icc a b) from fun x hx => (dF x hx).continuousWithinAt)
  rw [ClosedIntervalArea, if_pos first.ordered] at primitive
  obtain ⟨J, second⟩ := productAreaExists primitive areaG
  have total := areaOfIntegrableDerivative (F := F*G) (first.add second)
    (fun x hx => (dF x hx).mul (dG x hx))
  rw [Pi.mul_apply, Pi.mul_apply] at total
  rw [← total, add_sub_cancel_left]
  exact second

/-- The derivative conditions concern intervals of positive length.
The Riemann areas on [0,0] are zero. -/
theorem remark_4_3_3 {F G f g t u I : ℝ → ℝ}
    (hd : ∀ x > 0, IntervalPrimitive 0 x f F ∧ IntervalPrimitive 0 x g G)
    (hr : ∀ x ≥ 0, RiemannArea f 0 x (t x) ∧ RiemannArea g 0 x (u x))
    (hi : ∀ x ≥ 0, RiemannArea (f*G) 0 x (I x))
    (hp : Tendsto (fun x => F x * G x) atTop (𝓝 A))
    (hl : Tendsto I atTop (𝓝 L)) :
    ∃ J : ℝ → ℝ, (∀ x ≥ 0, RiemannArea (F*g) 0 x (J x)) ∧
      Tendsto J atTop (𝓝 (A - F 0*G 0 - L)) := by
  refine ⟨fun x => F x * G x - F 0 * G 0 - I x, fun x hx => ?_,
    (hp.sub_const _).sub hl⟩
  rcases hx.eq_or_lt with rfl | positive
  · have zero := (hi 0 le_rfl).lower.unique (RiemannArea.singleton _ _).lower
    dsimp only
    rw [zero, sub_self, sub_zero]
    exact RiemannArea.singleton _ _
  obtain ⟨first, second⟩ := hd x positive
  exact finiteIntegrationByParts (fun y hy => (first y hy).2) (fun y hy => (second y hy).2)
    (hr x hx).2 (hi x hx)

abbrev ImproperIntegrationByParts := @remark_4_3_3

end Tao.Analysis2.Chapter04
