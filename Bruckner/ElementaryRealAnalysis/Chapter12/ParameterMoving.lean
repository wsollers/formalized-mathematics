import Bruckner.ElementaryRealAnalysis.Chapter12.Parameter

/-! §12.3, Exercise 3 and Note 276. Freeze the endpoints at the base
point and split off the two short intervals. On each short interval
the slope is the endpoint slope times an average over the unit interval.
This also covers stationary, reversed and coincident endpoints. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter08 Filter MeasureTheory Set
open scoped Topology

variable {f g : ℝ → ℝ → ℝ} {u v du dv : ℝ → ℝ}

theorem Parameter.slice (hf : Continuous (Function.uncurry f)) (y : ℝ) :
    Continuous (fun x => f x y) :=
  hf.comp (continuous_id.prodMk (continuous_const (y := y)))

theorem Parameter.values (hf : Continuous (Function.uncurry f)) (a b y : ℝ) :
    OrientedRiemannIntegral (fun x => f x y) a b (PartialIntegral f a b y) :=
  (Parameter.oriented (a := a) (b := b) (Parameter.slice hf y).continuousOn).2

theorem Parameter.fixed (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g))
    (hd : ∀ x t, HasDerivAt (f x) (g x t) t) (a b y : ℝ) :
    HasDerivAt (PartialIntegral f a b) (PartialIntegral g a b y) y := by
  have hy : y ∈ Ioo (y - 1) (y + 1) := ⟨sub_one_lt _, lt_add_one _⟩
  exact (theorem_12_9 (a := a) (b := b) hf.continuousOn hg.continuousOn
    (fun x _ t _ => (hd x t).hasDerivWithinAt) (Ioo_subset_Icc_self hy)).hasDerivAt
    (Icc_mem_nhds hy.1 hy.2)

abbrev p812_l36 (f : ℝ → ℝ → ℝ) (u v w : ℝ) : ℝ := PartialIntegral f u v w

abbrev ThreeVariableIntegral := p812_l36

theorem p813_l03 (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hd : ∀ x t, HasDerivAt (f x) (g x t) t) (a b y : ℝ) :
    HasDerivAt (fun t => ThreeVariableIntegral f t b y) (-f a y) a ∧
    HasDerivAt (fun t => ThreeVariableIntegral f a t y) (f b y) b ∧
    HasDerivAt (ThreeVariableIntegral f a b) (PartialIntegral g a b y) y := by
  have hc := Parameter.slice hf y
  refine ⟨?_, (hc.integral_hasStrictDerivAt a b).hasDerivAt, Parameter.fixed hf hg hd a b y⟩
  apply (hc.integral_hasStrictDerivAt b a).hasDerivAt.neg.congr_of_eventuallyEq
  exact Eventually.of_forall fun t => intervalIntegral.integral_symm b t

abbrev TheThreePartialsOfTheMovingIntegral := @p813_l03

private theorem movingContribution (hf : Continuous (Function.uncurry f))
    (hu : ∀ t, HasDerivAt u (du t) t) (y : ℝ) :
    HasDerivAt (fun t => PartialIntegral f (u y) (u t) t) (f (u y) y * du y) y := by
  let k := fun s t => f ((u t - u y) * s + u y) t
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have ck : Continuous (Function.uncurry k) := by
    have h : Continuous (fun p : ℝ × ℝ => ((u p.2 - u y) * p.1 + u y, p.2)) :=
      ((((cu.comp continuous_snd).sub continuous_const).mul continuous_fst).add
        continuous_const).prodMk continuous_snd
    exact hf.comp h
  have ca : ContinuousAt (PartialIntegral k 0 1) y :=
    (theorem_12_8 (a := 0) (b := 1) (c := y - 1) (d := y + 1) ck.continuousOn).continuousAt
      (Icc_mem_nhds (sub_one_lt _) (lt_add_one _))
  have ha : PartialIntegral k 0 1 y = f (u y) y := by
    simp [PartialIntegral, p724_l16, k, intervalIntegral.integral_const]
  have he (t : ℝ) : PartialIntegral f (u y) (u t) t =
      (u t - u y) * PartialIntegral k 0 1 t := by
    have h := intervalIntegral.smul_integral_comp_mul_add
      (a := 0) (b := 1) (fun x => f x t) (u t - u y) (u y)
    simpa only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] using h.symm
  rw [hasDerivAt_iff_tendsto_slope, mul_comm, ← ha]
  apply ((hu y).tendsto_slope.mul (ca.tendsto.mono_left nhdsWithin_le_nhds)).congr'
  filter_upwards with t
  rw [slope_def_field, slope_def_field, he t, he y, sub_self, zero_mul, sub_zero]
  ring

theorem note_276_corrected (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g)) (hd : ∀ x t, HasDerivAt (f x) (g x t) t)
    (hu : ∀ t, HasDerivAt u (du t) t) (hv : ∀ t, HasDerivAt v (dv t) t) (y : ℝ) :
    HasDerivAt (fun t => ThreeVariableIntegral f (u t) (v t) t)
      (PartialIntegral g (u y) (v y) y + f (v y) y * dv y - f (u y) y * du y) y := by
  have h := (p813_l03 hf hg hd (u y) (v y) y).2.2
  apply ((h.fun_add (movingContribution hf hv y)).fun_sub
    (movingContribution hf hu y)).congr_of_eventuallyEq
  filter_upwards with t
  have hi (r s : ℝ) : IntervalIntegrable (fun x => f x t) volume r s :=
    (Parameter.slice hf t).intervalIntegrable _ _
  change (∫ x in u t..v t, f x t) =
    (∫ x in u y..v y, f x t) + (∫ x in v y..v t, f x t) - (∫ x in u y..u t, f x t)
  rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
    eq_sub_iff_add_eq, add_comm, intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

abbrev MovingEndpointChainRuleWithUpperEndpointEvaluation := @note_276_corrected

theorem exercise_12_3_3 (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g)) (hd : ∀ x t, HasDerivAt (f x) (g x t) t)
    (hu : ∀ t, HasDerivAt u (du t) t) (hv : ∀ t, HasDerivAt v (dv t) t) (y : ℝ) :
    OrientedRiemannIntegral (fun x => f x y) (u y) (v y) (PartialIntegral f (u y) (v y) y) ∧
    OrientedRiemannIntegral (fun x => g x y) (u y) (v y) (PartialIntegral g (u y) (v y) y) ∧
    HasDerivAt (fun t => ∫ x in u t..v t, f x t)
      ((∫ x in u y..v y, g x y) + f (v y) y * dv y - f (u y) y * du y) y :=
  ⟨Parameter.values hf _ _ _, Parameter.values hg _ _ _, note_276_corrected hf hg hd hu hv y⟩

abbrev LeibnizRuleForTwoMovingLimits := @exercise_12_3_3

/-- The printed upper term uses the lower endpoint. Even `f(x,y) = x`,
`u(y) = 0`, `v(y) = y` at `y = 1` gives derivative one rather than zero. -/
theorem note_276_counterexample :
    Continuous (fun p : ℝ × ℝ => p.1) ∧
    (∀ x y : ℝ, HasDerivAt (fun _ : ℝ => x) 0 y) ∧
    (∀ x : ℝ, HasDerivAt (fun t : ℝ => t) 1 x) ∧
    (∀ y : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 y) ∧
    Continuous (fun _ : ℝ => (0 : ℝ)) ∧ Continuous (fun _ : ℝ => (1 : ℝ)) ∧
    Continuous (fun _ : ℝ × ℝ => (0 : ℝ)) ∧ Continuous (fun _ : ℝ × ℝ => (1 : ℝ)) ∧
    (∀ t : ℝ, OrientedRiemannIntegral (fun x => x) 0 t (∫ x in (0 : ℝ)..t, x)) ∧
    HasDerivAt (fun t : ℝ => ∫ x in (0 : ℝ)..t, x) 1 1 ∧
    ¬ HasDerivAt (fun t : ℝ => ∫ x in (0 : ℝ)..t, x)
      ((∫ _ in (0 : ℝ)..1, (0 : ℝ)) + 0 * 1 - 0 * 0) 1 := by
  have h : HasDerivAt (fun t : ℝ => ∫ x in (0 : ℝ)..t, x) 1 1 :=
    (continuous_id.integral_hasStrictDerivAt (0 : ℝ) 1).hasDerivAt
  refine ⟨continuous_fst, fun x y => hasDerivAt_const y x, hasDerivAt_id',
    fun y => hasDerivAt_const y _, continuous_const, continuous_const, continuous_const,
    continuous_const, fun t => (Parameter.oriented (a := 0) (b := t) continuousOn_id).2,
    h, fun hbad => ?_⟩
  simpa using h.unique hbad

abbrev BothTermsCannotUseTheLowerEndpoint := note_276_counterexample

end Bruckner.ElementaryRealAnalysis.Chapter12
