import Bruckner.ElementaryRealAnalysis.Chapter05.MonotoneLimitsExercises
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field

/-! §7.3.3. Computing an inverse derivative and proving it exists are different steps. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

variable {I J : Set ℝ} {f g : ℝ → ℝ} {x y d e : ℝ}

/-- The two identities; the maps' domains and codomains are specified by `MapsTo`. -/
abbrev p438_l50 (g f : ℝ → ℝ) (I J : Set ℝ) := InvOn g f I J

abbrev InverseOnTwoDomains := p438_l50

theorem p438_l53 :
    BijOn f I J ↔ ∃ g : ℝ → ℝ, MapsTo f I J ∧ MapsTo g J I ∧ p438_l50 g f I J := by
  constructor
  · intro h
    exact ⟨Function.invFunOn f I, h.mapsTo, h.surjOn.mapsTo_invFunOn, h.invOn_invFunOn⟩
  · rintro ⟨g, hf, hg, hi⟩
    exact InvOn.bijOn hi hf hg

abbrev BijectionExactlyWhenAnInverseExists := @p438_l53

theorem p439_l04 (hm : MapsTo f I J) (hs : SurjOn f I J)
    (h : ∀ a ∈ I, ∀ b, f a = b → g b = a) :
    p438_l50 g f I J ∧ BijOn f I J ∧ BijOn g J I := by
  have hl : LeftInvOn g f I := fun a ha => h a ha _ rfl
  have hi : InvOn g f I J := ⟨hl, hs.leftInvOn_of_rightInvOn hl⟩
  have hg := hl.mapsTo hs
  exact ⟨hi, hi.bijOn hm hg, hi.symm.bijOn hg hm⟩

abbrev ReverseAnOntoMapInBothDirections := @p439_l04

theorem p439_l08 (hx : x ∈ I) (hu : UniqueDiffWithinAt ℝ I x)
    (hm : MapsTo f I J) (hi : LeftInvOn g f I)
    (hf : HasDerivWithinAt f d I x) (hg : HasDerivWithinAt g e J (f x)) :
    e * d = 1 ∧ d ≠ 0 ∧ e = 1 / d := by
  have hc : HasDerivWithinAt id (e * d) I x :=
    (hg.comp x hf hm).congr_of_mem (fun _ ha => (hi ha).symm) hx
  have he := hu.eq_deriv I hc (hasDerivWithinAt_id x I)
  have hd : d ≠ 0 := by
    intro h
    simp [h] at he
  exact ⟨he, hd, (eq_div_iff hd).mpr he⟩

abbrev ChainRuleForTwoDifferentiableInverses := @p439_l08

/-- A continuous strictly increasing bijection can have a horizontal tangent. -/
theorem p438_l54_counterexample :
    ∃ g : ℝ → ℝ, InvOn g (fun t => t ^ 3) (Icc (-1) 1) (Icc (-1) 1) ∧
      MapsTo (fun t : ℝ => t ^ 3) (Icc (-1) 1) (Icc (-1) 1) ∧
      MapsTo g (Icc (-1) 1) (Icc (-1) 1) ∧ ContinuousOn g (Icc (-1) 1) ∧
      HasDerivWithinAt (fun t : ℝ => t ^ 3) 0 (Icc (-1) 1) 0 ∧
      ¬ DifferentiableWithinAt ℝ g (Icc (-1) 1) 0 := by
  have hm : StrictMono (fun t : ℝ => t ^ 3) := (show Odd (3 : ℕ) from ⟨1, rfl⟩).strictMono_pow
  have hb := Chapter05.exercise_5_9_16 (f := fun t : ℝ => t ^ 3) (a := -1) (b := 1) (by norm_num)
    (continuous_pow 3).continuousOn (hm.strictMonoOn _)
  norm_num at hb
  obtain ⟨hf, g, hi, hg, _, hc⟩ := hb
  have hd : HasDerivWithinAt (fun t : ℝ => t ^ 3) 0 (Icc (-1) 1) 0 := by
    simpa using (hasDerivWithinAt_pow (s := Icc (-1) 1) 3 (0 : ℝ))
  refine ⟨g, hi, hf.mapsTo, hg, hc, hd, ?_⟩
  intro h
  have hx : (0 : ℝ) ∈ Icc (-1) 1 := by norm_num
  have h' : HasDerivWithinAt g (derivWithin g (Icc (-1) 1) 0) (Icc (-1) 1) (0 ^ 3) := by
    simpa using h.hasDerivWithinAt
  exact (p439_l08 hx (uniqueDiffOn_Icc (by norm_num) 0 hx) hf.mapsTo hi.1 hd h').2.1 rfl

abbrev CubeHasNoFiniteInverseSlopeAtZero := p438_l54_counterexample

private theorem inverseSecants (hy : y ∈ J) (hm : MapsTo g J I) (hi : RightInvOn g f J)
    (hc : ContinuousWithinAt g J y) (hf : HasDerivWithinAt f d I (g y)) :
    Tendsto (fun z => (slope g y z)⁻¹) (𝓝[J \ {y}] y) (𝓝 d) := by
  have ht : Tendsto g (𝓝[J \ {y}] y) (𝓝[I \ {g y}] (g y)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(hc.mono sdiff_subset).tendsto, ?_⟩
    refine eventually_nhdsWithin_of_forall fun z hz => ⟨hm hz.1, ?_⟩
    intro he
    exact hz.2 ((hi hz.1).symm.trans ((congrArg f (show g z = g y from he)).trans (hi hy)))
  refine ((hasDerivWithinAt_iff_tendsto_slope.mp hf).comp ht).congr' ?_
  apply eventually_nhdsWithin_of_forall
  intro z hz
  simp only [Function.comp_apply, slope_def_field, hi hz.1, hi hy, inv_div]

/-- The inverse must approach the correct preimage. No two-sided neighborhood is needed. -/
theorem p438_l54_corrected (hy : y ∈ J) (hm : MapsTo g J I) (hi : RightInvOn g f J)
    (hc : ContinuousWithinAt g J y) (hf : HasDerivWithinAt f d I (g y)) (hd : d ≠ 0) :
    HasDerivWithinAt g (1 / d) J y := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  simpa only [inv_inv, one_div] using (inverseSecants hy hm hi hc hf).inv₀ hd

abbrev ContinuousInverseAtANonzeroSlope := @p438_l54_corrected

/-- Reflection of a horizontal tangent. Monotonicity specifies the sign of infinity. -/
theorem exercise_7_3_19_vertical (hy : y ∈ J) (hu : UniqueDiffWithinAt ℝ J y)
    (hm : MapsTo g J I) (hi : RightInvOn g f J) (hc : ContinuousWithinAt g J y)
    (hf : HasDerivWithinAt f 0 I (g y)) :
    ¬ DifferentiableWithinAt ℝ g J y ∧
    (StrictMonoOn g J →
      Tendsto (fun z => (g z - g y) / (z - y)) (𝓝[J \ {y}] y) atTop) ∧
    (StrictAntiOn g J →
      Tendsto (fun z => (g z - g y) / (z - y)) (𝓝[J \ {y}] y) atBot) := by
  have ht := inverseSecants hy hm hi hc hf
  refine ⟨?_, ?_, ?_⟩
  · intro hg
    have he := (p439_l08 hy hu hm hi hg.hasDerivWithinAt hf).1
    simp at he
  · intro h
    have hs : Tendsto (fun z => (slope g y z)⁻¹) (𝓝[J \ {y}] y) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
      exact eventually_nhdsWithin_of_forall fun z hz =>
        inv_pos.mpr (h.slope_pos hy hz.1 (show z ≠ y from hz.2).symm)
    simpa only [Function.comp_def, inv_inv, slope_def_field] using
      tendsto_inv_nhdsGT_zero.comp hs
  · intro h
    have hs : Tendsto (fun z => (slope g y z)⁻¹) (𝓝[J \ {y}] y) (𝓝[<] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
      exact eventually_nhdsWithin_of_forall fun z hz =>
        inv_lt_zero.mpr (h.slope_neg hy hz.1 (show z ≠ y from hz.2).symm)
    simpa only [Function.comp_def, inv_inv, slope_def_field] using
      tendsto_inv_nhdsLT_zero.comp hs

abbrev VerticalInverseTangentWithSignedInfiniteSlope := @exercise_7_3_19_vertical

theorem p440_l04 :
    HasDerivAt (fun t : ℝ => t ^ 2) 2 1 ∧
      ¬ ∃ g : ℝ → ℝ, LeftInvOn g (fun t => t ^ 2) univ := by
  refine ⟨by simpa using hasDerivAt_pow 2 (1 : ℝ), ?_⟩
  rintro ⟨g, h⟩
  have he := h.injOn (mem_univ (-1)) (mem_univ 1) (by norm_num)
  norm_num at he

abbrev OneNonzeroSlopeDoesNotGiveAGlobalInverse := p440_l04

theorem exercise_7_3_20 :
    StrictMono Real.exp ∧ range Real.exp = Ioi 0 ∧
      InvOn Real.log Real.exp univ (Ioi 0) ∧
      BijOn Real.exp univ (Ioi 0) ∧ BijOn Real.log (Ioi 0) univ := by
  have hi : InvOn Real.log Real.exp univ (Ioi 0) :=
    ⟨fun a _ => Real.log_exp a, fun _ hz => Real.exp_log hz⟩
  have hm : MapsTo Real.exp univ (Ioi 0) := fun a _ => Real.exp_pos a
  have hl : MapsTo Real.log (Ioi 0) univ := fun _ _ => mem_univ _
  exact ⟨Real.exp_strictMono, Real.range_exp, hi, hi.bijOn hm hl, hi.symm.bijOn hl hm⟩

abbrev ExponentialBijectionAndLogarithmRange := exercise_7_3_20

theorem example_7_12 {z : ℝ} (hz : 0 < z) :
    HasDerivAt Real.log (1 / z) z := by
  have hi := exercise_7_3_20.2.2.1
  have hd : HasDerivAt Real.exp z (Real.log z) :=
    (Real.hasDerivAt_exp _).congr_deriv (hi.2 hz)
  rw [one_div]
  exact HasDerivAt.of_local_left_inverse (Real.continuousAt_log hz.ne') hd hz.ne'
    (eventually_of_mem (Ioi_mem_nhds hz) fun _ ha => hi.2 ha)

abbrev LogarithmDerivativeByInvertingExponential := @example_7_12

end Bruckner.ElementaryRealAnalysis.Chapter07
