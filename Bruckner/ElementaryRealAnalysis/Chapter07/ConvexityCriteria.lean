import Bruckner.ElementaryRealAnalysis.Chapter07.ConvexityDerivatives
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt

/-! §7.10. Calculus descriptions of the two shapes. Tangents and the strict
first-derivative criteria allow relative derivatives at included endpoints.
Corollary 7.35 concerns an open interval and ordinary derivatives. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set

variable {I : Set ℝ} {f D E : ℝ → ℝ}

theorem p470_l15 (hI : I.OrdConnected) (hc : ContinuousOn f I)
    (hd : ∀ x ∈ interior I, HasDerivWithinAt f (D x) (interior I) x)
    (he : ∀ x ∈ interior I, HasDerivWithinAt D (E x) (interior I) x) :
    ((∀ x ∈ interior I, 0 ≤ E x) → ConvexOn ℝ I f) ∧
    ((∀ x ∈ interior I, E x ≤ 0) → ConcaveOn ℝ I f) :=
  ⟨convexOn_of_hasDerivWithinAt2_nonneg hI.convex hc hd he,
    concaveOn_of_hasDerivWithinAt2_nonpos hI.convex hc hd he⟩

abbrev SecondDerivativeSignsDetermineUpwardAndDownwardBending := @p470_l15

/-- One polynomial realizing the three successive pieces in the sketch.
The figure specifies neither a formula nor numerical abscissas. -/
theorem figure_7_10 :
    let F : ℝ → ℝ := fun x => x ^ 4 - 6 * x ^ 2
    ConvexOn ℝ (Iic (-1)) F ∧ ConcaveOn ℝ (Icc (-1) 1) F ∧ ConvexOn ℝ (Ici 1) F ∧
      IsLocalMin F (-Real.sqrt 3) ∧ IsLocalMax F 0 ∧ IsLocalMin F (Real.sqrt 3) := by
  intro F
  let D : ℝ → ℝ := fun x => 4 * x ^ 3 - 12 * x
  let E : ℝ → ℝ := fun x => 12 * x ^ 2 - 12
  have hd (x : ℝ) : HasDerivAt F (D x) x := by
    have h := (hasDerivAt_id' x).pow 4
    apply (h.sub (((hasDerivAt_id' x).pow 2).const_mul 6)).congr_deriv
    dsimp [D]
    ring
  have he (x : ℝ) : HasDerivAt D (E x) x := by
    apply ((((hasDerivAt_id' x).pow 3).const_mul 4).sub ((hasDerivAt_id' x).const_mul 12)).congr_deriv
    dsimp [E]
    ring
  have shape (J : Set ℝ) (hJ : J.OrdConnected) :=
    p470_l15 (f := F) (D := D) (E := E) hJ (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => (he x).hasDerivWithinAt)
  have hmin (t : ℝ) (ht : t ^ 2 = 3) : IsLocalMin F t := by
    have hm : IsMinOn F univ t := by
      intro u _
      change t ^ 4 - 6 * t ^ 2 ≤ u ^ 4 - 6 * u ^ 2
      rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht]
      nlinarith [sq_nonneg (u ^ 2 - 3)]
    exact hm.isLocalMin Filter.univ_mem
  have hmax : IsMaxOn F (Icc (-1) 1) 0 := by
    intro u hu
    have hu' : u ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hu.2)]
    change (0 : ℝ) ^ 4 - 6 * 0 ^ 2 ≥ u ^ 4 - 6 * u ^ 2
    nlinarith [mul_le_mul_of_nonneg_left hu' (sq_nonneg u)]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  refine ⟨(shape (Iic (-1)) ordConnected_Iic).1 ?_,
    (shape (Icc (-1) 1) ordConnected_Icc).2 ?_, (shape (Ici 1) ordConnected_Ici).1 ?_,
    hmin _ (by rw [neg_sq, hs]), hmax.isLocalMax (Icc_mem_nhds (by norm_num) zero_lt_one),
    hmin _ hs⟩
  · intro x hx
    have hx' : x ≤ -1 := mem_Iic.mp (interior_subset hx)
    dsimp only [E]
    nlinarith [sq_nonneg (x + 1)]
  · intro x hx
    obtain ⟨hl, hr⟩ := (show x ∈ Icc (-1 : ℝ) 1 from interior_subset hx)
    dsimp only [E]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
  · intro x hx
    have hx' : 1 ≤ x := mem_Ici.mp (interior_subset hx)
    dsimp only [E]
    nlinarith [sq_nonneg (x - 1)]

abbrev UpDownUpGraphWithTwoMinimaAndAMaximum := figure_7_10

theorem p470_l18 (hI : I.OrdConnected) (hd : DifferentiableOn ℝ f I) :
    (StrictConvexOn ℝ I f ↔ StrictMonoOn (derivWithin f I) I) ∧
    (StrictConcaveOn ℝ I f ↔ StrictAntiOn (derivWithin f I) I) := by
  have hder (x : ℝ) (hx : x ∈ interior I) : derivWithin f I x = deriv f x :=
    derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨⟨fun hf => hf.strictMonoOn_derivWithin hd, fun hm => ?_⟩,
    ⟨fun hf => hf.strictAntiOn_derivWithin hd, fun hm => ?_⟩⟩
  · apply StrictMonoOn.strictConvexOn_of_deriv hI.convex hd.continuousOn
    intro x hx y hy hxy
    rw [← hder x hx, ← hder y hy]
    exact hm (interior_subset hx) (interior_subset hy) hxy
  · apply StrictAntiOn.strictConcaveOn_of_deriv hI.convex hd.continuousOn
    intro x hx y hy hxy
    rw [← hder x hx, ← hder y hy]
    exact hm (interior_subset hx) (interior_subset hy) hxy

abbrev StrictDerivativeOrdersCharacterizeStrictBending := @p470_l18

theorem p470_l18_sufficient (hI : I.OrdConnected) (hd : DifferentiableOn ℝ f I) :
    (StrictMonoOn (derivWithin f I) I → ConvexOn ℝ I f) ∧
    (StrictAntiOn (derivWithin f I) I → ConcaveOn ℝ I f) :=
  ⟨fun hm => ((p470_l18 hI hd).1.mpr hm).convexOn,
    fun ha => ((p470_l18 hI hd).2.mpr ha).concaveOn⟩

abbrev IncreasingOrDecreasingDerivativeSufficesForBending := @p470_l18_sufficient

theorem p470_l18_obstruction :
    let f : ℝ → ℝ := fun _ => 0
    Differentiable ℝ f ∧ ConvexOn ℝ univ f ∧ ConcaveOn ℝ univ f ∧
      ¬ StrictMonoOn (deriv f) univ ∧ ¬ StrictAntiOn (deriv f) univ := by
  intro f
  refine ⟨differentiable_const _, convexOn_const _ convex_univ, concaveOn_const _ convex_univ,
    fun hm => ?_, fun ha => ?_⟩
  · have h := hm (mem_univ _) (mem_univ _) (show (0 : ℝ) < 1 from zero_lt_one)
    simp [f] at h
  · have h := ha (mem_univ _) (mem_univ _) (show (0 : ℝ) < 1 from zero_lt_one)
    simp [f] at h

abbrev ConstantGraphDoesNotRequireStrictDerivativeOrder := p470_l18_obstruction

theorem p470_l19 (hI : I.OrdConnected) (hd : ∀ x ∈ I, HasDerivWithinAt f (D x) I x) :
    ConvexOn ℝ I f ↔ ∀ x ∈ I, ∀ y ∈ I, f x + D x * (y - x) ≤ f y := by
  constructor
  · intro hf x hx y hy
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have h := hf.le_slope_of_hasDerivWithinAt hx hy hxy (hd x hx)
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at h
      linarith
    · simp
    · have h := hf.slope_le_of_hasDerivWithinAt hy hx hyx (hd x hx)
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hyx)] at h
      linarith
  · intro ht
    apply convexOn_of_slope_mono_adjacent hI.convex
    intro x z y hx hy hxz hzy
    have hz : z ∈ I := hI.out hx hy ⟨hxz.le, hzy.le⟩
    refine le_trans (b := D z) ?_ ?_
    · rw [div_le_iff₀ (sub_pos.mpr hxz)]
      linarith [ht z hz x hx]
    · rw [le_div_iff₀ (sub_pos.mpr hzy)]
      linarith [ht z hz y hy]

abbrev ConvexIffEveryTangentSupportsFromBelow := @p470_l19

theorem p470_l20 (hI : I.OrdConnected) (hd : ∀ x ∈ I, HasDerivWithinAt f (D x) I x) :
    ConcaveOn ℝ I f ↔ ∀ x ∈ I, ∀ y ∈ I, f y ≤ f x + D x * (y - x) := by
  rw [← neg_convexOn_iff, p470_l19 (f := -f) (D := -D) hI (fun x hx => (hd x hx).neg)]
  simp only [Pi.neg_apply, neg_mul, ← neg_add, neg_le_neg_iff]

abbrev ConcaveIffEveryTangentSupportsFromAbove := @p470_l20

theorem corollary_7_35_i (hI : I.OrdConnected) (ho : IsOpen I)
    (hd : DifferentiableOn ℝ f I) : ConvexOn ℝ I f ↔ MonotoneOn (deriv f) I := by
  constructor
  · intro hf
    have he (x : ℝ) (hx : x ∈ I) : derivWithin f (Ioi x) x = deriv f x :=
      (hd.differentiableAt (ho.mem_nhds hx)).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffWithinAt_Ioi x)
    intro x hx y hy hxy
    rw [← he x hx, ← he y hy]
    exact (p473_l04 ho hf).1 hx hy hxy
  · exact fun hm => MonotoneOn.convexOn_of_deriv hI.convex hd.continuousOn
      (hd.mono interior_subset) (hm.mono interior_subset)

abbrev FirstDerivativeTestForConvexity := @corollary_7_35_i

theorem corollary_7_35_ii (hI : I.OrdConnected) (ho : IsOpen I)
    (hd : DifferentiableOn ℝ f I) (he : DifferentiableOn ℝ (deriv f) I) :
    ConvexOn ℝ I f ↔ ∀ x ∈ I, 0 ≤ deriv (deriv f) x := by
  rw [corollary_7_35_i hI ho hd]
  constructor
  · intro hm x hx
    rw [← derivWithin_of_mem_nhds (f := deriv f) (ho.mem_nhds hx)]
    exact hm.derivWithin_nonneg
  · exact fun hp => monotoneOn_of_deriv_nonneg hI.convex he.continuousOn
      (he.mono interior_subset) (fun x hx => hp x (interior_subset hx))

abbrev SecondDerivativeTestForConvexity := @corollary_7_35_ii

theorem p470_l17 (hI : I.OrdConnected) (ho : IsOpen I) (hd : DifferentiableOn ℝ f I) :
    (ConcaveOn ℝ I f ↔ AntitoneOn (deriv f) I) ∧
    (DifferentiableOn ℝ (deriv f) I →
      (ConcaveOn ℝ I f ↔ ∀ x ∈ I, deriv (deriv f) x ≤ 0)) := by
  have hm : ConcaveOn ℝ I f ↔ AntitoneOn (deriv f) I :=
    ⟨fun hf => hf.antitoneOn_deriv fun _ hx => hd.differentiableAt (ho.mem_nhds hx),
      fun ha => AntitoneOn.concaveOn_of_deriv hI.convex hd.continuousOn
        (hd.mono interior_subset) (ha.mono interior_subset)⟩
  refine ⟨hm, fun he => ?_⟩
  rw [hm]
  constructor
  · intro ha x hx
    rw [← derivWithin_of_mem_nhds (f := deriv f) (ho.mem_nhds hx)]
    exact ha.derivWithin_nonpos
  · exact fun hn => antitoneOn_of_deriv_nonpos hI.convex he.continuousOn
      (he.mono interior_subset) (fun x hx => hn x (interior_subset hx))

abbrev FirstAndSecondDerivativeTestsForConcavity := @p470_l17

end Bruckner.ElementaryRealAnalysis.Chapter07
