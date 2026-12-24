import Lebl.TastyBitsOfSeveralComplexVariables.Chapter00.Jordan

/-!
# The Cauchy–Pompeiu formula

We represent the positively oriented boundary by Lebl's finite cycle
description on p. 205. On deleting a small closed disc, its circle is
subtracted, both in the integral and in the winding number.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter00 JordanGreen AppendixB Filter Set Function Complex Metric MeasureTheory
open scoped Topology Real

/-- The oriented boundary as a cycle, in the convention of Appendix B.
Only the trace and total index matter, so a parametrization can be
subdivided or changed without changing the formula. -/
structure PositiveBoundary (U : Set ℂ) (Γ : Cycle) : Prop where
  trace : (Contour.ofCycle Γ).K = frontier U
  inside : ∀ z ∈ U, CycleIndex Γ z = 1
  outside : ∀ z ∉ closure U, CycleIndex Γ z = 0

namespace Pompeiu

variable {U : Set ℂ} {Γ : Cycle} {z : ℂ} {r : ℝ} {f : ℂ → ℂ}

lemma cycleCover (Γ : Cycle) : SmallCover (Contour.ofCycle Γ).K := by
  suffices ∀ S : Finset (Fin Γ.n), SmallCover (⋃ j ∈ S, Trace (Γ.path j)) by
    simpa only [Contour.ofCycle,Finset.mem_univ,iUnion_true] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty,iUnion_false,iUnion_empty]
    exact ⟨1,one_pos,fun _ _ _ => ⟨[],by simp,by simp,by simp⟩⟩
  | @insert j S _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (traceCover (Γ.path j)).union ih

lemma cycleGreen (Γ : Cycle) (smooth : ContDiff ℝ 1 f) (compact : HasCompactSupport f) :
    Integrable (fun w => Dbar f w * (Contour.ofCycle Γ).index w) ∧
      (Contour.ofCycle Γ).J f = (2 * I) * ∫ w, Dbar f w * (Contour.ofCycle Γ).index w := by
  let kernel (j : Fin Γ.n) (w : ℂ) := Dbar f w * Winding (Γ.path j) w
  have finite (j) (_ : j ∈ Finset.univ) : Integrable (kernel j) :=
    (smoothGreenIntegrable (Γ.path j) smooth compact).1
  have split : (fun w => Dbar f w * (Contour.ofCycle Γ).index w) =
      fun w => ∑ j, kernel j w := by
    simp only [Contour.index_cycle,CycleIndex,p205_l39,Finset.mul_sum,kernel]
  rw [split]
  refine ⟨integrable_finsetSum _ finite,?_⟩
  rw [integral_finsetSum _ finite,Finset.mul_sum]
  change (∑ j, LineIntegral (Γ.path j) f) = _
  apply Finset.sum_congr rfl
  exact fun j _ => smoothGreen (Γ.path j) smooth compact

lemma differenceGreen (Γ : Cycle) (z : ℂ) (hr : 0 < r)
    (g : ℂ → ℂ) (smooth : ContDiff ℝ 1 g) (compact : HasCompactSupport g) :
    ((Contour.ofCycle Γ).difference (ringPath z hr) 1).J g =
      (2 * I) * ∫ w, Dbar g w * ((Contour.ofCycle Γ).difference (ringPath z hr) 1).index w := by
  obtain ⟨outerFinite,outer⟩ := cycleGreen Γ smooth compact
  obtain ⟨innerFinite,inner⟩ := smoothGreenIntegrable (circle z hr) smooth compact
  have index (w) : ((Contour.ofCycle Γ).difference (ringPath z hr) 1).index w =
      (Contour.ofCycle Γ).index w - Winding (circle z hr) w := by
    rw [Contour.index_difference,one_mul]; rfl
  change (Contour.ofCycle Γ).J g - 1 * LineIntegral (circle z hr) g = _
  simp only [index,mul_sub,one_mul]
  rw [integral_sub outerFinite innerFinite,outer,inner,mul_sub]

lemma excisedBoundary (opened : IsOpen U) (fit : closedBall z r ⊆ U) (hr : 0 < r) :
    frontier U ∪ sphere z r = frontier (U \ closedBall z r) := by
  rw [sdiff_eq,← frontier_closedBall z hr.ne',← frontier_compl (closedBall z r)]
  refine Subset.antisymm ?_ ((frontier_inter_subset _ _).trans
    (union_subset_union inter_subset_left inter_subset_right))
  rintro w (outer|inner)
  · have outside : w ∉ closedBall z r := fun member =>
      outer.2 (opened.interior_eq.symm ▸ fit member)
    refine ⟨?_,fun h => outer.2 (interior_mono inter_subset_left h)⟩
    rw [inter_comm]
    exact isClosed_closedBall.isOpen_compl.inter_closure ⟨outside,outer.1⟩
  have onBall : w ∈ closedBall z r := by
    rw [frontier_compl] at inner
    exact closure_minimal Subset.rfl isClosed_closedBall inner.1
  exact ⟨opened.inter_closure ⟨fit onBall,inner.1⟩,
    fun h => inner.2 (interior_mono inter_subset_right h)⟩

lemma excisedGreen (opened : IsOpen U) (bounded : Bornology.IsBounded U)
    (boundary : PositiveBoundary U Γ) (fit : closedBall z r ⊆ U) (hr : 0 < r)
    (continuous : ContinuousOn f (closure (U \ closedBall z r)))
    (regular : ContDiffOn ℝ 1 f (U \ closedBall z r))
    {B : ℝ} (bound : ∀ w ∈ U \ closedBall z r, ‖Dbar f w‖ ≤ B)
    (finite : IntegrableOn (Dbar f) (U \ closedBall z r)) :
    (Contour.ofCycle Γ).J f - (∮ w in C(z,r), f w) =
      (2*I) * ∫ w in U \ closedBall z r, Dbar f w := by
  let A := (Contour.ofCycle Γ).difference (ringPath z hr) 1
  have trace : A.K = frontier (U \ closedBall z r) := by
    change (Contour.ofCycle Γ).K ∪ (ringPath z hr).K = _
    rw [boundary.trace,ring_trace,excisedBoundary opened fit hr]
  have null : volume A.K = 0 := by
    have outer : volume (Contour.ofCycle Γ).K = 0 := measure_iUnion_null fun j =>
      nullTrace (Γ.path j)
    exact measure_union_null outer (nullTrace (circle z hr))
  have inside (w) (hw : w ∈ U \ closedBall z r) : A.index w = 1 := by
    rw [Contour.index_difference,Contour.index_cycle,boundary.inside w hw.1,
      ring_index_out z hr hw.2,mul_zero,sub_zero]
  have outside (w) (off : w ∉ A.K) (hw : w ∉ U \ closedBall z r) : A.index w = 0 := by
    rw [Contour.index_difference,Contour.index_cycle,one_mul]
    by_cases h : w ∈ U
    · have inBall : w ∈ ball z r := by
        have closed : w ∈ closedBall z r := Classical.byContradiction fun no => hw ⟨h,no⟩
        apply mem_ball.mpr
        apply lt_of_le_of_ne (mem_closedBall.mp closed)
        intro eq
        apply off
        right
        rw [ring_trace]
        exact mem_sphere.mpr eq
      rw [boundary.inside w h,ring_index_in z hr inBall,sub_self]
    have out : w ∉ closure U := by
      intro member
      apply off
      left
      rw [boundary.trace]
      exact ⟨member,fun hi => h (interior_subset hi)⟩
    rw [boundary.outside w out,ring_index_out z hr (fun hb => h (fit hb)),sub_self]
  have formula := green A (opened.sdiff isClosed_closedBall) (bounded.subset sdiff_subset)
    trace ((cycleCover Γ).union (traceCover (circle z hr))) null inside outside
    (differenceGreen Γ z hr) continuous regular bound finite
  change (Contour.ofCycle Γ).J f - 1 * (ringPath z hr).J f = _ at formula
  rwa [one_mul,ring_integral] at formula

lemma continuousBar (opened : IsOpen U) (regular : ContDiffOn ℝ 1 f U) :
    ContinuousOn (Dbar f) U := by
  have cont := regular.continuousOn_fderiv_of_isOpen opened (by simp)
  exact ((cont.clm_apply continuousOn_const).add
    (continuousOn_const.mul (cont.clm_apply continuousOn_const))).div_const 2

lemma barBound {B : ℝ} (partials : ∀ w ∈ U, ‖fderiv ℝ f w 1‖ ≤ B ∧ ‖fderiv ℝ f w I‖ ≤ B) :
    ∀ w ∈ U, ‖Dbar f w‖ ≤ B := by
  intro w hw
  obtain ⟨horizontal,vertical⟩ := partials w hw
  rw [Dbar,p007_l61,norm_div,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_I,one_mul]
  linarith

-- The same bounds apply outside a deleted disc and on the entire
-- domain when the pole is exterior. They require no boundary derivative.
lemma quotientAway (opened : IsOpen U) (bounded : Bornology.IsBounded U)
    (continuous : ContinuousOn f (closure U)) (regular : ContDiffOn ℝ 1 f U)
    {B : ℝ} (partials : ∀ w ∈ U, ‖fderiv ℝ f w 1‖ ≤ B ∧ ‖fderiv ℝ f w I‖ ≤ B)
    {V : Set ℂ} (sub : V ⊆ U) (openV : IsOpen V) (hr : 0 < r)
    (avoid : closure V ⊆ (ball z r)ᶜ) :
    let q := fun w => f w / (w-z)
    ContinuousOn q (closure V) ∧ ContDiffOn ℝ 1 q V ∧
      (∀ w ∈ V, ‖Dbar q w‖ ≤ B/r) ∧ IntegrableOn (Dbar q) V ∧
      EqOn (Dbar q) (fun w => Dbar f w / (w-z)) V := by
  let q := fun w => f w / (w-z)
  have bound := barBound partials
  have distinct (w) (hw : w ∈ closure V) : w ≠ z :=
    ne_of_mem_of_not_mem (mem_ball_self hr) (avoid hw) |>.symm
  have cont : ContinuousOn q (closure V) :=
    (continuous.mono (closure_mono sub)).div (continuousOn_id.sub continuousOn_const)
      (fun w hw => sub_ne_zero.mpr (distinct w hw))
  have smooth : ContDiffOn ℝ 1 q V := by
    intro w hw
    simp only [q,div_eq_mul_inv]
    exact (regular.mono sub w hw).mul
      (((contDiffAt_id.sub contDiffAt_const).inv
        (sub_ne_zero.mpr (distinct w (subset_closure hw)))).contDiffWithinAt)
  have density : EqOn (Dbar q) (fun w => Dbar f w / (w-z)) V := fun w hw =>
    p131_l32 ((regular.differentiableOn one_ne_zero).differentiableAt
      (opened.mem_nhds (sub hw))) (distinct w (subset_closure hw))
  have estimate (w) (hw : w ∈ V) : ‖Dbar q w‖ ≤ B/r := by
    rw [density hw,norm_div]
    have far : r ≤ ‖w-z‖ := (not_lt.mp (mt mem_ball_iff_norm.mpr (avoid (subset_closure hw))))
    exact (div_le_div_of_nonneg_left (norm_nonneg _) hr far).trans
      (div_le_div_of_nonneg_right (bound w (sub hw)) hr.le)
  have finite := (exercise_4_1_1 opened bounded (continuousBar opened regular) bound z).mono_set sub
  exact ⟨cont,smooth,estimate,finite.congr_fun density.symm openV.measurableSet,density⟩

-- Green's identity on the original positive boundary, with no excision.
lemma boundaryGreen (opened : IsOpen U) (bounded : Bornology.IsBounded U)
    (boundary : PositiveBoundary U Γ) (continuous : ContinuousOn f (closure U))
    (regular : ContDiffOn ℝ 1 f U) {B : ℝ} (bound : ∀ w ∈ U, ‖Dbar f w‖ ≤ B)
    (finite : IntegrableOn (Dbar f) U) :
    (Contour.ofCycle Γ).J f = (2*I) * ∫ w in U, Dbar f w := by
  have null : volume (Contour.ofCycle Γ).K = 0 := measure_iUnion_null fun j =>
    nullTrace (Γ.path j)
  refine green (Contour.ofCycle Γ) opened bounded boundary.trace (cycleCover Γ) null
    ?_ ?_ (fun _ smooth compact => (cycleGreen Γ smooth compact).2)
    continuous regular bound finite
  · intro w hw
    rw [Contour.index_cycle,boundary.inside w hw]
  intro w off outside
  rw [Contour.index_cycle]
  apply boundary.outside
  intro member
  apply off
  rw [boundary.trace]
  exact ⟨member,fun h => outside (interior_subset h)⟩

-- On the oriented basis (1,i), d(q dw) evaluates to
-- dq(1) i - dq(i). The two terms containing Dz cancel.
def exteriorDensity (q : ℂ → ℂ) (w : ℂ) :=
  fderiv ℝ q w 1 * I - fderiv ℝ q w I

lemma exteriorDensity_eq (q : ℂ → ℂ) (w : ℂ) :
    exteriorDensity q w = (2 * I) * Dbar q w := by
  rw [exteriorDensity,p130_l31,p130_l31,map_one,conj_I]
  ring

end Pompeiu
open Pompeiu

variable {U : Set ℂ} {Γ : Cycle} {z : ℂ} {r : ℝ} {f : ℂ → ℂ}

-- Use the quotient only on the excised region, where its denominator
-- stays uniformly away from zero, even on the closure.
theorem p131_l11 (opened : IsOpen U) (bounded : Bornology.IsBounded U)
    (boundary : PositiveBoundary U Γ) (fit : closedBall z r ⊆ U) (hr : 0 < r)
    (continuous : ContinuousOn f (closure U)) (regular : ContDiffOn ℝ 1 f U)
    {B : ℝ} (partials : ∀ w ∈ U, ‖fderiv ℝ f w 1‖ ≤ B ∧ ‖fderiv ℝ f w I‖ ≤ B) :
    let q := fun w => f w / (w-z)
    (Contour.ofCycle Γ).J q - (∮ w in C(z,r), q w) =
        (∫ w in U \ closedBall z r, exteriorDensity q w) ∧
      (∫ w in U \ closedBall z r, exteriorDensity q w) =
        (2*I) * ∫ w in U \ closedBall z r, Dbar f w / (w-z) := by
  dsimp only
  let V := U \ closedBall z r
  let q := fun w => f w / (w-z)
  have sub : V ⊆ U := sdiff_subset
  have openV : IsOpen V := opened.sdiff isClosed_closedBall
  have avoid : closure V ⊆ (ball z r)ᶜ :=
    closure_minimal (fun _ hw h => hw.2 (ball_subset_closedBall h)) isOpen_ball.isClosed_compl
  obtain ⟨cont,smooth,estimate,finite,density⟩ :=
    quotientAway opened bounded continuous regular partials sub openV hr avoid
  have exterior : (∫ w in V, exteriorDensity q w) = (2*I) * ∫ w in V, Dbar q w := by
    simp only [exteriorDensity_eq,integral_const_mul]
  refine ⟨?_,exterior.trans ?_⟩
  · exact (excisedGreen opened bounded boundary fit hr cont smooth estimate finite).trans exterior.symm
  rw [setIntegral_congr_fun openV.measurableSet density]
abbrev StokesOnExcisedDomain := @p131_l11

namespace Pompeiu

-- Parametrize the inner circle and cancel the pole against the velocity.
-- Periodicity puts the integral on the interval used in the circle limit.
lemma normalizedCircle (f : ℂ → ℂ) (z : ℂ) (hr : 0 < r) :
    period⁻¹ * (∮ w in C(z,r), f w / (w-z)) =
      (2*π : ℂ)⁻¹ * ∫ t in (-π)..π, f (z + (r:ℂ) * ray t) := by
  have cancel : (∮ w in C(z,r), f w / (w-z)) =
      I * ∫ t in (0:ℝ)..2*π, f (circleMap z r t) := by
    rw [circleIntegral,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    have nz := sub_ne_zero.mpr (circleMap_ne_center (c := z) (θ := t) hr.ne')
    simp only [smul_eq_mul,deriv_circleMap,← circleMap_sub_center z]
    field_simp
  have shift := ((periodic_circleMap z r).comp f).intervalIntegral_add_eq 0 (-π)
  rw [zero_add,show -π + 2*π = π by ring] at shift
  rw [cancel]
  simp only [comp_apply] at shift
  rw [shift]
  simp only [circleMap,ray,zero_add,ofReal_one,one_mul,period]
  field_simp

end Pompeiu

theorem theorem_4_1_1 {U : Set ℂ} (opened : IsOpen U) (bounded : Bornology.IsBounded U)
    {Γ : Cycle} (boundary : PositiveBoundary U Γ)
    {f : ℂ → ℂ} (continuous : ContinuousOn f (closure U)) (regular : ContDiffOn ℝ 1 f U)
    {B : ℝ} (partials : ∀ w ∈ U, ‖fderiv ℝ f w 1‖ ≤ B ∧ ‖fderiv ℝ f w I‖ ≤ B)
    {z : ℂ} (inside : z ∈ U) :
    f z = period⁻¹ * (Contour.ofCycle Γ).J (fun w => f w / (w-z)) +
      areaTerm U (Dbar f) z := by
  have bound := Pompeiu.barBound partials
  have finite := exercise_4_1_1 opened bounded (Pompeiu.continuousBar opened regular) bound z
  -- The normalized inner integral tends to f z. Integrability of the
  -- simple pole gives the full area term as the deleted disc shrinks.
  have circleLimit := p131_l57 opened (continuous.mono subset_closure) inside
  have areaLimit := p131_l38 opened finite z
  obtain ⟨R,positive,fit⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (opened.mem_nhds inside)
  unfold areaTerm
  refine tendsto_nhds_unique_of_eventuallyEq circleLimit
    (tendsto_const_nhds.add (areaLimit.const_mul (-(π:ℂ)⁻¹))) ?_
  filter_upwards [Ioo_mem_nhdsGT positive] with r hr
  obtain ⟨stokes,area⟩ := p131_l11 opened bounded boundary
    ((closedBall_subset_closedBall hr.2.le).trans fit) hr.1 continuous regular partials
  have compare := stokes.trans area
  rw [← Pompeiu.normalizedCircle f z hr.1]
  rw [← show period⁻¹ * (2*I) = (π:ℂ)⁻¹ by unfold period; field_simp]
  linear_combination -period⁻¹ * compare

abbrev CauchyPompeiu := @theorem_4_1_1

-- A pole outside the closure leaves a whole disc disjoint from the
-- domain. Green's identity therefore has no inner circle contribution.
theorem exercise_4_1_4 (opened : IsOpen U) (bounded : Bornology.IsBounded U)
    (boundary : PositiveBoundary U Γ)
    (continuous : ContinuousOn f (closure U)) (regular : ContDiffOn ℝ 1 f U)
    {B : ℝ} (partials : ∀ w ∈ U, ‖fderiv ℝ f w 1‖ ≤ B ∧ ‖fderiv ℝ f w I‖ ≤ B)
    (outside : z ∉ closure U) :
    period⁻¹ * (Contour.ofCycle Γ).J (fun w => f w / (w-z)) +
      areaTerm U (Dbar f) z = 0 := by
  obtain ⟨r,positive,disjoint⟩ := Metric.mem_nhds_iff.mp
    (isClosed_closure.isOpen_compl.mem_nhds outside)
  have avoid : closure U ⊆ (ball z r)ᶜ := fun _ member near => disjoint near member
  obtain ⟨cont,smooth,estimate,finite,density⟩ :=
    quotientAway opened bounded continuous regular partials Subset.rfl opened positive avoid
  have formula := boundaryGreen opened bounded boundary cont smooth estimate finite
  rw [setIntegral_congr_fun opened.measurableSet density] at formula
  rw [formula,areaTerm,← mul_assoc,show period⁻¹ * (2*I) = (π:ℂ)⁻¹ by unfold period; field_simp]
  ring

abbrev ExteriorCauchyPompeiu := @exercise_4_1_4

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
