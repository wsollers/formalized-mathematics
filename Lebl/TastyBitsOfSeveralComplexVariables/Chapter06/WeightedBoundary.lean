import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.FiberCount

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 AppendixB Set Metric Filter Complex MeasureTheory
open scoped Topology Real
variable {g h : ℂ → ℂ} {r : ℝ}

/-- Continuous boundary data permit integration on inner circles. All zeros
lie in a smaller disc, so the values are eventually identical. -/
theorem p171_l52_inner (pos : 0 < r) (d : DiffContOnCl ℂ g (ball 0 r))
    (e : DiffContOnCl ℂ h (ball 0 r)) (nz : ∀ z ∈ sphere (0 : ℂ) r, g z ≠ 0) :
    ∃ S : Finset ℂ, (∀ z, z ∈ S ↔ z ∈ ball 0 r ∧ g z = 0) ∧
      (∀ z ∈ S, analyticOrderAt g z ≠ ⊤) ∧
      ∀ᶠ s in 𝓝[<] r, contour s (fun z => h z * (deriv g z / g z)) =
        ∑ z ∈ S, (analyticOrderNatAt g z : ℂ) * h z := by
  let K := closedBall (0 : ℂ) r ∩ g ⁻¹' {0}
  have compact : IsCompact K := by
    have c := d.continuousOn
    rw [closure_ball _ pos.ne'] at c
    have closed := isClosed_closedBall.isClosedMap_subtype_val _
      (isClosed_singleton (x := (0 : ℂ)) |>.preimage (continuousOn_iff_continuous_restrict.mp c))
    rw [Set.restrict_eq, preimage_comp, image_preimage_eq_inter_range, Subtype.range_coe,
      inter_comm] at closed
    exact (isCompact_closedBall _ _).of_isClosed_subset closed inter_subset_left
  have bound : ∃ b < r, ∀ z ∈ K, ‖z‖ ≤ b := by
    rcases K.eq_empty_or_nonempty with empty | nonempty
    · exact ⟨0, pos, by simp [empty]⟩
    obtain ⟨w, hw, best⟩ := compact.exists_isMaxOn nonempty continuous_norm.continuousOn
    have le : ‖w‖ ≤ r := by simpa [mem_closedBall] using hw.1
    exact ⟨‖w‖, le.lt_of_ne fun eq => nz w (by simpa [mem_sphere] using eq) hw.2,
      fun _ hz => best hz⟩
  obtain ⟨b, lt, bound⟩ := bound
  have one (s : ℝ) (hs : max b 0 < s) (sr : s < r) :
      ∃ S : Finset ℂ, (∀ z, z ∈ S ↔ z ∈ ball 0 r ∧ g z = 0) ∧
        (∀ z ∈ S, analyticOrderAt g z ≠ ⊤) ∧
        contour s (fun z => h z * (deriv g z / g z)) =
          ∑ z ∈ S, (analyticOrderNatAt g z : ℂ) * h z := by
    obtain ⟨bs, ps⟩ := max_lt_iff.mp hs
    have sub : closedBall (0 : ℂ) s ⊆ ball 0 r := closedBall_subset_ball sr
    have away (z) (hz : z ∈ sphere (0 : ℂ) s) (eq : g z = 0) : False := by
      have le := bound z ⟨ball_subset_closedBall (sub (sphere_subset_closedBall hz)), eq⟩
      exact bs.not_ge ((show s = ‖z‖ by symm; simpa [mem_sphere] using hz).trans_le le)
    obtain ⟨S, zeros, ord, sum⟩ := circle_moment ps isOpen_ball sub d.1 away e.1
    refine ⟨S, fun z => (zeros z).trans ⟨fun hz => ⟨sub (ball_subset_closedBall hz.1), hz.2⟩,
      fun hz => ⟨?_, hz.2⟩⟩, ord, sum⟩
    rw [mem_ball, dist_zero_right]
    exact (bound z ⟨ball_subset_closedBall hz.1, hz.2⟩).trans_lt bs
  have near := ((eventually_gt_nhds (max_lt lt pos)).filter_mono
    (nhdsWithin_le_nhds (s := Iio r))).and self_mem_nhdsWithin
  obtain ⟨s, hs, sr⟩ := near.exists
  obtain ⟨S, zeros, ord, _⟩ := one s hs sr
  refine ⟨S, zeros, ord, ?_⟩
  filter_upwards [near] with t ht
  obtain ⟨T, other, _, sum⟩ := one t ht.1 ht.2
  rwa [show S = T from Finset.ext fun z => (zeros z).trans (other z).symm]

abbrev WeightedCountOnInnerCircles := @p171_l52_inner

namespace BoundaryExample

/-- The exponential is bounded in the disc but oscillates on its circle.
One factor of z - 1 gives continuity, and the factor z gives a simple zero. -/
def oscillation (z : ℂ) := exp (z - 1)⁻¹
def unitFactor (z : ℂ) := 4 + (z-1) * oscillation z
def exampleMap (z : ℂ) := z * unitFactor z

lemma size {z : ℂ} (le : ‖z‖ ≤ 1) : ‖oscillation z‖ ≤ 1 := by
  rw [oscillation, norm_exp, Real.exp_le_one_iff, inv_re, sub_re, one_re]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((re_le_norm z).trans le)) (normSq_nonneg _)

lemma edgeSize {z : ℂ} (unit : ‖z‖ = 1) (ne : z ≠ 1) :
    ‖oscillation z‖ = Real.exp (-1/2) := by
  rw [oscillation, norm_exp, inv_re, Real.exp_eq_exp,
    div_eq_iff (normSq_pos.mpr (sub_ne_zero.mpr ne)).ne']
  rw [normSq_sub, normSq_eq_norm_sq z, unit]
  simp
  ring

lemma bounded {z : ℂ} (le : ‖z‖ ≤ 1) : 0 < ‖unitFactor z‖ ∧ ‖unitFactor z‖ ≤ 6 := by
  have term : ‖(z - 1) * oscillation z‖ ≤ 2 := by
    rw [norm_mul]
    calc
      _ ≤ ‖z - 1‖ := mul_le_of_le_one_right (norm_nonneg _) (size le)
      _ ≤ 2 := by linarith [norm_sub_le z 1, norm_one (α := ℂ)]
  have aux : ‖(4 : ℂ)‖ = 4 := by norm_num
  unfold unitFactor
  constructor
  · have h := norm_sub_norm_le (4 : ℂ) (-((z - 1) * oscillation z))
    rw [sub_neg_eq_add, norm_neg] at h
    linarith
  · linarith [norm_add_le (4 : ℂ) ((z-1) * oscillation z)]

lemma derivative {z : ℂ} (ne : z ≠ 1) :
    HasDerivAt exampleMap (unitFactor z + z * (oscillation z * (1 - (z - 1)⁻¹))) z := by
  have d := (hasDerivAt_id' z).sub_const 1
  have nz := sub_ne_zero.mpr ne
  have e := (d.inv nz).cexp
  have H : HasDerivAt unitFactor (oscillation z * (1 - (z - 1)⁻¹)) z := by
    apply ((d.mul e).const_add 4).congr_deriv
    simp only [oscillation, Pi.inv_apply]
    field_simp
    ring
  simpa only [one_mul] using! (hasDerivAt_id' z).mul H

lemma regular : DiffContOnCl ℂ exampleMap (ball 0 1) := by
  constructor
  · intro z hz
    have lt : ‖z‖ < 1 := by simpa [mem_ball] using hz
    exact (derivative (fun eq => lt.ne (by simp [eq]))).differentiableAt.differentiableWithinAt
  rw [closure_ball _ one_ne_zero]
  intro z hz
  by_cases ne : z = 1
  · subst z
    apply continuousWithinAt_id.mul
    apply continuousWithinAt_const.add
    change Tendsto (fun z => (z - 1) * oscillation z) (𝓝[closedBall (0 : ℂ) 1] 1)
      (𝓝 ((1 - 1) * oscillation 1))
    rw [sub_self, zero_mul, tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
      (show Tendsto (fun z => ‖z - 1‖) (𝓝[closedBall (0 : ℂ) 1] 1) (𝓝 0) by
        simpa using (show ContinuousAt (fun z : ℂ => ‖z - 1‖) 1 by fun_prop).continuousWithinAt
          (s := closedBall 0 1) |>.tendsto)
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (size (by simpa [mem_closedBall] using hw))
  exact (derivative ne).continuousAt.continuousWithinAt

lemma boundInverse {z : ℂ} (unit : ‖z‖ = 1) :
    ‖(z - 1)⁻¹‖ ≤ 1 + (Real.exp (-1/2))⁻¹ *
      (6 * (‖deriv exampleMap z / exampleMap z‖ + 1)) := by
  by_cases ne : z = 1
  · rw [ne, sub_self, inv_zero, norm_zero]
    positivity
  let L := deriv exampleMap z / exampleMap z
  have h := bounded unit.le
  have hn := norm_pos_iff.mp h.1
  have zn := norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)
  have eq : oscillation z * (1 - (z-1)⁻¹) = unitFactor z * (L - z⁻¹) := by
    unfold L
    rw [(derivative ne).deriv]
    unfold exampleMap
    field_simp
    ring
  have lower := norm_sub_le (1 : ℂ) (1-(z-1)⁻¹)
  rw [sub_sub_cancel, norm_one] at lower
  apply lower.trans
  apply add_le_add le_rfl
  rw [← div_eq_inv_mul, le_div_iff₀' (Real.exp_pos _), ← edgeSize unit ne, ← norm_mul, eq,
    norm_mul]
  refine mul_le_mul h.2 ?_ (norm_nonneg _) (by norm_num)
  simpa [unit, L] using norm_sub_le L z⁻¹

lemma divergent : ¬ CircleIntegrable (fun z => deriv exampleMap z / exampleMap z) 0 1 := by
  intro ok
  have integral : CircleIntegrable (fun z => (z - 1)⁻¹) 0 1 := by
    unfold CircleIntegrable at ok ⊢
    apply (intervalIntegrable_const (c := (1 : ℝ)) |>.add
      (((ok.norm.add (intervalIntegrable_const (c := (1 : ℝ)))).const_mul 6).const_mul
        (Real.exp (-1/2))⁻¹)).mono_fun'
    · exact (show Measurable (fun t : ℝ => (circleMap 0 1 t - 1)⁻¹) from
        ((continuous_circleMap 0 1).measurable.sub measurable_const).inv).aestronglyMeasurable
    exact Eventually.of_forall fun t => boundInverse (by simp)
  simp [circleIntegrable_sub_inv_iff] at integral

end BoundaryExample
open BoundaryExample

/-- The literal boundary integral is not ensured by continuity alone.
The constant weight one and one simple interior zero already suffice. -/
theorem p171_l52_counterexample :
    DiffContOnCl ℂ exampleMap (ball 0 1) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, exampleMap z = 0 ↔ z = 0) ∧
    analyticOrderAt exampleMap 0 = 1 ∧
    ¬ CircleIntegrable (fun z => deriv exampleMap z / exampleMap z) 0 1 ∧
    contour 1 (fun z => deriv exampleMap z / exampleMap z) ≠ 1 := by
  refine ⟨regular, ?_, ?_, divergent, ?_⟩
  · intro z hz
    have le : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
    simp [exampleMap, norm_pos_iff.mp (bounded le).1]
  · have an := regular.1.analyticAt (ball_mem_nhds 0 one_pos)
    apply an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    · simp [exampleMap]
    rw [(derivative zero_ne_one).deriv, zero_mul, add_zero]
    exact norm_pos_iff.mp (bounded (by simp)).1
  rw [contour, circleIntegral.integral_undef divergent, mul_zero]
  exact zero_ne_one

abbrev NonintegrableLogarithmicDerivative := p171_l52_counterexample


/-- The actual preparation setting has a neighborhood of the closed
disc. In that case the printed circle itself gives every power sum. -/
theorem p171_l52_powers (pos : 0 < r) {W : Set ℂ} (o : IsOpen W)
    (sub : closedBall (0 : ℂ) r ⊆ W) (d : DifferentiableOn ℂ g W)
    (nz : ∀ z ∈ sphere (0 : ℂ) r, g z ≠ 0) {S : Finset ℂ}
    (zeros : ∀ z, z ∈ S ↔ z ∈ ball 0 r ∧ g z = 0) (m : ℕ) :
    contour r (fun z => z^m * (deriv g z / g z)) =
      ∑ z ∈ S, (analyticOrderNatAt g z : ℂ) * z^m := by
  obtain ⟨T, other, _, sum⟩ := circle_moment pos o sub d nz
    (show DifferentiableOn ℂ (fun z => z^m) W by fun_prop)
  rwa [show S = T from Finset.ext fun z => (zeros z).trans (other z).symm]

abbrev PowerSumsOnTheCircle := @p171_l52_powers

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
