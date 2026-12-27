import Zorich.MathematicalAnalysis2.Chapter10.LeadingDifferential
import Mathlib.Topology.Order.LocalExtr

namespace Zorich.MathematicalAnalysis2.Chapter10.LeadingDifferential
open Filter Topology Set

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f P : X → ℝ} {x : X} {k : ℕ} (term : LeadingDifferential f x k P)

include term

-- PDF 105:12–28. Approach zero through positive multiples of h.
-- Dividing by tᵏ leaves the leading coefficient plus an error
-- tending to zero. The same argument will also apply to −h.
theorem nonnegative (minimum : IsLocalMin f x) (h : X) : 0 ≤ P h := by
  let c : ℝ := (k.factorial : ℝ)⁻¹
  have positive : 0 < c := by unfold c; positivity
  have right : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ray : Tendsto (fun t : ℝ => t • h) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_smul] using right.smul_const h
  have path : Tendsto (fun t : ℝ => x + t • h) (𝓝[>] 0) (𝓝 x) := by
    simpa only [add_zero] using ray.const_add x
  have coefficient : Tendsto (fun t : ℝ => c * P h + term.α (t • h) * ‖h‖ ^ k)
      (𝓝[>] 0) (𝓝 (c * P h)) := by
    simpa only [Function.comp_def, zero_mul, add_zero] using
      ((term.small.comp ray).mul_const (‖h‖ ^ k)).const_add (c * P h)
  apply nonneg_of_mul_nonneg_right _ positive
  apply ge_of_tendsto coefficient
  filter_upwards [self_mem_nhdsWithin, path.eventually minimum] with t pos above
  change 0 < t at pos
  have difference : 0 ≤ f (x + t • h) - f x := sub_nonneg.mpr above
  rw [term.expansion, term.homogeneous, norm_smul, Real.norm_eq_abs, abs_of_pos pos,
    mul_pow] at difference
  apply nonneg_of_mul_nonneg_left _ (pow_pos pos k)
  unfold c
  linarith only [difference]

theorem necessaryForMinimum (minimum : IsLocalMin f x) (witness : ∃ h, P h ≠ 0) :
    Even k ∧ ∀ h, 0 ≤ P h := by
  have sign := term.nonnegative minimum
  refine ⟨?_, sign⟩
  obtain ⟨h, nonzero⟩ := witness
  rcases Nat.even_or_odd k with even | odd
  · exact even
  have opposite := sign ((-1 : ℝ) • h)
  rw [term.homogeneous, odd.neg_one_pow, neg_one_mul] at opposite
  exact False.elim (nonzero (le_antisymm (neg_nonneg.mp opposite) (sign h)))

-- PDF 105:29–41. Normalize a nonzero increment to the unit
-- sphere. The same lower bound works there in every direction.
theorem sufficientForMinimum {δ : ℝ} (positive : 0 < δ) (lower : ∀ h, ‖h‖ = 1 → δ ≤ P h) :
    IsLocalMin f x ∧ ∀ᶠ z in 𝓝[≠] x, f x < f z := by
  let c : ℝ := (k.factorial : ℝ)⁻¹
  have coefficient : 0 < c := by unfold c; positivity
  have shift : Tendsto (fun z => z - x) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self] using (show Tendsto (fun z : X => z) (𝓝 x) (𝓝 x) from
      tendsto_id).sub_const x
  have localSign : ∀ᶠ z in 𝓝 x, z ≠ x → f x < f z := by
    filter_upwards [(term.small.comp shift).eventually
      (lt_mem_nhds (neg_lt_zero.mpr (mul_pos coefficient positive)))] with z small
    intro different
    let h := z - x
    have nonzero : h ≠ 0 := sub_ne_zero.mpr different
    have length := norm_pos_iff.mpr nonzero
    have unit : ‖‖h‖⁻¹ • h‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr length),
        inv_mul_cancel₀ length.ne']
    have estimate := lower _ unit
    have direction : h = ‖h‖ • (‖h‖⁻¹ • h) := (smul_inv_smul₀ length.ne' h).symm
    have form : P h = ‖h‖ ^ k * P (‖h‖⁻¹ • h) :=
      (congrArg P direction).trans (term.homogeneous _ _)
    change -(c * δ) < term.α h at small
    have factor : 0 < c * P (‖h‖⁻¹ • h) + term.α h := by
      linarith only [small, mul_le_mul_of_nonneg_left estimate coefficient.le]
    apply sub_pos.mp
    have point : x + h = z := add_sub_cancel _ _
    rw [← point, term.expansion, form]
    unfold c at factor
    linarith only [mul_pos factor (pow_pos length k)]
  constructor
  · filter_upwards [localSign] with z sign
    rcases eq_or_ne z x with rfl | different
    · exact le_rfl
    exact (sign different).le
  filter_upwards [localSign.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z sign ne
  exact sign ne

end Zorich.MathematicalAnalysis2.Chapter10.LeadingDifferential
