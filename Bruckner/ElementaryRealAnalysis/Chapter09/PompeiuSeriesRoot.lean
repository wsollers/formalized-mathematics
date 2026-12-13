import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.MonotoneContinuity

/-! §9.7. The translated real cube root and the secants needed for Pompeiu's series.
Real powers of negative bases do not give the signed cube root. Instead invert
the order isomorphism given by cubing on the whole real line. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Filter Set
open scoped Topology

noncomputable section

namespace PompeiuKernel

private theorem oddThree : Odd (3 : ℕ) := ⟨1, rfl⟩

def cube : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (fun t : ℝ => t ^ 3) oddThree.strictMono_pow (by
    intro t
    rcases le_total 0 t with ht | ht
    · exact ⟨_, Real.rpow_inv_natCast_pow ht (by decide : (3 : ℕ) ≠ 0)⟩
    · refine ⟨-((-t) ^ (((3 : ℕ) : ℝ)⁻¹)), ?_⟩
      dsimp only
      rw [oddThree.neg_pow, Real.rpow_inv_natCast_pow (neg_nonneg.mpr ht) (by decide : (3 : ℕ) ≠ 0),
        neg_neg])

def root (a x : ℝ) : ℝ := cube.symm (x - a)

theorem root_cube (a x : ℝ) : root a x ^ 3 = x - a :=
  cube.apply_symm_apply (x - a)

theorem root_self (a : ℝ) : root a a = 0 := by
  apply oddThree.pow_inj.mp
  rw [root_cube, sub_self, zero_pow (by decide : (3 : ℕ) ≠ 0)]

theorem root_ne {a x : ℝ} (hx : x ≠ a) : root a x ≠ 0 := by
  intro h
  apply sub_ne_zero.mpr hx
  rw [← root_cube a x, h, zero_pow (by decide : (3 : ℕ) ≠ 0)]

theorem root_continuous (a : ℝ) : Continuous (root a) :=
  cube.symm.continuous.comp (continuous_id.sub (continuous_const (y := a)))

theorem root_strictMono (a : ℝ) : StrictMono (root a) :=
  fun _ _ h => cube.symm.strictMono (sub_lt_sub_right h a)

theorem root_abs_le {a x B : ℝ} (hB : 1 ≤ B) (h : |x - a| ≤ B) : |root a x| ≤ B := by
  apply oddThree.pow_le_pow.mp
  rw [← abs_pow, root_cube]
  exact h.trans (le_self_pow₀ hB (by decide : (3 : ℕ) ≠ 0))

private def quad (a x y : ℝ) : ℝ :=
  root a y ^ 2 + root a y * root a x + root a x ^ 2

private theorem root_slope (a : ℝ) {x y : ℝ} (hy : y ≠ x) :
    slope (root a) x y = 1 / quad a x y := by
  have hmul : (root a y - root a x) * quad a x y = y - x := by
    calc
      _ = root a y ^ 3 - root a x ^ 3 := by unfold quad; ring
      _ = y - x := by rw [root_cube, root_cube]; ring
  have hq : quad a x y ≠ 0 := by
    intro h
    apply sub_ne_zero.mpr hy
    rw [← hmul, h, mul_zero]
  rw [slope_def_field, div_eq_div_iff (sub_ne_zero.mpr hy) hq, one_mul, hmul]

private theorem quad_limit (a x : ℝ) :
    Tendsto (quad a x) (𝓝[≠] x) (𝓝 (3 * root a x ^ 2)) := by
  have hc : Continuous (quad a x) := by
    unfold quad
    exact (((root_continuous a).pow 2).add
      ((root_continuous a).mul continuous_const)).add continuous_const
  rw [show 3 * root a x ^ 2 = quad a x x by unfold quad; ring]
  exact (hc.tendsto x).mono_left nhdsWithin_le_nhds

theorem root_vertical (a : ℝ) : Tendsto (slope (root a) a) (𝓝[≠] a) atTop := by
  have hq : Tendsto (quad a a) (𝓝[≠] a) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [root_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using quad_limit a a
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simpa [quad, root_self] using sq_pos_of_ne_zero (root_ne (show y ≠ a from hy))
  refine (tendsto_inv_nhdsGT_zero.comp hq).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  change (quad a a y)⁻¹ = slope (root a) a y
  rw [root_slope a (show y ≠ a from hy), one_div]

theorem root_deriv {a x : ℝ} (hx : x ≠ a) :
    HasDerivAt (root a) (1 / (3 * root a x ^ 2)) x := by
  have hp : 0 < 3 * root a x ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero (root_ne hx))
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine ((tendsto_const_nhds (x := (1 : ℝ))).div (quad_limit a x) hp.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (root_slope a (show y ≠ x from hy)).symm

/-- The bound is independent of the second endpoint, even across the singularity. -/
theorem root_slope_bound {a x y : ℝ} (hx : x ≠ a) (hy : y ≠ x) :
    ‖slope (root a) x y‖ ≤ 4 * (1 / (3 * root a x ^ 2)) := by
  have hp : 0 < 3 * root a x ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero (root_ne hx))
  have h : 3 * root a x ^ 2 ≤ 4 * quad a x y := by
    unfold quad
    nlinarith only [sq_nonneg (2 * root a y + root a x)]
  have hq : 0 < quad a x y := by linarith
  rw [Real.norm_eq_abs, root_slope a hy, abs_of_pos (one_div_pos.mpr hq),
    ← mul_div_assoc, div_le_div_iff₀ hq hp, one_mul, mul_one]
  exact h

end PompeiuKernel

open PompeiuKernel

theorem p606_l15 (a : ℝ) :
    Tendsto (slope (root a) a) (𝓝[≠] a) atTop ∧
      ∀ x : ℝ, x ≠ a → HasDerivAt (root a) (1 / (3 * root a x ^ 2)) x :=
  ⟨root_vertical a, fun _ hx => root_deriv hx⟩

abbrev TranslatedCubeRootDerivative := p606_l15

theorem exercise_9_7_1 (a : ℝ) :
    Tendsto (slope (root a) a) (𝓝[≠] a) atTop ∧
      ∀ x : ℝ, x ≠ a → HasDerivAt (root a) (1 / (3 * root a x ^ 2)) x :=
  p606_l15 a

abbrev CubeRootVerticalAtItsCenter := exercise_9_7_1

end

end Bruckner.ElementaryRealAnalysis.Chapter09
