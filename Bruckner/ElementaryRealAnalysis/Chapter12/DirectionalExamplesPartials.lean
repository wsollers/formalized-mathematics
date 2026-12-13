import Bruckner.ElementaryRealAnalysis.Chapter12.DirectionalExamples
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Exercise 12.4.14(b). At a crease, a default value of `lineDeriv` is
not a partial derivative. Discontinuity is relative to the actual domain. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 DirectionalExamples Filter Set
open scoped Topology

private theorem partial_tent_x (x y d : ℝ) :
    HasPartialAt LinearParabolicFilling 0 !₂[x, y] d ↔
      HasDerivAt (fun t => ParabolicTent t y) d x := by
  rw [p713_l12, hasDerivAt_iff_tendsto_slope_zero]
  simp only [LinearParabolicFilling, p742_l18, p713_l08, smul_eq_mul, div_eq_inv_mul]
  simp

private theorem partial_tent_y (x y d : ℝ) :
    HasPartialAt LinearParabolicFilling 1 !₂[x, y] d ↔
      HasDerivAt (fun t => ParabolicTent x t) d y := by
  rw [p713_l12, hasDerivAt_iff_tendsto_slope_zero]
  simp only [LinearParabolicFilling, p742_l18, p713_l08, smul_eq_mul, div_eq_inv_mul]
  simp

private theorem tent_mul (x y : ℝ) :
    ParabolicTent x y * x = max (x ^ 2 - |y|) 0 := by
  by_cases hx : x = 0
  · subst x
    rw [zero_pow (by decide : 2 ≠ 0), max_eq_right (sub_nonpos.mpr (abs_nonneg y)), mul_zero]
  · exact div_mul_cancel₀ _ hx

private theorem no_transverse_max {g : ℝ → ℝ} {x b d : ℝ}
    (hz : g x = 0) (hg : HasDerivAt g b x) (hb : b ≠ 0)
    (hd : HasDerivAt (fun t => max (g t) 0) d x) : False := by
  have hm : IsLocalMin (fun t => max (g t) 0) x := by
    refine Eventually.of_forall fun t => ?_
    simp only [hz, max_self]
    exact le_max_right _ _
  have hn : IsLocalMin (fun t => max (g t) 0 - g t) x := by
    refine Eventually.of_forall fun t => ?_
    simp only [hz, max_self, sub_zero]
    exact sub_nonneg.mpr (le_max_left _ _)
  exact hb (by linarith [hm.hasDerivAt_eq_zero hd, hn.hasDerivAt_eq_zero (hd.sub hg)])

private theorem square_slope (x y : ℝ) :
    HasDerivAt (fun t => t ^ 2 - |y|) (2 * x) x := by
  simpa using (hasDerivAt_pow 2 x).sub_const |y|

private theorem abs_slope {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun t : ℝ => |t|) (if 0 < y then 1 else -1) y := by
  rcases hy.lt_or_gt with h | h
  · rw [if_neg (not_lt.mpr h.le)]
    exact hasDerivAt_abs_neg h
  · rw [if_pos h]
    exact hasDerivAt_abs_pos h

theorem exercise_12_4_14_b_x (x y : ℝ) :
    HasPartialAt LinearParabolicFilling 0 0 1 ∧
    (x ^ 2 < |y| → HasPartialAt LinearParabolicFilling 0 !₂[x, y] 0) ∧
    (|y| < x ^ 2 → HasPartialAt LinearParabolicFilling 0 !₂[x, y] (1 + |y| / x ^ 2)) ∧
    (x ≠ 0 → |y| = x ^ 2 → ¬ ∃ d, HasPartialAt LinearParabolicFilling 0 !₂[x, y] d) := by
  refine ⟨tent_partials.1, ?_, ?_, ?_⟩
  · intro h
    apply (partial_tent_x _ _ _).mpr
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [((continuous_id.pow 2).tendsto x).eventually_lt_const h] with t ht
    exact tent_outside ht.le
  · intro h
    have hx : x ≠ 0 := by
      intro h₀
      rw [h₀, zero_pow (by decide : 2 ≠ 0)] at h
      exact (abs_nonneg y).not_gt h
    apply (partial_tent_x _ _ _).mpr
    have hd := (square_slope x y).fun_div (hasDerivAt_id' x) hx
    have he : (2 * x * x - (x ^ 2 - |y|) * 1) / x ^ 2 = 1 + |y| / x ^ 2 := by
      field_simp <;> ring
    refine (hd.congr_deriv he).congr_of_eventuallyEq ?_
    filter_upwards [((continuous_id.pow 2).tendsto x).eventually_const_lt h] with t ht
    exact tent_inside ht.le
  · rintro hx h ⟨d, hd⟩
    have hm := ((partial_tent_x _ _ _).mp hd).mul (hasDerivAt_id' x)
    apply no_transverse_max (g := fun t => t ^ 2 - |y|) (d := d * x + ParabolicTent x y * 1)
      (sub_eq_zero.mpr h.symm) (square_slope x y) (mul_ne_zero (by norm_num) hx)
    exact hm.congr_of_eventuallyEq (Eventually.of_forall fun t => (tent_mul t y).symm)

abbrev HorizontalPartialAndParabolicCreases := exercise_12_4_14_b_x

theorem exercise_12_4_14_b_y (x y : ℝ) :
    HasPartialAt LinearParabolicFilling 1 0 0 ∧
    (x ^ 2 < |y| → HasPartialAt LinearParabolicFilling 1 !₂[x, y] 0) ∧
    (y ≠ 0 → |y| < x ^ 2 → HasPartialAt LinearParabolicFilling 1 !₂[x, y]
      (if 0 < y then -1 / x else 1 / x)) ∧
    (x ≠ 0 → |y| = x ^ 2 → ¬ ∃ d, HasPartialAt LinearParabolicFilling 1 !₂[x, y] d) ∧
    (x ≠ 0 → ¬ ∃ d, HasPartialAt LinearParabolicFilling 1 !₂[x, 0] d) := by
  refine ⟨tent_partials.2, ?_, ?_, ?_, ?_⟩
  · intro h
    apply (partial_tent_y _ _ _).mpr
    refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_abs.tendsto y).eventually_const_lt h] with t ht
    exact tent_outside ht.le
  · intro hy h
    apply (partial_tent_y _ _ _).mpr
    have hd := ((abs_slope hy).const_sub (x ^ 2)).div_const x
    have he : -(if 0 < y then (1 : ℝ) else -1) / x = (if 0 < y then -1 / x else 1 / x) := by
      split <;> simp
    refine (hd.congr_deriv he).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_abs.tendsto y).eventually_lt_const h] with t ht
    exact tent_inside ht.le
  · rintro hx h ⟨d, hd⟩
    have hy : y ≠ 0 := abs_pos.mp (by rw [h]; exact sq_pos_of_ne_zero hx)
    have hm := ((partial_tent_y _ _ _).mp hd).mul_const x
    have hg := (abs_slope hy).const_sub (x ^ 2)
    apply no_transverse_max (g := fun t => x ^ 2 - |t|) (d := d * x) (sub_eq_zero.mpr h.symm) hg
      (by split <;> norm_num)
    exact hm.congr_of_eventuallyEq (Eventually.of_forall fun t => (tent_mul x t).symm)
  · rintro hx ⟨d, hd⟩
    have hm := (((partial_tent_y _ _ _).mp hd).mul_const x).const_sub (x ^ 2)
    apply not_differentiableAt_abs_zero
    have h₀ : |(0 : ℝ)| < x ^ 2 := by simpa using sq_pos_of_ne_zero hx
    have he : (abs : ℝ → ℝ) =ᶠ[𝓝 0] fun t => x ^ 2 - ParabolicTent x t * x := by
      filter_upwards [(continuous_abs.tendsto 0).eventually_lt_const h₀] with t ht
      rw [tent_mul, max_eq_left (sub_nonneg.mpr ht.le), sub_sub_cancel]
    exact (hm.congr_of_eventuallyEq he).differentiableAt

abbrev VerticalPartialAndAllItsCreases := exercise_12_4_14_b_y

namespace DirectionalExamples

theorem path_zero {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (ha₀ : a 0 = 0) (hb₀ : b 0 = 0) :
    Tendsto (fun t => (!₂[a t, b t] : Rn 2)) (𝓝[>] 0) (𝓝 0) := by
  have h := (DirectionalExamples.pair ha hb).tendsto 0
  rw [ha₀, hb₀, pair_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

end DirectionalExamples

theorem exercise_12_4_14_b :
    ∀ i : Fin 2, ¬ ContinuousWithinAt (Partial LinearParabolicFilling i)
      {z | ∃ d, HasPartialAt LinearParabolicFilling i z d} 0 := by
  intro i
  fin_cases i
  · intro h
    have hp : Tendsto (fun t : ℝ => (!₂[0, t] : Rn 2)) (𝓝[>] 0) (𝓝 0) :=
      path_zero (a := fun _ => 0) (b := fun t => t) continuous_const continuous_id rfl rfl
    have hd : ∀ᶠ t : ℝ in 𝓝[>] 0, HasPartialAt LinearParabolicFilling 0 !₂[0, t] 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      exact (exercise_12_4_14_b_x 0 t).2.1 (by simpa using abs_pos.mpr ht.ne')
    have hl : Tendsto (fun t : ℝ => Partial LinearParabolicFilling 0 !₂[0, t])
        (𝓝[>] 0) (𝓝 (Partial LinearParabolicFilling 0 0)) :=
      h.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hp, hd.mono fun _ h => ⟨0, h⟩⟩)
    rw [p713_l18 tent_partials.1] at hl
    obtain ⟨t, h₁, h₂⟩ := (hd.and (hl.eventually_const_lt zero_lt_one)).exists
    exact (p713_l18 h₁).le.not_gt h₂
  · intro h
    have hp : Tendsto (fun t : ℝ => (!₂[t, t ^ 2 / 2] : Rn 2)) (𝓝[>] 0) (𝓝 0) :=
      path_zero (a := fun t => t) (b := fun t => t ^ 2 / 2) continuous_id
        ((continuous_id.pow 2).div_const 2) rfl (by norm_num)
    have hd : ∀ᶠ t : ℝ in 𝓝[>] 0,
        HasPartialAt LinearParabolicFilling 1 !₂[t, t ^ 2 / 2] (-1 / t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      have hh := half_pos (sq_pos_of_ne_zero ht.ne')
      have hb : |t ^ 2 / 2| < t ^ 2 := by rw [abs_of_pos hh]; linarith
      simpa only [if_pos hh] using (exercise_12_4_14_b_y t _).2.2.1 hh.ne' hb
    have hl : Tendsto (fun t : ℝ => Partial LinearParabolicFilling 1 !₂[t, t ^ 2 / 2])
        (𝓝[>] 0) (𝓝 (Partial LinearParabolicFilling 1 0)) :=
      h.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hp, hd.mono fun t h => ⟨-1 / t, h⟩⟩)
    rw [p713_l18 tent_partials.2] at hl
    have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 :=
      Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0)
        ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
    obtain ⟨t, h₁, h₂, h₃⟩ :=
      (hd.and ((hl.eventually_const_lt (by norm_num : (-1 : ℝ) < 0)).and ht)).exists
    rw [p713_l18 h₁, lt_div_iff₀ h₃.1] at h₂
    linarith [h₃.2]

abbrev BothPartialsDiscontinuousEvenOnTheirDomains := exercise_12_4_14_b

theorem p744_l31 (i : Fin 2) :
    ¬ ∀ᶠ z : Rn 2 in 𝓝 0, ∃ d, HasPartialAt LinearParabolicFilling i z d := by
  intro h
  have hp : Tendsto (fun t : ℝ => (!₂[t, t ^ 2] : Rn 2)) (𝓝[>] 0) (𝓝 0) :=
    path_zero (a := fun t => t) (b := fun t => t ^ 2) continuous_id
      (continuous_id.pow 2) rfl (by norm_num)
  obtain ⟨t, ht, hd⟩ := (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0)
    (hp.eventually h)).exists
  change 0 < t at ht
  have he := abs_of_nonneg (sq_nonneg t)
  fin_cases i
  · exact (exercise_12_4_14_b_x t _).2.2.2 ht.ne' he hd
  · exact (exercise_12_4_14_b_y t _).2.2.2.1 ht.ne' he hd

abbrev NeitherPartialExistsOnAWholeNeighborhood := p744_l31

end Bruckner.ElementaryRealAnalysis.Chapter12
