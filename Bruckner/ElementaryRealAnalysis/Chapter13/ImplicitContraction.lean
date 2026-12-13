import Bruckner.ElementaryRealAnalysis.Chapter12.ScalarImplicitExercises
import Bruckner.ElementaryRealAnalysis.Chapter13.Contractions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

/-! Exercise 13.11.3. The vertical derivative need not be continuous.
One uniform contraction constant suffices on the whole closed strip. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set
open scoped NNReal

variable {a b α β : ℝ} {F : ℝ × ℝ → ℝ}

theorem note_355 {g : ℝ → ℝ} (hβ : 0 < β)
    (hg : ∀ y, ∃ d, HasDerivAt g d y ∧ α ≤ d ∧ d ≤ β) (u v : ℝ) :
    dist (u - (1 / β) * g u) (v - (1 / β) * g v) ≤
      (1 - α / β) * dist u v := by
  choose d hd hlow hhigh using hg
  let T (y : ℝ) := y - (1 / β) * g y
  have hT (y : ℝ) : HasDerivAt T (1 - (1 / β) * d y) y :=
    (hasDerivAt_id' y).sub ((hd y).const_mul _)
  have hbound (y : ℝ) : ‖1 - (1 / β) * d y‖ ≤ 1 - α / β := by
    rw [Real.norm_eq_abs, one_div, ← div_eq_inv_mul,
      abs_of_nonneg (sub_nonneg.mpr ((div_le_one hβ).mpr (hhigh y)))]
    exact sub_le_sub_left (div_le_div_of_nonneg_right (hlow y) hβ.le) _
  simp only [dist_eq_norm]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := T) (f' := fun y => 1 - (1 / β) * d y)
    (fun y _ => (hT y).hasDerivWithinAt) (fun y _ => hbound y)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (mem_univ v) (mem_univ u)

abbrev VerticalMeanValueContractionEstimate := @note_355

def p959_l05 (β : ℝ) (hF : ContinuousOn F (Icc a b ×ˢ (Set.univ : Set ℝ)))
    (g : C(Icc a b, ℝ)) : C(Icc a b, ℝ) where
  toFun x := g x - (1 / β) * F (x, g x)
  continuous_toFun := g.continuous.sub (continuous_const.mul
    (hF.comp_continuous (continuous_subtype_val.prodMk g.continuous)
      (fun x => ⟨x.property, mem_univ _⟩)))

abbrev StripIteration := @p959_l05

theorem p959_l06 (hab : a ≤ b) (hβ : 0 < β)
    (hF : ContinuousOn F (Icc a b ×ˢ (Set.univ : Set ℝ))) (g : C(Icc a b, ℝ)) :
    Function.IsFixedPt (StripIteration β hF) g ↔ ∀ x : Icc a b, F (x, g x) = 0 := by
  have h := Chapter12.exercise_12_6_6 F (IccExtend hab g) a b β hβ
  constructor
  · intro hg x
    have he : ∀ y ∈ Icc a b, F (y, IccExtend hab g y) = 0 := by
      apply h.mp
      intro y hy
      simp only [IccExtend_of_mem _ _ hy]
      exact DFunLike.congr_fun hg.eq ⟨y, hy⟩
    simpa only [IccExtend_of_mem _ _ x.property] using he x x.property
  · intro hg
    show StripIteration β hF g = g
    ext x
    change g x - (1 / β) * F (x, g x) = g x
    rw [hg x, mul_zero, sub_zero]

abbrev FixedPointsAreExactlyTheContinuousImplicitGraphs := @p959_l06

theorem exercise_13_11_3 (hab : a ≤ b) (hα : 0 < α) (hβ : 0 < β)
    (hF : ContinuousOn F (Icc a b ×ˢ (Set.univ : Set ℝ)))
    (hd : ∀ x ∈ Icc a b, ∀ y : ℝ,
      ∃ d, HasDerivAt (fun z => F (x, z)) d y ∧ α ≤ d ∧ d ≤ β) :
    ∃! g : C(Icc a b, ℝ), ∀ x : Icc a b, F (x, g x) = 0 := by
  obtain ⟨_, _, hl, hu⟩ := hd a (left_mem_Icc.mpr hab) 0
  let K : ℝ≥0 := ⟨1 - α / β, sub_nonneg.mpr ((div_le_one hβ).mpr (hl.trans hu))⟩
  have hc : ContractingWith K (StripIteration β hF) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
    · change (1 - α / β : ℝ) < 1
      exact sub_lt_self _ (div_pos hα hβ)
    · apply (ContinuousMap.dist_le (mul_nonneg K.coe_nonneg dist_nonneg)).mpr
      intro x
      exact (note_355 hβ (hd x x.property) (f x) (g x)).trans
        (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist x) K.coe_nonneg)
  obtain ⟨g, hg, huq⟩ := theorem_13_75 hc
  exact ⟨g, (p959_l06 hab hβ hF g).mp hg,
    fun f hf => huq f ((p959_l06 hab hβ hF f).mpr hf)⟩

abbrev UniqueContinuousImplicitGraphByBanachContraction := @exercise_13_11_3

end Bruckner.ElementaryRealAnalysis.Chapter13
