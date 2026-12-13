import Bruckner.ElementaryRealAnalysis.Chapter08.InfiniteImproper
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformIntegral
import Mathlib.Tactic.Choose

/-! §9.5.3. Domination controls the tails of the improper integrals.
Uniform convergence is used only on finite initial intervals. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter Chapter08
open scoped Topology

variable {F : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {a b c d I J : ℝ}

theorem p598_l30 (hc : ∀ n, ContinuousOn (F n) (Ici a))
    (hu : ∀ b : ℝ, a < b → UniformLimitOn F f (Icc a b))
    (hg : CauchyTailConverges g a) (hd : ∀ n, ∀ x ∈ Ici a, |F n x| ≤ g x) :
    ContinuousOn f (Ici a) ∧ (∀ x ∈ Ici a, |f x| ≤ g x) ∧
      CauchyTailAbsolutelyConverges f a ∧ ∀ n, CauchyTailAbsolutelyConverges (F n) a := by
  have hf : ContinuousOn f (Ici a) := by
    intro x hx
    have hxb : x < x + 1 := lt_add_one x
    have hax : a ≤ x := hx
    have h := (theorem_9_26 (hax.trans_lt hxb) (fun n => (hc n).mono Icc_subset_Ici_self)
      (hu _ (hax.trans_lt hxb))).1
    apply (h x ⟨hax, hxb.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxb)] with y hy hyb
    exact ⟨hy, le_of_lt hyb⟩
  have hfg (x : ℝ) (hx : x ∈ Ici a) : |f x| ≤ g x := by
    have hxb : x < x + 1 := lt_add_one x
    have ht := (hu _ (lt_of_le_of_lt hx hxb)).tendsto_at
      (show x ∈ Icc a (x + 1) from ⟨hx, hxb.le⟩)
    exact le_of_tendsto ht.abs (Eventually.of_forall fun n => hd n x hx)
  exact ⟨hf, hfg, p530_l32_comparison hf hg hfg,
    fun n => p530_l32_comparison (hc n) hg (hd n)⟩

abbrev LocalUniformLimitInheritsDominationAndAbsoluteConvergence := @p598_l30

theorem p598_l32 (hf : ContinuousOn f (Ici a)) (hg : ContinuousOn g (Ici a))
    (hd : ∀ x ∈ Ici a, |f x| ≤ g x) (hac : a ≤ c) (hcd : c ≤ d) :
    |∫ x in c..d, f x| ≤ (∫ x in c..d, |f x|) ∧
      (∫ x in c..d, |f x|) ≤ ∫ x in c..d, g x :=
  ⟨intervalIntegral.abs_integral_le_integral_abs hcd,
    intervalIntegral.integral_mono_on hcd (Tail.compact hf.abs hac hcd)
      (Tail.compact hg hac hcd) (fun x hx => hd x (hac.trans hx.1))⟩

abbrev DominatorBoundsAllFiniteTailIntegrals := @p598_l32

private theorem tailError (hi : HasCauchyTailIntegral f a I) (hj : HasCauchyTailIntegral g a J)
    (hd : ∀ x ∈ Ici a, |f x| ≤ g x) (hab : a ≤ b) :
    |I - (∫ x in a..b, f x)| ≤ J - (∫ x in a..b, g x) := by
  refine le_of_tendsto_of_tendsto (hi.2.sub_const (∫ x in a..b, f x)).abs
    (hj.2.sub_const (∫ x in a..b, g x)) ?_
  filter_upwards [eventually_ge_atTop b] with t ht
  rw [Tail.prefixDifference hi.1 hab ht, Tail.prefixDifference hj.1 hab ht]
  obtain ⟨h₁, h₂⟩ := p598_l32 hi.1 hj.1 hd hab ht
  exact h₁.trans h₂

theorem p599_l08 {u : ℝ → ℝ} {U : ℝ} (hu : HasCauchyTailIntegral u a U)
    (hi : HasCauchyTailIntegral f a I) (hj : HasCauchyTailIntegral g a J)
    (hud : ∀ x ∈ Ici a, |u x| ≤ g x) (hfd : ∀ x ∈ Ici a, |f x| ≤ g x) (hab : a ≤ b) :
    |U - I| ≤ (∫ x in a..b, |u x - f x|) + 2 * (J - (∫ x in a..b, g x)) := by
  have h₁ := abs_le.mp (tailError hu hj hud hab)
  have h₂ := abs_le.mp (tailError hi hj hfd hab)
  have h₃ : |(∫ x in a..b, u x) - (∫ x in a..b, f x)| ≤ ∫ x in a..b, |u x - f x| := by
    rw [← intervalIntegral.integral_sub (Tail.compact hu.1 le_rfl hab)
      (Tail.compact hi.1 le_rfl hab)]
    exact intervalIntegral.abs_integral_le_integral_abs hab
  obtain ⟨hl, hr⟩ := abs_le.mp h₃
  rw [abs_le]
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, hl, hr]

abbrev ImproperIntegralErrorByCompactErrorAndDoubleTail := @p599_l08

theorem theorem_9_33 (hc : ∀ n, ContinuousOn (F n) (Ici a))
    (hu : ∀ b : ℝ, a < b → UniformLimitOn F f (Icc a b))
    (hg : CauchyTailConverges g a) (hd : ∀ n, ∀ x ∈ Ici a, |F n x| ≤ g x) :
    ∃ (u : ℕ → ℝ) (I : ℝ), (∀ n, HasCauchyTailIntegral (F n) a (u n)) ∧
      HasCauchyTailIntegral f a I ∧ Tendsto u atTop (𝓝 I) := by
  obtain ⟨hf, hfg, hi, hF⟩ := p598_l30 hc hu hg hd
  obtain ⟨I, hI⟩ := hi.1
  obtain ⟨J, hJ⟩ := hg
  choose u hU using fun n => (hF n).1
  refine ⟨u, I, hU, hI, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨b, hab, hb⟩ := ((eventually_gt_atTop a).and
    (Metric.tendsto_nhds.mp hJ.2 (ε / 4) (by positivity))).exists
  rw [Real.dist_eq, abs_sub_comm] at hb
  have htail : J - (∫ x in a..b, g x) < ε / 4 := (le_abs_self _).trans_lt hb
  have hw := sub_pos.mpr hab
  obtain ⟨N, hN⟩ := (definition_9_9_iff _ _ _).mp (hu b hab) _ (div_pos (half_pos hε) hw)
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have herr := p599_l08 (hU n) hI hJ (hd n) hfg hab.le
  have hcompact := (p592_l38 (p533_l42 hab ((hc n).mono Icc_subset_Ici_self))
    (p533_l42 hab (hf.mono Icc_subset_Ici_self)) (fun x hx => (hN n hn x hx).le)).2
  rw [mul_div_cancel₀ _ hw.ne'] at hcompact
  rw [Real.dist_eq]
  linarith only [herr, hcompact, htail]

abbrev DominatedCompactUniformLimitsCommuteWithImproperIntegration := @theorem_9_33

end Bruckner.ElementaryRealAnalysis.Chapter09
