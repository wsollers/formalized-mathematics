import Bruckner.ElementaryRealAnalysis.Chapter08.FiniteImproperRoots
import Bruckner.ElementaryRealAnalysis.Chapter08.InfiniteImproper
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! §9.5, exercises 8–10. Limits at exceptional endpoints are limits of
proper integrals. In 9.5.8 and 9.5.10 the first parameter is one. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Chapter08 Set Filter MeasureTheory
open scoped Topology

theorem exercise_9_5_8 {p : ℝ} (hp : -1 < p) :
    ∃ I : ℝ, HasCauchyTailIntegral (fun t => Real.exp (-t) * t ^ p) 1 I ∧
      Tendsto (fun n : ℕ => ∫ t in (1 : ℝ)..((n + 1 : ℕ) : ℝ),
        (1 - t / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) * t ^ p) atTop (𝓝 I) := by
  let g : ℝ → ℝ := fun t => Real.exp (-t) * t ^ p
  have hg : IntegrableOn g (Ioi 1) := by
    have h := Real.GammaIntegral_convergent (show 0 < p + 1 by linarith)
    rw [add_sub_cancel_right] at h
    exact h.mono_set (Ioi_subset_Ioi zero_le_one)
  have hpw : ContinuousOn (fun t : ℝ => t ^ p) (Ici 1) :=
    continuousOn_id.rpow_const fun _ ht => Or.inl (zero_lt_one.trans_le ht).ne'
  have hc : ContinuousOn g (Ici 1) := continuousOn_id.neg.rexp.mul hpw
  refine ⟨∫ t in Ioi 1, g t, ⟨hc, intervalIntegral_tendsto_integral_Ioi 1 hg tendsto_id⟩, ?_⟩
  let U : ℕ → ℝ → ℝ := fun n t => (1 - t / (n : ℝ)) ^ n * t ^ p
  let V : ℕ → ℝ → ℝ := fun n => (Iic (n : ℝ)).indicator (U n)
  have hU (n : ℕ) : ContinuousOn (U n) (Ioi 1) :=
    ((continuousOn_const.sub (continuousOn_id.div_const _)).pow n).mul
      (hpw.mono Ioi_subset_Ici_self)
  have hlim : Tendsto (fun n => ∫ t in Ioi 1, V n t) atTop (𝓝 (∫ t in Ioi 1, g t)) := by
    refine tendsto_integral_of_dominated_convergence (F := V) (f := g) g
      (fun n => ((hU n).aestronglyMeasurable measurableSet_Ioi).indicator measurableSet_Iic)
      hg ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht₀ := (zero_lt_one.trans (show 1 < t from ht)).le
      have htp := Real.rpow_nonneg ht₀ p
      by_cases htn : t ∈ Iic (n : ℝ)
      · have hn : 0 ≤ 1 - t / (n : ℝ) :=
          sub_nonneg.mpr (div_le_one_of_le₀ htn (Nat.cast_nonneg n))
        dsimp only [V, U, g]
        rw [indicator_of_mem htn, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hn _) htp)]
        exact mul_le_mul_of_nonneg_right (Real.one_sub_div_pow_le_exp_neg htn) htp
      · dsimp only [V, g]
        rw [indicator_of_notMem htn, norm_zero]
        exact mul_nonneg (Real.exp_pos _).le htp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have h : Tendsto (fun n => U n t) atTop (𝓝 (g t)) := by
        simpa only [U, g, neg_div, ← sub_eq_add_neg] using
          (Real.tendsto_one_add_div_pow_exp (-t)).mul_const (t ^ p)
      apply h.congr'
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop t)] with n hn
      exact (indicator_of_mem (show t ∈ Iic (n : ℝ) from hn) (U n)).symm
  apply (hlim.comp (tendsto_add_atTop_nat 1)).congr'
  refine Eventually.of_forall fun n => ?_
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by simp
  change (∫ t in Ioi 1, (Iic ((n + 1 : ℕ) : ℝ)).indicator (U (n + 1)) t) =
    ∫ t in (1 : ℝ)..((n + 1 : ℕ) : ℝ), U (n + 1) t
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioi_inter_Iic, intervalIntegral.integral_of_le hn]

abbrev MovingUpperLimitConvergesToExponentialPowerTail := @exercise_9_5_8

variable {a b c I J : ℝ} {f g : ℝ → ℝ} {F : ℕ → ℝ → ℝ}

private theorem leftTailDistance (hf : HasCauchyLeftImproper f a b I)
    (hg : HasCauchyLeftImproper g a b J) (hd : ∀ x ∈ Ioc a b, |f x| ≤ g x)
    (hc : c ∈ Ioo a b) :
    dist I (∫ t in c..b, f t) ≤ J - ∫ t in c..b, g t := by
  rw [Real.dist_eq]
  apply le_of_tendsto_of_tendsto (exercise_8_4_8_add hf hc).1.2.2.abs
    (exercise_8_4_8_add hg hc).1.2.2
  filter_upwards [Ioo_mem_nhdsGT hc.1] with s hs
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hs.2.le ?_
    (leftPiece hg.1 hs.1 hs.2.le hc.2.le)
  exact Eventually.of_forall fun t ht => by
    rw [Real.norm_eq_abs]
    exact hd t ⟨hs.1.trans ht.1, ht.2.trans hc.2.le⟩

/-- The left endpoint is the only possible singularity. On every closed
truncation the convergence is uniform; one convergent majorant controls
all the discarded pieces. The limit is allowed to be bounded at `a`. -/
theorem exercise_9_5_9 (hc : ∀ n, ContinuousOn (F n) (Ioc a b))
    (hu : ∀ c ∈ Ioo a b, UniformLimitOn F f (Icc c b))
    (hg : HasCauchyLeftImproper g a b J) (hd : ∀ n, ∀ x ∈ Ioc a b, |F n x| ≤ g x) :
    ∃ (A : ℕ → ℝ) (L : ℝ), (∀ n, HasCauchyLeftImproper (F n) a b (A n)) ∧
      HasCauchyLeftImproper f a b L ∧ Tendsto A atTop (𝓝 L) := by
  have hcut (c : ℝ) (h : c ∈ Ioo a b) :=
    theorem_9_26 h.2 (fun n => (hc n).mono (show Icc c b ⊆ Ioc a b from
      fun _ hx => ⟨h.1.trans_le hx.1, hx.2⟩)) (hu c h)
  have hf : ContinuousOn f (Ioc a b) := by
    intro x hx
    obtain ⟨c, hac, hcx⟩ := exists_between hx.1
    have h := (hcut c ⟨hac, hcx.trans_le hx.2⟩).1 x ⟨hcx.le, hx.2⟩
    apply h.mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hcx)]
      with y hy hy'
    exact ⟨le_of_lt hy', hy.2⟩
  have hdf (x : ℝ) (hx : x ∈ Ioc a b) : |f x| ≤ g x := by
    obtain ⟨c, hac, hcx⟩ := exists_between hx.1
    have h := (hu c ⟨hac, hcx.trans_le hx.2⟩).tendsto_at (show x ∈ Icc c b from ⟨hcx.le, hx.2⟩)
    exact le_of_tendsto' h.abs (fun n => hd n x hx)
  have hga := p527_l29 hg (fun x hx => (abs_nonneg _).trans (hd 0 x hx))
  have hA (n : ℕ) : CauchyLeftConverges (F n) a b :=
    (exercise_8_4_4 (hc n) hga (fun x hx => (hd n x hx).trans (le_abs_self _))).1
  obtain ⟨L, hL⟩ := (exercise_8_4_4 hf hga (fun x hx => (hdf x hx).trans (le_abs_self _))).1
  let A : ℕ → ℝ := fun n => (hA n).choose
  have ha (n : ℕ) : HasCauchyLeftImproper (F n) a b (A n) := (hA n).choose_spec
  refine ⟨A, L, ha, hL, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have he : 0 < ε / 3 := by positivity
  obtain ⟨c, hcb, hsmall⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hg.2.1)).and
    (hg.2.2.eventually (lt_mem_nhds (sub_lt_self J he)))).exists
  change J - ε / 3 < ∫ t in c..b, g t at hsmall
  filter_upwards [Metric.tendsto_nhds.mp (hcut c hcb).2 _ he] with n hn
  have h₁ := leftTailDistance (ha n) hg (hd n) hcb
  have h₂ := leftTailDistance hL hg hdf hcb
  rw [dist_comm L] at h₂
  apply lt_of_le_of_lt (dist_triangle4 (A n) (∫ t in c..b, F n t) (∫ t in c..b, f t) L)
  linarith only [h₁, hn, h₂, hsmall]

abbrev DominatedConvergenceAtSingularLeftEndpoint := @exercise_9_5_9

theorem exercise_9_5_10 :
    ∃ A : ℕ → ℝ, (∀ n : ℕ, HasSingularLeftIntegral
      (fun t => Real.exp (-(((n : ℝ) + 1) * t)) / Real.sqrt t) 0 1 (A n)) ∧
      Tendsto A atTop (𝓝 0) := by
  let U : ℕ → ℝ → ℝ := fun n t => Real.exp (-(((n : ℝ) + 1) * t)) / Real.sqrt t
  have hnum (n : ℕ) : Continuous (fun t : ℝ => Real.exp (-(((n : ℝ) + 1) * t))) :=
    (continuous_const.mul continuous_id).neg.rexp
  have hc (n : ℕ) : ContinuousOn (U n) (Ioc 0 1) :=
    (hnum n).continuousOn.div continuousOn_id.sqrt (fun _ ht => (Real.sqrt_pos.mpr ht.1).ne')
  have hd (n : ℕ) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : |U n t| ≤ InverseSquareRoot t := by
    have hne : -(((n : ℝ) + 1) * t) ≤ 0 := neg_nonpos.mpr (mul_nonneg (by positivity) ht.1.le)
    dsimp only [U, InverseSquareRoot, p525_l16]
    rw [abs_div, abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr hne) (Real.sqrt_nonneg _)
  have hu (c : ℝ) (h : c ∈ Ioo (0 : ℝ) 1) : UniformLimitOn U (fun _ => 0) (Icc c 1) := by
    have htop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    have ht : Tendsto (fun n => U n c) atTop (𝓝 0) := by
      simpa only [U, Function.comp_def, zero_div] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (htop.atTop_mul_const h.1)).div_const
          (Real.sqrt c)
    refine (definition_9_9_iff ..).mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
    refine ⟨N, fun n hn t ht => ?_⟩
    rw [sub_zero]
    apply lt_of_le_of_lt _ (hN n hn)
    dsimp only [U]
    rw [abs_div, abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ht.1 (by positivity))))
      (Real.sqrt_nonneg t)).trans (div_le_div_of_nonneg_left (Real.exp_pos _).le
        (Real.sqrt_pos.mpr h.1) (Real.sqrt_le_sqrt ht.1))
  obtain ⟨A, L, hA, hL, hlim⟩ := exercise_9_5_9 hc hu p525_l37.2 hd
  have hzero : L = 0 := tendsto_nhds_unique hL.2.2 (by
    simp only [intervalIntegral.integral_zero]
    exact tendsto_const_nhds)
  refine ⟨A, fun n => ⟨?_, hA n⟩, hzero ▸ hlim⟩
  have ht : Tendsto (fun t : ℝ => Real.exp (-(((n : ℝ) + 1) * t))) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((hnum n).tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  apply unboundedOfInfiniteLimit
  simpa only [InverseSquareRoot, p525_l16, ← mul_div_assoc, mul_one] using
    ht.pos_mul_atTop one_pos rootBlowsUp

abbrev ExponentiallyDampedInverseRootIntegralVanishes := exercise_9_5_10

end Bruckner.ElementaryRealAnalysis.Chapter09
