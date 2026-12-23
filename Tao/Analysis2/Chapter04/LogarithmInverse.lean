import Tao.Analysis2.Chapter04.EulerPower
import Tao.Analysis1.Chapter10.Inverse

/-! The positive range of the exponential and Definition 4.5.5
(PDF 93). Use powers of e to bracket the target, then the
intermediate value theorem and the monotone inverse theorem. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter09 Tao.Analysis1.Chapter10

theorem p093_l27_limits :
    Tendsto seriesExp atTop atTop ∧ Tendsto seriesExp atBot (𝓝 0) := by
  have ht : Tendsto seriesExp atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt p093_l27).eventually
      (eventually_ge_atTop b)).exists
    rw [← exercise_4_5_3_natural] at hn
    filter_upwards [eventually_ge_atTop (n:ℝ)] with x hx
    exact hn.trans (seriesExpStrictMono.monotone hx)
  refine ⟨ht,((ht.comp tendsto_neg_atBot_atTop).inv_tendsto_atTop).congr ?_⟩
  intro x
  change (seriesExp (-x))⁻¹ = seriesExp x
  rw [(theorem_4_5_2_e.2 x).2,one_div,inv_inv]

abbrev ExponentialLimits := p093_l27_limits

theorem p093_l28 : BijOn seriesExp univ (Ioi 0) := by
  refine ⟨fun x _ => seriesExpPositive x,seriesExpStrictMono.injective.injOn,?_⟩
  intro y hy
  obtain ⟨a,ha⟩ := (p093_l27_limits.2.eventually (gt_mem_nhds (show 0 < y from hy))).exists
  obtain ⟨b,hb⟩ := (p093_l27_limits.1.eventually (eventually_gt_atTop y)).exists
  have hab := (theorem_4_5_2_f a b).mp (lt_trans ha hb)
  obtain ⟨c,_,hc⟩ := theorem_9_7_1 hab theorem_4_5_2_c.1.continuousOn (.inl ⟨ha.le,hb.le⟩)
  exact ⟨c,mem_univ _,hc⟩

abbrev ExponentialBijection := p093_l28

def definition_4_5_5 := Function.invFun seriesExp

abbrev seriesLog := definition_4_5_5

theorem definition_4_5_5_inverse : InvOn seriesLog seriesExp univ (Ioi 0) := by
  refine ⟨fun x _ => Function.leftInverse_invFun seriesExpStrictMono.injective x,?_⟩
  intro y hy
  obtain ⟨x,_,hx⟩ := p093_l28.surjOn hy
  exact Function.invFun_eq ⟨x,hx⟩

abbrev LogarithmInverseLaws := definition_4_5_5_inverse

theorem seriesLogExp (x : ℝ) : seriesLog (seriesExp x) = x :=
  definition_4_5_5_inverse.1 (mem_univ _)

theorem seriesExpLog {y : ℝ} (hy : 0 < y) : seriesExp (seriesLog y) = y :=
  definition_4_5_5_inverse.2 hy

theorem p093_l35 :
    ContinuousOn seriesLog (Ioi 0) ∧ StrictMonoOn seriesLog (Ioi 0) := by
  constructor
  · intro y hy
    obtain ⟨a,ha⟩ := (p093_l27_limits.2.eventually (gt_mem_nhds (show 0 < y from hy))).exists
    obtain ⟨b,hb⟩ := (p093_l27_limits.1.eventually (eventually_gt_atTop y)).exists
    have hab := (theorem_4_5_2_f a b).mp (lt_trans ha hb)
    obtain ⟨_,g,_,hi,hc,_⟩ := exercise_9_8_4 hab theorem_4_5_2_c.1.continuousOn
      (seriesExpStrictMono.strictMonoOn _)
    have he : EqOn seriesLog g (Icc (seriesExp a) (seriesExp b)) := by
      intro z hz
      apply seriesExpStrictMono.injective
      rw [seriesExpLog ((seriesExpPositive a).trans_le hz.1),hi.2 hz]
    exact ((hc.congr he).continuousAt (Icc_mem_nhds ha hb)).continuousWithinAt
  · intro x hx y hy h
    apply (theorem_4_5_2_f _ _).mp
    rwa [seriesExpLog hx,seriesExpLog hy]

abbrev LogarithmContinuousIncreasing := p093_l35

theorem theorem_4_5_6_a_derivative {y : ℝ} (hy : 0 < y) :
    HasDerivAt seriesLog (1/y) y := by
  have hd : HasSlope univ seriesExp (seriesLog y) y := by
    refine definition_10_1_1_iff.mpr ⟨mem_univ _,punctureAdheres _,?_⟩
    have h := theorem_4_5_2_b (seriesLog y)
    rw [seriesExpLog hy] at h
    exact h.hasDerivWithinAt
  have h := theorem_10_4_2 p093_l28.mapsTo (fun _ _ => mem_univ _)
    definition_4_5_5_inverse (seriesExpLog hy) hd (p093_l35.1 _ hy) hy.ne'
  exact (definition_10_1_1_iff.mp h).2.2.hasDerivAt (Ioi_mem_nhds hy)

abbrev LogarithmDerivative := @theorem_4_5_6_a_derivative

theorem seriesLogBridge {y : ℝ} (hy : 0 < y) : seriesLog y = Real.log y := by
  apply seriesExpStrictMono.injective
  rw [seriesExpLog hy,seriesExpBridge,Real.exp_log hy]

end

end Tao.Analysis2.Chapter04
