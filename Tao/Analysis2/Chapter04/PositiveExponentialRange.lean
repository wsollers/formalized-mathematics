import Tao.Analysis2.Chapter02.ConnectedImages
import Tao.Analysis2.Chapter04.EulerPower

/-! The exponential bijection and its increasing continuous inverse (PDF 93, lines 28–36).
Bracket each positive value, then apply the intermediate value
theorem of §2.4 on the interval between the two arguments. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology

lemma intermediateValueOnSegment {f : ℝ → ℝ} {a b y : ℝ} (ordered : a ≤ b)
    (continuous : Continuous f) (between : f a ≤ y ∧ y ≤ f b ∨ f b ≤ y ∧ y ≤ f a) :
    ∃ c ∈ Icc a b, f c = y := by
  have connected : Chapter02.ConnectedSubset Chapter01.RealDistance (Icc a b) := by
    apply (Chapter02.theorem_2_4_5 (nonempty_Icc.mpr ordered)).1.mpr
    exact fun _ left _ right _ _ inside => ⟨left.1.trans inside.1, inside.2.trans right.2⟩
  exact Chapter02.corollary_2_4_7 Chapter01.example_1_1_4
    (Chapter02.continuousBridge.mpr continuous) connected
    (left_mem_Icc.mpr ordered) (right_mem_Icc.mpr ordered) between

theorem p093_l28 : BijOn seriesExp univ (Ioi 0) := by
  refine ⟨fun x _ => seriesExpPositive x, seriesExpStrictMono.injective.injOn, ?_⟩
  intro y positive
  obtain ⟨a, lower⟩ := (p093_l27_limits.2.eventually
    (gt_mem_nhds (show 0 < y from positive))).exists
  obtain ⟨b, upper⟩ := (p093_l27_limits.1.eventually (eventually_gt_atTop y)).exists
  have ordered := (theorem_4_5_2_f a b).mp (lt_trans lower upper)
  obtain ⟨c, _, value⟩ := intermediateValueOnSegment ordered.le theorem_4_5_2_c.1
    (.inl ⟨lower.le, upper.le⟩)
  exact ⟨c, mem_univ _, value⟩

abbrev ExponentialBijection := p093_l28

/-- The natural logarithm on the positive ray. Its values elsewhere
do not enter the inverse identities. -/
def definition_4_5_5 : ℝ → ℝ := Function.invFun seriesExp

abbrev seriesLog := definition_4_5_5

theorem definition_4_5_5_inverse : InvOn seriesLog seriesExp univ (Ioi 0) := by
  have rightInverse (y : ℝ) (positive : 0 < y) : seriesExp (seriesLog y) = y := by
    obtain ⟨x, _, value⟩ := p093_l28.surjOn positive
    exact Function.invFun_eq ⟨x, value⟩
  refine ⟨?_, fun y positive => rightInverse y positive⟩
  intro x _
  apply seriesExpStrictMono.injective
  exact rightInverse (seriesExp x) (seriesExpPositive x)

abbrev LogarithmInverseLaws := definition_4_5_5_inverse

theorem seriesLogExp (x : ℝ) : seriesLog (seriesExp x) = x :=
  definition_4_5_5_inverse.1 (mem_univ _)

theorem seriesExpLog {y : ℝ} (hy : 0 < y) : seriesExp (seriesLog y) = y :=
  definition_4_5_5_inverse.2 hy

/-- Transfer strict inequalities through the inverse. For each positive y,
exponentiating the endpoints of an interval around log y produces a
neighborhood of y on which the logarithm stays in that interval. -/
theorem p093_l35 :
    ContinuousOn seriesLog (Ioi 0) ∧ StrictMonoOn seriesLog (Ioi 0) := by
  have increasing : StrictMonoOn seriesLog (Ioi 0) := by
    intro x positiveX y positiveY less
    apply (theorem_4_5_2_f _ _).mp
    rwa [seriesExpLog positiveX, seriesExpLog positiveY]
  refine ⟨?_, increasing⟩
  intro y positive
  apply ContinuousAt.continuousWithinAt
  refine tendsto_order.2 ⟨fun a lower => ?_, fun b upper => ?_⟩
  · have below := seriesExpStrictMono lower
    rw [seriesExpLog positive] at below
    filter_upwards [lt_mem_nhds below] with z above
    have positiveZ := (seriesExpPositive a).trans above
    simpa only [seriesLogExp] using increasing (seriesExpPositive a) positiveZ above
  · have above := seriesExpStrictMono upper
    rw [seriesExpLog positive] at above
    filter_upwards [Ioi_mem_nhds (show 0 < y from positive), gt_mem_nhds above]
      with z positiveZ below
    simpa only [seriesLogExp] using increasing positiveZ (seriesExpPositive b) below

abbrev LogarithmContinuousIncreasing := p093_l35

end

end Tao.Analysis2.Chapter04
