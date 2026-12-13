import Bruckner.ElementaryRealAnalysis.Chapter13.HomeomorphismsPlane
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricConvergence

/-! §13.6.2, Exercises 30–31. Reflection about 3/2 exchanges the two
components, and with them the continuous and discrete parts of the metric. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter
open scoped Topology

abbrev SwapIntervals13 := ↥(Ioo (0 : ℝ) 1 ∪ Ioo 2 3)

namespace IntervalSwap13

abbrev L (x : SwapIntervals13) := x.val ∈ Ioo (0 : ℝ) 1
abbrev R (x : SwapIntervals13) := x.val ∈ Ioo (2 : ℝ) 3

private def reflect (x : SwapIntervals13) : SwapIntervals13 :=
  ⟨3 - x.val, by
    rcases x.property with h | h
    · exact Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩
    · exact Or.inl ⟨by linarith [h.2], by linarith [h.1]⟩⟩

private theorem twice (x : SwapIntervals13) : reflect (reflect x) = x := by
  apply Subtype.ext
  change 3 - (3 - x.val) = x.val
  ring

def flip13 : SwapIntervals13 ≃ SwapIntervals13 := ⟨reflect, reflect, twice, twice⟩

private theorem left_iff (x : SwapIntervals13) : L (flip13 x) ↔ R x := by
  change (0 < 3 - x.val ∧ 3 - x.val < 1) ↔ 2 < x.val ∧ x.val < 3
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

open scoped Classical in
def d (x y : SwapIntervals13) : ℝ :=
  if x = y then 0 else if L x ∧ L y then |x.val - y.val| else 1

private theorem d_same (x : SwapIntervals13) : d x x = 0 := if_pos rfl

private theorem d_left {x y : SwapIntervals13} (hx : L x) (hy : L y) :
    d x y = dist x.val y.val := by
  classical
  by_cases he : x = y
  · subst y
    rw [d_same, dist_self]
  · simp [d, he, hx, hy, Real.dist_eq]

private theorem d_far {x y : SwapIntervals13} (hne : x ≠ y) (h : ¬ (L x ∧ L y)) :
    d x y = 1 := by
  unfold d
  rw [if_neg hne, if_neg h]

private theorem d_nonneg (x y : SwapIntervals13) : 0 ≤ d x y := by
  unfold d
  split
  · exact le_rfl
  · split
    · exact abs_nonneg _
    · exact zero_le_one

private theorem d_le (x y : SwapIntervals13) : d x y ≤ 1 := by
  unfold d
  split
  · exact zero_le_one
  · split
    · rename_i h
      rw [abs_le]
      constructor <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]
    · exact le_rfl

private theorem laws : MetricLaws d := by
  refine ⟨d_nonneg, ?_, ?_, ?_⟩
  · intro x y
    by_cases he : x = y
    · subst y
      simp [d_same]
    refine iff_of_false ?_ he
    by_cases h : L x ∧ L y
    · rw [d_left h.1 h.2]
      exact fun hz => he (Subtype.ext (dist_eq_zero.mp hz))
    · rw [d_far he h]
      exact one_ne_zero
  · intro x y
    simp only [d, eq_comm (a := x) (b := y), and_comm (a := L x) (b := L y),
      abs_sub_comm x.val y.val]
  · intro x y z
    by_cases hx : x = z
    · subst z
      simp [d_same]
    by_cases hy : z = y
    · subst z
      simp [d_same]
    by_cases h : L x ∧ L z
    · by_cases k : L z ∧ L y
      · rw [d_left h.1 k.2, d_left h.1 h.2, d_left k.1 k.2]
        exact dist_triangle _ _ _
      · rw [d_far hy k]
        exact (d_le x y).trans (le_add_of_nonneg_left (d_nonneg _ _))
    · rw [d_far hx h]
      exact (d_le x y).trans (le_add_of_nonneg_right (d_nonneg _ _))

def leftMetric : MetricSpace SwapIntervals13 := metricOfLaws laws
def rightMetric : MetricSpace SwapIntervals13 := MetricSpace.induced flip13 flip13.injective leftMetric

def swapHomeomorph : @Homeomorph SwapIntervals13 SwapIntervals13
    (topologyOf13 leftMetric) (topologyOf13 rightMetric) :=
  @Homeomorph.symm _ _ (topologyOf13 rightMetric) (topologyOf13 leftMetric)
    (@Equiv.toHomeomorphOfIsInducing SwapIntervals13 SwapIntervals13
      (topologyOf13 rightMetric) (topologyOf13 leftMetric) flip13
      (@Topology.IsInducing.mk _ _ (topologyOf13 rightMetric) (topologyOf13 leftMetric) flip13 rfl))

def mid : SwapIntervals13 := ⟨1/2, Or.inl (by norm_num [mem_Ioo])⟩

def u (n : ℕ) : SwapIntervals13 :=
  ⟨1/2 + unitFraction13 n / 4, Or.inl
    ⟨by linarith [(unitFraction13_mem n).1], by linarith [(unitFraction13_mem n).2]⟩⟩

private theorem u_left (n : ℕ) : L (u n) := by
  change 0 < 1/2 + unitFraction13 n / 4 ∧ 1/2 + unitFraction13 n / 4 < 1
  constructor <;> linarith [(unitFraction13_mem n).1, (unitFraction13_mem n).2]

private theorem u_ne (n : ℕ) : u n ≠ mid := by
  intro h
  have he : 1/2 + unitFraction13 n / 4 = (1/2 : ℝ) := congrArg Subtype.val h
  have hp : 0 < unitFraction13 n := by unfold unitFraction13; positivity
  linarith

private theorem u_dist (n : ℕ) : d (u n) mid = unitFraction13 n / 4 := by
  rw [d_left (u_left n) (show L mid by norm_num [L, mid, mem_Ioo]), Real.dist_eq]
  change |1/2 + unitFraction13 n / 4 - 1/2| = _
  rw [add_sub_cancel_left, abs_of_nonneg (div_nonneg (unitFraction13_mem n).1 (by norm_num))]

private theorem u_far (n : ℕ) : distanceOf13 rightMetric (u n) (u (n+1)) = 1 := by
  change d (flip13 (u n)) (flip13 (u (n+1))) = 1
  refine d_far (flip13.injective.ne ?_) ?_
  · intro he
    have hf : 1/2 + unitFraction13 n / 4 = 1/2 + unitFraction13 (n+1) / 4 :=
      congrArg Subtype.val he
    have hlt : unitFraction13 (n+1) < unitFraction13 n := by
      apply one_div_lt_one_div_of_lt n.cast_add_one_pos
      exact add_lt_add_left (Nat.cast_lt.mpr (Nat.lt_succ_self n)) _
    linarith
  · intro h
    linarith [((left_iff _).mp h.1).1, (u_left n).2]

private theorem distTendsto {X : Type*} (m : MetricSpace X) (v : ℕ → X) (x : X) :
    Tendsto v atTop (@nhds X (topologyOf13 m) x) ↔
      Tendsto (fun n => distanceOf13 m (v n) x) atTop (𝓝 0) := by
  letI := m
  exact tendsto_iff_dist_tendsto_zero

private theorem noLimit {X : Type*} (m : MetricSpace X) (v : ℕ → X)
    (hv : ∀ n, distanceOf13 m (v n) (v (n+1)) = 1) (x : X) :
    ¬ Tendsto v atTop (@nhds X (topologyOf13 m) x) := by
  letI := m
  intro ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((distTendsto m v x |>.mp ht).eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)))
  have h₁ : dist (v N) x < 1/2 := hN N le_rfl
  have h₂ : dist (v (N+1)) x < 1/2 := hN _ (Nat.le_succ N)
  have hd : dist (v N) (v (N+1)) = 1 := hv N
  linarith [dist_triangle (v N) x (v (N+1)), dist_comm x (v (N+1))]

private theorem seqLimit : Tendsto u atTop (@nhds _ (topologyOf13 leftMetric) mid) := by
  rw [distTendsto]
  change Tendsto (fun n => d (u n) mid) atTop (𝓝 0)
  simp only [u_dist]
  simpa only [zero_div] using unitFraction13_tendsto.div_const 4

private theorem singletonDifference :
    IsOpen[topologyOf13 leftMetric] {flip13 mid} ∧
      ¬ IsOpen[topologyOf13 rightMetric] {flip13 mid} := by
  constructor
  · apply (openCriterion13 leftMetric _).mpr
    intro x hx
    obtain rfl : x = flip13 mid := hx
    refine ⟨1, zero_lt_one, fun y hy => ?_⟩
    change d y (flip13 mid) < 1 at hy
    by_contra he
    have hn : ¬ (L y ∧ L (flip13 mid)) := by
      intro h
      have hm := (left_iff mid).mp h.2
      norm_num [R, mid, mem_Ioo] at hm
    exact hy.ne (d_far he hn)
  · intro ho
    obtain ⟨r, hr, hb⟩ := (openCriterion13 rightMetric _).mp ho _ (mem_singleton _)
    obtain ⟨n, hn⟩ := (((distTendsto leftMetric u mid).mp seqLimit).eventually
      (gt_mem_nhds hr)).exists
    have hm : flip13 (u n) ∈ ballOf13 rightMetric (flip13 mid) r := by
      change d (reflect (reflect (u n))) (reflect (reflect mid)) < r
      rw [twice, twice]
      exact hn
    exact u_ne n (flip13.injective (hb hm))

end IntervalSwap13

open IntervalSwap13

open scoped Classical in
theorem exercise_13_6_30_metrics (x y : SwapIntervals13) (hne : x ≠ y) :
    distanceOf13 leftMetric x y = (if L x ∧ L y then |x.val - y.val| else 1) ∧
    distanceOf13 rightMetric x y = (if R x ∧ R y then |x.val - y.val| else 1) := by
  constructor
  · exact if_neg hne
  · change d (flip13 x) (flip13 y) = _
    unfold d
    rw [if_neg (flip13.injective.ne hne)]
    by_cases h : R x ∧ R y
    · have hl : L (flip13 x) ∧ L (flip13 y) := ⟨(left_iff x).mpr h.1, (left_iff y).mpr h.2⟩
      rw [if_pos hl, if_pos h]
      change |(3 - x.val) - (3 - y.val)| = |x.val - y.val|
      rw [show (3 - x.val) - (3 - y.val) = y.val - x.val by ring, abs_sub_comm]
    · rw [if_neg (show ¬ (L (flip13 x) ∧ L (flip13 y)) from
        fun k => h ⟨(left_iff x).mp k.1, (left_iff y).mp k.2⟩), if_neg h]

abbrev TwoMetricsWithInterchangedDiscreteComponents := exercise_13_6_30_metrics

theorem exercise_13_6_30 :
    (∀ x, ((@Homeomorph.toEquiv _ _ (topologyOf13 leftMetric) (topologyOf13 rightMetric) swapHomeomorph) x).val = 3 - x.val) ∧
    ¬ @IsHomeomorph SwapIntervals13 SwapIntervals13 (topologyOf13 leftMetric)
      (topologyOf13 rightMetric) id ∧
    (IsOpen[topologyOf13 leftMetric] {flip13 mid} ∧ ¬ IsOpen[topologyOf13 rightMetric] {flip13 mid}) ∧
    Tendsto u atTop (@nhds _ (topologyOf13 leftMetric) mid) ∧
    ∀ x, ¬ Tendsto u atTop (@nhds _ (topologyOf13 rightMetric) x) := by
  refine ⟨fun _ => rfl, ?_, singletonDifference, seqLimit, noLimit rightMetric u u_far⟩
  intro h
  exact singletonDifference.2 (((p856_l19 leftMetric rightMetric).mpr h _).mp singletonDifference.1)

abbrev ReflectionWorksButIdentityOpensAndLimitsDiffer := exercise_13_6_30

theorem p859_l17 :
    Nonempty (@Homeomorph SwapIntervals13 SwapIntervals13 (topologyOf13 leftMetric)
      (topologyOf13 rightMetric)) ∧ topologyOf13 leftMetric ≠ topologyOf13 rightMetric := by
  refine ⟨⟨swapHomeomorph⟩, fun h => singletonDifference.2 ?_⟩
  rw [← h]
  exact singletonDifference.1

abbrev HomeomorphicMetricsNeedNotHaveTheSameOpens := p859_l17

theorem exercise_13_6_31 :
    @Homeomorph.trans _ _ _ (topologyOf13 leftMetric) (topologyOf13 rightMetric)
      (topologyOf13 leftMetric) swapHomeomorph
      (@Homeomorph.symm _ _ (topologyOf13 leftMetric) (topologyOf13 rightMetric) swapHomeomorph) =
      @Homeomorph.refl SwapIntervals13 (topologyOf13 leftMetric) ∧
    ¬ @IsHomeomorph SwapIntervals13 SwapIntervals13 (topologyOf13 leftMetric)
      (topologyOf13 rightMetric) id :=
  ⟨@Homeomorph.self_trans_symm _ _ (topologyOf13 leftMetric) (topologyOf13 rightMetric) swapHomeomorph, exercise_13_6_30.2.1⟩

abbrev InverseCompositeReturnsToOriginalTopology := exercise_13_6_31

end Bruckner.ElementaryRealAnalysis.Chapter13
