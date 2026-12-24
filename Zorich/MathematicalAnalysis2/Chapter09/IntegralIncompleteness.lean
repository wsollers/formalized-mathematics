import Zorich.MathematicalAnalysis2.Chapter09.Completeness
import Zorich.MathematicalAnalysis2.Chapter09.FunctionMetrics

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Filter Topology MeasureTheory
open Zorich.MathematicalAnalysis1

variable {a b c : ℝ}

-- PDF 39:48–53. In (9.14) take p = 1 in the integral distance.
def p039_l50 (f g : SegmentFunction a b) : ℝ :=
  ∫ t in a..b, |onSegment f t - onSegment g t|

lemma integralMetric (ab : a < b) :
    definition_9_1_1 (p039_l50 (a := a) (b := b)) := by
  have same : (p039_l50 (a := a) (b := b)) =
      (fun f g => p020_l40 a b 1 (onSegment f) (onSegment g)) := by
    funext f g
    exact (p021_l06 _ _ _ _).1.symm
  rw [same]
  exact example_9_1_8 ab le_rfl

namespace Ramp

-- PDF 40:3–14, Figure 9.2. Centering at c gives the construction
-- on every interval with a < c < b. Slot n has slope n+1.
def sequence (a b c : ℝ) (n : ℕ) : SegmentFunction a b :=
  ⟨fun x => max (-1) (min 1 (Chapter03.rank n * (x.val-c))),by fun_prop⟩

def width (n : ℕ) := 1 / Chapter03.rank n

lemma value (n : ℕ) {x : ℝ} (inside : x ∈ Icc a b) :
    onSegment (sequence a b c n) x =
      max (-1) (min 1 (Chapter03.rank n * (x-c))) :=
  onSegment_value _ ⟨x,inside⟩

lemma left (n : ℕ) {x : ℝ} (inside : x ∈ Icc a b) (far : width n ≤ c-x) :
    onSegment (sequence a b c n) x = -1 := by
  have large := (div_le_iff₀ (Chapter03.rank_pos n)).mp far
  rw [value n inside,max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

lemma right (n : ℕ) {x : ℝ} (inside : x ∈ Icc a b) (far : width n ≤ x-c) :
    onSegment (sequence a b c n) x = 1 := by
  have large := (div_le_iff₀ (Chapter03.rank_pos n)).mp far
  rw [value n inside,min_eq_left (by linarith),max_eq_right (by norm_num)]

theorem p040_l06 (n : ℕ) {x : ℝ} (inside : x ∈ Icc (-1:ℝ) 1) :
    onSegment (sequence (-1) 1 0 n) x =
      if x ≤ -width n then -1 else if width n ≤ x then 1 else Chapter03.rank n * x := by
  split_ifs with first last
  · exact left n inside (by linarith)
  · exact right n inside (by linarith)
  have lower := (lt_div_iff₀ (Chapter03.rank_pos n)).mp
    (show width n > -x from by linarith)
  have upper := (lt_div_iff₀ (Chapter03.rank_pos n)).mp (lt_of_not_ge last)
  rw [value n inside,sub_zero,min_eq_right (by linarith),max_eq_right (by linarith)]

-- Outside the strip [c-r,c+r] both approximants are identical.
-- Inside it each value lies between -1 and 1.
lemma stripEstimate {r : ℝ} (positive : 0 < r) (first : a ≤ c-r) (last : c+r ≤ b)
    {m n : ℕ} (hm : width m ≤ r) (hn : width n ≤ r) :
    p039_l50 (sequence a b c m) (sequence a b c n) ≤ 4*r := by
  let error := fun t => |onSegment (sequence a b c m) t - onSegment (sequence a b c n) t|
  have continuous : ContinuousOn error (Icc a b) :=
    ((onSegment_continuous _).sub (onSegment_continuous _)).abs
  have middle : c-r ≤ c+r := by linarith
  have integrable {u v : ℝ} (hu : a ≤ u) (order : u ≤ v) (hv : v ≤ b) :
      IntervalIntegrable error volume u v :=
    (continuous.mono (Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc order
  have front := integrable le_rfl first (middle.trans last)
  have center := integrable first middle last
  have tail := integrable (first.trans middle) last le_rfl
  have frontZero : (∫ t in a..c-r, error t) = 0 := by
    have zero : EqOn error (fun _ => 0) (uIcc a (c-r)) := by
      rw [uIcc_of_le first]
      intro x hx
      have inside : x ∈ Icc a b := ⟨hx.1,hx.2.trans (middle.trans last)⟩
      simp only [error,left m inside (c := c) (by linarith [hx.2]),
        left n inside (c := c) (by linarith [hx.2]),sub_self,abs_zero]
    simpa using intervalIntegral.integral_congr (μ := volume) zero
  have tailZero : (∫ t in c+r..b, error t) = 0 := by
    have zero : EqOn error (fun _ => 0) (uIcc (c+r) b) := by
      rw [uIcc_of_le last]
      intro x hx
      have inside : x ∈ Icc a b := ⟨first.trans (middle.trans hx.1),hx.2⟩
      simp only [error,right m inside (c := c) (by linarith [hx.1]),
        right n inside (c := c) (by linarith [hx.1]),sub_self,abs_zero]
    simpa using intervalIntegral.integral_congr (μ := volume) zero
  have bounded (x : ℝ) (hx : x ∈ Icc (c-r) (c+r)) : error x ≤ 2 := by
    have inside := Icc_subset_Icc first last hx
    have range (k : ℕ) : onSegment (sequence a b c k) x ∈ Icc (-1:ℝ) 1 := by
      rw [value k inside]
      exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
    exact abs_le.mpr ⟨by linarith [(range m).1,(range n).2],
      by linarith [(range m).2,(range n).1]⟩
  change (∫ t in a..b, error t) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (front.trans center) tail,
    ← intervalIntegral.integral_add_adjacent_intervals front center,frontZero,tailZero,
    zero_add,add_zero]
  apply (intervalIntegral.integral_mono_on middle center
    (intervalIntegrable_const (c := (2:ℝ))) bounded).trans
  rw [intervalIntegral.integral_const,smul_eq_mul]
  exact le_of_eq (by ring)

theorem p040_l15 (ac : a < c) (cb : c < b) :
    ∀ ε > 0, ∃ N, ∀ m > N, ∀ n > N,
      p039_l50 (sequence a b c m) (sequence a b c n) < ε := by
  intro ε positive
  let r := min (min (c-a) (b-c)) (ε/8)
  have radius : 0 < r := lt_min (lt_min (sub_pos.mpr ac) (sub_pos.mpr cb)) (by positivity)
  obtain ⟨N,small⟩ := eventually_atTop.1
    (Chapter03.example_3_1_1.1.eventually (gt_mem_nhds radius))
  have bounds : r ≤ c-a ∧ r ≤ b-c ∧ r ≤ ε/8 :=
    ⟨(min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  exact ⟨N,fun m hm n hn => (stripEstimate radius (by linarith [bounds.1])
    (by linarith [bounds.2.1]) (m := m) (n := n)
    (small m hm.le).le (small n hn.le).le).trans_lt (by linarith [bounds.2.2])⟩

-- If the sequence is eventually constant on a fixed subinterval,
-- a continuous limit has the same value there. Otherwise the integral
-- of the error is strictly positive on that subinterval.
lemma plateau {d e k : ℝ} (ad : a ≤ d) (de : d < e) (eb : e ≤ b)
    {f : SegmentFunction a b}
    (limit : Tendsto (fun n => p039_l50 (sequence a b c n) f) atTop (𝓝 0))
    (eventual : ∀ᶠ n in atTop, ∀ x ∈ Icc d e, onSegment (sequence a b c n) x = k) :
    ∀ x ∈ Icc d e, onSegment f x = k := by
  let error := fun t => |k - onSegment f t|
  have continuous : ContinuousOn error (Icc d e) :=
    (continuousOn_const.sub ((onSegment_continuous f).mono (Icc_subset_Icc ad eb))).abs
  have bound : (∫ t in d..e, error t) ≤ 0 := by
    apply ge_of_tendsto limit
    filter_upwards [eventual] with n constant
    let difference := fun t => |onSegment (sequence a b c n) t - onSegment f t|
    have integrable : IntervalIntegrable difference volume a b :=
      ((onSegment_continuous _).sub (onSegment_continuous f)).abs.intervalIntegrable_of_Icc
        (ad.trans (de.le.trans eb))
    have equal : EqOn error difference (uIcc d e) := by
      rw [uIcc_of_le de.le]
      intro x inside
      simp only [difference,error,constant x inside]
    rw [intervalIntegral.integral_congr equal]
    exact intervalIntegral.integral_mono_interval ad de.le eb
      (Eventually.of_forall fun _ => abs_nonneg _) integrable
  intro x inside
  by_contra different
  have positive : 0 < error x := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm different))
  exact bound.not_gt (Chapter06.exercise_6_2_1_a (Chapter06.corollary_6_1_1 de continuous)
    (fun _ _ => abs_nonneg _) inside (continuous x inside) positive)

-- PDF 40:17–21. Exhaust each side by closed subintervals that
-- stay a positive distance from the jump, retaining both endpoints.
theorem p040_l17 (ac : a < c) (cb : c < b) {f : SegmentFunction a b}
    (limit : Tendsto (fun n => p039_l50 (sequence a b c n) f) atTop (𝓝 0)) :
    (∀ x ∈ Ico a c, onSegment f x = -1) ∧ (∀ x ∈ Ioc c b, onSegment f x = 1) := by
  constructor
  · intro x hx
    obtain ⟨e,xe,ec⟩ := exists_between hx.2
    refine plateau le_rfl (hx.1.trans_lt xe) (ec.trans cb).le limit ?_ x ⟨hx.1,xe.le⟩
    filter_upwards [Chapter03.example_3_1_1.1.eventually
      (gt_mem_nhds (sub_pos.mpr ec))] with n small
    intro t ht
    exact left n ⟨ht.1,ht.2.trans (ec.trans cb).le⟩
      (small.le.trans (sub_le_sub_left ht.2 _))
  intro x hx
  obtain ⟨d,cd,dx⟩ := exists_between hx.1
  refine plateau (ac.trans cd).le (dx.trans_le hx.2) le_rfl limit ?_ x ⟨dx.le,hx.2⟩
  filter_upwards [Chapter03.example_3_1_1.1.eventually
    (gt_mem_nhds (sub_pos.mpr cd))] with n small
  intro t ht
  exact right n ⟨(ac.trans cd).le.trans ht.1,ht.2⟩
    (small.le.trans (sub_le_sub_right ht.1 _))

theorem p040_l21 (ac : a < c) (cb : c < b) (f : SegmentFunction a b) :
    ¬ Tendsto (fun n => p039_l50 (sequence a b c n) f) atTop (𝓝 0) := by
  intro limit
  obtain ⟨negative,positive⟩ := p040_l17 ac cb limit
  have closed (k : ℝ) : IsClosed (Icc a b ∩ onSegment f ⁻¹' {k}) :=
    (onSegment_continuous f).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have first : Ico a c ⊆ Icc a b ∩ onSegment f ⁻¹' {-1} :=
    fun x hx => ⟨⟨hx.1,(hx.2.trans cb).le⟩,negative x hx⟩
  have second : Ioc c b ⊆ Icc a b ∩ onSegment f ⁻¹' {1} :=
    fun x hx => ⟨⟨(ac.trans hx.1).le,hx.2⟩,positive x hx⟩
  have firstClosure := closure_minimal first (closed _)
  have secondClosure := closure_minimal second (closed _)
  rw [closure_Ico ac.ne] at firstClosure
  rw [closure_Ioc cb.ne] at secondClosure
  have low : onSegment f c = -1 := (firstClosure (right_mem_Icc.mpr ac.le)).2
  have high : onSegment f c = 1 := (secondClosure (left_mem_Icc.mpr cb.le)).2
  linarith

end Ramp

-- Bind the uniformity explicitly to the distance under discussion.
-- On continuous functions the default uniformity is that of (9.9).
def CompleteForDistance {X : Type*} {d : X → X → ℝ} (metric : definition_9_1_1 d) : Prop :=
  letI := metric.toMetricSpace
  CompleteSpace X

lemma incompleteOfSequence {X : Type*} {d : X → X → ℝ} (metric : definition_9_1_1 d)
    (u : ℕ → X) (cauchy : ∀ ε > 0, ∃ N, ∀ m > N, ∀ n > N, d (u m) (u n) < ε)
    (noLimit : ∀ f, ¬ Tendsto (fun n => d (u n) f) atTop (𝓝 0)) :
    ¬ CompleteForDistance metric := by
  letI := metric.toMetricSpace
  intro complete
  obtain ⟨f,limit⟩ := (definition_9_5_3 X).mp complete u ((definition_9_5_1 u).mpr cauchy)
  exact noLimit f (tendsto_iff_dist_tendsto_zero.mp limit)

theorem example_9_5_5 (ab : a < b) : ¬ CompleteForDistance (integralMetric ab) := by
  obtain ⟨c,ac,cb⟩ := exists_between ab
  exact incompleteOfSequence (integralMetric ab) (Ramp.sequence a b c)
    (Ramp.p040_l15 ac cb) (Ramp.p040_l21 ac cb)

abbrev AbsoluteIntegralDistance := @p039_l50
abbrev p040_l06 := @Ramp.p040_l06
abbrev PiecewiseLinearRamp := @p040_l06
abbrev p040_l15 := @Ramp.p040_l15
abbrev RampsAreCauchy := @p040_l15
abbrev p040_l17 := @Ramp.p040_l17
abbrev ForcedRampLimits := @p040_l17
abbrev p040_l21 := @Ramp.p040_l21
abbrev RampLimitImpossible := @p040_l21
abbrev IncompleteIntegralMetric := @example_9_5_5
end
end Zorich.MathematicalAnalysis2.Chapter09
