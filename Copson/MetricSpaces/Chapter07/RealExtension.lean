import Copson.MetricSpaces.Chapter07.UniformLimits
import Copson.MetricSpaces.Chapter05.Compression
import Mathlib.Topology.TietzeExtension

noncomputable section
open Set Filter Metric Topology
namespace Copson.MetricSpaces.Chapter07

variable {X : Type*} [MetricSpace X] {A B F : Set X} {f : X → ℝ} {M : ℝ}

open Classical in
private def gauge (A : Set X) (x : X) :=
  if _ : A.Nonempty then infDist x A else 1

private lemma gaugeRegular (A : Set X) : Continuous (gauge A) := by
  by_cases inhabited : A.Nonempty
  · have same : gauge A = fun x => infDist x A := by funext x; simp [gauge, inhabited]
    rw [same]
    exact continuous_infDist_pt A
  · have same : gauge A = fun _ => 1 := by funext x; simp [gauge, inhabited]
    rw [same]
    exact continuous_const

private lemma gaugeZero {x : X} (inside : x ∈ A) : gauge A x = 0 := by
  simp [gauge, show A.Nonempty from ⟨_, inside⟩, infDist_zero_of_mem inside]

private lemma gaugePositive (closed : IsClosed A) {x : X} (outside : x ∉ A) : 0 < gauge A x := by
  by_cases inhabited : A.Nonempty
  · simpa [gauge, inhabited] using (closed.notMem_iff_infDist_pos inhabited).mp outside
  · simp [gauge, inhabited]

def p111_l17 (A B : Set X) (x : X) :=
  (gauge A x - gauge B x) / (gauge A x + gauge B x)
abbrev SignedSeparator := @p111_l17

theorem p111_l17_b (left : A.Nonempty) (right : B.Nonempty) (x : X) :
    p111_l17 A B x = (infDist x A - infDist x B) / (infDist x A + infDist x B) := by
  simp [p111_l17, gauge, left, right]
abbrev SeparatorDistanceFormula := @p111_l17_b

theorem p111_l16 (apart : Disjoint A B) :
    A ∪ B ∪ (Aᶜ ∩ Bᶜ) = univ ∧ Disjoint A (Aᶜ ∩ Bᶜ) ∧ Disjoint B (Aᶜ ∩ Bᶜ) := by
  refine ⟨by ext; simp; tauto, disjoint_left.mpr fun _ member outside => outside.1 member,
    disjoint_left.mpr fun _ member outside => outside.2 member⟩
abbrev ClosedPairAndRemainder := @p111_l16

theorem p111_l12 (left : IsClosed A) (right : IsClosed B) (apart : Disjoint A B) :
    Continuous (p111_l17 A B) ∧ (∀ x ∈ A, p111_l17 A B x = -1) ∧
      (∀ x ∈ B, p111_l17 A B x = 1) ∧
      ∀ x ∈ Aᶜ ∩ Bᶜ, |p111_l17 A B x| < 1 := by
  have positive (x : X) : 0 < gauge A x + gauge B x := by
    by_cases first : x ∈ A
    · rw [gaugeZero first, zero_add]
      exact gaugePositive right (disjoint_left.mp apart first)
    by_cases second : x ∈ B
    · rw [gaugeZero second, add_zero]
      exact gaugePositive left first
    exact add_pos (gaugePositive left first) (gaugePositive right second)
  refine ⟨((gaugeRegular A).sub (gaugeRegular B)).div
    ((gaugeRegular A).add (gaugeRegular B)) (fun x => (positive x).ne'), ?_, ?_, ?_⟩
  · intro x inside
    have nonzero := (gaugePositive right (disjoint_left.mp apart inside)).ne'
    simp [p111_l17, gaugeZero inside, nonzero]
  · intro x inside
    have nonzero := (gaugePositive left (disjoint_left.mp apart.symm inside)).ne'
    simp [p111_l17, gaugeZero inside, nonzero]
  · intro x outside
    rw [p111_l17, abs_div, abs_of_pos (positive x), div_lt_one (positive x), abs_lt]
    constructor <;> linarith [gaugePositive left outside.1, gaugePositive right outside.2]
abbrev StrictSeparationByContinuousFunction := @p111_l12

theorem p111_l23 (closed : IsClosed F) (regular : ContinuousOn f F) (M : ℝ) (positive : 0 < M) :
    let lower := F ∩ f ⁻¹' Icc (-M) (-(M/3))
    let upper := F ∩ f ⁻¹' Icc (M/3) M
    IsClosed lower ∧ IsClosed upper ∧ Disjoint lower upper := by
  refine ⟨regular.preimage_isClosed_of_isClosed closed isClosed_Icc,
    regular.preimage_isClosed_of_isClosed closed isClosed_Icc, disjoint_left.mpr ?_⟩
  intro x first second
  have low : f x ≤ -(M/3) := first.2.2
  have high : M/3 ≤ f x := second.2.1
  linarith
abbrev ClosedDisjointOuterThirds := @p111_l23

theorem p111_l28_counterexample :
    ∃ F : Set ℝ, IsClosed F ∧ ContinuousOn (fun _ => (0 : ℝ)) F ∧ (∀ x ∈ F, |(0 : ℝ)| ≤ 0) ∧
      ¬ ∃ g : ℝ → ℝ, ∀ x ∈ Fᶜ, |g x| < 0 / 3 := by
  refine ⟨{0}, isClosed_singleton, continuousOn_const, by simp, ?_⟩
  rintro ⟨g, strict⟩
  have impossible := strict 1 (by simp)
  exact (abs_nonneg _).not_gt (by simpa using impossible)
abbrev ZeroBoundPrecludesStrictExterior := p111_l28_counterexample

-- `positive` added because of Errata Copson-033.
theorem p111_l28_corrected (closed : IsClosed F) (regular : ContinuousOn f F)
    (positive : 0 < M) (bound : ∀ x ∈ F, |f x| ≤ M) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ x, |g x| ≤ M / 3) ∧
      (∀ x ∈ F, |f x - g x| ≤ 2 * M / 3) ∧ ∀ x ∈ Fᶜ, |g x| < M / 3 := by
  let lower := F ∩ f ⁻¹' Icc (-M) (-(M/3))
  let upper := F ∩ f ⁻¹' Icc (M/3) M
  let sign := p111_l17 lower upper
  obtain ⟨left, right, apart⟩ := p111_l23 closed regular M positive
  obtain ⟨continuous, low, high, middle⟩ := p111_l12 left right apart
  have small (x) : |sign x| ≤ 1 := by
    by_cases first : x ∈ lower
    · rw [show sign x = -1 from low x first]
      norm_num
    by_cases second : x ∈ upper
    · rw [show sign x = 1 from high x second]
      norm_num
    exact (middle x ⟨first, second⟩).le
  have size (x) : |M / 3 * sign x| ≤ M / 3 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < M / 3)]
    exact mul_le_of_le_one_right (by positivity) (small x)
  refine ⟨fun x => M / 3 * sign x, continuous_const.mul continuous, size, ?_, ?_⟩
  · intro x member
    change |f x - M / 3 * sign x| ≤ 2 * M / 3
    obtain ⟨below, above⟩ := abs_le.mp (bound x member)
    by_cases first : f x ≤ -(M/3)
    · have equal : sign x = -1 := low x ⟨member, below, first⟩
      rw [equal, abs_le]
      constructor <;> linarith
    by_cases second : M/3 ≤ f x
    · have equal : sign x = 1 := high x ⟨member, second, above⟩
      rw [equal, abs_le]
      constructor <;> linarith
    obtain ⟨lowerBound, upperBound⟩ := abs_le.mp (size x)
    rw [abs_le]
    constructor <;> linarith
  · intro x outside
    change |M / 3 * sign x| < M / 3
    rw [abs_mul, abs_of_pos (by positivity : 0 < M / 3)]
    exact mul_lt_of_lt_one_right (by positivity)
      (middle x ⟨fun member => outside member.1, fun member => outside member.1⟩)
abbrev ScaledThirdApproximation := @p111_l28_corrected

theorem p111_l19 (closed : IsClosed F) (regular : ContinuousOn f F)
    (bound : ∀ x ∈ F, |f x| ≤ 3) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ x ∈ F, |g x| ≤ 1) ∧
      (∀ x ∈ F, |f x - g x| ≤ 2) ∧ ∀ x ∈ Fᶜ, |g x| < 1 := by
  obtain ⟨g, continuous, size, error, exterior⟩ := p111_l28_corrected closed regular
    (by norm_num : (0 : ℝ) < 3) bound
  norm_num at size error exterior
  exact ⟨g, continuous, fun x _ => size x, error, exterior⟩
abbrev UnitThirdApproximation := @p111_l19

def p112_l14 (M : ℝ) (n : ℕ) := (2 / 3 : ℝ) ^ n * M
abbrev ResidualBudget := p112_l14

theorem p112_l12 (closed : IsClosed F) (regular : ContinuousOn f F)
    (nonnegative : 0 ≤ M) (bound : ∀ x ∈ F, |f x| ≤ M) :
    ∃ g : ℕ → X → ℝ, g 0 = (fun _ => 0) ∧ (∀ n, Continuous (g n)) ∧
      (∀ n, ∀ x ∈ F, |f x - g n x| ≤ ResidualBudget M n) ∧
      ∀ n x, |g (n+1) x - g n x| ≤ ResidualBudget M (n+1) / 2 := by
  rcases nonnegative.eq_or_lt with zero | positive
  · subst M
    exact ⟨fun _ _ => 0, rfl, fun _ => continuous_const,
      fun _ x member => by simpa [ResidualBudget, p112_l14] using bound x member,
      by simp [ResidualBudget, p112_l14]⟩
  let Stage := fun n => {h : X → ℝ // Continuous h ∧ ∀ x ∈ F, |f x - h x| ≤ ResidualBudget M n}
  let initial : Stage 0 := ⟨fun _ => 0, continuous_const,
    by simpa [ResidualBudget, p112_l14] using bound⟩
  have step (n : ℕ) (h : Stage n) :
      ∃ updated : Stage (n+1), ∀ x, |updated.val x - h.val x| ≤ ResidualBudget M (n+1) / 2 := by
    obtain ⟨correction, continuous, size, error, _⟩ := p111_l28_corrected closed
      (regular.sub h.property.1.continuousOn)
      (by unfold ResidualBudget p112_l14; positivity : 0 < ResidualBudget M n) h.property.2
    refine ⟨⟨fun x => h.val x + correction x, h.property.1.add continuous, ?_⟩, ?_⟩
    · intro x member
      rw [← sub_sub]
      exact (error x member).trans_eq (by unfold ResidualBudget p112_l14; rw [pow_succ]; ring)
    · intro x
      rw [add_sub_cancel_left]
      exact (size x).trans_eq (by unfold ResidualBudget p112_l14; rw [pow_succ]; ring)
  choose advance small using step
  let stages : ∀ n, Stage n := Nat.rec (motive := Stage) initial advance
  exact ⟨fun n => (stages n).val, rfl, fun n => (stages n).property.1,
    fun n => (stages n).property.2, fun n => small n (stages n)⟩
abbrev IteratedThirdCorrections := @p112_l12

theorem p112_l04 (closed : IsClosed F) (regular : ContinuousOn f F)
    (nonnegative : 0 ≤ M) (bound : ∀ x ∈ F, |f x| ≤ M) :
    ∃ first second : X → ℝ, Continuous first ∧ Continuous second ∧
      (∀ x ∈ F, |f x - first x| ≤ 2/3 * M ∧ |f x - second x| ≤ (2/3)^2 * M) ∧
      ∀ x, |first x| ≤ M/3 ∧ |second x - first x| ≤ (2/3)^2 * M / 2 := by
  obtain ⟨g, initial, continuous, error, step⟩ := p112_l12 closed regular nonnegative bound
  refine ⟨g 1, g 2, continuous 1, continuous 2, fun x member =>
    ⟨by simpa [ResidualBudget, p112_l14] using error 1 x member, error 2 x member⟩,
      fun x => ⟨?_, step 1 x⟩⟩
  have size := step 0 x
  simp [initial, ResidualBudget, p112_l14] at size
  linarith
abbrev FirstTwoCorrections := @p112_l04

variable {g : ℕ → X → ℝ}

theorem p112_l16 (positive : 0 < M)
    (step : ∀ n x, |g (n+1) x - g n x| ≤ ResidualBudget M (n+1) / 2)
    (x : X) {m n : ℕ} (ordered : n ≤ m) :
    |g m x - g n x| ≤ ResidualBudget M n - ResidualBudget M m ∧
      ResidualBudget M n - ResidualBudget M m < ResidualBudget M n := by
  refine ⟨?_, sub_lt_self _ (by unfold ResidualBudget p112_l14; positivity)⟩
  induction m, ordered using Nat.le_induction with
  | base => simp
  | succ m _ previous =>
    have relation : ResidualBudget M (m+1) / 2 + ResidualBudget M (m+1) = ResidualBudget M m := by
      unfold ResidualBudget p112_l14
      rw [pow_succ]
      ring
    linarith [abs_sub_le (g (m+1) x) (g m x) (g n x), step m x]
abbrev GeometricTailEstimate := @p112_l16

private lemma decay (M : ℝ) : Tendsto (ResidualBudget M) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ n * M) atTop (𝓝 0)
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2/3)
      (by norm_num : (2 : ℝ)/3 < 1)).mul_const M

theorem p112_l18 (positive : 0 < M)
    (step : ∀ n x, |g (n+1) x - g n x| ≤ ResidualBudget M (n+1) / 2)
    {ε : ℝ} (small : 0 < ε) : ∃ start, ∀ m ≥ start, ∀ n ≥ start, ∀ x,
      |g m x - g n x| < ε := by
  obtain ⟨start, tail⟩ := eventually_atTop.mp ((decay M).eventually (gt_mem_nhds small))
  refine ⟨start, fun m left n right x => ?_⟩
  rcases le_total n m with ordered | ordered
  · obtain ⟨bound, strict⟩ := p112_l16 positive step x ordered
    exact (bound.trans_lt strict).trans (tail n right)
  · rw [abs_sub_comm]
    obtain ⟨bound, strict⟩ := p112_l16 positive step x ordered
    exact (bound.trans_lt strict).trans (tail m left)
abbrev UniformCauchyCorrections := @p112_l18

theorem p112_l20 (positive : 0 < M)
    (step : ∀ n x, |g (n+1) x - g n x| ≤ ResidualBudget M (n+1) / 2) (x : X) :
    CauchySeq (fun n => g n x) ∧ ∃ y, Tendsto (fun n => g n x) atTop (𝓝 y) := by
  have cauchy : CauchySeq (fun n => g n x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε small
    obtain ⟨start, tail⟩ := p112_l18 positive step small
    exact ⟨start, fun m left n right => by rw [Real.dist_eq]; exact tail m left n right x⟩
  exact ⟨cauchy, cauchySeq_tendsto_of_complete cauchy⟩
abbrev CorrectionsConvergeAtEveryPoint := @p112_l20

theorem p112_l22 (positive : 0 < M) (regular : ∀ n, Continuous (g n))
    (error : ∀ n, ∀ x ∈ F, |f x - g n x| ≤ ResidualBudget M n)
    (step : ∀ n x, |g (n+1) x - g n x| ≤ ResidualBudget M (n+1) / 2) :
    ∃ limit, TendstoUniformly g limit atTop ∧ EqOn limit f F ∧ Continuous limit := by
  choose limit converges using fun x => (p112_l20 positive step x).2
  have uniform : TendstoUniformly g limit atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε small
    filter_upwards [(decay M).eventually (gt_mem_nhds small)] with n near
    intro x
    refine lt_of_le_of_lt ?_ near
    apply le_of_tendsto ((converges x).dist tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop n] with m ordered
    rw [Real.dist_eq]
    obtain ⟨bound, strict⟩ := p112_l16 positive step x ordered
    exact bound.trans strict.le
  refine ⟨limit, uniform, ?_, p108_l24 regular uniform⟩
  intro x member
  apply tendsto_nhds_unique (converges x)
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => by
    rw [Real.dist_eq, abs_sub_comm]; exact error n x member) (decay M)
abbrev UniformLimitExtendsOriginal := @p112_l22

theorem p111_l07 (closed : IsClosed F) (regular : ContinuousOn f F)
    (bounded : ∃ M : ℝ, ∀ x ∈ F, |f x| ≤ M) :
    ∃ g : X → ℝ, Continuous g ∧ EqOn g f F := by
  obtain ⟨M, bound⟩ := bounded
  obtain ⟨g, _, continuous, error, step⟩ := p112_l12 closed regular
    (zero_le_one.trans (le_max_left 1 M)) (fun x member => (bound x member).trans (le_max_right _ _))
  obtain ⟨limit, _, agrees, regularLimit⟩ := p112_l22
    (lt_of_lt_of_le one_pos (le_max_left 1 M)) continuous error step
  exact ⟨limit, regularLimit, agrees⟩
abbrev BoundedTietzeExtension := @p111_l07

theorem p112_l26 (closed : IsClosed F) (regular : ContinuousOn f F) :
    ∃ g : X → ℝ, Continuous g ∧ EqOn g f F := by
  let restricted : C(F, ℝ) := ⟨_, continuousOn_iff_continuous_restrict.mp regular⟩
  obtain ⟨extended, same⟩ := ContinuousMap.exists_restrict_eq closed restricted
  exact ⟨extended, extended.continuous, fun x member => DFunLike.congr_fun same ⟨x, member⟩⟩
abbrev UnboundedTietzeExtension := @p112_l26

theorem p112_l27 (closed : IsClosed F) (regular : ContinuousOn f F) :
    ∃ h : X → ℝ, Continuous h ∧ EqOn h (Real.tanh ∘ f) F ∧ ∀ x, |h x| < 1 := by
  obtain ⟨g, continuous, agrees⟩ := p112_l26 closed regular
  have tanhContinuous : Continuous Real.tanh := by
    rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')
  exact ⟨_, tanhContinuous.comp continuous, fun _ member => congrArg _ (agrees member),
    fun _ => Real.abs_tanh_lt_one _⟩
abbrev StrictTanhTransformExtension := @p112_l27

end Copson.MetricSpaces.Chapter07
