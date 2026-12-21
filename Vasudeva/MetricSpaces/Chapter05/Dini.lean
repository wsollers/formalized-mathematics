import Vasudeva.MetricSpaces.Chapter05.Ascoli
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter05
open Filter Set Metric Topology Real Chapter01 Chapter02

theorem exercise_5_6_1 {X : Type*} [MetricSpace X] [CompactSpace X]
    {u : ℕ → X → ℝ} {f : X → ℝ} (regular : ∀ n, Continuous (u n))
    (ordered : Monotone u ∨ Antitone u) (continuous : Continuous f)
    (pointwise : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    TendstoUniformly u f atTop :=
  ordered.elim (fun increasing => increasing.tendstoUniformly_of_forall_tendsto
    regular continuous pointwise) (fun decreasing =>
      decreasing.tendstoUniformly_of_forall_tendsto regular continuous pointwise)
abbrev DiniUniformConvergence := @exercise_5_6_1

theorem p201_l27 {X : Type*} [MetricSpace X] {u : ℕ → X → ℝ} {f : X → ℝ}
    (regular : ∀ n, Continuous (u n)) (descending : Antitone u) (continuous : Continuous f)
    (pointwise : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) (x : X)
    {ε : ℝ} (positive : 0 < ε) :
    ∃ N, ∃ r > 0, ∀ y ∈ ball x r, ∀ n ≥ N, u n y - f y ∈ Ico 0 ε := by
  obtain ⟨N, small⟩ := ((pointwise x).eventually
    (gt_mem_nhds (show f x < f x + ε by linarith))).exists
  have near : {y | u N y - f y < ε} ∈ 𝓝 x :=
    ((regular N).sub continuous).continuousAt.preimage_mem_nhds (gt_mem_nhds (by
      change u N x < f x + ε at small
      change u N x - f x < ε
      linarith))
  obtain ⟨r, radius, localBound⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨N, r, radius, fun y inside n late => ⟨sub_nonneg.mpr ?_,
    (sub_le_sub (descending late y) le_rfl).trans_lt (localBound inside)⟩⟩
  exact le_of_tendsto (pointwise y) ((eventually_ge_atTop n).mono fun m later =>
    descending later y)
abbrev LocalDescendingErrorControl := @p201_l27

def rationalDecay (n : ℕ) (x : ℝ) := 1 / (1 + ((n : ℝ)+1)*x)

private lemma rationalRegular (n : ℕ) : ContinuousOn (rationalDecay n) (Icc 0 1) := by
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro x inside
  have := inside.1
  positivity

private lemma rationalOrdered {x : ℝ} (positive : 0 ≤ x) :
    Antitone (fun n => rationalDecay n x) := by
  intro m n earlier
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

private lemma rationalLimit {x : ℝ} (positive : 0 < x) :
    Tendsto (fun n => rationalDecay n x) atTop (𝓝 0) := by
  have grows : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  apply tendsto_const_nhds.div_atTop
  exact tendsto_atTop_mono (fun n => le_add_of_nonneg_left zero_le_one)
    (grows.atTop_mul_const positive)

private lemma halfHeight (n : ℕ) : rationalDecay n (stepRadius n) = 1/2 := by
  have cancel : ((n : ℝ)+1) * stepRadius n = 1 := by unfold stepRadius; field_simp
  norm_num [rationalDecay, cancel]

theorem exercise_5_6_1_i :
    ¬IsCompact (Ioo (0 : ℝ) 1) ∧ (∀ n, ContinuousOn (rationalDecay n) (Ioo 0 1)) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, Antitone (fun n => rationalDecay n x) ∧
      Tendsto (fun n => rationalDecay n x) atTop (𝓝 0)) ∧
    ¬TendstoUniformlyOn rationalDecay (fun _ => 0) atTop (Ioo 0 1) := by
  refine ⟨example_5_1_2_i.2, fun n => (rationalRegular n).mono Ioo_subset_Icc_self,
    fun _ member => ⟨rationalOrdered member.1.le, rationalLimit member.1⟩, fun uniform => ?_⟩
  obtain ⟨n, near, small⟩ := ((Metric.tendstoUniformlyOn_iff.mp uniform (1/2)
    (by norm_num)).and (radiusLimit.eventually (gt_mem_nhds one_pos))).exists
  have fails := near _ ⟨radiusPositive n, small⟩
  norm_num [Real.dist_eq, halfHeight] at fails
abbrev DiniNeedsCompactDomain := exercise_5_6_1_i

def clippedSine (n : ℕ) (x : UnitSegment) :=
  Real.sin (((n : ℝ)+1) * π * min x.val (stepRadius n))

theorem exercise_5_6_1_ii :
    (∀ n, Continuous (clippedSine n)) ∧
    (∀ x, Tendsto (fun n => clippedSine n x) atTop (𝓝 0)) ∧
    (¬ (Monotone clippedSine ∨ Antitone clippedSine)) ∧
    ¬TendstoUniformly clippedSine (fun _ => 0) atTop := by
  have regular (n : ℕ) : Continuous (clippedSine n) := by unfold clippedSine; fun_prop
  have pointwise (x : UnitSegment) : Tendsto (fun n => clippedSine n x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    rcases x.property.1.eq_or_lt with zero | positive
    · exact Eventually.of_forall fun n => by simp [clippedSine, ← zero, (radiusPositive n).le]
    filter_upwards [radiusLimit.eventually (gt_mem_nhds positive)] with n small
    have cancel : ((n : ℝ)+1) * π * stepRadius n = π := by
      unfold stepRadius; field_simp
    simp [clippedSine, min_eq_right small.le, cancel]
  have fails : ¬TendstoUniformly clippedSine (fun _ => 0) atTop := by
    intro uniform
    obtain ⟨n, estimate⟩ := (Metric.tendstoUniformly_iff.mp uniform 1 one_pos).exists
    have positive := radiusPositive n
    let x : UnitSegment := ⟨stepRadius n / 2, (half_pos positive).le,
      (half_le_self positive.le).trans (p177_l07.1 n).2⟩
    have peak : clippedSine n x = 1 := by
      have cancel : ((n : ℝ)+1) * π * (stepRadius n / 2) = π/2 := by
        unfold stepRadius; field_simp
      exact (congrArg Real.sin (by
        rw [show x.val = stepRadius n / 2 from rfl, min_eq_left (half_le_self positive.le)]
        exact cancel : ((n : ℝ)+1) * π * min x.val (stepRadius n) = π/2)).trans Real.sin_pi_div_two
    have bound := estimate x
    norm_num [peak, Real.dist_eq] at bound
  exact ⟨regular, pointwise, fun ordered => fails
    (exercise_5_6_1 regular ordered continuous_const pointwise), fails⟩
abbrev DiniNeedsMonotonicity := exercise_5_6_1_ii

def isolatedValue (x : ℝ) := if x = 0 then (1 : ℝ) else 0

theorem exercise_5_6_1_iii :
    (∀ n, ContinuousOn (rationalDecay n) (Icc 0 1)) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, Antitone (fun n => rationalDecay n x) ∧
      Tendsto (fun n => rationalDecay n x) atTop (𝓝 (isolatedValue x))) ∧
    ¬ContinuousOn isolatedValue (Icc 0 1) ∧
    ¬TendstoUniformlyOn rationalDecay isolatedValue atTop (Icc 0 1) := by
  have discontinuous : ¬ContinuousOn isolatedValue (Icc 0 1) := by
    intro regular
    have limit := (regular 0 (by norm_num)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨radiusLimit,
        Eventually.of_forall fun n => Ioc_subset_Icc_self (p177_l07.1 n)⟩)
    have zero : Tendsto (isolatedValue ∘ stepRadius) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun n => by
        simp [isolatedValue, (radiusPositive n).ne'])
    simpa [isolatedValue] using tendsto_nhds_unique limit zero
  refine ⟨rationalRegular, fun x inside => ⟨rationalOrdered inside.1, ?_⟩, discontinuous,
    fun uniform => discontinuous (uniform.continuousOn
      (Eventually.of_forall rationalRegular).frequently)⟩
  rcases inside.1.eq_or_lt with zero | positive
  · simp [← zero, rationalDecay, isolatedValue, tendsto_const_nhds]
  simpa [isolatedValue, positive.ne'] using rationalLimit positive
abbrev DiniNeedsContinuousLimit := exercise_5_6_1_iii

end Vasudeva.MetricSpaces.Chapter05
