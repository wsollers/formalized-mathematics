import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannExamplesCriterion
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp

/-! §9.5.2, the note on (12). Bounded convergence gives the limit of the
integral values, but a tagged integral for the limit needs its own hypothesis. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter MeasureTheory Chapter08
open Chapter04 (RationalPoints)
open Chapter05 (RealCharacteristic)
open scoped Topology Interval

theorem p596_l35 {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ n, RiemannIntegrable (F n) a b) (hf : RiemannIntegrable f a b)
    (hb : ∃ M : ℝ, ∀ n, ∀ x ∈ Icc a b, |F n x| ≤ M)
    (hp : PointwiseLimitOn F f (Icc a b)) :
    HasRiemannIntegral f a b (∫ x in a..b, f x) ∧
      Tendsto (fun n => ∫ x in a..b, F n x) atTop (𝓝 (∫ x in a..b, f x)) := by
  obtain ⟨M, hM⟩ := hb
  have hsub : Ι a b ⊆ Icc a b := by
    rw [uIoc_of_le hf.choose_spec.1.le]
    exact Ioc_subset_Icc_self
  refine ⟨(riemannIntegral_iff hf).mpr rfl,
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => M) ?_ ?_ intervalIntegrable_const ?_⟩
  · exact Eventually.of_forall fun n =>
      (intervalIntegrable_iff.mp (theorem_8_17_value (hF n).choose_spec).1).aestronglyMeasurable
  · refine Eventually.of_forall fun n => Eventually.of_forall fun x hx => ?_
    rw [Real.norm_eq_abs]
    exact hM n x (hsub hx)
  · exact Eventually.of_forall fun x hx => hp x (hsub hx)

abbrev BoundedPointwiseConvergenceWithTaggedIntegrableLimit := @p596_l35

noncomputable abbrev p596_l28 (n : ℕ) (x : ℝ) : ℝ :=
  max 0 (1 - |2 * ((n : ℝ) + 1) * x - 1|)

noncomputable abbrev UnitHeightTent := p596_l28

theorem p596_l17 :
    (∀ n, ContinuousOn (UnitHeightTent n) (Icc 0 1)) ∧
    (∀ n, ∀ x ∈ Icc (0 : ℝ) 1, |UnitHeightTent n x| ≤ 1) ∧
    (∀ n : ℕ, UnitHeightTent n (1 / (2 * ((n : ℝ) + 1))) = 1) ∧
    PointwiseLimitOn UnitHeightTent (fun _ => 0) (Icc 0 1) ∧
    ¬ UniformLimitOn UnitHeightTent (fun _ => 0) (Icc 0 1) ∧
    Tendsto (fun n => ∫ x in (0 : ℝ)..1, UnitHeightTent n x) atTop (𝓝 0) := by
  have hc (n : ℕ) : ContinuousOn (UnitHeightTent n) (Icc 0 1) := by
    unfold UnitHeightTent p596_l28
    fun_prop
  have hb (n : ℕ) (x : ℝ) (_ : x ∈ Icc (0 : ℝ) 1) : |UnitHeightTent n x| ≤ 1 := by
    unfold UnitHeightTent p596_l28
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (sub_le_self _ (abs_nonneg _))
  have ht (n : ℕ) : UnitHeightTent n (1 / (2 * ((n : ℝ) + 1))) = 1 := by
    unfold UnitHeightTent p596_l28
    rw [mul_div_cancel₀ _ (by positivity : 2 * ((n : ℝ) + 1) ≠ 0)]
    norm_num
  have hp : PointwiseLimitOn UnitHeightTent (fun _ => 0) (Icc 0 1) := by
    intro x hx
    refine tendsto_const_nhds.congr' ?_
    rcases hx.1.eq_or_lt with h | h
    · subst x
      exact Eventually.of_forall fun n => by norm_num [UnitHeightTent, p596_l28]
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds h)]
      with n hn
    have hh := (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mp hn
    unfold UnitHeightTent p596_l28
    symm
    exact max_eq_left (sub_nonpos.mpr
      ((show 1 ≤ 2 * ((n : ℝ) + 1) * x - 1 by nlinarith).trans (le_abs_self _)))
  refine ⟨hc, hb, ht, hp, ?_, ?_⟩
  · intro hu
    obtain ⟨N, hN⟩ := (definition_9_9_iff _ _ _).mp hu 1 one_pos
    have hn : 1 / (2 * ((N : ℝ) + 1)) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have hh := hN N le_rfl _ hn
    rw [ht, sub_zero, abs_one] at hh
    exact (lt_irrefl _) hh
  · have hz : RiemannIntegrable (fun _ => 0) 0 1 := p533_l42 zero_lt_one continuousOn_const
    simpa using (p596_l35 (fun n => p533_l42 zero_lt_one (hc n)) hz ⟨1, hb⟩ hp).2

abbrev UnitHeightTentsIntegrateToZeroWithoutUniformConvergence := p596_l17

noncomputable abbrev p596_l39 (r : ℕ → ℝ) (n : ℕ) :=
  RealCharacteristic (r '' Iic n)

noncomputable abbrev RationalPrefixIndicator := p596_l39

theorem p596_l38 :
    ∃ r : ℕ → ℝ, RationalPoints ∩ Icc (0 : ℝ) 1 = range r ∧
      (∀ n, RiemannIntegrable (RationalPrefixIndicator r n) 0 1) ∧
      (∀ n, ∀ x ∈ Icc (0 : ℝ) 1, |RationalPrefixIndicator r n x| ≤ 1) ∧
      PointwiseLimitOn (RationalPrefixIndicator r) (RealCharacteristic RationalPoints) (Icc 0 1) ∧
      ¬ RiemannIntegrable (RealCharacteristic RationalPoints) 0 1 := by
  have hq : RationalPoints.Countable := countable_range ((↑) : ℚ → ℝ)
  have hn : (RationalPoints ∩ Icc (0 : ℝ) 1).Nonempty :=
    ⟨0, ⟨(0 : ℚ), Rat.cast_zero⟩, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨r, hr⟩ := (hq.mono (inter_subset_left (t := Icc (0 : ℝ) 1))).exists_eq_range hn
  have hb (n : ℕ) (x : ℝ) (_ : x ∈ Icc (0 : ℝ) 1) : |RationalPrefixIndicator r n x| ≤ 1 := by
    by_cases h : x ∈ r '' Iic n
    <;> simp [RationalPrefixIndicator, p596_l39, RealCharacteristic, Chapter05.p318_l29, h]
  refine ⟨r, hr, ?_, hb, ?_, exercise_8_6_1 zero_lt_one⟩
  · intro n
    have hs : (r '' Iic n).Finite := (finite_Iic n).image r
    apply exercise_8_2_15 zero_lt_one ⟨1, hb n⟩
    refine hs.subset ?_
    rintro x ⟨_, hd⟩
    by_contra hx
    apply hd
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hs.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact indicator_of_notMem hy _
  · intro x hx
    refine tendsto_const_nhds.congr' ?_
    by_cases hxq : x ∈ RationalPoints
    · have hm : x ∈ RationalPoints ∩ Icc (0 : ℝ) 1 := ⟨hxq, hx⟩
      rw [hr] at hm
      obtain ⟨k, hk⟩ := hm
      filter_upwards [eventually_ge_atTop k] with n hn
      exact ((Chapter05.p318_l33 x).1 hxq).trans
        (indicator_of_mem (show x ∈ r '' Iic n from ⟨k, hn, hk⟩) (fun _ => (1 : ℝ))).symm
    · refine Eventually.of_forall fun n => ((Chapter05.p318_l33 x).2 hxq).trans ?_
      have hnot : x ∉ r '' Iic n := by
        rintro ⟨k, _, hk⟩
        have hh : x ∈ range r := ⟨k, hk⟩
        rw [← hr] at hh
        exact hxq hh.1
      exact (indicator_of_notMem hnot _).symm

abbrev BoundedRationalPrefixesLackTaggedIntegrableLimit := p596_l38

end Bruckner.ElementaryRealAnalysis.Chapter09
