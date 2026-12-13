import Bruckner.ElementaryRealAnalysis.Chapter02.ChallengesMeans
import Bruckner.ElementaryRealAnalysis.Chapter03.Ordered
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! §3.9–3.9.1. Both indices in the iterated sums start at zero. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology
noncomputable section

theorem p211_l18 (s : ℝ) : s = 1 - s ↔ s = 1 / 2 := by
  constructor <;> intro h <;> linarith

abbrev GrandiFormalFixedPoint := p211_l18

abbrev p211_l28 (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range (n + 1), a i

abbrev InclusivePrefix := p211_l28

theorem p211_l33 (a : ℕ → ℝ) :
    (¬ ∃ x, OrderedSum a x) ↔ ¬ ∃ x, Tendsto (InclusivePrefix a) atTop (𝓝 x) := by
  exact not_congr (exists_congr fun x => p143_l06 a x)

abbrev DivergenceOfInclusivePrefixes := p211_l33

abbrev p213_l23_mean (s : ℕ → ℝ) (n : ℕ) : ℝ := InclusivePrefix s n / (n + 1 : ℝ)

abbrev InitialArithmeticMean := p213_l23_mean

abbrev definition_3_54_mean (a : ℕ → ℝ) := InitialArithmeticMean (InclusivePrefix a)

abbrev CesaroMean := definition_3_54_mean

def definition_3_54 (a : ℕ → ℝ) (x : ℝ) : Prop := Tendsto (CesaroMean a) atTop (𝓝 x)

abbrev CesaroSum := definition_3_54

abbrev p213_l17 (method : (ℕ → ℝ) → ℝ → Prop) : Prop :=
  ∀ ⦃a x⦄, OrderedSum a x → method a x

abbrev RegularSummationMethod := p213_l17

theorem p214_l08 {s : ℕ → ℝ} {x : ℝ} (hs : Tendsto s atTop (𝓝 x)) :
    Tendsto (InitialArithmeticMean s) atTop (𝓝 x) := by
  simpa only [InitialArithmeticMean, p213_l23_mean, InclusivePrefix, p211_l28,
    Nat.cast_add, Nat.cast_one] using Chapter02.exercise_2_14_2 s x hs

abbrev InitialMeansPreserveSequenceLimit := @p214_l08

theorem theorem_3_55 : RegularSummationMethod CesaroSum := by
  intro a x ha
  exact p214_l08 ((p143_l06 a x).mp ha)

abbrev CesaroMethodIsRegular := theorem_3_55

theorem p213_l38 (s : ℕ → ℝ) (b : ℝ) (N m : ℕ) (h : ∀ i ≥ N, s i < b) :
    InitialArithmeticMean s (N + m) ≤
      ((∑ i ∈ range N, s i) + (m + 1 : ℝ) * b) / (↑(N + m) + 1 : ℝ) := by
  unfold InitialArithmeticMean p213_l23_mean InclusivePrefix p211_l28
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Nat.add_assoc, sum_range_add]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ _i ∈ range (m + 1), b := sum_le_sum fun i _ => (h (N + i) (Nat.le_add_right _ _)).le
    _ = _ := by simp

abbrev ArithmeticMeanFiniteHeadBound := p213_l38

private theorem mean_mono_real {s t : ℕ → ℝ} (h : ∀ i, s i ≤ t i) :
    ∀ᶠ n in atTop, (InitialArithmeticMean s n : EReal) ≤ InitialArithmeticMean t n := by
  exact Eventually.of_forall fun n => EReal.coe_le_coe_iff.mpr
    (div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity))

theorem p213_l23 (s : ℕ → ℝ) :
    liminf (fun i => (s i : EReal)) atTop ≤
      liminf (fun i => (InitialArithmeticMean s i : EReal)) atTop ∧
    liminf (fun i => (InitialArithmeticMean s i : EReal)) atTop ≤
      limsup (fun i => (InitialArithmeticMean s i : EReal)) atTop ∧
    limsup (fun i => (InitialArithmeticMean s i : EReal)) atTop ≤
      limsup (fun i => (s i : EReal)) atTop := by
  refine ⟨?_, liminf_le_limsup, ?_⟩
  · by_contra! h
    obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real h
    have ht : Tendsto (fun i => min (s i) b) atTop (𝓝 b) := by
      apply tendsto_const_nhds.congr'
      exact (eventually_lt_of_lt_liminf hb').mono fun _ hi =>
        (min_eq_right (EReal.coe_lt_coe_iff.mp hi).le).symm
    have hm := mean_mono_real (s := fun i => min (s i) b) (t := s) fun _ => min_le_left _ _
    exact hb.not_ge ((EReal.tendsto_coe.mpr (p214_l08 ht)).liminf_eq.ge.trans
      (liminf_le_liminf hm))
  · by_contra! h
    obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real h
    have ht : Tendsto (fun i => max (s i) b) atTop (𝓝 b) := by
      apply tendsto_const_nhds.congr'
      exact (eventually_lt_of_limsup_lt hb).mono fun _ hi =>
        (max_eq_right (EReal.coe_lt_coe_iff.mp hi).le).symm
    have hm := mean_mono_real (s := s) (t := fun i => max (s i) b) fun _ => le_max_left _ _
    exact hb'.not_ge ((limsup_le_limsup hm).trans
      (EReal.tendsto_coe.mpr (p214_l08 ht)).limsup_eq.le)

abbrev ArithmeticMeansNarrowExtremeLimits := p213_l23

theorem p213_l42 (s : ℕ → ℝ) (b : ℝ)
    (hb : limsup (fun i => (s i : EReal)) atTop < b) :
    (∀ᶠ i in atTop, s i < b) ∧
      limsup (fun i => (InitialArithmeticMean s i : EReal)) atTop ≤ b := by
  exact ⟨(eventually_lt_of_limsup_lt hb).mono fun _ hi => EReal.coe_lt_coe_iff.mp hi,
    (p213_l23 s).2.2.trans hb.le⟩

abbrev StrictUpperLimitBoundsControlMeans := p213_l42

theorem p214_l13 (n : ℕ) :
    InclusivePrefix (fun i => (-1 : ℝ) ^ i) n = (1 + (-1 : ℝ) ^ n) / 2 := by
  unfold InclusivePrefix p211_l28
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

abbrev GrandiPrefixFormula := p214_l13

theorem p214_l14 :
    ¬ Tendsto (fun i : ℕ => (-1 : ℝ) ^ i) atTop (𝓝 0) := by
  intro h
  have hu : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    simpa only [abs_pow, abs_neg, abs_one, one_pow, abs_zero] using h.abs
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hu)

abbrev GrandiTermsAreNotNull := p214_l14

theorem example_3_56 :
    (¬ ∃ x, OrderedSum (fun i => (-1 : ℝ) ^ i) x) ∧
      CesaroSum (fun i => (-1 : ℝ) ^ i) (1 / 2) := by
  let a (i : ℕ) := (-1 : ℝ) ^ i
  constructor
  · rintro ⟨x, hx⟩
    apply p214_l14
    have ht := ((p143_l06 a x).mp hx).sub hx
    simpa only [sum_range_succ, add_sub_cancel_left, sub_self, a] using ht
  · have hb (i : ℕ) : 0 ≤ InclusivePrefix a i ∧ InclusivePrefix a i ≤ 1 := by
      rw [show InclusivePrefix a i = (1 + a i) / 2 from p214_l13 i]
      unfold a
      have ha := abs_le.mp (show |(-1 : ℝ) ^ i| ≤ 1 by simp [abs_pow])
      constructor <;> linarith
    have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have hz : Tendsto (InitialArithmeticMean a) atTop (𝓝 0) :=
      tendsto_bdd_div_atTop_nhds_zero (Eventually.of_forall fun n => (hb n).1)
        (Eventually.of_forall fun n => (hb n).2) ht
    have he (n : ℕ) : CesaroMean a n = 1 / 2 + InitialArithmeticMean a n / 2 := by
      have hs : InclusivePrefix (InclusivePrefix a) n =
          ((↑n + 1) + InclusivePrefix a n) / 2 := by
        change (∑ i ∈ range (n + 1), InclusivePrefix a i) = _
        calc
          _ = ∑ i ∈ range (n + 1), (1 + a i) / 2 :=
            sum_congr rfl fun i _ => p214_l13 i
          _ = _ := by
            rw [← sum_div, sum_add_distrib]
            simp [InclusivePrefix, p211_l28]
      change InclusivePrefix (InclusivePrefix a) n / (↑n + 1) =
        1 / 2 + InclusivePrefix a n / (↑n + 1) / 2
      rw [hs]
      have hn : (↑n + 1 : ℝ) ≠ 0 := by positivity
      field_simp <;> ring
    have hl := (hz.div_const 2).const_add (1 / 2)
    rw [zero_div, add_zero] at hl
    exact hl.congr fun n => (he n).symm

abbrev GrandiDivergesButIsCesaroHalf := example_3_56

end
end Bruckner.ElementaryRealAnalysis.Chapter03
