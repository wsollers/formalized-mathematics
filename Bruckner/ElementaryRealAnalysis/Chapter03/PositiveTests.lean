import Bruckner.ElementaryRealAnalysis.Chapter03.Criteria
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! §§3.6.1–3.6.5. All series conclusions refer to the ordered prefixes. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology
noncomputable section

namespace PositiveTest

abbrev Conv (a : ℕ → ℝ) : Prop := ∃ x, OrderedSum a x

def index (n : ℕ) : ℝ := (n : ℝ) + 1

lemma index_pos (n : ℕ) : 0 < index n := by unfold index; positivity

lemma index_one (n : ℕ) : 1 ≤ index n := by
  unfold index
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

lemma index_top : Tendsto index atTop atTop := by
  exact tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop

lemma index_inv : Tendsto (fun n => (index n)⁻¹) atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp index_top

lemma of_summable {a : ℕ → ℝ} (h : Summable a) : Conv a := by
  exact ⟨_, h.hasSum.tendsto_sum_nat⟩

lemma conv_iff {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) : Conv a ↔ Summable a := by
  exact Criteria.nonneg ha

lemma power_iff (p : ℝ) : Conv (fun n => 1 / index n ^ p) ↔ 1 < p := by
  have hp (n : ℕ) := index_pos n
  rw [conv_iff (a := fun n => 1 / index n ^ p)
    (fun n => (one_div_pos.mpr (Real.rpow_pos_of_pos (hp n) p)).le)]
  have he (n : ℕ) : |(n : ℝ) + 1| = index n := abs_of_pos (hp n)
  simpa only [he] using Real.summable_one_div_nat_add_rpow 1 p

lemma square : Conv (fun n => 1 / index n ^ 2) := by
  simpa only [Real.rpow_two] using (power_iff 2).mpr (by norm_num)

lemma harmonic : ¬ Conv (fun n => 1 / index n) := by
  simpa only [Real.rpow_one, lt_self_iff_false, iff_false] using power_iff 1

lemma half : ¬ Conv (fun n => 1 / Real.sqrt (index n)) := by
  simp_rw [Real.sqrt_eq_rpow]
  exact fun h => (by norm_num : ¬ (1 : ℝ) < 1 / 2) ((power_iff _).mp h)

def ratio (a : ℕ → ℝ) (n : ℕ) := a (n + 1) / a n

def root (a : ℕ → ℝ) (n : ℕ) := a n ^ (index n)⁻¹

lemma index_root : Tendsto (root index) atTop (𝓝 1) := by
  unfold root
  simpa only [Function.comp_def, one_div] using tendsto_rpow_div.comp index_top

end PositiveTest

open PositiveTest

theorem p161_l52 {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    Conv a ↔ BddAbove (Set.range fun n => ∑ k ∈ range n, a k) := by
  unfold Conv
  rw [p154_l31 ha]
  exact ⟨fun ⟨M, h⟩ => ⟨M, Set.forall_mem_range.mpr h⟩,
    fun ⟨M, h⟩ => ⟨M, fun n => h (Set.mem_range_self n)⟩⟩

abbrev NonnegativeSeriesBoundedPrefixes := @p161_l52

theorem p162_l09 {a : ℕ → ℝ} (h : Conv a) : Tendsto a atTop (𝓝 0) := by
  obtain ⟨x, hx⟩ := h
  exact p149_l27 hx

abbrev ConvergentSeriesTermsVanish := @p162_l09

theorem theorem_3_18 {a : ℕ → ℝ} (h : ¬ Tendsto a atTop (𝓝 0)) : ¬ Conv a := by
  exact fun ha => h (p162_l09 ha)

abbrev TrivialDivergenceTest := @theorem_3_18

theorem p162_l11 :
    Tendsto (fun n => 1 / root index n) atTop (𝓝 1) ∧
    ¬ Conv (fun n => 1 / root index n) := by
  have h : Tendsto (fun n => 1 / root index n) atTop (𝓝 1) := by
    simpa only [one_div, inv_one] using index_root.inv₀ one_ne_zero
  exact ⟨h, theorem_3_18 fun h' => one_ne_zero (tendsto_nhds_unique h h')⟩

abbrev ReciprocalNthRootsDiverge := p162_l11

theorem p163_l04 :
    ∃ a b : ℕ → ℝ, (∀ n, a n ≤ b n) ∧ Conv b ∧ ¬ Conv a := by
  refine ⟨fun _ => -1, fun _ => 0, fun _ => by norm_num, of_summable summable_zero,
    theorem_3_18 ?_⟩
  intro h
  have he : (-1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
  norm_num at he

abbrev SignedComparisonCounterexample := p163_l04

theorem p162_l49 {a b : ℕ → ℝ} {x : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hab : ∀ n, a n ≤ b n) (hb : OrderedSum b x) (n : ℕ) :
    ∑ k ∈ range n, a k ≤ x := by
  have h : HasSum b x := (hasSum_iff_tendsto_nat_of_nonneg
    (fun i => (ha i).trans (hab i)) x).mpr hb
  exact (sum_le_sum fun k _ => hab k).trans
    (sum_le_hasSum (range n) (fun i _ => (ha i).trans (hab i)) h)

abbrev LargerSumBoundsSmallerPrefixes := @p162_l49

theorem theorem_3_19 {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hab : ∀ n, a n ≤ b n) (hb : Conv b) : Conv a := by
  obtain ⟨x, hx⟩ := hb
  apply (p161_l52 ha).mpr
  exact ⟨x, Set.forall_mem_range.mpr (p162_l49 ha hab hx)⟩

abbrev DirectComparisonConvergence := @theorem_3_19

theorem p163_l39 {a b : ℕ → ℝ}
    (hab : ∀ᶠ n in atTop, 0 ≤ a n ∧ a n ≤ b n) (hb : Conv b) : Conv a := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 hab
  apply (theorem_3_11 a m).mpr
  exact theorem_3_19 (fun n => (hm _ (Nat.le_add_right m n)).1)
    (fun n => (hm _ (Nat.le_add_right m n)).2) ((theorem_3_11 b m).mp hb)

abbrev EventualDirectComparison := @p163_l39

theorem theorem_3_20 {a c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (hca : ∀ n, c n ≤ a n) (h : ¬ Conv c) : ¬ Conv a := by
  exact fun ha => h (theorem_3_19 hc hca ha)

abbrev DirectComparisonDivergence := @theorem_3_20

namespace PositiveTest

def cubicTerm (n : ℕ) :=
  (index n + 5) / (index n ^ 3 + index n ^ 2 + index n + 1)

def radicalTerm (n : ℕ) :=
  Real.sqrt ((index n + 5) / (index n ^ 2 + index n + 1))

lemma scale {a : ℕ → ℝ} (h : Conv a) (c : ℝ) : Conv (fun n => c * a n) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨_, theorem_3_9 hx c⟩

end PositiveTest

theorem example_3_21 : (∀ n, cubicTerm n ≤ 6 * (1 / index n ^ 2)) ∧ Conv cubicTerm := by
  have h (n : ℕ) : cubicTerm n ≤ 6 * (1 / index n ^ 2) := by
    have hx := index_one n
    have hp := index_pos n
    unfold cubicTerm
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg (index n))]
  exact ⟨h, theorem_3_19 (fun n => by have := index_pos n; unfold cubicTerm; positivity)
    h (scale square 6)⟩

abbrev CubicDenominatorComparison := example_3_21

theorem example_3_22 :
    (∀ n, Real.sqrt (1 / 4) * (1 / Real.sqrt (index n)) ≤ radicalTerm n) ∧
    ¬ Conv radicalTerm := by
  have h (n : ℕ) : Real.sqrt (1 / 4) * (1 / Real.sqrt (index n)) ≤ radicalTerm n := by
    have hx := index_one n
    have hp := index_pos n
    unfold radicalTerm
    rw [← mul_div_assoc, mul_one, ← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ hp (by positivity)]
    nlinarith
  refine ⟨h, theorem_3_20 (fun _ => by positivity) h ?_⟩
  intro hc
  apply half
  simpa only [← mul_assoc, inv_mul_cancel₀ (show Real.sqrt (1 / 4) ≠ 0 by positivity),
    one_mul] using scale hc (Real.sqrt (1 / 4))⁻¹

abbrev RadicalDenominatorComparison := example_3_22

theorem theorem_3_23 {a b : ℕ → ℝ} {l : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hb : ∀ n, 0 < b n) (hl : Tendsto (fun n => a n / b n) atTop (𝓝 l))
    (h : Conv b) : Conv a := by
  refine p163_l39 ?_ (scale h (l + 1))
  filter_upwards [hl.eventually_le_const (lt_add_of_pos_right l zero_lt_one)] with n hn
  exact ⟨ha n, (div_le_iff₀ (hb n)).mp hn⟩

abbrev LimitComparisonConvergence := @theorem_3_23

theorem theorem_3_24 {a c : ℕ → ℝ} {l : ℝ} (ha : ∀ n, 0 < a n)
    (hc : ∀ n, 0 < c n) (hl : Tendsto (fun n => a n / c n) atTop (𝓝 l))
    (hp : 0 < l) (h : ¬ Conv c) : ¬ Conv a := by
  intro h'
  apply h
  refine theorem_3_23 (l := l⁻¹) (fun n => (hc n).le) ha ?_ h'
  simpa only [inv_div] using hl.inv₀ hp.ne'

abbrev LimitComparisonDivergence := @theorem_3_24

theorem example_3_25 :
    Tendsto (fun n => cubicTerm n / (1 / index n ^ 2)) atTop (𝓝 1) ∧ Conv cubicTerm := by
  let f (x : ℝ) := (1 + 5*x) / (1 + x + x^2 + x^3)
  have hc : ContinuousAt f 0 := by unfold f; fun_prop (disch := norm_num)
  have h : Tendsto (fun n => cubicTerm n / (1 / index n ^ 2)) atTop (𝓝 1) := by
    have h0 : f 0 = 1 := by norm_num [f]
    have hf := hc.tendsto.comp index_inv
    rw [h0] at hf
    refine hf.congr' (Eventually.of_forall fun n => ?_)
    have hp := index_pos n
    simp only [Function.comp_apply, f, cubicTerm]
    field_simp
    <;> ring
  exact ⟨h, theorem_3_23 (fun n => by have := index_pos n; unfold cubicTerm; positivity)
    (fun n => by have := index_pos n; positivity) h square⟩

abbrev CubicDenominatorLimit := example_3_25

theorem example_3_26 :
    Tendsto (fun n => radicalTerm n / (1 / Real.sqrt (index n))) atTop (𝓝 1) ∧
    ¬ Conv radicalTerm := by
  let f (x : ℝ) := Real.sqrt ((1 + 5*x) / (1 + x + x^2))
  have hc : ContinuousAt f 0 := by unfold f; fun_prop (disch := norm_num)
  have h : Tendsto (fun n => radicalTerm n / (1 / Real.sqrt (index n))) atTop (𝓝 1) := by
    have h0 : f 0 = 1 := by norm_num [f]
    have hf := hc.tendsto.comp index_inv
    rw [h0] at hf
    refine hf.congr' (Eventually.of_forall fun n => ?_)
    have hp := index_pos n
    simp only [Function.comp_apply, f, radicalTerm, one_div, div_inv_eq_mul]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
    <;> ring
  exact ⟨h, theorem_3_24 (fun n => by have := index_pos n; unfold radicalTerm; positivity)
    (fun n => by have := index_pos n; positivity) h zero_lt_one half⟩

abbrev RadicalDenominatorLimit := example_3_26

theorem p167_l40 {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (n : ℕ) :
    ratio (fun k => a * r ^ k) n = r := by
  unfold ratio
  rw [pow_succ]
  field_simp

abbrev CommonRatioOfGeometricTerms := @p167_l40

theorem theorem_3_27 {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hr : ∀ᶠ n in atTop, ratio a n ≤ ratio b n) (h : Conv b) : Conv a := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp hr
  have hstep (n : ℕ) (hn : m ≤ n) : a (n+1) / b (n+1) ≤ a n / b n := by
    rw [div_le_div_iff₀ (hb _) (hb _), mul_comm (a n)]
    exact (div_le_div_iff₀ (ha n) (hb n)).mp (hm n hn)
  refine p163_l39 ?_ (scale h (a m / b m))
  filter_upwards [eventually_ge_atTop m] with n hn
  refine ⟨(ha n).le, (div_le_iff₀ (hb n)).mp ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (hstep n hn).trans ih

abbrev RatioComparison := @theorem_3_27

theorem p168_l33 {a : ℕ → ℝ} {r : ℝ} (ha : ∀ n, 0 < a n)
    (hr : 0 < r) (hr' : r < 1) (h : ∀ᶠ n in atTop, ratio a n ≤ r) : Conv a := by
  refine theorem_3_27 ha (b := fun n => r ^ (n+1)) (fun n => by positivity) ?_
    (of_summable ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr.le hr')))
  filter_upwards [h] with n hn
  have he : ratio (fun k => r ^ (k+1)) n = r := by
    unfold ratio
    rw [pow_succ r (n+1)]
    field_simp
  exact hn.trans_eq he.symm

abbrev EventualGeometricRatioBound := @p168_l33

theorem theorem_3_28 {a : ℕ → ℝ} {l : ℝ} (ha : ∀ n, 0 < a n)
    (hl : Tendsto (ratio a) atTop (𝓝 l)) (hlt : l < 1) : Conv a := by
  obtain ⟨r, h1, h2⟩ := exists_between hlt
  have hn : 0 ≤ l := ge_of_tendsto' hl (fun n => (div_pos (ha (n+1)) (ha n)).le)
  exact p168_l33 ha (hn.trans_lt h1) h2 (hl.eventually_le_const h1)

abbrev DalembertRatioTest := @theorem_3_28

theorem p169_l29 {a : ℕ → ℝ} {l : ℝ} (ha : ∀ n, 0 < a n)
    (hl : Tendsto (ratio a) atTop (𝓝 l)) (hlt : 1 < l) :
    (∃ r : ℝ, 1 < r ∧ ∃ m, ∀ n : ℕ, r ^ n * a m ≤ a (n + m)) ∧
      Tendsto a atTop atTop ∧ ¬ Conv a := by
  obtain ⟨r, h1, h2⟩ := exists_between hlt
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hl.eventually_const_le h2)
  have hstep (n : ℕ) : r * a (n+m) ≤ a (n+m+1) :=
    (le_div_iff₀ (ha _)).mp (hm _ (Nat.le_add_left m n))
  have hpow (n : ℕ) : r ^ n * a m ≤ a (n + m) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, Nat.succ_add]
      exact (mul_le_mul_of_nonneg_left ih (zero_le_one.trans h1.le)).trans (hstep n)
  have ht : Tendsto a atTop atTop := by
    rw [← tendsto_add_atTop_iff_nat m]
    exact tendsto_atTop_mono hpow
      ((tendsto_pow_atTop_atTop_of_one_lt h1).atTop_mul_const (ha m))
  exact ⟨⟨r, h1, m, hpow⟩, ht, theorem_3_18 (not_tendsto_nhds_of_tendsto_atTop ht 0)⟩

abbrev RatioAboveOneGeometricGrowth := @p169_l29

end

end Bruckner.ElementaryRealAnalysis.Chapter03
