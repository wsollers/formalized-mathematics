import Bruckner.ElementaryRealAnalysis.Chapter03.SeriesProduct
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

/-! §3.8.2 and Exercise 3.8.5. The alternating signs are constant along a diagonal.
The two halves of the unsigned diagonal have different summable majorants. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

namespace SeriesProduct

def weight (p : ℝ) (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ p

def alt (p : ℝ) (n : ℕ) : ℝ := (-1 : ℝ) ^ n * weight p n

theorem weight_pos (p : ℝ) (n : ℕ) : 0 < weight p n := by
  unfold weight
  positivity

theorem weight_antitone {p : ℝ} (hp : 0 ≤ p) : Antitone (weight p) := by
  intro i j hij
  unfold weight
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact Real.rpow_le_rpow (by positivity) (add_le_add (Nat.cast_le.mpr hij) le_rfl) hp

theorem weight_exponent {p q : ℝ} (hpq : p ≤ q) (n : ℕ) : weight q n ≤ weight p n := by
  unfold weight
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact Real.rpow_le_rpow_of_exponent_le (by simp) hpq

theorem weight_mul (p q : ℝ) (n : ℕ) : weight p n * weight q n = weight (p + q) n := by
  unfold weight
  rw [Real.rpow_add (by positivity), div_mul_div_comm, one_mul]

theorem weight_limit {p : ℝ} (hp : 0 < p) : Tendsto (weight p) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  unfold weight
  simp only [one_div]
  exact ((tendsto_rpow_atTop hp).comp ht).inv_tendsto_atTop

theorem weight_summable (p : ℝ) : Summable (weight p) ↔ 1 < p := by
  have h (n : ℕ) : |(n : ℝ) + 1| = (n : ℝ) + 1 := abs_of_pos (by positivity)
  unfold weight
  simpa only [h] using Real.summable_one_div_nat_add_rpow 1 p

theorem alt_sum {p : ℝ} (hp : 0 < p) : ∃ x, OrderedSum (alt p) x := by
  exact (weight_antitone hp.le).tendsto_alternating_series_of_tendsto_zero (weight_limit hp)

theorem alt_abs (p : ℝ) (n : ℕ) : |alt p n| = weight p n := by
  rw [alt, abs_mul, abs_neg_one_pow, one_mul, abs_of_pos (weight_pos p n)]

theorem alt_product (p q : ℝ) (n : ℕ) :
    FormalProduct (alt p) (alt q) n = (-1 : ℝ) ^ n * FormalProduct (weight p) (weight q) n := by
  have hw (r : ℝ) : alt r = fun i => weight r i * (-1) ^ i := by
    funext i
    exact mul_comm _ _
  rw [hw p, hw q, p205_l76, mul_comm]

theorem weight_product_nonneg (p q : ℝ) (n : ℕ) :
    0 ≤ FormalProduct (weight p) (weight q) n := by
  unfold FormalProduct definition_3_51
  exact sum_nonneg fun i _ => mul_nonneg (weight_pos p i).le (weight_pos q _).le

theorem product_abs (p q : ℝ) (n : ℕ) :
    |FormalProduct (alt p) (alt q) n| = FormalProduct (weight p) (weight q) n := by
  rw [alt_product, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (weight_product_nonneg p q n)]

theorem alt_tail {p x : ℝ} (hp : 0 < p) (ha : OrderedSum (alt p) x) (m : ℕ) :
    |(∑ i ∈ range m, alt p i) - x| ≤ weight p m := by
  let g (i : ℕ) := weight p (m + i)
  have hg : Antitone g := fun _ _ h => weight_antitone hp.le (Nat.add_le_add_left h m)
  have h0 : Tendsto g atTop (𝓝 0) := by
    simpa only [g, Function.comp_def, Nat.add_comm m] using
      (weight_limit hp).comp (tendsto_add_atTop_nat m)
  obtain ⟨y, hy⟩ := hg.tendsto_alternating_series_of_tendsto_zero h0
  have hy0 : 0 ≤ y := by simpa using hg.alternating_series_le_tendsto hy 0
  have hym : y ≤ weight p m := by simpa [g] using hg.tendsto_le_alternating_series hy 0
  have hs : OrderedSum (fun i => alt p (m + i)) ((-1 : ℝ) ^ m * y) := by
    have hy' : OrderedSum (fun i => (-1 : ℝ) ^ i * g i) y := hy
    simpa only [alt, g, pow_add, mul_assoc] using theorem_3_9 hy' ((-1 : ℝ) ^ m)
  rw [abs_sub_comm, theorem_3_7 ((p145_l26 _ m _).mp ha) hs,
    abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg hy0]
  exact hym

private def wing (p q : ℝ) (n i : ℕ) : ℝ :=
  weight p i * weight q (max i (n - i))

private theorem wing_nonneg (p q : ℝ) (n i : ℕ) : 0 ≤ wing p q n i := by
  exact mul_nonneg (weight_pos _ _).le (weight_pos _ _).le

private theorem wing_limit {p q : ℝ} (hq : 0 < q) (hs : 1 < p + q) :
    Tendsto (fun n => ∑ i ∈ range (n + 1), wing p q n i) atTop (𝓝 0) := by
  have hm := (weight_summable (p + q)).mpr hs
  have hb (n i : ℕ) : wing p q n i ≤ weight (p + q) i := by
    rw [← weight_mul]
    exact mul_le_mul_of_nonneg_left (weight_antitone hq.le (le_max_left _ _)) (weight_pos _ _).le
  have ht (i : ℕ) : Tendsto (fun n => wing p q n i) atTop (𝓝 0) := by
    have h : Tendsto (fun n => max i (n - i)) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_max_right _ _) (tendsto_sub_atTop_nat i)
    simpa only [wing, Function.comp_def, mul_zero] using
      ((weight_limit hq).comp h).const_mul (weight p i)
  have ht' : Tendsto (fun n => ∑' i, wing p q n i) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (f := wing p q) (g := fun _ => 0)
      hm ht (Eventually.of_forall fun n i => by
        rw [Real.norm_eq_abs, abs_of_nonneg (wing_nonneg _ _ _ _)]
        exact hb n i)
    simpa only [tsum_zero] using h
  refine squeeze_zero (fun n => sum_nonneg fun i _ => wing_nonneg _ _ _ _) (fun n => ?_) ht'
  exact (hm.of_nonneg_of_le (wing_nonneg p q n) (hb n)).sum_le_tsum _
    (fun i _ => wing_nonneg _ _ _ _)

theorem diagonal_limit {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 1 < p + q) :
    Tendsto (FormalProduct (weight p) (weight q)) atTop (𝓝 0) := by
  have h := (wing_limit hq hs).add (wing_limit hp (show 1 < q + p by rwa [add_comm]))
  rw [add_zero] at h
  refine squeeze_zero (weight_product_nonneg _ _) (fun n => ?_) h
  unfold FormalProduct definition_3_51
  rw [← sum_range_reflect (wing q p n) (n + 1), ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hik : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [Nat.add_sub_cancel, wing, Nat.sub_sub_self hik]
  rcases le_total i (n - i) with hi' | hi'
  · rw [max_eq_right hi']
    exact le_add_of_nonneg_right (mul_nonneg (weight_pos _ _).le (weight_pos _ _).le)
  · rw [max_eq_right hi', mul_comm (weight q (n - i)) (weight p i)]
    exact le_add_of_nonneg_left (mul_nonneg (weight_pos _ _).le (weight_pos _ _).le)

theorem alt_product_sum {p q x y : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 1 < p + q)
    (ha : OrderedSum (alt p) x) (hb : OrderedSum (alt q) y) :
    OrderedSum (FormalProduct (alt p) (alt q)) (x * y) := by
  have he : Tendsto (fun n => (∑ k ∈ range n, FormalProduct (alt p) (alt q) k) -
      (∑ i ∈ range n, alt p i) * y) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) (diagonal_limit hp hq hs)
    simp only [Function.comp_apply]
    rw [trianglePrefix, sum_mul, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    unfold FormalProduct definition_3_51
    rw [sum_range_succ]
    refine le_add_of_le_of_nonneg (sum_le_sum fun i hi => ?_)
      (mul_nonneg (weight_pos _ _).le (weight_pos _ _).le)
    rw [← mul_sub, abs_mul, alt_abs]
    exact mul_le_mul_of_nonneg_left (alt_tail hq hb _) (weight_pos _ _).le
  unfold OrderedSum definition_3_6 at ha ⊢
  simpa only [sub_add_cancel, zero_add] using he.add (ha.mul_const y)

theorem small_exponents {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q ≤ 1) (n : ℕ) :
    1 ≤ |FormalProduct (alt p) (alt q) n| := by
  rw [product_abs]
  calc
    (1 : ℝ) = ∑ _i ∈ range (n + 1), weight 1 n := by
      rw [sum_const, card_range, nsmul_eq_mul, weight, Real.rpow_one, Nat.cast_add, Nat.cast_one]
      field_simp
    _ ≤ FormalProduct (weight p) (weight q) n := by
      unfold FormalProduct definition_3_51
      refine sum_le_sum fun i hi => (weight_exponent hs n).trans ?_
      rw [← weight_mul]
      exact mul_le_mul (weight_antitone hp (Nat.le_of_lt_succ (mem_range.mp hi)))
        (weight_antitone hq (Nat.sub_le _ _)) (weight_pos _ _).le (weight_pos _ _).le

theorem nonpositive_left {p : ℝ} (hp : p ≤ 0) (q : ℝ) (n : ℕ) :
    1 ≤ |FormalProduct (alt p) (alt q) n| := by
  rw [product_abs]
  have h := single_le_sum (f := fun i => weight p i * weight q (n - i))
    (fun i _ => mul_nonneg (weight_pos _ _).le (weight_pos _ _).le) (self_mem_range_succ n)
  refine le_trans ?_ h
  simpa [weight] using weight_exponent hp n

theorem not_null {a : ℕ → ℝ} (h : ∀ n, 1 ≤ |a n|) : ¬ Tendsto a atTop (𝓝 0) := by
  intro ha
  have h0 := (tendsto_zero_iff_abs_tendsto_zero _).mp ha
  obtain ⟨n, hn⟩ := (h0.eventually (gt_mem_nhds zero_lt_one)).exists
  exact (h n).not_gt hn

end SeriesProduct

open SeriesProduct

def p208_l24_term (n : ℕ) : ℝ := (-1 : ℝ) ^ n * (1 / Real.sqrt ((n : ℝ) + 1))

abbrev CauchyAlternatingRootTerm := p208_l24_term

private theorem rootTerm_eq_alt : CauchyAlternatingRootTerm = alt (1 / 2) := by
  funext n
  simp only [CauchyAlternatingRootTerm, p208_l24_term, Real.sqrt_eq_rpow, alt, weight]

theorem p208_l24 :
    (∃ x, OrderedSum CauchyAlternatingRootTerm x) ∧
      ¬ ∃ y, OrderedSum (fun n => |CauchyAlternatingRootTerm n|) y := by
  rw [rootTerm_eq_alt]
  refine ⟨alt_sum (by norm_num), ?_⟩
  simp only [alt_abs]
  rintro ⟨y, hy⟩
  have h := (hasSum_iff_tendsto_nat_of_nonneg (fun n => (weight_pos (1 / 2) n).le) y).mpr hy
  have := (weight_summable _).mp h.summable
  norm_num at this

abbrev AlternatingInverseRootsConvergeOnlyConditionally := p208_l24

theorem p208_l19 :
    ∃ a b : ℕ → ℝ, Summable a ∧ (∃ y, OrderedSum b y) ∧ ¬ Summable b ∧
      (∃ z, OrderedSum (FormalProduct a b) z) ∧ ¬ Summable (FormalProduct a b) := by
  let a : ℕ → ℝ := fun n => if n = 0 then 1 else 0
  have ha : Summable a := (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable
  have he : FormalProduct a CauchyAlternatingRootTerm = CauchyAlternatingRootTerm := by
    funext n
    simp [FormalProduct, definition_3_51, a, ite_mul]
  have hns : ¬ Summable CauchyAlternatingRootTerm :=
    fun h => p208_l24.2 ⟨_, h.abs.hasSum.tendsto_sum_nat⟩
  refine ⟨a, CauchyAlternatingRootTerm, ha, p208_l24.1, hns, ?_⟩
  rw [he]
  exact ⟨p208_l24.1, hns⟩

abbrev SingleAbsoluteFactorNeedNotGiveAbsoluteProduct := p208_l19

theorem p209_l04 (k : ℕ) :
    FormalProduct CauchyAlternatingRootTerm CauchyAlternatingRootTerm k =
      (-1 : ℝ) ^ k * ∑ i ∈ range (k + 1),
        1 / Real.sqrt (((i : ℝ) + 1) * (((k - i : ℕ) : ℝ) + 1)) := by
  unfold FormalProduct definition_3_51
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  unfold CauchyAlternatingRootTerm p208_l24_term
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hik, div_mul_div_comm, one_mul,
    Real.sqrt_mul (by positivity)]

abbrev CauchyRootProductExpansion := p209_l04

theorem p209_l29_counterexample :
    ¬ (1 / ((0 : ℝ) + 1) < 1 / Real.sqrt (((0 : ℝ) + 1) * ((0 : ℝ) + 1))) := by
  norm_num

abbrev RootDiagonalZeroHasEquality := p209_l29_counterexample

theorem p209_l29_corrected {k i : ℕ} (hk : 0 < k) (hi : i ≤ k) :
    1 / ((k : ℝ) + 1) < 1 / Real.sqrt (((i : ℝ) + 1) * (((k - i : ℕ) : ℝ) + 1)) := by
  refine one_div_lt_one_div_of_lt (by positivity) ?_
  rw [Real.sqrt_lt' (by positivity), Nat.cast_sub hi]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  nlinarith [sq_nonneg ((i : ℝ) - k / 2), sq_nonneg (k : ℝ)]

abbrev PositiveRootDiagonalsHaveStrictLowerBound := @p209_l29_corrected

theorem p209_l30 :
    let c := FormalProduct CauchyAlternatingRootTerm CauchyAlternatingRootTerm
    (∀ k, 1 ≤ |c k|) ∧ ¬ Tendsto c atTop (𝓝 0) ∧ ¬ ∃ z, OrderedSum c z := by
  intro c
  have h (k : ℕ) : 1 ≤ |c k| := by
    simpa only [c, rootTerm_eq_alt] using
      small_exponents (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num) k
  exact ⟨h, not_null h, fun ⟨_, hz⟩ => not_null h (p149_l27 hz)⟩

abbrev CauchyRootSquareDiverges := p209_l30

theorem p209_l32 :
    ∃ a b : ℕ → ℝ, ((∃ x, OrderedSum a x) ∧ ¬ Summable a) ∧
      ((∃ y, OrderedSum b y) ∧ ¬ Summable b) ∧ ¬ ∃ z, OrderedSum (FormalProduct a b) z := by
  have h : (∃ x, OrderedSum CauchyAlternatingRootTerm x) ∧ ¬ Summable CauchyAlternatingRootTerm :=
    ⟨p208_l24.1, fun h => p208_l24.2 ⟨_, h.abs.hasSum.tendsto_sum_nat⟩⟩
  exact ⟨_, _, h, h, p209_l30.2.2⟩

abbrev TwoConditionalSumsCanHaveDivergentFormalProduct := p209_l32

theorem p209_l33_counterexample {a b : ℕ → ℝ} {x y : ℝ} (ha : OrderedSum a x)
    (hb : OrderedSum b y) :
    let S := fun n => (∑ i ∈ range n, a i) * ∑ j ∈ range n, b j
    OrderedSum (fun n => S (n + 1) - S n) (x * y) := by
  intro S
  have ht : Tendsto S atTop (𝓝 (x * y)) := ha.mul hb
  unfold OrderedSum definition_3_6
  simpa only [sum_range_sub, show S 0 = 0 by simp [S], sub_zero] using ht

abbrev SquareShellsAlwaysRepresentTheProduct := @p209_l33_counterexample

theorem p206_l41 :
    ∃ (a : ℕ → ℝ) (x : ℝ), OrderedSum a x ∧ ¬ Summable a ∧
      (let S := fun n => (∑ i ∈ range n, a i) * ∑ j ∈ range n, a j;
       OrderedSum (fun n => S (n + 1) - S n) (x * x)) ∧
      ¬ ∃ z, OrderedSum (FormalProduct a a) z := by
  obtain ⟨x, hx⟩ := p208_l24.1
  exact ⟨CauchyAlternatingRootTerm, x, hx, fun h => p208_l24.2 ⟨_, h.abs.hasSum.tendsto_sum_nat⟩,
    p209_l33_counterexample hx hx, p209_l30.2.2⟩

abbrev SquareAndDiagonalGroupingsCanDisagree := p206_l41

theorem exercise_3_8_5 (p q : ℝ) :
    (∃ z, OrderedSum (FormalProduct (fun n => (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ p)
      (fun n => (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ q)) z) ↔ 0 < p ∧ 0 < q ∧ 1 < p + q := by
  have he (r : ℝ) : (fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ r) = alt r := by
    funext n
    exact div_eq_mul_one_div _ _
  rw [he p, he q]
  constructor
  · rintro ⟨z, hz⟩
    have hn := p149_l27 hz
    have hp : 0 < p := by
      by_contra! h
      exact not_null (nonpositive_left h q) hn
    have hq : 0 < q := by
      by_contra! h
      rw [SeriesProduct.comm] at hn
      exact not_null (nonpositive_left h p) hn
    refine ⟨hp, hq, ?_⟩
    by_contra! h
    exact not_null (small_exponents hp.le hq.le h) hn
  · rintro ⟨hp, hq, hs⟩
    obtain ⟨x, hx⟩ := alt_sum hp
    obtain ⟨y, hy⟩ := alt_sum hq
    exact ⟨x * y, alt_product_sum hp hq hs hx hy⟩

abbrev AlternatingPowerProductConvergenceRegion := exercise_3_8_5

end Bruckner.ElementaryRealAnalysis.Chapter03
