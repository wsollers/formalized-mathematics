import Bruckner.ElementaryRealAnalysis.Chapter03.Criteria
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

/-! §3.11. Index zero represents the first factor. Only a finite initial segment
may contain zeros; an ordinary prefix limit alone does not express convergence. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology
noncomputable section

abbrev p222_l32 (b : ℕ → ℝ) (n : ℕ) := ∏ k ∈ range n, b k

abbrev ProductPrefix := p222_l32

def definition_3_61 (b : ℕ → ℝ) (p : ℝ) : Prop :=
  ∃ (N : ℕ) (t : ℝ), (∀ k, b (N + k) ≠ 0) ∧ t ≠ 0 ∧
    Tendsto (ProductPrefix (fun k => b (N + k))) atTop (𝓝 t) ∧ p = ProductPrefix b N * t

abbrev OrderedProduct := definition_3_61

namespace InfiniteProduct

variable {b a : ℕ → ℝ} {p : ℝ}

lemma of_nonzero (hb : ∀ k, b k ≠ 0) (hp : p ≠ 0)
    (h : Tendsto (ProductPrefix b) atTop (𝓝 p)) : OrderedProduct b p := by
  refine ⟨0, p, ?_, hp, ?_, ?_⟩
  · simpa using hb
  · simpa using h
  · simp [ProductPrefix, p222_l32]

lemma prefix_limit (h : OrderedProduct b p) :
    Tendsto (ProductPrefix b) atTop (𝓝 p) := by
  obtain ⟨N, t, _, _, ht, rfl⟩ := h
  apply (tendsto_add_atTop_iff_nat N).mp
  refine (ht.const_mul (ProductPrefix b N)).congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [Nat.add_comm n N]
  exact (prod_range_add b N n).symm

lemma unique {q : ℝ} (hp : OrderedProduct b p) (hq : OrderedProduct b q) : p = q := by
  exact tendsto_nhds_unique (prefix_limit hp) (prefix_limit hq)

lemma shift (b : ℕ → ℝ) (n : ℕ) {p : ℝ}
    (h : OrderedProduct (fun k => b (n + k)) p) :
    OrderedProduct b (ProductPrefix b n * p) := by
  obtain ⟨m, t, hn, ht, hl, rfl⟩ := h
  refine ⟨n + m, t, ?_, ht, ?_, ?_⟩
  · simpa only [Nat.add_assoc] using hn
  · simpa only [Nat.add_assoc] using hl
  · simp only [ProductPrefix, p222_l32, prod_range_add, mul_assoc]

lemma ordered_nonneg (ha : ∀ n, 0 ≤ a n) :
    (∃ s, OrderedSum a s) ↔ Summable a := by
  exact Criteria.nonneg ha

end InfiniteProduct

open InfiniteProduct

theorem p224_l16 {b : ℕ → ℝ} {p : ℝ} (hp : OrderedProduct b p) :
    Tendsto (ProductPrefix b) atTop (𝓝 p) ∧ ∀ q, OrderedProduct b q → p = q := by
  exact ⟨prefix_limit hp, fun _ => InfiniteProduct.unique hp⟩

abbrev OrderedProductValueIsUnique := @p224_l16

theorem theorem_3_62 {b : ℕ → ℝ} {p : ℝ} (h : OrderedProduct b p) :
    p = 0 ↔ ∃ k, b k = 0 := by
  obtain ⟨N, t, hb, ht, _, rfl⟩ := h
  rw [mul_eq_zero, or_iff_left ht, ProductPrefix, p222_l32, prod_eq_zero_iff]
  constructor
  · exact fun ⟨k, _, hk⟩ => ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    rcases lt_or_ge k N with hlt | hge
    · exact ⟨k, mem_range.mpr hlt, hk⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
      exact (hb j hk).elim

abbrev ProductZeroIffZeroFactor := @theorem_3_62

abbrev p224_l37 := @p149_l27

abbrev SeriesTermTestBeforeProducts := @p224_l37

theorem p225_l11 :
    ∃ b : ℕ → ℝ, b 0 = 0 ∧ Tendsto (ProductPrefix b) atTop (𝓝 0) ∧
      ¬ Tendsto b atTop (𝓝 1) := by
  let b := fun k : ℕ => if k = 0 then (0 : ℝ) else 2
  refine ⟨b, by simp [b], ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (prod_eq_zero (f := b) (mem_range.mpr hn) (by simp [b])).symm
  · intro h
    have h2 : Tendsto b atTop (𝓝 2) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
      simp [b, hk.ne']
    have := tendsto_nhds_unique h h2
    norm_num at this

abbrev InitialZeroCanMaskNonunitFactors := p225_l11

theorem p225_l13_corrected {b : ℕ → ℝ} {t : ℝ} (hb : ∀ k, b k ≠ 0) (ht : t ≠ 0)
    (hl : Tendsto (ProductPrefix b) atTop (𝓝 t)) :
    (∀ n, ProductPrefix b (n + 1) / ProductPrefix b n = b n) ∧
      Tendsto (fun n => ProductPrefix b (n + 1) / ProductPrefix b n) atTop (𝓝 1) := by
  have hs := ((tendsto_add_atTop_iff_nat 1).mpr hl).div hl ht
  rw [div_self ht] at hs
  refine ⟨fun n => ?_, hs⟩
  have hn : ProductPrefix b n ≠ 0 := prod_ne_zero_iff.mpr fun k _ => hb k
  exact (div_eq_iff hn).mpr (prod_range_succ_comm b n)

abbrev PrefixRatiosAreFactorsAndApproachOne := @p225_l13_corrected

theorem p225_l13_counterexample :
    ∃ b : ℕ → ℝ, OrderedProduct b 2 ∧ (∀ n, b n ≠ 0) ∧ b 0 ≠ 1 ∧
      Tendsto (fun n => ProductPrefix b (n + 1) / ProductPrefix b n) atTop (𝓝 1) := by
  let b := fun k : ℕ => if k = 0 then (2 : ℝ) else 1
  have hb (k : ℕ) : b k ≠ 0 := by unfold b; split <;> norm_num
  have hl : Tendsto (ProductPrefix b) atTop (𝓝 2) :=
    (hasProd_ite_eq (0 : ℕ) (2 : ℝ)).tendsto_prod_nat
  exact ⟨b, of_nonzero hb (by norm_num) hl, hb, by norm_num [b],
    (p225_l13_corrected hb (by norm_num) hl).2⟩

abbrev IndividualFactorNeedNotEqualRatioLimit := p225_l13_counterexample

theorem theorem_3_63 {b : ℕ → ℝ} {p : ℝ} (h : OrderedProduct b p) :
    Tendsto b atTop (𝓝 1) := by
  obtain ⟨N, t, hb, ht, hl, _⟩ := h
  obtain ⟨he, hs⟩ := p225_l13_corrected hb ht hl
  apply (tendsto_add_atTop_iff_nat N).mp
  refine hs.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [Nat.add_comm n N]
  exact he n

abbrev ProductFactorsTendToOne := @theorem_3_63

theorem p225_l22_form (b : ℕ → ℝ) : ∃ a : ℕ → ℝ, ∀ k, b k = 1 + a k := by
  exact ⟨fun k => b k - 1, fun k => by ring⟩

abbrev FactorsAsOnePlusTerms := p225_l22_form

theorem p225_l22 {a : ℕ → ℝ} {p : ℝ} (h : OrderedProduct (fun n => 1 + a n) p) :
    Tendsto a atTop (𝓝 0) ∧ Set.Finite {k | a k = -1} := by
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [add_sub_cancel_left, sub_self] using (theorem_3_63 h).sub_const 1
  refine ⟨ha, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.eventually_const_lt neg_one_lt_zero)
  refine (Set.finite_Iio N).subset ?_
  intro k hk
  exact lt_of_not_ge fun hge => (hN k hge).ne' hk

abbrev ProductTermsVanishAndRarelyEqualMinusOne := @p225_l22

theorem p226_l12 {b : ℕ → ℝ} (hb : ∀ k, 1 ≤ b k) :
    Monotone (ProductPrefix b) ∧
      ((∃ p, OrderedProduct b p) ↔ BddAbove (Set.range (ProductPrefix b))) := by
  have hm : Monotone (ProductPrefix b) := by
    intro m n hmn
    exact prod_le_prod_of_subset_of_one_le (range_mono hmn)
      (fun k _ => zero_le_one.trans (hb k)) (fun k _ _ => hb k)
  refine ⟨hm, fun ⟨_, h⟩ => (prefix_limit h).bddAbove_range, fun h => ?_⟩
  have hl := tendsto_atTop_ciSup hm h
  have h1 := ge_of_tendsto' hl
    (fun n => one_le_prod (s := range n) (f := b) (fun k _ => hb k))
  exact ⟨_, of_nonzero (fun k => (zero_lt_one.trans_le (hb k)).ne')
    (zero_lt_one.trans_le h1).ne' hl⟩

abbrev NondecreasingProductBoundednessTest := @p226_l12

theorem p226_l15 {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (n : ℕ) :
    1 + ∑ k ∈ range n, a k ≤ ProductPrefix (fun k => 1 + a k) n := by
  unfold ProductPrefix p222_l32
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, prod_range_succ]
    have hs := sum_nonneg (s := range n) (fun k _ => ha k)
    nlinarith [mul_nonneg hs (ha n), mul_le_mul_of_nonneg_right ih (ha n)]

abbrev ProductDominatesOnePlusPartialSum := @p226_l15

theorem p226_l19 {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (n : ℕ) :
    ProductPrefix (fun k => 1 + a k) n ≤ Real.exp (∑ k ∈ range n, a k) := by
  exact Real.prod_one_add_le_exp_sum (range n) ha

abbrev ProductBelowExponentialOfPartialSum := @p226_l19

namespace InfiniteProduct

lemma nonnegative_criterion {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) :
    (∃ p, OrderedProduct (fun k => 1 + a k) p) ↔ ∃ s, OrderedSum a s := by
  rw [ordered_nonneg ha]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨C, hC⟩ := (prefix_limit hp).bddAbove_range
    refine summable_of_sum_range_le (c := C) ha fun n => ?_
    exact (le_add_of_nonneg_left zero_le_one).trans
      ((p226_l15 ha n).trans (hC (Set.mem_range_self n)))
  · intro h
    apply (p226_l12 (b := fun k => 1 + a k) (fun k => le_add_of_nonneg_right (ha k))).2.mpr
    obtain ⟨C, hC⟩ := h.hasSum.tendsto_sum_nat.rexp.bddAbove_range
    refine ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (p226_l19 ha n).trans (hC (Set.mem_range_self n))

end InfiniteProduct

theorem theorem_3_64 {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) :
    (∃ p, OrderedProduct (fun k => 1 + a k) p) ↔ ∃ s, OrderedSum a s := by
  exact nonnegative_criterion fun k => (ha k).le

abbrev PositiveProductIffSeriesConverges := @theorem_3_64

end

end Bruckner.ElementaryRealAnalysis.Chapter03
