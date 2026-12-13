import Bruckner.ElementaryRealAnalysis.Chapter03.SummabilityMethodsAbel
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! §3.8. Each prefix has length `n`; the coefficient indexed by `n` is not in it. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

theorem p203_l30 {a b : ℕ → ℝ} {x y : ℝ} (ha : OrderedSum a x) (hb : OrderedSum b y) :
    OrderedSum (fun k => a k + b k) (x + y) ∧
      Tendsto (fun n => (∑ i ∈ range (n + 1), a i) + ∑ j ∈ range (n + 1), b j)
        atTop (𝓝 (x + y)) := by
  exact ⟨theorem_3_8 ha hb, ((p143_l06 a x).mp ha).add ((p143_l06 b y).mp hb)⟩

abbrev ZeroBasedSeriesAddition := @p203_l30

theorem p204_l13 {a b : ℕ → ℝ} {x y : ℝ} (ha : OrderedSum a x) (hb : OrderedSum b y) :
    Tendsto (fun n => (∑ i ∈ range (n + 1), a i) * ∑ j ∈ range (n + 1), b j)
      atTop (𝓝 (x * y)) := by
  exact ((p143_l06 a x).mp ha).mul ((p143_l06 b y).mp hb)

abbrev LimitOfProductsOfPrefixes := @p204_l13

theorem p204_l27_corrected (a b : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n + 1), a i) * (∑ j ∈ range (n + 1), b j) =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), a i * b j := by
  exact sum_mul_sum _ _ _ _

abbrev SquareProductIncludesBothZeroIndices := p204_l27_corrected

theorem p204_l37_corrected {a b : ℕ → ℝ} {x y : ℝ} (ha : OrderedSum a x) (hb : OrderedSum b y) :
    Tendsto (fun n => ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), a i * b j)
      atTop (𝓝 (x * y)) := by
  simpa only [p204_l27_corrected] using p204_l13 ha hb

abbrev SquareArrayProductLimit := @p204_l37_corrected

theorem p204_l27_counterexample :
    ∃ a b : ℕ → ℝ, OrderedSum a 1 ∧ OrderedSum b 1 ∧
      (∀ n, (∑ i ∈ range (n + 1), a i) * (∑ j ∈ range (n + 1), b j) ≠
        ∑ i ∈ range (n + 1), ∑ j ∈ Icc 1 n, a i * b j) ∧
      ¬ Tendsto (fun n => ∑ i ∈ range (n + 1), ∑ j ∈ Icc 1 n, a i * b j)
        atTop (𝓝 (1 * 1 : ℝ)) := by
  let u : ℕ → ℝ := fun i => if i = 0 then 1 else 0
  have hu : OrderedSum u 1 := (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).tendsto_sum_nat
  have hz (n : ℕ) : (∑ i ∈ range (n + 1), ∑ j ∈ Icc 1 n, u i * u j) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j hj => ?_
    have hj' : j ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hj).1
    simp [u, hj']
  refine ⟨u, u, hu, hu, fun n => ?_, fun h => ?_⟩
  · rw [hz]
    simp [u]
  · simp only [hz, one_mul] at h
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)

abbrev OmittingColumnZeroChangesFiniteAndInfiniteProducts := p204_l27_counterexample

theorem figure_3_3 (a b : ℕ → ℝ) (m n : ℕ) :
    (∑ i ∈ range m, a i) * (∑ j ∈ range n, b j) =
      ∑ p ∈ range m ×ˢ range n, a p.1 * b p.2 := by
  rw [sum_product, sum_mul_sum]

abbrev RectangularProductArray := figure_3_3

theorem p205_l70 (a b : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    (∑ i ∈ range (n + 1), a i * x ^ i) * (∑ j ∈ range (n + 1), b j * x ^ j) =
      ∑ k ∈ range (2 * n + 1),
        (∑ p ∈ range (n + 1) ×ˢ range (n + 1) with p.1 + p.2 = k, a p.1 * b p.2) * x ^ k := by
  let S := range (n + 1) ×ˢ range (n + 1)
  have maps : ∀ p ∈ S, p.1 + p.2 ∈ range (2 * n + 1) := by
    intro p hp
    simp only [S, mem_product, mem_range] at hp ⊢
    omega
  rw [figure_3_3, ← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2) maps]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [← (mem_filter.mp hp).2, pow_add]
  ring

abbrev PolynomialProductGroupedByDegree := p205_l70

def definition_3_51 (a b : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k + 1), a i * b (k - i)

abbrev FormalProduct := definition_3_51

theorem p205_l76 (a b : ℕ → ℝ) (x : ℝ) :
    FormalProduct (fun i => a i * x ^ i) (fun j => b j * x ^ j) =
      fun k => FormalProduct a b k * x ^ k := by
  funext k
  unfold FormalProduct definition_3_51
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hik]

abbrev PowerSeriesProductCoefficients := p205_l76

theorem p206_l37 (a b : ℕ → ℝ) :
    (∀ k, FormalProduct a b k = ∑ p ∈ antidiagonal k, a p.1 * b p.2) ∧
      ∀ p : ℕ × ℕ, ∃! k, p ∈ antidiagonal k := by
  refine ⟨fun k => (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => a i * b j) k).symm, fun p => ?_⟩
  exact ⟨p.1 + p.2, mem_antidiagonal.mpr rfl, fun _ h => (mem_antidiagonal.mp h).symm⟩

abbrev EveryPairOccursOnOneDiagonal := p206_l37

theorem p205_l74 (a b : ℕ → ℝ) {n k : ℕ} (hk : k ≤ n) :
    (∑ p ∈ range (n + 1) ×ˢ range (n + 1) with p.1 + p.2 = k, a p.1 * b p.2) =
      FormalProduct a b k := by
  rw [(p206_l37 a b).1]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [mem_filter, mem_product, mem_range, mem_antidiagonal]
  omega

abbrev LowDegreeDiagonalsAreUntruncated := @p205_l74

theorem p206_l47 {a : ℕ → ℝ} {x : ℝ} (ha : HasSum a x) (σ : Equiv.Perm ℕ) :
    OrderedSum (a ∘ σ) x := by
  exact (σ.hasSum_iff.mpr ha).tendsto_sum_nat

abbrev AbsoluteSumsPermitPermutations := @p206_l47

namespace SeriesProduct

theorem trianglePrefix (a b : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range n, FormalProduct a b k) =
      ∑ i ∈ range n, a i * ∑ j ∈ range (n - i), b j := by
  simp only [FormalProduct, definition_3_51, mul_sum]
  exact sum_range_diag_flip n (fun i j => a i * b j)

theorem comm (a b : ℕ → ℝ) : FormalProduct a b = FormalProduct b a := by
  funext k
  rw [(p206_l37 a b).1, (p206_l37 b a).1]
  have h := Finset.Nat.sum_antidiagonal_swap (n := k) (f := fun p => a p.1 * b p.2)
  simpa only [Prod.fst_swap, Prod.snd_swap, mul_comm] using h.symm

theorem norms {a : ℕ → ℝ} (ha : Summable a) : Summable (fun n => ‖a n‖) := by
  simpa only [Real.norm_eq_abs] using ha.abs

end SeriesProduct

theorem theorem_3_52 {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b) :
    Summable (fun k => |FormalProduct a b k|) ∧
      OrderedSum (FormalProduct a b) ((∑' i, a i) * ∑' j, b j) := by
  have h := hasSum_sum_range_mul_of_summable_norm (SeriesProduct.norms ha) (SeriesProduct.norms hb)
  exact ⟨h.summable.abs, h.tendsto_sum_nat⟩

abbrev CauchyAbsoluteProduct := @theorem_3_52

theorem p207_l63 {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b) (n : ℕ) :
    (∑ k ∈ range n, |FormalProduct a b k|) ≤
      (∑ k ∈ range n, FormalProduct (fun i => |a i|) (fun j => |b j|) k) ∧
    (∑ k ∈ range n, FormalProduct (fun i => |a i|) (fun j => |b j|) k) ≤
      (∑ i ∈ range n, |a i|) * (∑ j ∈ range n, |b j|) ∧
    (∑ i ∈ range n, |a i|) * (∑ j ∈ range n, |b j|) ≤
      (∑' i, |a i|) * (∑' j, |b j|) := by
  refine ⟨sum_le_sum fun k _ => ?_, ?_, ?_⟩
  · simpa only [FormalProduct, definition_3_51, abs_mul] using
      abs_sum_le_sum_abs (fun i => a i * b (k - i)) (range (k + 1))
  · rw [SeriesProduct.trianglePrefix, sum_mul]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le n i)) (fun _ _ _ => abs_nonneg _)
  · exact mul_le_mul (ha.abs.sum_le_tsum _ fun _ _ => abs_nonneg _)
      (hb.abs.sum_le_tsum _ fun _ _ => abs_nonneg _)
      (sum_nonneg fun _ _ => abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _)

abbrev AbsoluteTriangleBoundedBySquare := @p207_l63

theorem p207_l89 {a b : ℕ → ℝ} {x y : ℝ} (ha : HasSum a x) (hb : HasSum b y)
    (e : ℕ ≃ ℕ × ℕ) :
    OrderedSum (fun i => a (e i).1 * b (e i).2) (x * y) ∧
    HasSum (fun i => |a (e i).1 * b (e i).2|) ((∑' i, |a i|) * ∑' j, |b j|) ∧
    ∀ n, (∑ i ∈ range n, |a (e i).1 * b (e i).2|) ≤ (∑' i, |a i|) * ∑' j, |b j| := by
  have hp := ha.mul hb (summable_mul_of_summable_norm
    (SeriesProduct.norms ha.summable) (SeriesProduct.norms hb.summable))
  have h := ha.summable.abs.hasSum.mul hb.summable.abs.hasSum
    (ha.summable.abs.mul_of_nonneg hb.summable.abs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _))
  have he : HasSum (fun i => |a (e i).1 * b (e i).2|) ((∑' i, |a i|) * ∑' j, |b j|) := by
    simpa only [Function.comp_def, abs_mul] using e.hasSum_iff.mpr h
  exact ⟨(e.hasSum_iff.mpr hp).tendsto_sum_nat, he,
    fun n => sum_le_hasSum (range n) (fun _ _ => abs_nonneg _) he⟩

abbrev AbsolutelyConvergentArrayInAnyOrder := @p207_l89

theorem p208_l06 (a b : ℕ → ℝ) :
    ∃ e : ℕ ≃ ℕ × ℕ, (∀ m j, j < m → e (m ^ 2 + j) = (m, j)) ∧
      (∀ m i, i ≤ m → e (m ^ 2 + m + i) = (i, m)) ∧ ∀ n,
      (∑ k ∈ range (n ^ 2), a (e k).1 * b (e k).2) =
        (∑ i ∈ range n, a i) * (∑ j ∈ range n, b j) := by
  let E : ℕ × ℕ ≃ ℕ := (Equiv.prodComm ℕ ℕ).trans Nat.pairEquiv
  refine ⟨E.symm, ?_, ?_, ?_⟩
  · intro m j hj
    apply E.injective
    rw [E.apply_symm_apply]
    change m ^ 2 + j = Nat.pair j m
    rw [Nat.pair, if_pos hj, pow_two]
  · intro m i hi
    apply E.injective
    rw [E.apply_symm_apply]
    change m ^ 2 + m + i = Nat.pair m i
    rw [Nat.pair, if_neg (not_lt.mpr hi), pow_two]
  intro n
  rw [figure_3_3]
  symm
  refine sum_equiv E ?_ (fun p _ => by rw [E.symm_apply_apply])
  rintro ⟨i, j⟩
  simp only [mem_product, mem_range]
  change i < n ∧ j < n ↔ Nat.pair j i < n ^ 2
  constructor
  · intro h
    exact lt_of_lt_of_le (Nat.pair_lt_max_add_one_sq j i)
      (Nat.pow_le_pow_left (show max j i + 1 ≤ n by omega) 2)
  · intro h
    have hmn : max j i < n := by
      by_contra! hle
      exact (not_le_of_gt h) ((Nat.pow_le_pow_left hle 2).trans
        ((Nat.le_add_right _ _).trans (Nat.max_sq_add_min_le_pair j i)))
    omega

abbrev EnumerateByGrowingSquares := p208_l06

namespace SeriesProduct

theorem mertens {a b : ℕ → ℝ} {x y : ℝ} (ha : HasSum a x) (hb : OrderedSum b y) :
    OrderedSum (FormalProduct a b) (x * y) := by
  let B (n : ℕ) := ∑ j ∈ range n, b j
  change Tendsto B atTop (𝓝 y) at hb
  obtain ⟨C, hC⟩ := hb.norm.bddAbove_range
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun n i => a i * B (n - i)) (g := fun i => a i * y)
    ((norms ha.summable).mul_right C)
    (fun i => (hb.comp (tendsto_sub_atTop_nat i)).const_mul (a i))
    (Eventually.of_forall fun n i => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC (Set.mem_range_self (n - i))) (norm_nonneg _))
  rw [(ha.mul_right y).tsum_eq] at h
  refine h.congr fun n => ?_
  rw [trianglePrefix]
  refine tsum_eq_sum fun i hi => ?_
  have hin : n ≤ i := le_of_not_gt (fun hlt => hi (mem_range.mpr hlt))
  simp [B, Nat.sub_eq_zero_of_le hin]

end SeriesProduct

theorem p208_l18 {a b : ℕ → ℝ} {x y : ℝ} (ha : OrderedSum a x) (hb : OrderedSum b y)
    (hs : Summable a ∨ Summable b) : OrderedSum (FormalProduct a b) (x * y) := by
  rcases hs with hs | hs
  · exact SeriesProduct.mertens ((hasSum_iff_tendsto_nat hs).mpr ha) hb
  · rw [SeriesProduct.comm, mul_comm]
    exact SeriesProduct.mertens ((hasSum_iff_tendsto_nat hs).mpr hb) ha

abbrev OneAbsoluteFactorSuffices := @p208_l18

theorem theorem_3_53 {a b : ℕ → ℝ} {x y z : ℝ} (ha : OrderedSum a x)
    (hb : OrderedSum b y) (hc : OrderedSum (FormalProduct a b) z) : z = x * y := by
  exact theorem_3_60 (c := FormalProduct a b) (fun _ => rfl) ha hb hc

abbrev AbelValueOfConvergentFormalProduct := @theorem_3_53

end Bruckner.ElementaryRealAnalysis.Chapter03
