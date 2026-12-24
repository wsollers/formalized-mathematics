import Zorich.MathematicalAnalysis2.Chapter10.FinitePowerNorms
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter Topology Cardinal
open Zorich.MathematicalAnalysis2.Chapter09
open Zorich.MathematicalAnalysis1.Chapter05

variable {p q : ℝ} {K : Type} [NormedField K] {x y : ℕ → K}

-- PDF 61:15–25. Keep the convergence condition separate from the
-- series expression, so that every use of an infinite sum is justified.
def p061_l15 (p : ℝ) (x : ℕ → K) := Summable fun i => ‖x i‖^p
def formula_10_10 (p : ℝ) (x : ℕ → K) := (∑' i, ‖x i‖^p)^(1/p)

def initialSegment (x : ℕ → K) (n : ℕ) : Fin n → K := fun i => x i.val

theorem sequenceNormNonnegative (p : ℝ) (x : ℕ → K) : 0 ≤ formula_10_10 p x :=
  Real.rpow_nonneg (tsum_nonneg fun i => Real.rpow_nonneg (norm_nonneg (x i)) p) _

-- Uniform bounds for the finite norms say exactly that the power
-- series converges and its norm obeys the same bound.
theorem boundedInitialSegments (positive : 0 < p) {M : ℝ} (bound : 0 ≤ M) :
    (∀ n, formula_10_9 p (initialSegment x n) ≤ M) ↔
      p061_l15 p x ∧ formula_10_10 p x ≤ M := by
  let terms := fun i => ‖x i‖^p
  have nonnegative (i) : 0 ≤ terms i := Real.rpow_nonneg (norm_nonneg _) _
  have finite (n) : formula_10_9 p (initialSegment x n) ≤ M ↔
      ∑ i ∈ Finset.range n, terms i ≤ M^p := by
    rw [← Fin.sum_univ_eq_sum_range]
    unfold formula_10_9 powerLength
    rw [one_div]
    exact Real.rpow_inv_le_iff_of_pos
      (Finset.sum_nonneg fun i _ => nonnegative i.val) bound positive
  have infinite : formula_10_10 p x ≤ M ↔ ∑' i, terms i ≤ M^p := by
    unfold formula_10_10
    rw [one_div]
    exact Real.rpow_inv_le_iff_of_pos (tsum_nonneg nonnegative) bound positive
  simp_rw [finite, infinite]
  constructor
  · intro limits
    exact ⟨summable_of_sum_range_le nonnegative limits,
      Real.tsum_le_of_sum_range_le nonnegative limits⟩
  rintro ⟨summable, limit⟩ n
  exact (Summable.sum_le_tsum (Finset.range n) (fun i _ => nonnegative i) summable).trans limit

theorem initialSegmentBound (positive : 0 < p) (hx : p061_l15 p x) (n : ℕ) :
    formula_10_9 p (initialSegment x n) ≤ formula_10_10 p x :=
  (boundedInitialSegments positive (sequenceNormNonnegative _ _)).mpr ⟨hx, le_rfl⟩ n

-- PDF 61:26–28. Each finite initial segment obeys Minkowski,
-- so the sum sequence is in the space and the norm is subadditive.
theorem p061_l26 (hp : 1 ≤ p) (hx : p061_l15 p x) (hy : p061_l15 p y) :
    p061_l15 p (x+y) ∧ formula_10_10 p (x+y) ≤ formula_10_10 p x + formula_10_10 p y := by
  have positive := zero_lt_one.trans_le hp
  apply (boundedInitialSegments positive (add_nonneg (sequenceNormNonnegative _ _)
    (sequenceNormNonnegative _ _))).mp
  intro n
  have triangle := (example_10_1_6 (V := fun _ : Fin n => K) K hp).triangle
    (initialSegment x n) (initialSegment y n)
  exact triangle.trans (add_le_add (initialSegmentBound positive hx n)
    (initialSegmentBound positive hy n))

theorem scaleSequence (positive : 0 < p) (hx : p061_l15 p x) (c : K) :
    p061_l15 p (c • x) ∧ formula_10_10 p (c • x) = ‖c‖ * formula_10_10 p x := by
  unfold p061_l15 formula_10_10
  simp_rw [Pi.smul_apply, norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _)]
  refine ⟨Summable.mul_left _ hx, ?_⟩
  rw [tsum_mul_left, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p)
    (tsum_nonneg fun i => Real.rpow_nonneg (norm_nonneg (x i)) p), one_div,
    Real.rpow_rpow_inv (norm_nonneg c) positive.ne']

def powerSequences (K : Type) [NormedField K] (hp : 1 ≤ p) : Submodule K (ℕ → K) where
  carrier := {x | p061_l15 p x}
  zero_mem' := by
    have positive := zero_lt_one.trans_le hp
    simp [p061_l15, Real.zero_rpow positive.ne']
  add_mem' := fun hx hy => (p061_l26 hp hx hy).1
  smul_mem' := fun c _ hx => (scaleSequence (zero_lt_one.trans_le hp) hx c).1

theorem sequenceCoordinateBound (hp : 1 ≤ p) (hx : p061_l15 p x) (i : ℕ) :
    ‖x i‖ ≤ formula_10_10 p x := by
  let u := initialSegment x (i+1)
  exact (norm_le_pi_norm u ⟨i, Nat.lt_succ_self _⟩).trans
    ((p061_l11 hp u).1.trans (initialSegmentBound (zero_lt_one.trans_le hp) hx _))

theorem example_10_1_7 (K : Type) [NormedField K] (hp : 1 ≤ p) :
    definition_10_1_1 K (fun x : powerSequences K hp => formula_10_10 p x.val) := by
  have positive := zero_lt_one.trans_le hp
  refine ⟨fun x => ?_, fun c x => (scaleSequence positive x.property c).2,
    fun x y => (p061_l26 hp x.property y.property).2⟩
  constructor
  · intro zero
    apply Subtype.ext
    funext i
    exact norm_eq_zero.mp (le_antisymm ((sequenceCoordinateBound hp x.property i).trans_eq zero)
      (norm_nonneg _))
  rintro rfl
  change formula_10_10 p (0 : ℕ → K) = 0
  simp [formula_10_10, Real.zero_rpow positive.ne', Real.zero_rpow (inv_ne_zero positive.ne')]

-- PDF 61:28–29. The independent coordinate vectors still belong to
-- this smaller space, and filling the tail with zeros embeds Kⁿ.
theorem p061_l28 (K : Type) [NormedField K] (hp : 1 ≤ p) :
    ℵ₀ ≤ Module.rank K (powerSequences K hp) := by
  have positive := zero_lt_one.trans_le hp
  have member (i : ℕ) : coordinateVector K i ∈ powerSequences K hp := by
    apply summable_of_ne_finset_zero (s := {i})
    intro j outside
    simp only [Finset.mem_singleton] at outside
    simp [coordinateVector, outside, Real.zero_rpow positive.ne']
  let units := fun i : ℕ => (⟨_, member i⟩ : powerSequences K hp)
  have independent : LinearIndependent K units :=
    LinearIndependent.of_comp (powerSequences K hp).subtype (p058_l22 K ℕ)
  exact independent.aleph0_le_rank

theorem p061_l29 (K : Type) [NormedField K] (hp : 1 ≤ p) (n : ℕ) :
    ∃ extend : (Fin n → K) →ₗ[K] powerSequences K hp, Function.Injective extend ∧
      (∀ x, initialSegment (extend x).val n = x) ∧
      ∀ x, formula_10_10 p (extend x).val = formula_10_9 p x := by
  let pad := fun (x : Fin n → K) (i : ℕ) => if hi : i < n then x ⟨i, hi⟩ else 0
  have positive := zero_lt_one.trans_le hp
  have tail (x) (i : ℕ) (outside : i ∉ Finset.range n) : ‖pad x i‖^p = 0 := by
    simp only [Finset.mem_range] at outside
    simp [pad, outside, Real.zero_rpow positive.ne']
  let extend : (Fin n → K) →ₗ[K] powerSequences K hp :=
    { toFun := fun x => ⟨pad x, summable_of_ne_finset_zero (tail x)⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        funext i
        change pad (x+y) i = pad x i + pad y i
        by_cases h : i < n <;> simp [pad, h]
      map_smul' := by
        intro c x
        apply Subtype.ext
        funext i
        change pad (c • x) i = c • pad x i
        by_cases h : i < n <;> simp [pad, h] }
  have recovers (x) : initialSegment (extend x).val n = x := by
    funext i
    exact dif_pos i.isLt
  refine ⟨extend, Function.LeftInverse.injective
    (g := fun y : powerSequences K hp => initialSegment y.val n) recovers, recovers, fun x => ?_⟩
  change (∑' i, ‖pad x i‖^p)^(1/p) = _
  rw [tsum_eq_sum (tail x), ← Fin.sum_univ_eq_sum_range]
  simp [pad, formula_10_9, powerLength]

-- PDF 61:30. The right-hand comparison is on the common domain.
-- In particular summability of |xᵢ| guarantees membership in every ℓᵖ.
theorem p061_l30 (hp : 1 ≤ p) (hx : p061_l15 p x) :
    (∃ M, IsGreatest (range fun i => ‖x i‖) M ∧ M ≤ formula_10_10 p x) ∧
    (p061_l15 1 x → formula_10_10 p x ≤ formula_10_10 1 x) ∧
    (∀ q ≥ p, p061_l15 q x ∧ formula_10_10 q x ≤ formula_10_10 p x) := by
  have compare {r s : ℝ} (hr : 1 ≤ r) (order : r ≤ s) (member : p061_l15 r x) :
      p061_l15 s x ∧ formula_10_10 s x ≤ formula_10_10 r x := by
    have positive := zero_lt_one.trans_le hr
    apply (boundedInitialSegments (positive.trans_le order) (sequenceNormNonnegative _ _)).mp
    intro n
    exact (productNormAntitone hr order _).trans (initialSegmentBound positive member n)
  refine ⟨?_, fun h => (compare le_rfl hp h).2, fun _ order => compare hp order hx⟩
  by_cases zero : ∀ i, x i = 0
  · exact ⟨0, ⟨⟨0, by simp [zero]⟩, by rintro _ ⟨i, rfl⟩; simp [zero]⟩,
      sequenceNormNonnegative _ _⟩
  obtain ⟨i, nonzero⟩ := not_forall.mp zero
  have positive := zero_lt_one.trans_le hp
  have small : Tendsto (fun j => ‖x j‖^p) atTop (𝓝 0) := Summable.tendsto_atTop_zero hx
  obtain ⟨N, later⟩ := eventually_atTop.1
    (small.eventually (gt_mem_nhds (Real.rpow_pos_of_pos (norm_pos_iff.mpr nonzero) p)))
  let indices := insert i (Finset.range N)
  obtain ⟨k, _, largest⟩ := Finset.exists_max_image indices (fun j => ‖x j‖)
    ⟨i, Finset.mem_insert_self _ _⟩
  refine ⟨‖x k‖, ⟨⟨k, rfl⟩, ?_⟩, sequenceCoordinateBound hp hx k⟩
  rintro _ ⟨j, rfl⟩
  rcases lt_or_ge j N with before | after
  · exact largest j (Finset.mem_insert_of_mem (Finset.mem_range.mpr before))
  have less := (Real.rpow_lt_rpow_iff (norm_nonneg _) (norm_nonneg _) positive).mp (later j after)
  exact less.le.trans (largest i (Finset.mem_insert_self _ _))

-- PDF 61:31. First take limits coordinatewise, then pass to the
-- limit on each finite initial segment while keeping the bound fixed.
private theorem finiteSegmentLimit {u : ℕ → ℕ → K} (positive : 0 < p)
    (coordinate : ∀ i, Tendsto (fun m => u m i) atTop (𝓝 (x i))) (n : ℕ) :
    Tendsto (fun m => formula_10_9 p (initialSegment (u m) n)) atTop
      (𝓝 (formula_10_9 p (initialSegment x n))) := by
  unfold formula_10_9 powerLength
  apply Tendsto.rpow_const _ (Or.inr (one_div_pos.mpr positive).le)
  apply tendsto_finsetSum
  intro i _
  exact (coordinate i.val).norm.rpow_const (Or.inr positive.le)

theorem p061_l31 (K : Type) [NormedField K] [CompleteSpace K] (hp : 1 ≤ p) :
    definition_10_1_4 (example_10_1_7 K hp) := by
  apply (banachCriterion _).mpr
  intro u cauchy
  have positive := zero_lt_one.trans_le hp
  have scalar (i : ℕ) : CauchySeq (fun n => (u n).val i) := by
    apply (definition_9_5_1 _).mpr
    intro ε pos
    obtain ⟨N, small⟩ := cauchy ε pos
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    exact (sequenceCoordinateBound hp (u m - u n).property i).trans_lt (small m hm n hn)
  choose x coordinate using fun i => cauchySeq_tendsto_of_complete (scalar i)
  have difference (ε : ℝ) (pos : 0 < ε) : ∃ N, ∀ n > N,
      p061_l15 p (x - (u n).val) ∧ formula_10_10 p (x - (u n).val) ≤ ε := by
    obtain ⟨N, small⟩ := cauchy ε pos
    refine ⟨N, fun n hn => (boundedInitialSegments positive pos.le).mp fun k => ?_⟩
    have pointwise (i) : Tendsto (fun m => ((u m).val - (u n).val) i) atTop
        (𝓝 ((x - (u n).val) i)) := (coordinate i).sub_const _
    apply le_of_tendsto (finiteSegmentLimit (u := fun m => (u m).val - (u n).val)
      positive pointwise k)
    filter_upwards [eventually_gt_atTop N] with m hm
    exact (initialSegmentBound positive (u m - u n).property k).trans (small m hm n hn).le
  -- One summable difference already puts the limit in the space.
  obtain ⟨N, bounded⟩ := difference 1 zero_lt_one
  have member : p061_l15 p x := by
    have offset := (bounded (N+1) (Nat.lt_succ_self _)).1
    simpa only [sub_add_cancel] using (p061_l26 hp offset (u (N+1)).property).1
  refine ⟨⟨x, member⟩, Metric.tendsto_nhds.mpr fun ε pos => ?_⟩
  obtain ⟨M, near⟩ := difference (ε/2) (half_pos pos)
  filter_upwards [eventually_gt_atTop M] with n hn
  change dist (formula_10_10 p (x - (u n).val)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sequenceNormNonnegative _ _)]
  exact (near n hn).2.trans_lt (half_lt_self pos)

abbrev SummablePowers := @p061_l15
abbrev SequencePowerNorm := @formula_10_10
abbrev MinkowskiForSequenceSums := @p061_l26
abbrev SequencePowerNormAxioms := @example_10_1_7
abbrev InfiniteDimensionalPowerSequences := @p061_l28
abbrev ZeroTailLinearIsometry := @p061_l29
abbrev SequenceMaximumAndPowerComparisons := @p061_l30
abbrev CompletePowerSequenceSpace := @p061_l31

end
end Zorich.MathematicalAnalysis2.Chapter10
