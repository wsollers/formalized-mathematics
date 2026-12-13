import Bruckner.ElementaryRealAnalysis.Chapter03.Ordered
import Bruckner.ElementaryRealAnalysis.Chapter03.UnorderedExamples
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# §3.10 · Double series

Both arguments of the array are offsets from its first entry. Only the disk
cutoff needs the original coordinate labels: `first = 1` in the discussion,
but `first = 0` in Exercise 3.10.6. The two iterations follow the displayed
formulas, with the inner index summed first.
-/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

abbrev p219_l25 := UnorderedDoubleSum
abbrev PairIndexedDoubleSeries := p219_l25

abbrev p220_l04 (a : ℕ → ℕ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun n => ∑ p ∈ range n ×ˢ range n, a p.1 p.2) atTop (𝓝 x)

abbrev SquareDoubleSum := p220_l04

abbrev p220_l18 (a : ℕ → ℕ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun mn : ℕ × ℕ => ∑ p ∈ range mn.1 ×ˢ range mn.2, a p.1 p.2) atTop (𝓝 x)

abbrev RectangularDoubleSum := p220_l18

def doubleSeriesDisk (first : ℕ) (r : ℝ) : Finset (ℕ × ℕ) :=
  (range (⌊r⌋₊ + 1) ×ˢ range (⌊r⌋₊ + 1)).filter fun p =>
    ((p.1 : ℝ) + first) ^ 2 + ((p.2 : ℝ) + first) ^ 2 ≤ r ^ 2

abbrev p220_l32 (first : ℕ) (a : ℕ → ℕ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun r : ℝ => ∑ p ∈ doubleSeriesDisk first r, a p.1 p.2) atTop (𝓝 x)

abbrev CircularDoubleSum := p220_l32

abbrev p220_l39 (a : ℕ → ℕ → ℝ) (x : ℝ) : Prop :=
  ∃ b : ℕ → ℝ, (∀ j, OrderedSum (a j) (b j)) ∧ OrderedSum b x

abbrev SumRowsThenColumns := p220_l39

abbrev p221_l04 (a : ℕ → ℕ → ℝ) (x : ℝ) : Prop :=
  SumRowsThenColumns (fun k j => a j k) x

abbrev SumColumnsThenRows := p221_l04

private theorem rectangleExhaustion :
    Tendsto (fun mn : ℕ × ℕ => range mn.1 ×ˢ range mn.2) atTop atTop := by
  exact tendsto_finsetProd_atTop.comp (tendsto_finset_range.prod_atTop tendsto_finset_range)

private theorem squareExhaustion :
    Tendsto (fun n => range n ×ˢ range n) atTop atTop := by
  have h := rectangleExhaustion.comp (tendsto_atTop_diagonal (α := ℕ))
  simpa only [Function.comp_def] using h

private theorem mem_doubleSeriesDisk (first : ℕ) (p : ℕ × ℕ) {r : ℝ} (hr : 0 ≤ r) :
    p ∈ doubleSeriesDisk first r ↔
      ((p.1 : ℝ) + first) ^ 2 + ((p.2 : ℝ) + first) ^ 2 ≤ r ^ 2 := by
  simp only [doubleSeriesDisk, mem_filter, mem_product, mem_range]
  refine ⟨And.right, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
  · apply Nat.lt_succ_of_le
    apply Nat.le_floor
    exact (le_add_of_nonneg_right (Nat.cast_nonneg first)).trans
      (le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans h) hr)
  · apply Nat.lt_succ_of_le
    apply Nat.le_floor
    exact (le_add_of_nonneg_right (Nat.cast_nonneg first)).trans
      (le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans h) hr)

private theorem diskExhaustion (first : ℕ) :
    Tendsto (doubleSeriesDisk first) atTop atTop := by
  refine tendsto_atTop.2 fun I => ?_
  change ∀ᶠ r : ℝ in atTop, ∀ p ∈ I, p ∈ doubleSeriesDisk first r
  refine (eventually_all_finset I).2 fun p _ => ?_
  let u := (p.1 : ℝ) + first
  let v := (p.2 : ℝ) + first
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  refine (eventually_ge_atTop (u + v)).mono fun r hr => ?_
  have hr₀ := (add_nonneg hu hv).trans hr
  apply (mem_doubleSeriesDisk first p hr₀).2
  change u ^ 2 + v ^ 2 ≤ r ^ 2
  refine le_trans ?_ ((sq_le_sq₀ (add_nonneg hu hv) hr₀).2 hr)
  nlinarith [mul_nonneg hu hv]

/- Every finite subsum is eventually bounded by the approximating sums.
This is the only direction of the exhaustion argument that needs signs. -/
private theorem exhaustion_iff_pair {ι : Type*} {F : Filter ι} [F.NeBot]
    {E : ι → Finset (ℕ × ℕ)} (hE : Tendsto E F atTop)
    {a : ℕ → ℕ → ℝ} (ha : ∀ j k, 0 ≤ a j k) (x : ℝ) :
    Tendsto (fun n => ∑ p ∈ E n, a p.1 p.2) F (𝓝 x) ↔ UnorderedDoubleSum a x := by
  refine ⟨fun h => ?_, fun h => h.comp hE⟩
  have hs : Summable (fun p : ℕ × ℕ => a p.1 p.2) := by
    apply summable_of_sum_le (f := fun p : ℕ × ℕ => a p.1 p.2) (c := x)
      (fun p => ha p.1 p.2)
    intro I
    apply ge_of_tendsto h
    exact (hE.eventually (eventually_ge_atTop I)).mono fun _ hI =>
      sum_le_sum_of_subset_of_nonneg hI (fun p _ _ => ha p.1 p.2)
  exact hs.hasSum_iff.mpr (tendsto_nhds_unique (hs.hasSum.comp hE) h)

theorem exercise_3_10_1 {a : ℕ → ℕ → ℝ} (ha : ∀ j k, 0 ≤ a j k) (x : ℝ) :
    SquareDoubleSum a x ↔ UnorderedDoubleSum a x := by
  exact exhaustion_iff_pair squareExhaustion ha x

abbrev NonnegativeSquareSumIffUnordered := @exercise_3_10_1

theorem exercise_3_10_2 (a : ℕ → ℕ → ℝ) :
    (∃ x, SquareDoubleSum (fun j k => |a j k|) x) ↔
      Summable (fun p : ℕ × ℕ => a p.1 p.2) := by
  rw [← summable_abs_iff]
  exact exists_congr fun x =>
    exercise_3_10_1 (a := fun j k => |a j k|) (fun _ _ => abs_nonneg _) x

abbrev AbsoluteSquareConvergenceIffUnordered := exercise_3_10_2

private theorem transpose_pair_iff (a : ℕ → ℕ → ℝ) (x : ℝ) :
    UnorderedDoubleSum (fun k j => a j k) x ↔ UnorderedDoubleSum a x := by
  exact (Equiv.prodComm ℕ ℕ).hasSum_iff (f := fun p : ℕ × ℕ => a p.1 p.2)

private theorem rows_of_pair {a : ℕ → ℕ → ℝ} {x : ℝ} (h : UnorderedDoubleSum a x) :
    SumRowsThenColumns a x := by
  let b := fun j => ∑' k, a j k
  have hr (j : ℕ) : HasSum (a j) (b j) := (h.summable.prod_factor j).hasSum
  exact ⟨b, fun j => (hr j).tendsto_sum_nat, (h.prod_fiberwise (g := b) hr).tendsto_sum_nat⟩

private theorem rows_iff_pair {a : ℕ → ℕ → ℝ} (ha : ∀ j k, 0 ≤ a j k) (x : ℝ) :
    SumRowsThenColumns a x ↔ UnorderedDoubleSum a x := by
  refine ⟨?_, rows_of_pair⟩
  rintro ⟨b, hr, hb⟩
  have hrow (j : ℕ) : HasSum (a j) (b j) :=
    (hasSum_iff_tendsto_nat_of_nonneg (ha j) (b j)).mpr (hr j)
  have hn (j : ℕ) : 0 ≤ b j := hasSum_le (ha j) hasSum_zero (hrow j)
  have houter : HasSum b x := (hasSum_iff_tendsto_nat_of_nonneg hn x).mpr hb
  have hs : Summable (fun p : ℕ × ℕ => a p.1 p.2) := by
    apply (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => a p.1 p.2)
      (fun p => ha p.1 p.2)).mpr
    exact ⟨fun j => (hrow j).summable, houter.summable.congr fun j => (hrow j).tsum_eq.symm⟩
  exact hs.hasSum_iff.mpr ((hs.hasSum.prod_fiberwise (g := b) hrow).unique houter)

theorem exercise_3_10_3 {a : ℕ → ℕ → ℝ} (ha : ∀ j k, 0 ≤ a j k) (x : ℝ) :
    (SquareDoubleSum a x ↔ UnorderedDoubleSum a x) ∧
    (RectangularDoubleSum a x ↔ UnorderedDoubleSum a x) ∧
    (CircularDoubleSum 1 a x ↔ UnorderedDoubleSum a x) ∧
    (SumRowsThenColumns a x ↔ UnorderedDoubleSum a x) ∧
    (SumColumnsThenRows a x ↔ UnorderedDoubleSum a x) := by
  exact ⟨exercise_3_10_1 ha x, exhaustion_iff_pair rectangleExhaustion ha x,
    exhaustion_iff_pair (diskExhaustion 1) ha x, rows_iff_pair ha x,
    (rows_iff_pair (a := fun k j => a j k) (fun k j => ha j k) x).trans
      (transpose_pair_iff a x)⟩

abbrev NonnegativeDoubleSumMethodsAgree := @exercise_3_10_3

theorem exercise_3_10_4 :
    ∃ a : ℕ → ℕ → ℝ, 0 < a 0 0 ∧ a 0 1 < 0 ∧
      SumRowsThenColumns a 0 ∧ SumColumnsThenRows a 1 ∧ ¬ ∃ x, UnorderedDoubleSum a x := by
  let a : ℕ → ℕ → ℝ := fun j k =>
    (if k = j then 1 else 0) - (if k = j + 1 then 1 else 0)
  have hr (j : ℕ) : HasSum (a j) 0 := by
    simpa only [a, sub_self] using
      (hasSum_ite_eq j (1 : ℝ)).sub (hasSum_ite_eq (j + 1) (1 : ℝ))
  let b : ℕ → ℝ := fun k => if k = 0 then 1 else 0
  have hc (k : ℕ) : HasSum (fun j => a j k) (b k) := by
    cases k with
    | zero => simpa [a, b] using hasSum_ite_eq' (0 : ℕ) (1 : ℝ)
    | succ k =>
      simpa [a, b, Nat.succ_eq_add_one] using
        (hasSum_ite_eq' (k + 1) (1 : ℝ)).sub (hasSum_ite_eq' k (1 : ℝ))
  have hz : HasSum (fun _ : ℕ => (0 : ℝ)) 0 := hasSum_zero
  have hb : HasSum b 1 := hasSum_ite_eq 0 1
  refine ⟨a, by norm_num [a], by norm_num [a],
    ⟨fun _ => 0, fun j => (hr j).tendsto_sum_nat, hz.tendsto_sum_nat⟩,
    ⟨b, fun k => (hc k).tendsto_sum_nat, hb.tendsto_sum_nat⟩, ?_⟩
  rintro ⟨x, h⟩
  have hx : x = 0 := (h.prod_fiberwise (g := fun _ => 0) hr).unique hz
  have hy : x = 1 := (((transpose_pair_iff a x).mpr h).prod_fiberwise (g := b) hc).unique hb
  exact zero_ne_one (hx.symm.trans hy)

abbrev SignedArrayWithDifferentIteratedSums := exercise_3_10_4

theorem p221_l12 :
    (∀ a : ℕ → ℕ → ℝ, (∀ j k, 0 ≤ a j k) → ∀ x : ℝ,
      (UnorderedDoubleSum a x ∨ SquareDoubleSum a x ∨ RectangularDoubleSum a x ∨
        CircularDoubleSum 1 a x ∨ SumRowsThenColumns a x ∨ SumColumnsThenRows a x) →
      UnorderedDoubleSum a x ∧ SquareDoubleSum a x ∧ RectangularDoubleSum a x ∧
        CircularDoubleSum 1 a x ∧ SumRowsThenColumns a x ∧ SumColumnsThenRows a x) ∧
    ∃ a : ℕ → ℕ → ℝ, 0 < a 0 0 ∧ a 0 1 < 0 ∧
      SumRowsThenColumns a 0 ∧ SumColumnsThenRows a 1 := by
  constructor
  · intro a ha x
    obtain ⟨hs, hr, hd, hj, hk⟩ := exercise_3_10_3 ha x
    simp only [hs, hr, hd, hj, hk, or_self, and_self, imp_self]
  · obtain ⟨a, hp, hn, hr, hc, _⟩ := exercise_3_10_4
    exact ⟨a, hp, hn, hr, hc⟩

abbrev SignsMatterForDoubleSums := p221_l12

theorem exercise_3_10_5 :
    let a : ℕ → ℕ → ℝ := fun j k => 1 / (((j + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 4)
    ¬ ∃ x, UnorderedDoubleSum a x ∨ SquareDoubleSum a x ∨ RectangularDoubleSum a x ∨
      CircularDoubleSum 1 a x ∨ SumRowsThenColumns a x ∨ SumColumnsThenRows a x := by
  intro a
  have ha : ∀ j k, 0 ≤ a j k := by intros; unfold a; positivity
  rintro ⟨x, h⟩
  have hu := (p221_l12.1 a ha x h).1
  apply exercise_3_3_10_a
  simpa [a] using (hu.summable.prod_symm.prod_factor 0)

abbrev HarmonicTimesFourthPowerDiverges := exercise_3_10_5

theorem exercise_3_10_6 (x y : ℝ) :
    let a : ℕ → ℕ → ℝ := fun j k =>
      x ^ j * y ^ k / ((j.factorial : ℝ) * (k.factorial : ℝ))
    let s := Real.exp (x + y)
    UnorderedDoubleSum a s ∧ SquareDoubleSum a s ∧ RectangularDoubleSum a s ∧
      CircularDoubleSum 0 a s ∧ SumRowsThenColumns a s ∧ SumColumnsThenRows a s := by
  intro a s
  have he (z : ℝ) : HasSum (fun n : ℕ => z ^ n / (n.factorial : ℝ)) (Real.exp z) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have hu : UnorderedDoubleSum a s := by
    unfold s
    rw [Real.exp_add]
    apply (exercise_3_3_6_c (he x) (he y)).1.congr_fun
    intro p
    exact (div_mul_div_comm _ _ _ _).symm
  exact ⟨hu, hu.comp squareExhaustion, hu.comp rectangleExhaustion, hu.comp (diskExhaustion 0),
    rows_of_pair hu, rows_of_pair ((transpose_pair_iff a s).mpr hu)⟩

abbrev DoubleExponentialSeries := exercise_3_10_6

end Bruckner.ElementaryRealAnalysis.Chapter03
