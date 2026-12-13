import Bruckner.ElementaryRealAnalysis.Chapter03.InfiniteProduct
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! §3.11.3. Sharp bounds when the sum, but not its distribution, is specified. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset InfiniteProduct
open scoped Topology
noncomputable section

namespace InfiniteProduct

lemma weak_bounds {a : ℕ → ℝ} {s p : ℝ} (ha : ∀ k, 0 ≤ a k)
    (hs : OrderedSum a s) (hp : OrderedProduct (fun k => 1 + a k) p) :
    1 + s ≤ p ∧ p ≤ Real.exp s := by
  unfold OrderedSum definition_3_6 at hs
  exact ⟨le_of_tendsto_of_tendsto' (hs.const_add 1) (prefix_limit hp) (p226_l15 ha),
    le_of_tendsto_of_tendsto' (prefix_limit hp) hs.rexp (p226_l19 ha)⟩

def FixedSumProducts (s : ℝ) : Set ℝ :=
  {p | ∃ a : ℕ → ℝ, (∀ k, 0 < a k) ∧ OrderedSum a s ∧ OrderedProduct (fun k => 1 + a k) p}

-- Attach a strictly positive geometric tail of mass t to n equal terms.
lemma equal_head {s t : ℝ} (ht : 0 < t) (hts : t < s) {n : ℕ} (hn : 0 < n) :
    ∃ p ∈ FixedSumProducts s, (1 + (s - t) / n) ^ n ≤ p ∧
      p ≤ (1 + (s - t) / n) ^ n * Real.exp t := by
  let u : ℝ := (s - t) / n
  let a := fun k : ℕ => if k < n then u else t / 2 / 2 ^ (k - n)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hu : 0 < u := div_pos (sub_pos.mpr hts) hn'
  have ha (k : ℕ) : 0 < a k := by
    unfold a
    split <;> positivity
  have head (k : ℕ) (hk : k ∈ range n) : a k = u := if_pos (mem_range.mp hk)
  have tail (k : ℕ) : a (n + k) = t / 2 / 2 ^ k := by
    simp [a, Nat.not_lt.mpr (Nat.le_add_right n k)]
  have mass : (∑ k ∈ range n, a k) = s - t := by
    calc
      _ = ∑ _k ∈ range n, u := sum_congr rfl head
      _ = n * u := by rw [sum_const, card_range, nsmul_eq_mul]
      _ = s - t := mul_div_cancel₀ (s - t) hn'.ne'
  have hprod : ProductPrefix (fun k => 1 + a k) n = (1 + u) ^ n := by
    calc
      _ = ∏ _k ∈ range n, (1 + u) :=
        prod_congr rfl (fun k hk => congrArg (1 + ·) (head k hk))
      _ = (1 + u) ^ n := by rw [prod_const, card_range]
  have htail : OrderedSum (fun k => a (n + k)) t := by
    simp_rw [tail]
    exact (hasSum_geometric_two' t).tendsto_sum_nat
  have hs : OrderedSum a s := by
    apply (p145_l26 _ n _).mpr
    rwa [mass, sub_sub_cancel]
  obtain ⟨q, hq⟩ := (theorem_3_64 (fun k => ha (n + k))).mpr ⟨_, htail⟩
  have hp := InfiniteProduct.shift (fun k => 1 + a k) n hq
  rw [hprod] at hp
  have hb := weak_bounds (fun k => (ha (n + k)).le) htail hq
  have hnn : 0 ≤ (1 + u) ^ n := by positivity
  exact ⟨_, ⟨a, ha, hs, hp⟩, le_mul_of_one_le_right hnn
    ((le_add_of_nonneg_right ht.le).trans hb.1), mul_le_mul_of_nonneg_left hb.2 hnn⟩

end InfiniteProduct

theorem exercise_3_11_3 {a : ℕ → ℝ} {s p : ℝ} (ha : ∀ k, 0 < a k)
    (hs : OrderedSum a s) (hp : OrderedProduct (fun k => 1 + a k) p) :
    1 + s < p ∧ p < Real.exp s := by
  have ht : OrderedSum (fun k => a (1 + k)) (s - a 0) := by
    simpa using (p145_l26 a 1 s).mp hs
  have htpos : 0 < s - a 0 := by
    have h2 := (p145_l26 a 2 s).mp hs
    have hle := ge_of_tendsto' h2
      (fun n => sum_nonneg (s := range n) (fun k _ => (ha (2 + k)).le))
    norm_num [sum_range_succ] at hle
    linarith [ha 1]
  obtain ⟨q, hq⟩ := (theorem_3_64 (fun k => ha (1 + k))).mpr ⟨_, ht⟩
  have he := InfiniteProduct.unique hp (InfiniteProduct.shift (fun k => 1 + a k) 1 hq)
  simp only [ProductPrefix, p222_l32, prod_range_one] at he
  obtain ⟨hl, hu⟩ := weak_bounds (fun k => (ha (1 + k)).le) ht hq
  rw [he]
  have h0 := ha 0
  constructor
  · nlinarith [mul_pos h0 htpos, mul_le_mul_of_nonneg_left hl h0.le]
  · calc
      _ ≤ (1 + a 0) * Real.exp (s - a 0) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ < Real.exp (a 0) * Real.exp (s - a 0) := by
        apply mul_lt_mul_of_pos_right _ (Real.exp_pos _)
        rw [add_comm]
        exact Real.add_one_lt_exp h0.ne'
      _ = Real.exp s := by rw [← Real.exp_add]; congr 1; ring

abbrev StrictBoundsForPositiveProduct := @exercise_3_11_3

theorem exercise_3_11_3_sharp {s : ℝ} (hs : 0 < s) :
    IsGLB (FixedSumProducts s) (1 + s) ∧ IsLUB (FixedSumProducts s) (Real.exp s) := by
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hb {p : ℝ} (hp : p ∈ FixedSumProducts s) : 1 + s < p ∧ p < Real.exp s := by
    obtain ⟨a, ha, hsum, hprod⟩ := hp
    exact exercise_3_11_3 ha hsum hprod
  refine ⟨⟨fun _ hp => (hb hp).1.le, ?_⟩, ⟨fun _ hp => (hb hp).2.le, ?_⟩⟩
  · intro c hc
    have h := ((h0.const_sub s).const_add 1).mul h0.rexp
    rw [sub_zero, Real.exp_zero, mul_one] at h
    apply ge_of_tendsto h
    filter_upwards [Ioo_mem_nhdsGT hs] with t ht
    obtain ⟨p, hp, _, hle⟩ := equal_head ht.1 ht.2 (n := 1) (by decide)
    simpa only [Nat.cast_one, div_one, pow_one] using (hc hp).trans hle
  · intro c hc
    apply le_of_tendsto (Real.tendsto_one_add_div_pow_exp s)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have h := (((h0.const_sub s).div_const n).const_add 1).pow n
    rw [sub_zero] at h
    apply le_of_tendsto h
    filter_upwards [Ioo_mem_nhdsGT hs] with t ht
    obtain ⟨p, hp, hle, _⟩ := equal_head ht.1 ht.2 hn
    exact hle.trans (hc hp)

abbrev OptimalBoundsAtFixedPositiveSum := @exercise_3_11_3_sharp

end

end Bruckner.ElementaryRealAnalysis.Chapter03
