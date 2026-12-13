import Bruckner.ElementaryRealAnalysis.Chapter03.InfiniteProductAbsolute

/-! §3.11.8. The finite sign and zero contribution is permutation invariant.
Only convergence and the sum of the reordered logarithms can change. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset InfiniteProduct
open scoped Topology
noncomputable section

namespace InfiniteProduct

-- This is 0 at a zero, ±1 elsewhere. It makes sense even when a prefix vanishes.
def signFactor (x : ℝ) := x / Real.exp (Real.log x)

lemma sign_product {b : ℕ → ℝ} (h : ∀ᶠ k in atTop, 0 < b k) :
    Multipliable (fun k => signFactor (b k)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  apply multipliable_of_ne_finset_one (s := range N)
  intro k hk
  have hpos := hN k (le_of_not_gt (mt mem_range.mpr hk))
  rw [signFactor, Real.exp_log hpos, div_self hpos.ne']

lemma ordered_value {b : ℕ → ℝ} {s p : ℝ} (h : ∀ᶠ k in atTop, 0 < b k)
    (hs : OrderedSum (fun k => Real.log (b k)) s) (hp : OrderedProduct b p) :
    p = (∏' k, signFactor (b k)) * Real.exp s := by
  unfold OrderedSum definition_3_6 at hs
  apply tendsto_nhds_unique (prefix_limit hp)
  refine ((sign_product h).hasProd.tendsto_prod_nat.mul hs.rexp).congr'
    (Eventually.of_forall fun n => ?_)
  rw [Real.exp_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun k _ => div_mul_cancel₀ _ (Real.exp_ne_zero _)

end InfiniteProduct

theorem exercise_3_11_8 {b : ℕ → ℝ} {p : ℝ} (hp : OrderedProduct b p)
    (σ : Equiv.Perm ℕ) (q : ℝ) :
    OrderedProduct (b ∘ σ) q ↔ ∃ s, OrderedSum (fun k => Real.log (b (σ k))) s ∧
      q = (∏' k, signFactor (b k)) * Real.exp s := by
  have h : ∀ᶠ k in atTop, 0 < (b ∘ σ) k :=
    ((theorem_3_63 hp).comp σ.injective.nat_tendsto_atTop).eventually_const_lt zero_lt_one
  have he (s r : ℝ) (hs : OrderedSum (fun k => Real.log (b (σ k))) s)
      (hr : OrderedProduct (b ∘ σ) r) :
      r = (∏' k, signFactor (b k)) * Real.exp s := by
    have hv := ordered_value h hs hr
    simpa only [Function.comp_apply, σ.tprod_eq (fun k => signFactor (b k))] using hv
  constructor
  · intro hq
    obtain ⟨s, hs⟩ := ((log_criterion _).mp ⟨q, hq⟩).2
    exact ⟨s, hs, he s q hs hq⟩
  · rintro ⟨s, hs, hq⟩
    obtain ⟨r, hr⟩ := (log_criterion (b ∘ σ)).mpr ⟨h, s, hs⟩
    rw [hq, ← he s r hs hr]
    exact hr

abbrev ReorderedProductByLogarithms := @exercise_3_11_8

theorem exercise_3_11_8_absolute {a : ℕ → ℝ} {p : ℝ} (ha : AbsoluteProduct a)
    (hp : OrderedProduct (fun k => 1 + a k) p) (σ : Equiv.Perm ℕ) :
    AbsoluteProduct (a ∘ σ) ∧ OrderedProduct (fun k => 1 + a (σ k)) p := by
  have hs := (absolute_iff a).mp ha
  refine ⟨(absolute_iff _).mpr (σ.summable_iff.mpr hs), ?_⟩
  have hl := (Real.summable_log_one_add_of_summable hs).hasSum
  apply (exercise_3_11_8 hp σ p).mpr
  exact ⟨_, (σ.hasSum_iff.mpr hl).tendsto_sum_nat,
    ordered_value ((theorem_3_63 hp).eventually_const_lt zero_lt_one) hl.tendsto_sum_nat hp⟩

abbrev AbsoluteProductInvariantUnderPermutations := @exercise_3_11_8_absolute

end

end Bruckner.ElementaryRealAnalysis.Chapter03
