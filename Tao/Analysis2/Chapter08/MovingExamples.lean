import Tao.Analysis2.Chapter08.MovingBump

/-! The second question of Exercise 8.2.9 and Exercise 8.2.10.
Use a moving interval of length one on the line and a single
moving unit entry in the discrete example. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07 Filter Topology
open scoped Classical ENNReal

theorem p192_l09 :
    ∃ f : ℕ → Coordinates 1 → ℝ,
      (∀ k, MeasurableOnDomain univ (f k)) ∧ (∀ k x, 0 ≤ f k x) ∧
      (∀ x, Tendsto (fun k => f k x) atTop (𝓝 0)) ∧
      ∀ E : Set (Coordinates 1), outer E < 1 →
        ¬ TendstoUniformlyOn f (fun _ => 0) atTop (univ \ E) := by
  let f (k : ℕ) := characteristic (bumpInterval k)
  refine ⟨f,fun k => (example_8_1_2 p171_l33.2 (bumpMeasurable k)).1,
    fun k x => indicatorNonneg _ _,?_,?_⟩
  · intro x
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N,hN⟩ := exists_nat_gt (x 0)
    filter_upwards [eventually_ge_atTop N] with k hk
    have h : x ∉ bumpInterval k := by
      intro hm
      have : (k:ℝ)+1 ≤ x 0 := hm.1
      linarith [show (N:ℝ) ≤ k by exact_mod_cast hk]
    exact (indicator_of_notMem h (fun _ => (1:ℝ))).symm
  · intro E he ht
    obtain ⟨k,hk⟩ := (Metric.tendstoUniformlyOn_iff.mp ht 1 one_pos).exists
    have hs : bumpInterval k ⊆ E := by
      intro x hx
      by_contra hn
      have h := hk x ⟨mem_univ _,hn⟩
      simp [f,characteristic,hx,Real.dist_eq] at h
    exact he.not_ge ((bumpMeasure k).ge.trans (lemma_7_2_5_vii hs))

abbrev AlmostUniformFailsOnLine := p192_l09

def diagonalEntry (n m : ℕ) : ℝ := if n = m then 1 else 0

theorem exercise_8_2_10 :
    (∀ n m, diagonalEntry n m = 0 ∨ diagonalEntry n m = 1) ∧
    (∀ n m, 0 ≤ diagonalEntry n m ∧ diagonalEntry n m ≤ 1) ∧
    (∀ n, HasSum (diagonalEntry n) 1) ∧
    (∀ m, Tendsto (fun n => diagonalEntry n m) atTop (𝓝 0)) ∧
    Tendsto (fun n => ∑' m, diagonalEntry n m) atTop (𝓝 1) ∧
    (∑' _ : ℕ, (0:ℝ)) ≠ 1 := by
  have ht (n) : HasSum (diagonalEntry n) 1 := by
    have he : diagonalEntry n = fun m => if m = n then 1 else 0 := by
      funext m
      simp [diagonalEntry,eq_comm]
    rw [he]
    exact hasSum_ite_eq n (1:ℝ)
  refine ⟨?_,?_,ht,?_,?_,by simp⟩
  · intro n m
    by_cases h : n = m <;> simp [diagonalEntry,h]
  · intro n m
    by_cases h : n = m <;> simp [diagonalEntry,h]
  · intro m
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop m] with n hn
    exact (if_neg hn.ne').symm
  · exact tendsto_const_nhds.congr' (.of_forall fun n => (ht n).tsum_eq.symm)

abbrev DiscreteMovingBump := exercise_8_2_10

end

end Tao.Analysis2.Chapter08
