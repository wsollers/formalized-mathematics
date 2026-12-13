import Bruckner.ElementaryRealAnalysis.Chapter05.LimitBounds
import Bruckner.ElementaryRealAnalysis.Chapter06.CategoryExercises
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformContinuityDini
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Mul

/-! §9.9, Problems 9.9.1–2 (PDF 612) and Note 249 (PDF 614).
The first term is indexed by zero. No continuity at an endpoint is
assumed for a convex function. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Metric

variable {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}

-- The endpoints control the upper bound. Reflecting x across the midpoint
-- turns this into a lower bound using only one more convergent sequence.
private theorem convexFamilyBound (hp : PointwiseLimitOn F f (Icc 0 1))
    (hc : ∀ n, ConvexOn ℝ (Icc 0 1) (F n)) :
    ∃ M : ℝ, ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, |F n x| ≤ M := by
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨A, hA⟩ := Chapter05.p302_l20 (hp 0 h₀)
  obtain ⟨B, hB⟩ := Chapter05.p302_l20 (hp 1 h₁)
  obtain ⟨C, hC⟩ := Chapter05.p302_l20 (hp (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hu (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : F n x ≤ max A B :=
    ((hc n).le_on_segment h₀ h₁ (Icc_subset_segment hx)).trans
      (max_le_max ((le_abs_self _).trans (hA n)) ((le_abs_self _).trans (hB n)))
  refine ⟨max A B + 2 * C, fun n x hx => abs_le.mpr ⟨?_, ?_⟩⟩
  · have hy : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
    have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hm := (hc n).2 hx hy hh hh (by norm_num)
    simp only [smul_eq_mul] at hm
    rw [show (1 / 2 : ℝ) * x + 1 / 2 * (1 - x) = 1 / 2 by ring] at hm
    linarith only [hm, hu n _ hy, (abs_le.mp (hC n)).1]
  · linarith only [hu n x hx, hC₀]

/-- A common Lipschitz constant on each interior interval upgrades
pointwise convergence to uniform convergence by Exercise 9.4.10(b). -/
theorem exercise_9_9_1 (hp : PointwiseLimitOn F f (Icc 0 1))
    (hc : ∀ n, ConvexOn ℝ (Icc 0 1) (F n)) {a b : ℝ}
    (hI : Icc a b ⊆ Ioo 0 1) : UniformLimitOn F f (Icc a b) := by
  by_cases hab : a ≤ b
  · have ha := (hI (left_mem_Icc.mpr hab)).1
    have hb := (hI (right_mem_Icc.mpr hab)).2
    let δ := min a (1 - b) / 2
    have hδ : 0 < δ := half_pos (lt_min ha (sub_pos.mpr hb))
    have hs : ball (1 / 2 : ℝ) (1 / 2) ⊆ Icc 0 1 := by
      intro x hx
      rw [mem_ball, Real.dist_eq, abs_lt] at hx
      exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
    have hi : Icc a b ⊆ ball (1 / 2 : ℝ) (1 / 2 - δ) := by
      intro x hx
      rw [mem_ball, Real.dist_eq, abs_lt]
      dsimp only [δ]
      constructor
      · linarith only [hx.1, ha, min_le_left a (1 - b)]
      · linarith only [hx.2, hb, min_le_right a (1 - b)]
    obtain ⟨M, hM⟩ := convexFamilyBound hp hc
    refine exercise_9_4_10_b (M := (2 * M / δ).toNNReal) ?_
      (fun x hx => hp x (Ioo_subset_Icc_self (hI hx)))
    intro n
    have h := (hc n).subset hs (convex_ball _ _)
    exact (h.lipschitzOnWith_of_abs_le hδ (fun x hx => hM n x (hs (mem_ball.mpr hx)))).mono hi
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hab)]
    exact tendstoUniformlyOn_empty

abbrev ConvexPointwiseLimitsAreUniformOnInteriorIntervals := @exercise_9_9_1

/-- On the full interval, the powers from Example 9.4 are already convex. -/
theorem exercise_9_9_1_counterexample :
    (∀ n : ℕ, ConvexOn ℝ (Icc 0 1) (fun x : ℝ => x ^ (n + 1))) ∧
    PointwiseLimitOn (fun n x => x ^ (n + 1)) PowerEndpointLimit (Icc 0 1) ∧
    ¬ UniformLimitOn (fun n x => x ^ (n + 1)) PowerEndpointLimit (Icc 0 1) :=
  ⟨fun n => (convexOn_pow (𝕜 := ℝ) (n + 1)).subset Icc_subset_Ici_self (convex_Icc _ _),
    example_9_4.2.1, p565_l31.2⟩

abbrev ConvexPowersFailUniformConvergenceAtTheEndpoint := exercise_9_9_1_counterexample

/-- Compare the whole tail with a single continuous member. Include that
member in the finite prefix so its bound works on both sides of the cutoff. -/
theorem exercise_9_9_2_uniform (hc : ∀ n, ContinuousOn (F n) (Icc 0 1))
    (hu : UniformLimitOn F f (Icc 0 1)) :
    ∃ M : ℝ, ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, |F n x| < M := by
  have hb (n : ℕ) : ∃ B : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |F n x| ≤ B :=
    Chapter05.theorem_5_49 (hc n)
  choose B hB using hb
  obtain ⟨N, hN⟩ := (definition_9_11_iff F _).mp
    (TendstoUniformlyOn.uniformCauchySeqOn hu) 1 zero_lt_one
  obtain ⟨K, hK⟩ := ((finite_Iic N).image B).bddAbove
  have hprefix (n : ℕ) (hn : n ≤ N) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |F n x| ≤ K :=
    (hB n x hx).trans (hK (mem_image_of_mem B (mem_Iic.mpr hn)))
  refine ⟨K + 1, fun n x hx => ?_⟩
  rcases le_total n N with hn | hn
  · exact (hprefix n hn x hx).trans_lt (lt_add_one _)
  · calc
      |F n x| = |F n x - F N x + F N x| := by rw [sub_add_cancel]
      _ ≤ |F n x - F N x| + |F N x| := abs_add_le _ _
      _ < K + 1 := by linarith only [hN n hn N le_rfl x hx, hprefix N le_rfl x hx]

abbrev UniformlyConvergentContinuousSequenceIsUniformlyBounded := @exercise_9_9_2_uniform

/-- Note 249. The Baire step needs only pointwise bounds. Each closed set
keeps the domain constraint, since continuity is only given on `[0,1]`. -/
theorem note_249 (hc : ∀ n, ContinuousOn (F n) (Icc 0 1))
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, ∃ M : ℝ, ∀ n, |F n x| ≤ M) :
    ∃ k : ℕ, ∃ u v : ℝ, u < v ∧ Ioo u v ⊆ Ioo 0 1 ∧
      ∀ n, ∀ x ∈ Ioo u v, |F n x| ≤ (k : ℝ) := by
  let A (k : ℕ) := ⋂ n, Icc (0 : ℝ) 1 ∩ ((fun x => |F n x|) ⁻¹' Iic (k : ℝ))
  have hA (k : ℕ) : IsClosed (A k) :=
    isClosed_iInter fun n => (hc n).abs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hcover : Ioo (0 : ℝ) 1 ⊆ ⋃ k, A k := by
    intro x hx
    have hx' := Ioo_subset_Icc_self hx
    obtain ⟨M, hM⟩ := hb x hx'
    obtain ⟨k, hk⟩ := exists_nat_gt M
    exact mem_iUnion.mpr ⟨k, mem_iInter.mpr fun n => ⟨hx', (hM n).trans hk.le⟩⟩
  obtain ⟨k, u, v, huv, hI, hs⟩ := Chapter06.exercise_6_4_5 zero_lt_one hcover
  rw [(hA k).closure_eq] at hs
  exact ⟨k, u, v, huv, hI, fun n _ hx => (mem_iInter.mp (hs hx) n).2⟩

abbrev BairePlacesACommonIntegerBoundOnAnOpenInterval := @note_249

theorem exercise_9_9_2_pointwise (hc : ∀ n, ContinuousOn (F n) (Icc 0 1))
    (hp : PointwiseLimitOn F f (Icc 0 1)) :
    ∃ a b M : ℝ, a < b ∧ Icc a b ⊂ Icc 0 1 ∧ ∀ n, ∀ x ∈ Icc a b, |F n x| < M := by
  obtain ⟨k, u, v, huv, hI, hk⟩ := note_249 hc (fun x hx => Chapter05.p302_l20 (hp x hx))
  obtain ⟨a, hua, hav⟩ := exists_between huv
  obtain ⟨b, hab, hbv⟩ := exists_between hav
  have hs : Icc a b ⊆ Ioo u v := Icc_subset_Ioo hua hbv
  refine ⟨a, b, (k : ℝ) + 1, hab, ⟨(hs.trans hI).trans Ioo_subset_Icc_self, ?_⟩,
    fun n x hx => (hk n x (hs hx)).trans_lt (lt_add_one _)⟩
  intro h
  exact (lt_irrefl (0 : ℝ)) (hI (hs (h (left_mem_Icc.mpr zero_le_one)))).1

abbrev ContinuousPointwiseConvergenceGivesAStrictSubintervalBound := @exercise_9_9_2_pointwise

end Bruckner.ElementaryRealAnalysis.Chapter09
