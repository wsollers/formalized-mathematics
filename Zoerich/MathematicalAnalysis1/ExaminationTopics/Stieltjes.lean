import Zoerich.MathematicalAnalysis1.Chapter06.IntervalFunctions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Distribution.Distribution

namespace Zoerich.MathematicalAnalysis1.ExaminationTopics
noncomputable section
open Chapter06 Set Filter Topology
variable {a b c : ℝ} {f G g : ℝ → ℝ}

def weightedSum (f G : ℝ → ℝ) (q : Tagged a b) :=
  ∑ i ∈ Finset.range q.p.n, f (q.t i) * (G (q.p.x (i+1)) - G (q.p.x i))

-- 576:26. Tags are in the source cells, not in the image under G.
def topic_2_1_9 (f G : ℝ → ℝ) (a b L : ℝ) :=
  a < b ∧ Tendsto (weightedSum f G) (FineFilter a b) (𝓝 L)
abbrev HasStieltjesIntegral := topic_2_1_9

-- The mean-value sample for G need not be the tag used for f.
private lemma sampleError (hG : ContinuousOn G (Icc a b))
    (dG : ∀ x ∈ Ioo a b, HasDerivAt G (g x) x) (hg : Proper g a b)
    {C : ℝ} (B : ∀ t ∈ Icc a b, |f t| ≤ C) (q : Tagged a b) :
    |weightedSum f G q - definition_6_1_3 (f * g) q| ≤
      C * weight q.p (spread g q.p) := by
  rw [weightedSum, definition_6_1_3, ← Finset.sum_sub_distrib, weight, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have r := Finset.mem_range.mp hi
  have u := q.p.inc i r
  have S := inside q.p r
  obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope G g u (hG.mono S)
    (fun t ht => dG t ⟨lt_of_le_of_lt (node_mem q.p r.le).1 ht.1,
      lt_of_lt_of_le ht.2 (node_mem q.p r).2⟩)
  have osc : |g x - g (q.t i)| ≤ spread g q.p i :=
    (p356_l50 (proposition_6_1_1 hg) q.p r).1
      ⟨x, Ioo_subset_Icc_self hx, q.t i, q.mem i r, rfl⟩
  have bound := B _ (S (q.mem i r))
  have inc : G (q.p.x (i+1)) - G (q.p.x i) = g x * dx q.p i :=
    ((eq_div_iff (sub_pos.mpr u).ne').mp e).symm
  rw [inc, Pi.mul_apply, ← mul_assoc, ← sub_mul, ← mul_sub, abs_mul,
    abs_mul, abs_of_pos (width_pos q.p r), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul bound osc (abs_nonneg _) ((abs_nonneg _).trans bound)) (width_pos q.p r).le

-- 576:26–27. Neither monotonicity of G nor continuity of its derivative is needed.
theorem topic_2_1_9_reduction (hf : Proper f a b) (hg : Proper g a b)
    (hG : ContinuousOn G (Icc a b)) (dG : ∀ x ∈ Ioo a b, HasDerivAt G (g x) x) :
    topic_2_1_9 f G a b (∫ x in a..b, f x * g x) := by
  obtain ⟨C, B⟩ := proposition_6_1_1 hf
  have H := (((proposition_6_1_2_prime hf.1).mp hg).2).const_mul C
  rw [mul_zero] at H
  have L := p354_l23.mp (bridge (proposition_6_1_4_e hf hg)).2
  refine ⟨hf.1, Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  filter_upwards [H.eventually (gt_mem_nhds (half_pos he)),
    Metric.tendsto_nhds.mp L _ (half_pos he)] with q hq lq
  apply (dist_triangle _ (definition_6_1_3 (f * g) q) _).trans_lt
  rw [Real.dist_eq]
  exact (add_lt_add ((sampleError hG dG hg B q).trans_lt hq) lq).trans_eq (add_halves ε)
abbrev StieltjesReductionByDerivative := @topic_2_1_9_reduction

def atomStep (c t : ℝ) : ℝ := if c ≤ t then 1 else 0

-- 576:27. The jump belongs to just one right-closed cell, even at an internal cut.
theorem topic_2_1_9_jump (hc : c ∈ Ioc a b) (hf : ContinuousWithinAt f (Icc a b) c) :
    topic_2_1_9 f (atomStep c) a b (f c) := by
  refine ⟨hc.1.trans_le hc.2, Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨δ, hd, H⟩ := Metric.continuousWithinAt_iff.mp hf ε he
  refine fine_basis.eventually_iff.mpr ⟨δ, hd, fun q hq => ?_⟩
  obtain ⟨i, hi, ci⟩ := locate q.p hc
  have E : weightedSum f (atomStep c) q = stair q.p (fun j => f (q.t j)) c := by
    unfold weightedSum stair
    apply Finset.sum_congr rfl
    intro j hj
    have u := q.p.inc j (Finset.mem_range.mp hj)
    by_cases left : c ≤ q.p.x j
    · have out : c ∉ Ioc (q.p.x j) (q.p.x (j+1)) := fun h => h.1.not_ge left
      rw [Set.indicator_of_notMem out]
      simp [atomStep, left, left.trans u.le]
    by_cases right : c ≤ q.p.x (j+1)
    · have hit : c ∈ Ioc (q.p.x j) (q.p.x (j+1)) := ⟨lt_of_not_ge left, right⟩
      rw [Set.indicator_of_mem hit]
      simp [atomStep, left, right]
    · have out : c ∉ Ioc (q.p.x j) (q.p.x (j+1)) := fun h => right h.2
      rw [Set.indicator_of_notMem out]
      simp [atomStep, left, right]
  rw [E, stair_at q.p _ hi ci]
  have ti := q.mem i hi
  apply H (inside q.p hi ti)
  apply lt_of_le_of_lt _ ((width_le q.p hi).trans_lt hq)
  rw [Real.dist_eq, abs_le]
  unfold dx
  constructor <;> linarith [ci.1, ci.2, ti.1, ti.2]
abbrev StieltjesJumpEvaluation := @topic_2_1_9_jump

-- 576:27–28. Continuous linear functionals on smooth compactly supported real tests.
abbrev topic_2_1_9_distribution := Distribution (⊤ : TopologicalSpace.Opens ℝ) ℝ ⊤
abbrev RealLineGeneralizedFunction := topic_2_1_9_distribution

theorem topic_2_1_9_delta (hc : c ∈ Ioc a b)
    (φ : TestFunction (⊤ : TopologicalSpace.Opens ℝ) ℝ ⊤) :
    topic_2_1_9 φ (atomStep c) a b ((Distribution.delta c : topic_2_1_9_distribution) φ) := by
  rw [Distribution.delta_apply]
  exact topic_2_1_9_jump hc (φ.continuous.continuousWithinAt)
abbrev DiracAsStieltjesAction := @topic_2_1_9_delta

end
end Zoerich.MathematicalAnalysis1.ExaminationTopics
