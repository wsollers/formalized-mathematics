import Tao.Analysis2.Chapter01.Convergence
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Exercise 1.1.15 (PDF 23–24). In infinitely many coordinates,
the two finite-dimensional convergence criteria can part company. -/

namespace Tao.Analysis2.Chapter01

noncomputable section

open Filter Topology

abbrev AbsolutelySummable := {a : ℕ → ℝ // Summable (fun i => |a i|)}

def seriesDistance (x y : AbsolutelySummable) := ∑' i, |x.val i - y.val i|

def uniformDistance (x y : AbsolutelySummable) := ⨆ i, |x.val i - y.val i|

theorem summableDifferences (x y : AbsolutelySummable) :
    Summable (fun i => |x.val i - y.val i|) :=
  (x.property.of_abs.sub y.property.of_abs).abs

theorem seriesCoordinateBound (x y : AbsolutelySummable) (i : ℕ) :
    |x.val i - y.val i| ≤ seriesDistance x y :=
  (summableDifferences x y).le_tsum i (fun _ _ => abs_nonneg _)

theorem uniformCoordinateBound (x y : AbsolutelySummable) (i : ℕ) :
    |x.val i - y.val i| ≤ uniformDistance x y := by
  unfold uniformDistance
  apply le_ciSup _ i
  exact ⟨seriesDistance x y, Set.forall_mem_range.mpr (seriesCoordinateBound x y)⟩

lemma separatesSequences (d : AbsolutelySummable → AbsolutelySummable → ℝ)
    (lower : ∀ x y i, |x.val i - y.val i| ≤ d x y) (x y : AbsolutelySummable) (hne : x ≠ y) :
    0 < d x y := by
  by_contra! h
  apply hne
  exact Subtype.ext (funext fun i => sub_eq_zero.mp (abs_nonpos_iff.mp ((lower x y i).trans h)))

theorem exercise_1_1_15_metrics : MetricLaws seriesDistance ∧ MetricLaws uniformDistance := by
  constructor
  · refine ⟨fun _ _ => tsum_nonneg fun _ => abs_nonneg _, fun _ => by simp [seriesDistance],
      separatesSequences _ seriesCoordinateBound, fun x y => ?_, fun x y z => ?_⟩
    · exact tsum_congr fun i => abs_sub_comm _ _
    · unfold seriesDistance
      rw [← (summableDifferences x y).tsum_add (summableDifferences y z)]
      exact (summableDifferences x z).tsum_le_tsum (fun _ => abs_sub_le ..)
        ((summableDifferences x y).add (summableDifferences y z))
  · refine ⟨fun x y => (abs_nonneg _).trans (uniformCoordinateBound x y 0),
      fun _ => by simp [uniformDistance], separatesSequences _ uniformCoordinateBound,
      fun x y => ?_, fun x y z => ?_⟩
    · exact iSup_congr fun i => abs_sub_comm _ _
    · exact ciSup_le fun i => (abs_sub_le (x.val i) (y.val i) (z.val i)).trans
        (add_le_add (uniformCoordinateBound _ _ i) (uniformCoordinateBound _ _ i))

abbrev SummableSequenceMetrics := exercise_1_1_15_metrics

theorem exercise_1_1_15_implication {u : ℕ → AbsolutelySummable} {m : ℤ}
    {x : AbsolutelySummable} (h : ConvergesIn seriesDistance m u x) :
    ConvergesIn uniformDistance m u x := by
  intro ε hε
  obtain ⟨N, hm, hN⟩ := h ε hε
  exact ⟨N, hm, fun n hn => (ciSup_le (seriesCoordinateBound (u n) x)).trans (hN n hn)⟩

abbrev SeriesLimitImpliesUniformLimit := @exercise_1_1_15_implication

def zeroSeries : AbsolutelySummable := ⟨fun _ => 0, by simp⟩

def flatBlock (n : ℕ) : AbsolutelySummable :=
  ⟨fun i => if i < n then 1 / (n : ℝ) else 0, by
    apply summable_of_ne_finset_zero (s := Finset.range n)
    intro i hi
    simp [Finset.mem_range] at hi
    simp [if_neg (not_lt.mpr hi)]⟩

lemma flatBlockUniformLimit : ConvergesIn uniformDistance 1 flatBlock zeroSeries := by
  have h := (realConvergence_iff 1 _ _).mpr
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  intro ε hε
  obtain ⟨N, hm, hN⟩ := h ε hε
  refine ⟨N, hm, fun n hn => ciSup_le fun i => ?_⟩
  by_cases hi : i < n
  · simpa [flatBlock, zeroSeries, hi] using hN n hn
  · simpa [flatBlock, zeroSeries, hi] using hε.le

lemma flatBlockMass (n : ℕ) (hn : 1 ≤ n) : seriesDistance (flatBlock n) zeroSeries = 1 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  unfold seriesDistance
  rw [tsum_eq_sum (s := Finset.range n)]
  · calc
      _ = ∑ _ ∈ Finset.range n, 1 / (n : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [flatBlock, zeroSeries, Finset.mem_range.mp hi]
      _ = 1 := by simp [hp.ne']
  · intro i hi
    simp [flatBlock, zeroSeries, show ¬ i < n from mt Finset.mem_range.mpr hi]

theorem exercise_1_1_15 :
    ∃ u : ℕ → AbsolutelySummable, (∃ x, ConvergesIn uniformDistance 1 u x) ∧
      ¬ ∃ x, ConvergesIn seriesDistance 1 u x := by
  refine ⟨flatBlock, ⟨zeroSeries, flatBlockUniformLimit⟩, ?_⟩
  rintro ⟨x, hx⟩
  have h := proposition_1_1_20 exercise_1_1_15_metrics.2
    (exercise_1_1_15_implication hx) flatBlockUniformLimit
  subst x
  obtain ⟨N, hm, hN⟩ := hx (1 / 2) (by norm_num)
  have := hN N le_rfl
  rw [flatBlockMass N (by omega)] at this
  norm_num at this

abbrev UniformLimitWithoutSeriesLimit := exercise_1_1_15

end
end Tao.Analysis2.Chapter01
