import Abbott.UnderstandingAnalysis.Chapter03.PerfectSets
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Abbott.UnderstandingAnalysis.Chapter03
open Set Filter Metric
open scoped Topology

open MeasureTheory
open scoped ENNReal

def RationalBalls (r : ℕ → ℚ) : Set ℝ :=
  ⋃ n, ball (r n : ℝ) ((1/2:ℝ)^(n+1))

theorem RationalBallsBound (r : ℕ → ℚ) : volume (RationalBalls r) ≤ 2 := by
  apply (measure_iUnion_le _).trans
  simp_rw [Real.volume_ball,show ∀ n : ℕ, (2:ℝ)*(1/2:ℝ)^(n+1)=(1/2:ℝ)^n from
    fun n => by rw [pow_succ]; ring]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)),tsum_geometric_two]
  norm_num

theorem IrrationalRemainderLarge (r : ℕ → ℚ) :
    ¬ (Icc (0:ℝ) 3 ∩ (RationalBalls r)ᶜ).Countable := by
  intro h
  have hs : Icc (0:ℝ) 3 ⊆ RationalBalls r ∪ (Icc 0 3 ∩ (RationalBalls r)ᶜ) := by
    intro x hx
    by_cases hm : x ∈ RationalBalls r
    · exact Or.inl hm
    · exact Or.inr ⟨hx,hm⟩
  have hb := (measure_mono (μ := volume) hs).trans (measure_union_le _ _)
  rw [h.measure_zero _,add_zero,Real.volume_Icc] at hb
  have := hb.trans (RationalBallsBound r)
  norm_num at this

theorem exercise_3_4_9_a (r : ℕ → ℚ) (hr : Function.Surjective r) :
    IsClosed (RationalBalls r)ᶜ ∧ (RationalBalls r)ᶜ.Nonempty ∧
    (RationalBalls r)ᶜ ⊆ {x : ℝ | Irrational x} := by
  refine ⟨(isOpen_iUnion fun _ => isOpen_ball).isClosed_compl,?_,?_⟩
  · by_contra! he
    exact IrrationalRemainderLarge r (by simp [he])
  · rintro x hx ⟨q,rfl⟩
    obtain ⟨n,rfl⟩ := hr q
    exact hx (mem_iUnion.mpr ⟨n,mem_ball_self (by positivity)⟩)
abbrev IrrationalClosedRemainder := @exercise_3_4_9_a

theorem exercise_3_4_9_b (r : ℕ → ℚ) (hr : Function.Surjective r) :
    interior (RationalBalls r)ᶜ = ∅ ∧ IsTotallyDisconnected (RationalBalls r)ᶜ := by
  have hs := (exercise_3_4_9_a r hr).2.2
  refine ⟨eq_empty_of_subset_empty ((interior_mono hs).trans ?_),?_⟩
  · exact (show Dense RationalPoints from Rat.denseRange_cast).interior_compl.subset
  · exact fun _ h => exercise_3_4_7_b _ (h.trans hs)
abbrev IrrationalRemainderDisconnected := @exercise_3_4_9_b

theorem exercise_3_4_9_c (r : ℕ → ℚ) (hr : Function.Surjective r) :
    ∃ P : Set ℝ, Perfect P ∧ P.Nonempty ∧ P ⊆ (RationalBalls r)ᶜ ∧ P ⊆ {x | Irrational x} := by
  obtain ⟨hc,_,hs⟩ := exercise_3_4_9_a r hr
  obtain ⟨P,hp,hn,h⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable
    (isClosed_Icc.inter hc) (IrrationalRemainderLarge r)
  exact ⟨P,hp,hn,h.trans inter_subset_right,h.trans (inter_subset_right.trans hs)⟩
abbrev PerfectIrrationalKernel := @exercise_3_4_9_c

theorem exercise_3_2_6_d : ∃ A : Set ℝ, Bornology.IsBounded A ∧ A.Infinite ∧ IsClosed A ∧ Disjoint A RationalPoints := by
  obtain ⟨r,hr⟩ := exists_surjective_nat ℚ
  obtain ⟨hc,_,hs⟩ := exercise_3_4_9_a r hr
  exact ⟨Icc 0 3 ∩ (RationalBalls r)ᶜ,isCompact_Icc.isBounded.subset inter_subset_left,
    fun hf => IrrationalRemainderLarge r hf.countable,isClosed_Icc.inter hc,
    disjoint_left.mpr fun _ hx hq => hs hx.2 hq⟩
abbrev BoundedClosedWithoutRationals := @exercise_3_2_6_d

end Abbott.UnderstandingAnalysis.Chapter03
