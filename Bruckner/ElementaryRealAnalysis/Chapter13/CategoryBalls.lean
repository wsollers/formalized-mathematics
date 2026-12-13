import Bruckner.ElementaryRealAnalysis.Chapter13.Category
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! The nested-ball argument on PDF 933–934. Here `0` indexes the original
ball, and `s n` is the nowhere dense set avoided at step `n + 1`. We use
closures of open balls, without identifying them with closed balls. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter Metric
open scoped Topology

variable {X : Type*} [MetricSpace X] {s : ℕ → Set X}

theorem p933_l21 {A : Set X} (ha : IsNowhereDense A) (x : X) {r t : ℝ}
    (hr : 0 < r) (ht : 0 < t) :
    ∃ y ∈ ball x r \ closure A, (A.Nonempty → 0 < infDist y (closure A)) ∧
      ∃ δ > 0, δ < t ∧ closure (ball y δ) ⊆ ball x r \ closure A := by
  have hd := (exercise_13_13_6_b isClosed_closure).mp ha.closure
  obtain ⟨y, hy, hy'⟩ := hd.inter_open_nonempty (ball x r) isOpen_ball
    ⟨x, mem_ball_self hr⟩
  have hyA : y ∈ ball x r \ closure A := ⟨hy, hy'⟩
  have hn := (isOpen_ball.sdiff isClosed_closure).mem_nhds hyA
  obtain ⟨d, hd, hs⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨y, hyA, fun h => (isClosed_closure.notMem_iff_infDist_pos
    (h.mono subset_closure)).mp hy', min d t / 2, half_pos (lt_min hd ht),
    (half_lt_self (lt_min hd ht)).trans_le (min_le_right _ _), ?_⟩
  exact closure_ball_subset_closedBall.trans ((closedBall_subset_ball
    ((half_lt_self (lt_min hd ht)).trans_le (min_le_left _ _))).trans hs)

abbrev ChooseSmallerBallAvoidingTheClosedObstacle := @p933_l21

theorem p933_l17 (hs : ∀ n, IsNowhereDense (s n)) (x : X) {r : ℝ} (hr : 0 < r) :
    ∃ (c : ℕ → X) (ρ : ℕ → ℝ), c 0 = x ∧ ρ 0 = r ∧ (∀ n, 0 < ρ n) ∧
      (∀ n : ℕ, ρ (n + 1) < 1 / ((n : ℝ) + 1)) ∧
      (∀ n, closure (ball (c (n + 1)) (ρ (n + 1))) ⊆ ball (c n) (ρ n) \ closure (s n)) := by
  let Y := X × {d : ℝ // 0 < d}
  have hstep (n : ℕ) (p : Y) : ∃ q : Y, q.2.val < 1 / ((n : ℝ) + 1) ∧
      closure (ball q.1 q.2.val) ⊆ ball p.1 p.2.val \ closure (s n) := by
    obtain ⟨y, _, _, d, hd, hd', hi⟩ := p933_l21 (hs n) p.1 p.2.property
      (show 0 < 1 / ((n : ℝ) + 1) by positivity)
    exact ⟨(y, ⟨d, hd⟩), hd', hi⟩
  choose step hnext using hstep
  let w : ℕ → Y := fun n => Nat.recOn n (motive := fun _ => Y) (x, ⟨r, hr⟩) step
  exact ⟨fun n => (w n).1, fun n => (w n).2.val, rfl, rfl, fun n => (w n).2.property,
    fun n => (hnext n (w n)).1, fun n => (hnext n (w n)).2⟩

abbrev NestedBallsAvoidSuccessiveNowhereDenseSets := @p933_l17

variable {c : ℕ → X} {ρ : ℕ → ℝ}

private theorem nestedBalls13
    (hi : ∀ n, closure (ball (c (n + 1)) (ρ (n + 1))) ⊆ ball (c n) (ρ n) \ closure (s n)) :
    Antitone (fun n => ball (c n) (ρ n)) :=
  antitone_nat_of_succ_le fun n _ h => (hi n (subset_closure h)).1

theorem p933_l27 (hp : ∀ n, 0 < ρ n) (hb : ∀ n : ℕ, ρ (n + 1) < 1 / ((n : ℝ) + 1))
    (hi : ∀ n, closure (ball (c (n + 1)) (ρ (n + 1))) ⊆ ball (c n) (ρ n) \ closure (s n)) :
    (∀ k m n : ℕ, k + 1 ≤ m → k + 1 ≤ n → dist (c m) (c n) < 2 / ((k : ℝ) + 1)) ∧
      CauchySeq c := by
  have ht (k m : ℕ) (hm : k + 1 ≤ m) : dist (c m) (c (k + 1)) < 1 / ((k : ℝ) + 1) :=
    (mem_ball.mp (nestedBalls13 hi hm (mem_ball_self (hp m)))).trans (hb k)
  constructor
  · intro k m n hm hn
    refine (dist_triangle_right _ _ (c (k + 1))).trans_lt
      ((add_lt_add (ht k m hm) (ht k n hn)).trans_eq ?_)
    ring
  · refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨k, hk⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (half_pos hε))).exists
    refine ⟨k + 1, fun m hm n hn => (dist_triangle_right _ _ (c (k + 1))).trans_lt ?_⟩
    exact (add_lt_add ((ht k m hm).trans hk) ((ht k n hn).trans hk)).trans_eq (add_halves ε)

abbrev TwoOverNBoundAndCauchyCenters := @p933_l27

theorem p934_l04 [CompleteSpace X] (hp : ∀ n, 0 < ρ n)
    (hb : ∀ n : ℕ, ρ (n + 1) < 1 / ((n : ℝ) + 1))
    (hi : ∀ n, closure (ball (c (n + 1)) (ρ (n + 1))) ⊆ ball (c n) (ρ n) \ closure (s n)) :
    ∃ y, Tendsto c atTop (𝓝 y) ∧
      y ∈ (⋂ n, closure (ball (c (n + 1)) (ρ (n + 1)))) ∧
      (⋂ n, closure (ball (c (n + 1)) (ρ (n + 1)))) ⊆ ball (c 0) (ρ 0) ∩ (⋃ n, s n)ᶜ := by
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (p933_l27 hp hb hi).2
  refine ⟨y, hy, mem_iInter.mpr fun n => ?_, ?_⟩
  · apply isClosed_closure.mem_of_tendsto hy
    exact (eventually_ge_atTop (n + 1)).mono fun m hm =>
      subset_closure (nestedBalls13 hi hm (mem_ball_self (hp m)))
  · intro z hz
    have hz' (n : ℕ) := hi n (mem_iInter.mp hz n)
    refine ⟨(hz' 0).1, fun hm => ?_⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp hm
    exact (hz' n).2 (subset_closure hn)

abbrev LimitInAllClosuresAvoidsTheUnion := @p934_l04

theorem p933_l13 [CompleteSpace X] (hs : ∀ n, IsNowhereDense (s n)) (x : X)
    {r : ℝ} (hr : 0 < r) : ((⋃ n, s n)ᶜ ∩ ball x r).Nonempty := by
  obtain ⟨c, ρ, h0, hr0, hp, hb, hi⟩ := p933_l17 hs x hr
  obtain ⟨y, _, hy, hi'⟩ := p934_l04 hp hb hi
  have hm := hi' hy
  rw [h0, hr0] at hm
  exact ⟨y, hm.2, hm.1⟩

abbrev EveryBallMeetsTheComplementByNestedBalls := @p933_l13

end Bruckner.ElementaryRealAnalysis.Chapter13
