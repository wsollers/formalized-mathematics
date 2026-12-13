import Abbott.UnderstandingAnalysis.Chapter05.Grid

namespace Abbott.UnderstandingAnalysis.Chapter05
open Set Filter Metric
open scoped Topology

noncomputable def hinge (u : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  (1/2:ℝ)^n*(x+|x-u n|-|u n|)
noncomputable def corners (u : ℕ → ℝ) (x : ℝ) := ∑' n, hinge u n x
theorem hingeDiff (u : ℕ → ℝ) (n : ℕ) {x y : ℝ} (h : x ≤ y) :
    0 ≤ hinge u n y-hinge u n x ∧ hinge u n y-hinge u n x ≤ (1/2:ℝ)^n*(2*(y-x)) := by
  unfold hinge; rw [← mul_sub]
  have e := abs_abs_sub_abs_le_abs_sub (y-u n) (x-u n)
  rw [sub_sub_sub_cancel_right,abs_of_nonneg (sub_nonneg.mpr h)] at e
  exact ⟨mul_nonneg (by positivity) (by linarith [(abs_le.mp e).1]),
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp e).2]) (by positivity)⟩
theorem hingeSum (u : ℕ → ℝ) (x : ℝ) : Summable (fun n => hinge u n x) := by
  refine ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right
    (2*|x|)).of_norm_bounded ?_
  intro n
  rw [Real.norm_eq_abs]
  rcases le_total 0 x with h|h
  · have e := hingeDiff u n h
    rw [show hinge u n 0 = 0 by simp [hinge],sub_zero,sub_zero] at e
    rw [abs_of_nonneg e.1,abs_of_nonneg h]; exact e.2
  have e := hingeDiff u n h
  rw [show hinge u n 0 = 0 by simp [hinge],zero_sub,zero_sub] at e
  rw [abs_of_nonpos (neg_nonneg.mp e.1),abs_of_nonpos h]
  exact e.2

theorem theorem_P178L011 (u : ℕ → ℝ) : Continuous (corners u) ∧ StrictMono (corners u + id) ∧
    ∀ n, ¬ DifferentiableAt ℝ (corners u + id) (u n) := by
  have est (x y : ℝ) (h : x ≤ y) :
      0 ≤ corners u y-corners u x ∧ corners u y-corners u x ≤ 4*(y-x) := by
    unfold corners
    rw [← (hingeSum u y).tsum_sub (hingeSum u x)]
    have sm := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    refine ⟨tsum_nonneg fun n => (hingeDiff u n h).1,
      (((hingeSum u y).sub (hingeSum u x)).tsum_le_tsum (fun n => (hingeDiff u n h).2)
        (sm.mul_right (2*(y-x)))).trans_eq ?_⟩
    rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  refine ⟨?_,fun x y h => by simp only [Pi.add_apply,id_eq]; linarith [(est x y h.le).1],?_⟩
  · have l : LipschitzWith 4 (corners u) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [Real.dist_eq]
      norm_num
      rcases le_total y x with p|p
      · rw [abs_of_nonneg (est y x p).1,abs_of_nonneg (sub_nonneg.mpr p)]; exact (est y x p).2
      rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (est x y p).1,abs_of_nonneg (sub_nonneg.mpr p)]
      exact (est x y p).2
    exact l.continuous
  intro n h
  have hd : DifferentiableAt ℝ (corners u) (u n) := by simpa using h.sub differentiableAt_id
  let x := u n
  let r := (1/2:ℝ)^n
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨δ,hδ,k⟩ := linearError hd.hasDerivAt (half_pos hr)
  obtain ⟨t,ht,lt⟩ := exists_between hδ
  have l := k (x-t) (by change |x-t-x| < δ; simpa [abs_of_pos ht] using lt)
  have p := k (x+t) (by change |x+t-x| < δ; simpa [abs_of_pos ht] using lt)
  change |corners u (x-t)-corners u x-_*(x-t-x)| ≤ r/2*|x-t-x| at l
  change |corners u (x+t)-corners u x-_*(x+t-x)| ≤ r/2*|x+t-x| at p
  rw [show x-t-x = -t by ring,abs_neg,abs_of_pos ht] at l
  rw [add_sub_cancel_left,abs_of_pos ht] at p
  have low : 2*r*t ≤ corners u (x+t)+corners u (x-t)-2*corners u x := by
    unfold corners
    rw [← (hingeSum u _).tsum_add (hingeSum u _),← tsum_mul_left,
      ← ((hingeSum u _).add (hingeSum u _)).tsum_sub ((hingeSum u x).mul_left 2)]
    refine le_trans ?_ ((((hingeSum u _).add (hingeSum u _)).sub
      ((hingeSum u x).mul_left 2)).le_tsum n (fun m _ => ?_))
    · simp [hinge,x,r,abs_of_pos ht,show ∀ y : ℝ, y-t-y = -t by intro y; ring]; linarith
    have a := abs_add_le (x+t-u m) (x-t-u m)
    rw [show x+t-u m+(x-t-u m) = 2*(x-u m) by ring,abs_mul,abs_of_pos two_pos] at a
    unfold hinge
    rw [mul_left_comm (2:ℝ),← mul_add,← mul_sub]
    exact mul_nonneg (by positivity) (by linarith)
  nlinarith [(abs_le.mp l).2,(abs_le.mp p).2]
abbrev CountableCorners := @theorem_P178L011

end Abbott.UnderstandingAnalysis.Chapter05
