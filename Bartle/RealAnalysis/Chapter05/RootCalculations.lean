import Bartle.RealAnalysis.Chapter05.Bisection

namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set Real

/- The final bracket and strict monotonicity certify every midpoint comparison on the way. -/
def cut (c : ℝ) (P : ℝ × ℝ) :=
  if mid P = c then (c,c) else if mid P < c then (mid P,P.2) else (P.1,mid P)

theorem keepRight {a b c m : ℝ} (e : mid (a,b) = m) (h : m < c) :
    cut c (a,b) = (m,b) := by simp [cut,e,h,h.ne]
theorem keepLeft {a b c m : ℝ} (e : mid (a,b) = m) (h : c < m) :
    cut c (a,b) = (a,m) := by simp [cut,e,h.ne',h.not_gt]

theorem cuts {f : ℝ → ℝ} {a b c : ℝ} (p : StrictMonoOn f (Icc a b))
    (h : c ∈ Icc a b) (z : f c = 0) (n : ℕ) :
    (bisect f)^[n] (a,b) = (cut c)^[n] (a,b) ∧
      (cut c)^[n] (a,b) ∈ Icc a c ×ˢ Icc c b := by
  induction n with
  | zero => exact ⟨rfl,⟨le_rfl,h.1⟩,⟨h.2,le_rfl⟩⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih.1]
    generalize (cut c)^[n] (a,b) = P at *
    have l := ih.2.1
    have r := ih.2.2
    have m : mid P ∈ Icc a b := by
      unfold mid; constructor <;> linarith [l.1,l.2,r.1,r.2]
    have e : f (mid P) = 0 ↔ mid P = c := by rw [← z]; exact p.injOn.eq_iff m h
    have d : f (mid P) < 0 ↔ mid P < c := by rw [← z]; exact p.lt_iff_lt m h
    simp only [bisect,cut,e,d,mem_prod,mem_Icc]
    split_ifs <;> simp_all [mem_Icc] <;> grind

theorem hint_5_3_7 : 0.7390 < cos 0.7390 ∧ cos 0.7391 < 0.7391 := by
  have s : 1.414213 < √2 ∧ √2 < 1.414214 := by
    constructor <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg (2:ℝ)]
  have H (x t : ℝ) (ht : |t| ≤ 1) (e : |π/4-t-x| ≤ 0.000001) :
      |cos x-√2/2*(cos t+sin t)| ≤ 0.000001 := by
    rw [mul_add,← cos_pi_div_four,show cos (π/4)*sin t = sin (π/4)*sin t by rw [cos_pi_div_four,sin_pi_div_four],
      ← cos_sub,abs_sub_comm]
    exact (abs_cos_sub_cos_le _ _).trans e
  constructor
  · have h := abs_le.mp (H 0.739 0.046398 (by norm_num)
      (abs_le.mpr (by constructor <;> linarith [pi_gt_d6,pi_lt_d6])))
    have C := abs_le.mp (cos_bound (by norm_num : |(0.046398:ℝ)| ≤ 1))
    have S := abs_le.mp (sin_bound (by norm_num : |(0.046398:ℝ)| ≤ 1))
    norm_num at C S
    nlinarith [mul_le_mul_of_nonneg_left (show 1.04530 ≤ cos 0.046398+sin 0.046398 by linarith)
      (sqrt_nonneg (2:ℝ)),s.1]
  · have h := abs_le.mp (H 0.7391 0.046298 (by norm_num)
      (abs_le.mpr (by constructor <;> linarith [pi_gt_d6,pi_lt_d6])))
    have C := abs_le.mp (cos_bound (by norm_num : |(0.046298:ℝ)| ≤ 1))
    have S := abs_le.mp (sin_bound (by norm_num : |(0.046298:ℝ)| ≤ 1))
    norm_num at C S
    nlinarith [mul_le_mul_of_nonneg_left (show cos 0.046298+sin 0.046298 ≤ 1.045211 by linarith)
      (sqrt_nonneg (2:ℝ)),s.2]

theorem exercise_5_3_7 : ∃ c ∈ Icc (0:ℝ) (π/2), c = cos c ∧ c ∈ Ioo (0.739:ℝ) 0.7391 ∧
    (bisect (fun x => x-cos x))^[9] (0,1) = (0.73828125,0.740234375) ∧
    |c-0.7392578125| < 0.001 := by
  let f x := x-cos x
  obtain ⟨c,hc,e⟩ := theorem_5_3_5 (f := f) (by norm_num : (0.739:ℝ) ≤ 0.7391)
    (by unfold f; fun_prop) (Or.inl ⟨sub_neg.mpr (by rw [show (0.739:ℝ) = 0.7390 by norm_num]; exact hint_5_3_7.1),sub_pos.mpr hint_5_3_7.2⟩)
  have m : StrictMonoOn f (Icc 0 1) := by
    intro x hx y hy l
    exact sub_lt_sub l (strictAntiOn_cos ⟨hx.1,by linarith [hx.2,pi_gt_three]⟩
      ⟨hy.1,by linarith [hy.2,pi_gt_three]⟩ l)
  have l := hc.1
  have r := hc.2
  refine ⟨c,⟨by linarith,by linarith [pi_gt_three]⟩,sub_eq_zero.mp e,hc,?_,
    abs_lt.mpr (by constructor <;> linarith)⟩
  rw [(cuts m ⟨by linarith,by linarith⟩ e 9).1]
  have A : cut c (0,1) = (0.5,1) := keepRight (by norm_num [mid]) (by linarith)
  have B : cut c (0.5,1) = (0.5,0.75) := keepLeft (by norm_num [mid]) (by linarith)
  have C : cut c (0.5,0.75) = (0.625,0.75) := keepRight (by norm_num [mid]) (by linarith)
  have D : cut c (0.625,0.75) = (0.6875,0.75) := keepRight (by norm_num [mid]) (by linarith)
  have E : cut c (0.6875,0.75) = (0.71875,0.75) := keepRight (by norm_num [mid]) (by linarith)
  have F : cut c (0.71875,0.75) = (0.734375,0.75) := keepRight (by norm_num [mid]) (by linarith)
  have G : cut c (0.734375,0.75) = (0.734375,0.7421875) := keepLeft (by norm_num [mid]) (by linarith)
  have H : cut c (0.734375,0.7421875) = (0.73828125,0.7421875) := keepRight (by norm_num [mid]) (by linarith)
  have I : cut c (0.73828125,0.7421875) = (0.73828125,0.740234375) := keepLeft (by norm_num [mid]) (by linarith)
  simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,A,B,C,D,E,F,G,H] using I

abbrev logRoot (x : ℝ) := 2*log x+√x-2
theorem logIncrease : StrictMonoOn logRoot (Icc 1 2) := by
  intro x hx y hy l
  unfold logRoot
  linarith [log_lt_log (zero_lt_one.trans_le hx.1) l,sqrt_le_sqrt l.le]

theorem hint_5_3_8_counterexample : ∀ x ∈ Icc (1.4687:ℝ) 1.4765, logRoot x < 0 := by
  have h := abs_le.mp (exp_bound (by norm_num : |(0.391:ℝ)| ≤ 1) (by decide : 0 < 7))
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have r : log 1.4765625 < 0.391 := (log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)
  have g : logRoot 1.4765625 < 0 := by
    unfold logRoot
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 1.4765625)]
  intro x hx
  exact (logIncrease ⟨by linarith [hx.1],by linarith [hx.2]⟩ (by norm_num)
    (by linarith [hx.2] : x < 1.4765625)).trans g
theorem hint_5_3_8_corrected : logRoot 1.4765625 < 0 ∧ 0 < logRoot 1.484375 := by
  have h := abs_le.mp (exp_bound (by norm_num : |(0.391:ℝ)| ≤ 1) (by decide : 0 < 7))
  have k := abs_le.mp (exp_bound (by norm_num : |(0.392:ℝ)| ≤ 1) (by decide : 0 < 7))
  norm_num [Finset.sum_range_succ,Nat.factorial] at h k
  have r : log 1.4765625 < 0.391 := (log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)
  have s : 0.392 < log 1.484375 := (lt_log_iff_exp_lt (by norm_num)).mpr (by linarith)
  unfold logRoot
  constructor
  · nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 1.4765625)]
  · nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 1.484375),sqrt_nonneg (1.484375:ℝ)]

theorem exercise_5_3_8 : ∃ c ∈ Icc (1:ℝ) 2, logRoot c = 0 ∧
    (bisect logRoot)^[7] (1,2) = (1.4765625,1.484375) ∧ |c-1.48046875| < 0.01 := by
  obtain ⟨c,hc,e⟩ := theorem_5_3_5 (f := logRoot) (by norm_num)
    (by
      unfold logRoot
      refine (continuousOn_const.mul (continuousOn_id.log ?_) |>.add continuous_sqrt.continuousOn).sub continuousOn_const
      intro x hx; exact ne_of_gt (by linarith [hx.1] : 0 < x)) (Or.inl hint_5_3_8_corrected)
  have l := hc.1
  have r := hc.2
  have i : c ∈ Icc (1:ℝ) 2 := ⟨by linarith,by linarith⟩
  refine ⟨c,i,e,?_,abs_lt.mpr (by constructor <;> linarith)⟩
  rw [(cuts logIncrease i e 7).1]
  have A : cut c (1,2) = (1,1.5) := keepLeft (by norm_num [mid]) (by linarith)
  have B : cut c (1,1.5) = (1.25,1.5) := keepRight (by norm_num [mid]) (by linarith)
  have C : cut c (1.25,1.5) = (1.375,1.5) := keepRight (by norm_num [mid]) (by linarith)
  have D : cut c (1.375,1.5) = (1.4375,1.5) := keepRight (by norm_num [mid]) (by linarith)
  have E : cut c (1.4375,1.5) = (1.46875,1.5) := keepRight (by norm_num [mid]) (by linarith)
  have F : cut c (1.46875,1.5) = (1.46875,1.484375) := keepLeft (by norm_num [mid]) (by linarith)
  have G : cut c (1.46875,1.484375) = (1.4765625,1.484375) := keepRight (by norm_num [mid]) l
  simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,A,B,C,D,E,F] using G

abbrev fiveRoots (x : ℝ) := (x-1)*(x-2)*(x-3)*(x-4)*(x-5)
theorem onlyRoot {f : ℝ → ℝ} {a b c : ℝ} (l : a < c) (r : c < b)
    (h : ∀ x ∈ Icc a b, f x = 0 ↔ x = c) (t : ContinuousOn f (Icc a b))
    (s : f a < 0) (z : 0 < f b) (n : ℕ) :
    let P := (bisect f)^[n] (a,b)
    c ∈ Icc P.1 P.2 ∧ ∀ x ∈ Icc P.1 P.2, f x = 0 → x = c := by
  suffices H : ∀ m, let P := (bisect f)^[m] (a,b)
      a ≤ P.1 ∧ P.1 ≤ c ∧ c ≤ P.2 ∧ P.2 ≤ b by
    obtain ⟨u,v,w,y⟩ := H n
    exact ⟨⟨v,w⟩,fun x hx => (h x ⟨u.trans hx.1,hx.2.trans y⟩).mp⟩
  intro m
  induction m with
  | zero => exact ⟨le_rfl,l.le,r.le,le_rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    generalize (bisect f)^[m] (a,b) = P at *
    obtain ⟨u,v,w,y⟩ := ih
    have q : mid P ∈ Icc a b := by unfold mid; constructor <;> linarith
    simp only [bisect]
    split
    · have E := (h _ q).mp ‹f (mid P) = 0›; grind
    · split
      · obtain ⟨x,hx,e⟩ := theorem_5_3_5 q.2 (t.mono (Icc_subset_Icc q.1 le_rfl))
          (Or.inl ⟨‹f (mid P) < 0›,z⟩)
        have E := (h x ⟨q.1.trans hx.1.le,hx.2.le⟩).mp e; grind
      · have k : 0 < f (mid P) := by grind
        obtain ⟨x,hx,e⟩ := theorem_5_3_5 q.1 (t.mono (Icc_subset_Icc le_rfl q.2))
          (Or.inl ⟨s,k⟩)
        have E := (h x ⟨hx.1.le,hx.2.le.trans q.2⟩).mp e; grind

theorem exercise_5_3_9_a :
    (∀ x, fiveRoots x = 0 ↔ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) ∧
    (bisect fiveRoots)^[2] (0,7) = (0,1.75) ∧
    ∀ n : ℕ, let P := (bisect fiveRoots)^[n+2] (0,7)
             (1:ℝ) ∈ Icc P.1 P.2 ∧ ∀ x ∈ Icc P.1 P.2, fiveRoots x = 0 → x = 1 := by
  have e : (bisect fiveRoots)^[2] (0,7) = (0,1.75) := by norm_num [Function.iterate_succ_apply',bisect,mid,fiveRoots]
  refine ⟨fun x => by simp [fiveRoots,sub_eq_zero,or_assoc],e,fun n => ?_⟩
  rw [Function.iterate_add_apply,e]
  exact onlyRoot (by norm_num) (by norm_num) (by intro x hx; norm_num at hx; simp [fiveRoots,sub_eq_zero]; grind)
    (by unfold fiveRoots; fun_prop) (by norm_num [fiveRoots]) (by norm_num [fiveRoots]) n
theorem exercise_5_3_9_b :
    let g x := fiveRoots (x-1)
    (∀ x, g x = 0 ↔ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6) ∧
    (bisect g)^[2] (0,7) = (5.25,7) ∧
    ∀ n : ℕ, let P := (bisect g)^[n+2] (0,7)
             (6:ℝ) ∈ Icc P.1 P.2 ∧ ∀ x ∈ Icc P.1 P.2, g x = 0 → x = 6 := by
  let g x := fiveRoots (x-1)
  have e : (bisect g)^[2] (0,7) = (5.25,7) := by norm_num [Function.iterate_succ_apply',bisect,mid,g,fiveRoots]
  refine ⟨fun x => by simp [g,fiveRoots]; grind,e,fun n => ?_⟩
  rw [Function.iterate_add_apply,e]
  exact onlyRoot (by norm_num) (by norm_num) (by intro x hx; norm_num at hx; simp [g,fiveRoots]; grind)
    (by dsimp only [g,fiveRoots]; fun_prop) (by norm_num [g,fiveRoots]) (by norm_num [g,fiveRoots]) n

abbrev CosineBracket := @hint_5_3_7
abbrev CosineBisection := @exercise_5_3_7
abbrev LogRootObstruction := @hint_5_3_8_counterexample
abbrev LogRootRepair := @hint_5_3_8_corrected
abbrev LogBisection := @exercise_5_3_8
abbrev FirstQuintic := @exercise_5_3_9_a
abbrev SecondQuintic := @exercise_5_3_9_b

end
end Bartle.RealAnalysis.Chapter05
