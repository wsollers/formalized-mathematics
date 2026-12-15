import Bartle.RealAnalysis.Chapter09.AbsoluteExercises

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
open Chapter03 Filter Topology Finset Real
variable {x y : SeqR} {r s a : ℝ} {K n : ℕ}
abbrev NZ (x : SeqR) := ∀ n ≥ 1, x n ≠ 0
def root (x : SeqR) (n : ℕ) := |x n| ^ (1/(n:ℝ))
def ratio (x : SeqR) (n : ℕ) := |x (n+1)/x n|
def raabe (x : SeqR) (n : ℕ) := (n:ℝ)*(1-ratio x n)

-- 269:29-43 AbsoluteLimitComparison
theorem theorem_9_2_1_a (u : NZ x) (v : NZ y) (h : Lim (fun n => |x n/y n|) r)
    (g : r ≠ 0) : Absolute x ↔ Absolute y :=
  theorem_3_7_8_a (fun n l => abs_pos.mpr (u n l)) (fun n l => abs_pos.mpr (v n l))
    (by simpa only [abs_div] using h) g
-- 269:45-47 ZeroAbsoluteComparison
theorem theorem_9_2_1_b (u : NZ x) (v : NZ y) (h : Lim (fun n => |x n/y n|) 0)
    (g : Absolute y) : Absolute x :=
  theorem_3_7_8_b (fun n l => abs_pos.mpr (u n l)) (fun n l => abs_pos.mpr (v n l))
    (by simpa only [abs_div] using h) g

theorem rootPow (x : SeqR) (n : ℕ) (hn : 1 ≤ n) : root x n ^ n = |x n| := by
  rw [root,one_div,rpow_inv_natCast_pow (abs_nonneg _) (by omega)]

-- 269:55-61 RootUpperTest
theorem theorem_9_2_2_a (hr : r < 1) (h : ∀ᶠ n in atTop, root x n ≤ r) : Absolute x := by
  obtain ⟨i,u⟩ := h.exists
  have p : 0 ≤ r := (rpow_nonneg (abs_nonneg _) _).trans u
  apply theorem_3_7_7_a _ (orderedOfSummable (summable_geometric_of_lt_one p hr))
  filter_upwards [h,eventually_ge_atTop 1] with n e hn
  exact ⟨abs_nonneg _,(rootPow x n hn).symm.le.trans (pow_le_pow_left₀
    (rpow_nonneg (abs_nonneg _) _) e _)⟩

-- 269:62-71 RootLowerTest
theorem theorem_9_2_2_b (h : ∀ᶠ n in atTop, 1 ≤ root x n) : divergent x := by
  intro t
  have g := (theorem_3_7_3 t).abs
  rw [abs_zero] at g
  obtain ⟨n,⟨a,b⟩,c⟩ := ((h.and (eventually_ge_atTop 1)).and (g.eventually (gt_mem_nhds one_pos))).exists
  exact c.not_ge ((one_le_pow₀ a).trans (rootPow x n b).le)

-- 270:3-12 RootLimitTest
theorem corollary_9_2_3 (h : Lim (root x) r) :
    (r < 1 → Absolute x) ∧ (1 < r → divergent x) := by
  constructor
  · intro e; obtain ⟨b,g,l⟩ := exists_between e
    exact theorem_9_2_2_a l ((h.eventually (gt_mem_nhds g)).mono fun _ t => t.le)
  · exact fun e => theorem_9_2_2_b ((h.eventually (lt_mem_nhds e)).mono fun _ t => t.le)

theorem ratio_le (u : NZ x) (hn : 1 ≤ n) : ratio x n ≤ r ↔ |x (n+1)| ≤ r*|x n| := by
  rw [ratio,abs_div,div_le_iff₀ (abs_pos.mpr (u _ hn))]

-- 270:19-35 RatioUpperTest
theorem theorem_9_2_4_a (u : NZ x) (_ : 0 < r) (hr : r < 1)
    (h : ∀ᶠ n in atTop, ratio x n ≤ r) : Absolute x := by
  apply absolute_iff.mpr
  apply summable_of_ratio_norm_eventually_le hr
  filter_upwards [h,eventually_ge_atTop 1] with n e hn
  simpa [Real.norm_eq_abs] using (ratio_le u hn).mp e

-- 270:36-60 RatioLowerTest
theorem theorem_9_2_4_b (u : NZ x) (h : ∀ᶠ n in atTop, 1 ≤ ratio x n) : divergent x := by
  obtain ⟨N,g⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 1))
  have m (i : ℕ) (hi : N ≤ i) : |x N| ≤ |x i| := by
    induction i,hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      have e := (g i hi).1
      rw [ratio,abs_div,le_div_iff₀ (abs_pos.mpr (u i (g i hi).2)),one_mul] at e
      exact ih.trans e
  intro t
  have a := (theorem_3_7_3 t).abs
  rw [abs_zero] at a
  exact (abs_pos.mpr (u N (g N le_rfl).2)).not_ge
    (ge_of_tendsto a ((eventually_ge_atTop N).mono m))

-- 270:64-85 RatioLimitTest
theorem corollary_9_2_5 (u : NZ x) (h : Lim (ratio x) r) :
    (r < 1 → Absolute x) ∧ (1 < r → divergent x) := by
  constructor
  · intro e; obtain ⟨b,g,l⟩ := exists_between e
    exact theorem_9_2_4_a u ((ge_of_tendsto h (.of_forall fun _ => abs_nonneg _)).trans_lt g)
      l ((h.eventually (gt_mem_nhds g)).mono fun _ t => t.le)
  · exact fun e => theorem_9_2_4_b u ((h.eventually (lt_mem_nhds e)).mono fun _ t => t.le)

def weight (x : SeqR) (n : ℕ) := (n:ℝ)*|x (n+1)|
-- 272:74-85 RaabeTelescope
theorem p272_l74 (u : NZ x) (hn : 1 ≤ n) (h : ∀ k ≥ n+1, ratio x k ≤ 1-a/k)
    (m : ℕ) : (a-1) * (ps (fun k => |x k|) (n+m) - ps (fun k => |x k|) n) ≤
      weight x n - weight x (n+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have t := (ratio_le u (by omega : 1 ≤ n+m+1)).mp (h _ (by omega))
    have e := mul_le_mul_of_nonneg_left t (show (0:ℝ) ≤ ↑(n+m+1) by positivity)
    rw [← mul_assoc,show (↑(n+m+1):ℝ)*(1-a/↑(n+m+1)) = ↑(n+m+1)-a by field_simp] at e
    rw [← Nat.add_assoc, (p101_l26 _).2 (n+m)]
    unfold weight at *
    push_cast at *
    linarith

-- 272:37-52 RaabeUpperTest
theorem theorem_9_2_8_a (u : NZ x) (p : 1 < a) (h : ∀ᶠ n in atTop, ratio x n ≤ 1-a/n) :
    Absolute x := by
  obtain ⟨N,g⟩ := eventually_atTop.mp h
  let k := N+1
  let y := fun n => |x n|
  apply upperConverges (fun _ _ => abs_nonneg _) (M := ps y k + weight x k / (a-1))
  intro n _
  rcases le_total n k with l|l
  · exact ((theorem_3_7_5 (x := y) (fun _ _ => abs_nonneg _)).1 l).trans
      (le_add_of_nonneg_right (by unfold weight; positivity))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  have e := p272_l74 u (Nat.succ_pos N) (fun i hi => g i (by omega)) m
  rw [← sub_le_iff_le_add',le_div_iff₀ (by linarith)]
  change (ps y (k+m) - ps y k) * _ ≤ _
  have b : 0 ≤ weight x (k+m) := by unfold weight; positivity
  unfold y k at *; linarith

-- 272:53-273:8 RaabeLowerTest
theorem theorem_9_2_8_b (u : NZ x) (p : a ≤ 1) (h : ∀ᶠ n in atTop, 1-a/n ≤ ratio x n) :
    ¬ Absolute x := by
  obtain ⟨N,g⟩ := eventually_atTop.mp h
  let k := N+1
  have c : 0 < weight x k := mul_pos (by unfold k; positivity) (abs_pos.mpr (u _ (by omega)))
  have m (i : ℕ) (hi : k ≤ i) : weight x k ≤ weight x i := by
    induction i,hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      have e := g (i+1) (by omega)
      rw [ratio,abs_div,le_div_iff₀ (abs_pos.mpr (u _ (by omega)))] at e
      have z := mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ ↑(i+1) by positivity)
      rw [← mul_assoc,show (↑(i+1):ℝ)*(1-a/↑(i+1)) = ↑(i+1)-a by field_simp] at z
      apply ih.trans; unfold weight; push_cast at *
      nlinarith [abs_nonneg (x (i+1))]
  intro t
  apply example_3_7_6_b.2
  apply theorem_3_7_7_a _ (orderedOfSummable (((summable_nat_add_iff 1).mpr
    (absolute_iff.mp t).abs).mul_left (weight x k)⁻¹))
  filter_upwards [eventually_ge_atTop k] with i hi
  have ip : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  refine ⟨by positivity,?_⟩
  rw [← div_eq_inv_mul,div_le_div_iff₀ ip c]
  simpa [weight,mul_comm] using m i hi

-- 273:13-30 RaabeLimitTest
theorem corollary_9_2_9 (u : NZ x) (t : Lim (raabe x) a) :
    (1 < a → Absolute x) ∧ (a < 1 → ¬ Absolute x) := by
  constructor
  · intro p; obtain ⟨b,e,g⟩ := exists_between p
    apply theorem_9_2_8_a u e
    filter_upwards [t.eventually (lt_mem_nhds g),eventually_ge_atTop 1] with n l hn
    unfold raabe at l
    rw [le_sub_comm,div_le_iff₀ (by positivity)]; linarith
  · intro p; apply theorem_9_2_8_b u (le_refl 1)
    filter_upwards [t.eventually (gt_mem_nhds p),eventually_ge_atTop 1] with n l hn
    unfold raabe at l
    rw [sub_le_comm,le_div_iff₀ (by positivity)]; linarith

theorem tailLimit (h : sumsTo x s) (n : ℕ) :
    Lim (fun k => ps x (n+k)-ps x n) (s-ps x n) :=
  (h.comp (show Tendsto (fun k : ℕ => n+k) atTop atTop from
    tendsto_atTop_mono (fun k => Nat.le_add_left k n) tendsto_id)).sub_const _

theorem tailAbs (x : SeqR) (n k : ℕ) :
    |ps x (n+k)-ps x n| ≤ ps (fun i => |x i|) (n+k)-ps (fun i => |x i|) n := by
  rw [p103_l11,p103_l11]; exact abs_sum_le_sum_abs _ _

-- 386:26-26 FiniteGeometricTail
theorem hint_9_2_9 {C : ℝ} (p : 0 < C) (g : 0 < r) (q : r < 1)
    (h : ∀ i : ℕ, |x (n+i+1)| ≤ C*r^i) (k : ℕ) :
    |ps x (n+k)-ps x n| < C/(1-r) := by
  refine (tailAbs x n k).trans_lt ?_
  rw [p103_l11]
  refine (sum_le_sum (fun i _ => h i)).trans_lt ?_
  rw [← mul_sum,lt_div_iff₀ (by linarith),mul_assoc]
  have e := geom_sum_mul r k
  nlinarith [congrArg (C * ·) e,show 0 < C*r^k by positivity]

-- 274:55-56 RootRemainder
theorem exercise_9_2_9 (p : 0 < r) (q : r < 1) (t : sumsTo x s) (l : 1 ≤ n)
    (h : ∀ i ≥ n, root x i ≤ r) : |s-ps x n| ≤ r^(n+1)/(1-r) := by
  apply le_of_tendsto (tailLimit t n).abs
  filter_upwards with k
  refine (hint_9_2_9 (by positivity) p q (fun i => ?_) k).le
  rw [← pow_add,show n+1+i=n+i+1 by omega,← rootPow _ _ (by omega)]
  exact pow_le_pow_left₀ (rpow_nonneg (abs_nonneg _) _) (h _ (by omega)) _

-- 274:58-58 RatioRemainder
theorem exercise_9_2_10 (u : NZ x) (p : 0 < r) (q : r < 1) (t : sumsTo x s) (l : 1 ≤ n)
    (h : ∀ i ≥ n, ratio x i ≤ r) : |s-ps x n| ≤ r*|x n|/(1-r) := by
  have e (i) : |x (n+i+1)| ≤ r*|x n| * r^i := by
    induction i with
    | zero => simpa using (ratio_le u l).mp (h _ le_rfl)
    | succ i ih =>
      refine ((ratio_le u (by omega)).mp (h _ (by omega))).trans ?_
      calc
        _ ≤ r * (r * |x n| * r^i) := mul_le_mul_of_nonneg_left ih p.le
        _ = _ := by ring
  exact le_of_tendsto (tailLimit t n).abs (.of_forall fun k =>
    (hint_9_2_9 (mul_pos p (abs_pos.mpr (u n l))) p q e k).le)

-- 274:59-59 RaabeRemainder
theorem exercise_9_2_11 (u : NZ x) (p : 1 < a) (t : sumsTo x s) (l : 1 ≤ n)
    (h : ∀ i ≥ n, ratio x i ≤ 1-a/i) : |s-ps x n| ≤ n*|x n|/(a-1) := by
  apply le_of_tendsto (tailLimit t n).abs
  filter_upwards with k
  refine (tailAbs x n k).trans ?_
  rw [le_div_iff₀ (by linarith)]
  have g := p272_l74 u l (fun i hi => h i (by omega)) k
  have e := (ratio_le u l).mp ((h n le_rfl).trans (sub_le_self _ (by positivity)))
  unfold weight at g
  nlinarith [show 0 ≤ ((n+k:ℕ):ℝ)*|x (n+k+1)| by positivity,Nat.cast_nonneg (α := ℝ) n]

abbrev AbsoluteLimitComparison := @theorem_9_2_1_a
abbrev ZeroAbsoluteComparison := @theorem_9_2_1_b
abbrev RootUpperTest := @theorem_9_2_2_a
abbrev RootLowerTest := @theorem_9_2_2_b
abbrev RootLimitTest := @corollary_9_2_3
abbrev RatioUpperTest := @theorem_9_2_4_a
abbrev RatioLowerTest := @theorem_9_2_4_b
abbrev RatioLimitTest := @corollary_9_2_5
abbrev RaabeTelescope := @p272_l74
abbrev RaabeUpperTest := @theorem_9_2_8_a
abbrev RaabeLowerTest := @theorem_9_2_8_b
abbrev RaabeLimitTest := @corollary_9_2_9
abbrev FiniteGeometricTail := @hint_9_2_9
abbrev RootRemainder := @exercise_9_2_9
abbrev RatioRemainder := @exercise_9_2_10
abbrev RaabeRemainder := @exercise_9_2_11

end
end Bartle.RealAnalysis.Chapter09
