import Bartle.RealAnalysis.Chapter09.Weights
import Bartle.RealAnalysis.Chapter09.Shuffles

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
open Chapter03 Filter Topology Finset Real
variable {x : SeqR} {s M r : ℝ}

def correction (x : SeqR) : SeqR := fun i => ps x i/((i:ℝ)*(i+1))
theorem harmonicAbel (x : SeqR) (n) : ps (fun i => x i/i) n =
    ps x n/((n:ℝ)+1)+ps (correction x) n := by
  induction n with
  | zero => simp [ps,definition_3_7_1]
  | succ n ih =>
    rw [(p101_l26 _).2,ih,(p101_l26 (correction x)).2,correction,(p101_l26 x).2]
    push_cast; field_simp; ring

-- 278:50-52 HarmonicAbelValue
theorem exercise_9_3_10 (h : definition_3_2_1 (ps x)) :
    ∃ s, sumsTo (fun i => x i/i) s ∧ sumsTo (correction x) s := by
  have g : ordered (fun i => x i/i) := by
    convert theorem_9_3_4 (p081_l22 (by norm_num : (0:ℝ)<1/2) (by norm_num)).1 example_3_1_6_a h using 1
    ext; ring
  obtain ⟨a,t⟩ := g
  have l := t.sub (boundedNull tendsto_one_div_add_atTop_nhds_zero_nat h)
  rw [sub_zero] at l
  refine ⟨_,t,l.congr' ?_⟩
  filter_upwards with n; rw [harmonicAbel]; ring

-- 278:65-66 SublinearPartialSums
theorem exercise_9_3_14 (e : r < 1) (b : ∀ n ≥ 1, |ps x n| ≤ M*(n:ℝ)^r) :
    ordered (fun i => x i/i) := by
  have p : 0 ≤ M := by simpa using (abs_nonneg _).trans (b 1 le_rfl)
  have a : Absolute (correction x) := by
    apply theorem_3_7_7_a _ (scaleSeries M (example_3_7_6_d (p := 2-r) (by linarith)))
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine ⟨abs_nonneg _,?_⟩
    rw [correction,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)*(n+1)),pTerm,rpow_sub (by positivity),rpow_two]
    refine (div_le_div_of_nonneg_right (b n hn) (by positivity)).trans ?_
    field_simp; nlinarith [show 0 ≤ M*(n:ℝ)^r by positivity]
  have u : Lim (fun n => ps x n/((n:ℝ)+1)) 0 := by
    have t := ((tendsto_rpow_atTop (sub_pos.mpr e)).comp natTop).inv_tendsto_atTop.const_mul M
    rw [mul_zero] at t
    apply Metric.tendsto_nhds.mpr; intro ε he
    filter_upwards [eventually_ge_atTop 1,t.eventually (gt_mem_nhds he)] with n hn l
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
    refine (div_le_div_of_nonneg_right (b _ hn) (by positivity)).trans_lt (lt_of_le_of_lt ?_ l)
    change _ ≤ M*((n:ℝ)^(1-r))⁻¹
    simp only [Function.comp_apply,rpow_sub (by positivity : (0:ℝ)<n),rpow_one]
    field_simp; nlinarith [show 0 ≤ M*(n:ℝ)^r by positivity]
  obtain ⟨_,t⟩ := theorem_9_1_2 a
  exact ⟨_,(u.add t).congr' (.of_forall fun n => (harmonicAbel x n).symm)⟩

def runs (i : ℕ) := (-1:ℝ)^(stair i+1)
theorem triStep (k : ℕ) : triangle (k+1) = triangle k + k+1 := by
  unfold triangle
  rw [show (k+1)*(k+1+1) = k*(k+1)+2*(k+1) by ring,Nat.add_mul_div_left _ _ (by decide)]
  omega
theorem runSum (k j : ℕ) (h : j ≤ k+1) :
    ps runs (triangle k+j) = ps runs (triangle k)+j*(-1:ℝ)^k := by
  have g := (p081_l11 (by norm_num : (1:ℝ)<2)).2.2.1
  have e (i : ℕ) (hi : i ∈ range j) : stair (triangle k+i+1) = k+1 := by
    have a := mem_range.mp hi
    apply le_antisymm
    · apply (g _ _).mpr
      change _ ≤ triangle (k+1); rw [triStep]; omega
    · exact Nat.succ_le_of_lt (lt_of_not_ge fun l => by
        have : triangle k+i+1 ≤ triangle k := (g _ _).mp l
        omega)
  rw [← sub_eq_iff_eq_add',p103_l11]
  calc
    _ = ∑ _i ∈ range j, (-1:ℝ)^k := sum_congr rfl fun i hi => by simp [runs,e i hi,pow_succ]
    _ = _ := by simp
theorem boundary (k : ℕ) : ps runs (triangle (2*k)) = -(k:ℝ) ∧
    ps runs (triangle (2*k+1)) = k+1 := by
  have l (i) : ps runs (triangle (i+1)) = ps runs (triangle i)+((i:ℝ)+1)*(-1:ℝ)^i := by
    simpa [triStep,add_assoc] using runSum i (i+1) le_rfl
  have a (i : ℕ) : ps runs (triangle (2*i)) = -(i:ℝ) := by
    induction i with
    | zero => simp [triangle,ps,definition_3_7_1]
    | succ i ih =>
      rw [show 2*(i+1)=2*i+1+1 by omega,l,l,ih]
      simp [pow_mul,pow_succ]; ring
  exact ⟨a k,by rw [l,a]; simp [pow_mul]; ring⟩

-- 386:74-75 GrowingSignPrefixes
theorem hint_9_3_11 : ¬ definition_3_2_1 (ps runs) := by
  rintro ⟨M,p,h⟩
  obtain ⟨k,l⟩ := exists_nat_gt M
  have e : 0 < k := by exact_mod_cast p.trans l
  have w : 1 ≤ triangle (2*k) := by
    unfold triangle
    have : 2 ≤ 2*k*(2*k+1) := by nlinarith
    omega
  have t := h _ w
  rw [(boundary k).1,abs_neg,abs_of_nonneg (by positivity)] at t; linarith

-- 278:53-57 GrowingSignBlocks
theorem exercise_9_3_11 : ¬ definition_3_2_1 (ps runs) ∧ ordered (fun i => runs i/i) := by
  refine ⟨hint_9_3_11,exercise_9_3_14 (by norm_num : (1:ℝ)/2 < 1) (M := 5) ?_⟩
  intro n hn
  have g := (p081_l11 (by norm_num : (1:ℝ)<2)).2.2.1
  obtain ⟨k,hk⟩ : ∃ k, stair n = k+1 := Nat.exists_eq_succ_of_ne_zero (fun e => by
    have := (g n 0).mp e.le; omega)
  have u : triangle k < n := lt_of_not_ge fun l => by have := (g n k).mpr l; omega
  have v : n ≤ triangle k+k+1 := (triStep k) ▸ (g n (k+1)).mp hk.le
  have b : |ps runs (triangle k)| ≤ (k:ℝ) := by
    obtain ⟨i,e⟩ : ∃ i, k=2*i ∨ k=2*i+1 := ⟨k/2,by omega⟩
    rcases e with rfl|rfl
    · rw [(boundary i).1,abs_neg,abs_of_nonneg (by positivity)]; push_cast; linarith
    · rw [(boundary i).2,abs_of_nonneg (by positivity)]; push_cast; linarith
  have z : k*k ≤ 2*n := by
    unfold triangle at u
    have : k*k ≤ k*(k+1) := by nlinarith
    omega
  have w : (k:ℝ) ≤ 2*√(n:ℝ) := by
    have a : (k:ℝ)*k ≤ 2*n := by exact_mod_cast z
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) n),sqrt_nonneg n]
  have r := runSum k (n-triangle k) (by omega)
  rw [Nat.add_sub_of_le u.le] at r
  rw [r,← sqrt_eq_rpow]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n-triangle k))]
  have q : ((n-triangle k:ℕ):ℝ) ≤ k+1 := by exact_mod_cast (show n-triangle k ≤ k+1 by omega)
  linarith [show (1:ℝ) ≤ √(n:ℝ) by simpa using sqrt_le_sqrt (show (1:ℝ) ≤ n by exact_mod_cast hn)]

abbrev HarmonicAbelValue := @exercise_9_3_10
abbrev SublinearPartialSums := @exercise_9_3_14
abbrev GrowingSignPrefixes := @hint_9_3_11
abbrev GrowingSignBlocks := @exercise_9_3_11

end
end Bartle.RealAnalysis.Chapter09
