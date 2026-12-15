import Bridger.RealAnalysisConstructive.Chapter07.Algebra

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Set Filter Topology Real Chapter03
open scoped Classical
variable {u : FS} {S : Set ℝ} {x : ℝ}

lemma alternatingU (d : ∀ n x, x ∈ S → u (n+1) x ≤ u n x) (l : U u (fun _ => 0) S) :
    US (fun n x => u n x*(-1)^n) S := by
  apply theorem_7_1_21 (B := 1) _ l d
  intro x _ i
  rcases Nat.even_or_odd (i+1) with ⟨m,h⟩|⟨m,h⟩
  · rw [h,← two_mul,(p130_l36.1 m).1]; norm_num
  · rw [h,(p130_l36.1 m).2]; norm_num

def mix (n : ℕ) (x : ℝ) := (x^2+((n:ℝ)+1))/((n:ℝ)+1)^2

theorem exercise_7_1_12 :
    US (fun n x => mix n x*(-1)^n) (Icc 0 1) ∧
    ∀ x ∈ Icc (0:ℝ) 1, ¬Absolute (fun n => mix n x*(-1)^n) := by
  have E (n x) : mix n x = x^2*(harm n)^2+harm n := by unfold mix harm; field_simp <;> ring
  have p (n) : 0 < harm n := by unfold harm; positivity
  constructor
  · apply alternatingU
    · intro n x _; rw [E,E]; have := p (n+1); gcongr <;> apply harmAnti <;> omega
    apply envelope (show Lim (fun n => (harm n)^2+harm n) 0 by
      simpa using (p133_l119.1.pow 2).add p133_l119.1)
    refine Eventually.of_forall fun n x i => ?_
    have := p n; have := i.1
    rw [E,sub_zero,abs_of_nonneg (by positivity : 0 ≤ x^2*harm n^2+harm n)]
    exact add_le_add_left (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ i.1 i.2)) _
  intro x _ h
  apply p133_l119.2
  refine theorem_3_3_17_1 (Eventually.of_forall fun n => ?_) h
  rw [abs_of_pos (p _),abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,E]
  exact le_trans (le_add_of_nonneg_left (by positivity)) (le_abs_self _)

def flag (n : ℕ) (x : ℝ) : ℝ := if ∃ z : ℤ, z = (n.factorial:ℝ)*x then 1 else 0

-- Classical comparison: the flag is not a decision algorithm for real inputs.
theorem exercise_7_1_13_inner (n : ℕ) (x : ℝ) :
    Lim (fun k => cos ((n.factorial:ℝ)*π*x)^(2*k)) (flag n x) := by
  let y := (n.factorial:ℝ)*π*x
  have e : sin y = 0 ↔ ∃ z : ℤ, z = (n.factorial:ℝ)*x := by
    rw [sin_eq_zero_iff]; unfold y; rw [mul_right_comm]
    simp [mul_left_inj' pi_ne_zero]
  have q := sin_sq_add_cos_sq y
  unfold flag; split
  · rename_i h; rw [e.mpr h] at q
    simpa [pow_mul,show cos y^2 = 1 by linarith,y] using
      (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ)))
  rename_i h
  simp only [pow_mul]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (by
    nlinarith [sq_pos_of_ne_zero (mt e.mp h)])

theorem exercise_7_1_13 (x : ℝ) :
    Lim (fun n => flag n x) (if ∃ q : ℚ, (q:ℝ) = x then 1 else 0) := by
  apply tendsto_const_nhds.congr'
  split
  · rename_i h
    obtain ⟨q,rfl⟩ := h
    filter_upwards [eventually_ge_atTop q.den] with n i
    obtain ⟨m,l⟩ := Nat.dvd_factorial q.den_pos i
    apply Eq.symm; apply if_pos
    refine ⟨(m:ℤ)*q.num,?_⟩
    rw [l,Rat.cast_def]; push_cast
    have p := q.den_pos; field_simp
  rename_i h
  refine Eventually.of_forall fun n => Eq.symm (if_neg ?_)
  rintro ⟨z,k⟩
  apply h
  refine ⟨z/(n.factorial:ℚ),?_⟩
  push_cast; rw [k]; have := n.factorial_pos; field_simp

def logWeight (n : ℕ) (x : ℝ) := x^(n+1)*harm n

theorem exercise_7_1_14 : US (fun n x => logWeight n x*(-1)^n) (Icc 0 1) := by
  apply alternatingU
  · intro n x i
    exact mul_le_mul (pow_le_pow_of_le_one i.1 i.2 (by omega)) (harmAnti (Nat.le_succ n))
      (by unfold harm; positivity) (pow_nonneg i.1 _)
  apply envelope p133_l119.1
  refine Eventually.of_forall fun n x i => ?_
  have p : 0 < harm n := by unfold harm; positivity
  have q := i.1
  rw [logWeight,sub_zero,abs_of_nonneg (by positivity : 0 ≤ x^(n+1)*harm n)]
  exact mul_le_of_le_one_left p.le (pow_le_one₀ i.1 i.2)

theorem p248_l85 (i : x ∈ Ioc (-1:ℝ) 1) : Conv (fun n => logWeight n x*(-1)^n) := by
  rcases le_total 0 x with p|p
  · obtain ⟨f,t⟩ := exercise_7_1_14
    exact ⟨_,point t x ⟨p,i.2⟩⟩
  have q := abs_lt.mpr ⟨i.1,(by linarith : x < 1)⟩
  apply theorem_3_3_17_1 _ (show Conv (fun n => |x|^n) from
    ⟨_,ofSum (hasSum_geometric_of_lt_one (abs_nonneg _) q)⟩)
  refine Eventually.of_forall fun n => ?_
  simp only [logWeight,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one]
  exact (mul_le_of_le_one_right (by positivity) (by
    rw [abs_of_pos (by unfold harm; positivity : 0 < harm n),harm]
    exact (div_le_one (by positivity)).mpr (by simp))).trans
      (pow_le_pow_of_le_one (abs_nonneg _) q.le (by omega))

def p249_l03 (m : ℕ) (x : ℝ) := (∑ n ∈ Finset.range (m+1), geo n x)/(m+1:ℝ)

theorem exercise_7_1_15_b_end (h : |x| = 1) : ¬∃ y, Lim (fun n => geo n x) y := by
  rintro ⟨y,t⟩
  have w := (proposition_3_3_13 (s := (x^·)) ⟨y,ordered.mp t⟩).1.abs
  simp only [abs_pow,h,one_pow,abs_zero] at w
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds w)

theorem p249_l22_counterexample : p249_l03 2 (-1) ≠ 1/2 := by
  norm_num [p249_l03,geo,Finset.sum_range_succ]

lemma paritySum (n : ℕ) :
    (∑ j ∈ Finset.range (2*n), geo j (-1)) = (n:ℝ) ∧
    (∑ j ∈ Finset.range (2*n+1), geo j (-1)) = (n:ℝ)+1 := by
  have k (j) : geo j (-1) = pref (fun i => (-1)^i) (j+1) := rfl
  induction n with
  | zero => norm_num [geo]
  | succ n ih =>
    have t : (∑ j ∈ Finset.range (2*(n+1)), geo j (-1)) = (↑(n+1:ℕ):ℝ) := by
      rw [show 2*(n+1) = 2*n+1+1 by omega,Finset.sum_range_succ,ih.2,k,
        show 2*n+1+1 = 2*(n+1) by omega,(p130_l36.1 _).1]; simp
    exact ⟨t,by rw [Finset.sum_range_succ,t,k,(p130_l36.1 _).2]⟩

theorem p249_l22_corrected (n : ℕ) : p249_l03 (2*n+1) (-1) = 1/2 ∧
    p249_l03 (2*n) (-1) = (n+1:ℝ)/(2*n+1) := by
  unfold p249_l03
  rw [show 2*n+1+1 = 2*(n+1) by omega,(paritySum _).1,(paritySum _).2]
  push_cast; constructor <;> field_simp <;> ring

theorem exercise_7_1_15_b : PW p249_l03 pole (Ico (-1) 1) := by
  intro x i
  rcases i.1.eq_or_lt with z|p
  · subst x
    have h : Lim (fun n => p249_l03 n (-1)-1/2) 0 := by
      apply squeeze_zero _ _ p133_l119.1
      · intro n; rcases Nat.even_or_odd n with ⟨k,rfl⟩|⟨k,rfl⟩
        · rw [← two_mul,(p249_l22_corrected k).2]; field_simp; linarith
        rw [(p249_l22_corrected k).1]; simp
      intro n; rcases Nat.even_or_odd n with ⟨k,rfl⟩|⟨k,rfl⟩
      · rw [← two_mul,(p249_l22_corrected k).2,harm]; push_cast; field_simp; linarith
      rw [(p249_l22_corrected k).1,harm]; simp; positivity
    have t := h.add_const (1/2:ℝ)
    norm_num only [sub_add_cancel,zero_add] at t
    rw [show pole (-1) = 1/2 by norm_num [pole]]
    exact t
  simpa [p249_l03,div_eq_mul_inv,mul_comm] using
    (tendsto_add_atTop_iff_nat 1).mpr (example_7_1_5 x ⟨p,i.2⟩).cesaro

theorem exercise_7_1_15_c : ¬U p249_l03 pole (Ico (-1) 1) := by
  apply noPole _ (show Ioo (0:ℝ) 1 ⊆ Ico (-1) 1 from fun x i => ⟨by linarith [i.1],i.2⟩)
  refine fun n => ⟨n+1,fun x i => ?_⟩
  rw [p249_l03,div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _j ∈ Finset.range (n+1), (n+1:ℝ) := Finset.sum_le_sum fun j l =>
      (geoBound _ i).trans (by gcongr; exact Nat.le_of_lt_succ (Finset.mem_range.mp l))
    _ = _ := by simp <;> ring

abbrev MixedAlternation := @exercise_7_1_12
abbrev InnerFactorialLimit := @exercise_7_1_13_inner
abbrev RationalDetector := @exercise_7_1_13
abbrev AlternatingLogUniform := @exercise_7_1_14
abbrev LogPointwise := @p248_l85
abbrev CesaroGeometric := @p249_l03
abbrev BoundaryDivergence := @exercise_7_1_15_b_end
abbrev SecondAverage := @p249_l22_counterexample
abbrev CorrectParity := @p249_l22_corrected
abbrev CesaroAtMinusOne := @exercise_7_1_15_b
abbrev NoUniformCesaro := @exercise_7_1_15_c

end
end Bridger.RealAnalysisConstructive.Chapter07
