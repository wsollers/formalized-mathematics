import Bartle.RealAnalysis.Chapter03.CauchyExercises

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Set Topology
variable {x : SeqR}

theorem reciprocalStep {a b : ℝ} (p : 2 ≤ a) (q : 2 ≤ b) :
    |1/a-1/b| ≤ 1/4*|a-b| := by
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  rw [show 1/a-1/b = (b-a)/(a*b) by field_simp,abs_div,abs_of_pos (mul_pos ha hb),abs_sub_comm]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (show 4 ≤ a*b by nlinarith) (abs_nonneg (a-b))]

-- 98:63-64 InverseTranslate
theorem exercise_3_5_12 (p : 0 < x 1) (s : ∀ n ≥ 1, x (n+1) = (2+x n)⁻¹) :
    definition_3_5_7 x (1/4) ∧ Lim x (Real.sqrt 2-1) := by
  have h := preserve (x := x) (P := fun a => 0 < a) p (by intro n hn t; rw [s n hn]; positivity)
  have c : definition_3_5_7 x (1/4) := by
    refine ⟨by norm_num,by norm_num,fun n hn => ?_⟩
    have g := reciprocalStep (show 2 ≤ 2+x (n+1) by linarith [h (n+1) (by omega)])
      (show 2 ≤ 2+x n by linarith [h n hn])
    rw [add_sub_add_left_eq_sub,one_div,one_div] at g
    calc
      _ = |(2+x (n+1))⁻¹-(2+x n)⁻¹| := by rw [s (n+1) (by omega),s n hn]
      _ ≤ _ := g
  obtain ⟨l,t⟩ := (theorem_3_5_8 c).2
  have a : 0 ≤ l := ge_of_tendsto t (eventually_atTop.mpr ⟨1,fun n hn => (h n hn).le⟩)
  have g := fixed (f := fun a => (2+a)⁻¹) s t ((t.const_add 2).inv₀ (by positivity))
  field_simp at g
  have e : l+1 = Real.sqrt 2 := ((Real.sqrt_eq_iff_mul_self_eq_of_pos
    (by positivity : 0 < l+1)).mpr (by nlinarith)).symm
  exact ⟨c,by rwa [← e,add_sub_cancel_right]⟩
-- 98:65-69 TranslateInverse
theorem exercise_3_5_13 (e : x 1 = 2) (s : ∀ n ≥ 1, x (n+1) = 2+1/x n) :
    definition_3_5_7 x (1/4) ∧ Lim x (1+Real.sqrt 2) := by
  have p := preserve (x := x) (P := fun a => 2 ≤ a) e.ge (by
    intro n hn t; have : 0 < x n := by linarith
    rw [s n hn]; exact le_add_of_nonneg_right (by positivity))
  have c : definition_3_5_7 x (1/4) := by
    refine ⟨by norm_num,by norm_num,fun n hn => ?_⟩
    calc
      _ = |1/x (n+1)-1/x n| := by rw [s (n+1) (by omega),s n hn]; congr 1; ring
      _ ≤ _ := reciprocalStep (p _ (by omega)) (p _ hn)
  obtain ⟨l,t⟩ := (theorem_3_5_8 c).2
  exact ⟨c,by rwa [← p083_l03 e s t]⟩

def cubic (q c a : ℝ) := orbit (fun x => (x^3+c)/q) a

theorem cubicLimit {q c a : ℝ} (hq : 3 < q) (hc : 0 < c) (e : c+1 < q) (p : a ∈ Ioo (0:ℝ) 1) :
    (∀ n ≥ 1, cubic q c a n ∈ Ioo (0:ℝ) 1) ∧ definition_3_5_7 (cubic q c a) (3/q) ∧
    ∃ r ∈ Ioo (0:ℝ) 1, Lim (cubic q c a) r ∧ r^3-q*r+c = 0 := by
  let u := cubic q c a
  have z : 0 < q := by linarith
  have s (n) (hn : 1 ≤ n) : u (n+1) = (u n^3+c)/q := orbitStep _ _ hn
  have k {b : ℝ} (h : b ∈ Icc (0:ℝ) 1) : (b^3+c)/q ∈ Ioo (0:ℝ) 1 := by
    rcases h with ⟨w,v⟩
    exact ⟨by positivity,(div_lt_iff₀ z).mpr (by linarith [pow_le_one₀ (n := 3) w v])⟩
  have t := preserve (x := u) (P := fun y => y ∈ Ioo (0:ℝ) 1) p
    (by intro n hn w; rw [s n hn]; exact k ⟨w.1.le,w.2.le⟩)
  have h : definition_3_5_7 u (3/q) := by
    refine ⟨by positivity,(div_lt_iff₀ z).mpr (by linarith),fun n hn => ?_⟩
    obtain ⟨i,j⟩ := t n hn
    obtain ⟨l,m⟩ := t (n+1) (by omega)
    have b : u (n+1)^2+u (n+1)*u n+u n^2 ≤ 3 := by nlinarith
    have f : u (n+2)-u (n+1) = (u (n+1)^2+u (n+1)*u n+u n^2)/q*(u (n+1)-u n) := by
      rw [s (n+1) (by omega),s n hn]; ring
    rw [f,abs_mul,abs_of_pos (by positivity : 0 < (u (n+1)^2+u (n+1)*u n+u n^2)/q)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right b z.le) (abs_nonneg _)
  obtain ⟨r,l⟩ := (theorem_3_5_8 h).2
  have w : r ∈ Icc (0:ℝ) 1 := isClosed_Icc.mem_of_tendsto l
    (eventually_atTop.mpr ⟨1,fun n hn => ⟨(t n hn).1.le,(t n hn).2.le⟩⟩)
  have f := fixed (f := fun y => (y^3+c)/q) s l (((l.pow 3).add_const c).div_const q)
  exact ⟨t,h,r,by rw [f]; exact k w,l,by linarith [(eq_div_iff z.ne').mp f]⟩

-- 97:32-53 FirstCubicRoot
theorem example_3_5_10 {a : ℝ} (p : a ∈ Ioo (0:ℝ) 1) :
    (∀ n ≥ 1, cubic 7 2 a n ∈ Ioo (0:ℝ) 1) ∧ definition_3_5_7 (cubic 7 2 a) (3/7) ∧
    ∃ r ∈ Ioo (0:ℝ) 1, Lim (cubic 7 2 a) r ∧ r^3-7*r+2 = 0 :=
  cubicLimit (by norm_num) (by norm_num) (by norm_num) p

abbrev firstCubic := cubic 7 2 (1/2)
-- 97:53-60 FirstCubicDecimals
theorem p097_l53 : |firstCubic 2-0.303571429| < 5/10^10 ∧ |firstCubic 3-0.289710830| < 5/10^10 ∧
    |firstCubic 4-0.289188016| < 5/10^10 ∧ |firstCubic 5-0.289169244| < 5/10^10 ∧
    |firstCubic 6-0.289168571| < 5/10^10 ∧ |firstCubic 2-firstCubic 1| < 0.2 := by
  norm_num [firstCubic,cubic,orbit,Function.iterate_succ_apply']
-- 97:60-64 CubicInitialBound
theorem p097_l60 {r : ℝ} (t : Lim firstCubic r) (n : ℕ) (hn : 2 ≤ n) :
    |r-firstCubic n| < 3^(n-1)/(7^(n-2)*20) ∧ |r-firstCubic 6| < 0.0051 := by
  have h := (example_3_5_10 (a := 1/2) (by norm_num)).2.1
  have g (m) (hm : 2 ≤ m) : |r-firstCubic m| < 3^(m-1)/(7^(m-2)*20) := by
    refine (corollary_3_5_9_i h t m (by omega)).trans_lt ?_
    apply (mul_lt_mul_of_pos_left p097_l53.2.2.2.2.2 (by norm_num <;> positivity)).trans_eq
    rw [div_pow,show m-1 = m-2+1 by omega,pow_succ (7:ℝ)]
    ring
  exact ⟨g _ hn,(g 6 (by decide)).trans (by norm_num)⟩
-- 97:65-66 SixthStepObstruction
theorem p097_l65_counterexample : 0.0000005 < |firstCubic 6-firstCubic 5| ∧
    0.0000004 < 3/4*|firstCubic 6-firstCubic 5| := by
  norm_num [firstCubic,cubic,orbit,Function.iterate_succ_apply']
-- 97:65-67 SixthStepCorrection
theorem p097_l65_corrected {r : ℝ} (t : Lim firstCubic r) :
    |r-firstCubic 6| < 0.00000051 ∧ |r-0.28917| < 0.000005 := by
  have h := corollary_3_5_9_ii (example_3_5_10 (a := 1/2) (by norm_num)).2.1 t 6 (by decide)
  have b : |r-firstCubic 6| < 0.00000051 := h.trans_lt (by
    norm_num [firstCubic,cubic,orbit,Function.iterate_succ_apply'])
  exact ⟨b,abs_lt.mpr (by constructor <;> linarith [abs_lt.mp b,abs_lt.mp p097_l53.2.2.2.2.1])⟩

-- 97:66-67 SharperSixthError
theorem p097_l67 {r : ℝ} (t : Lim firstCubic r) : |r-firstCubic 6| < 0.0000004 := by
  have g := corollary_3_5_9_ii (example_3_5_10 (a := 1/2) (by norm_num)).2.1 t 7 (by decide)
  refine (abs_sub_le r (firstCubic 7) (firstCubic 6)).trans_lt ?_
  refine (add_le_add g (le_refl |firstCubic 7-firstCubic 6|)).trans_lt ?_
  norm_num [firstCubic,cubic,orbit,Function.iterate_succ_apply']

-- 98:70-71 SecondCubicRoot
theorem exercise_3_5_14 : definition_3_5_7 (cubic 5 1 (1/5)) (3/5) ∧
    ∃ r ∈ Ioo (0:ℝ) 1, r^3-5*r+1 = 0 ∧ Lim (cubic 5 1 (1/5)) r ∧
      |r-cubic 5 1 (1/5) 5| < 1/10^4 ∧ |r-0.20164| < 0.000005 := by
  obtain ⟨_,h,r,p,t,e⟩ := cubicLimit (q := 5) (c := 1) (a := 1/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have g := corollary_3_5_9_ii h t 5 (by decide)
  have b : |r-cubic 5 1 (1/5) 5| < 0.000001 := g.trans_lt
    (by norm_num [cubic,orbit,Function.iterate_succ_apply'])
  have w : |cubic 5 1 (1/5) 5-0.20164| < 0.000001 := by
    norm_num [cubic,orbit,Function.iterate_succ_apply']
  exact ⟨h,r,p,e,t,b.trans (by norm_num),abs_lt.mpr (by constructor <;> linarith [abs_lt.mp b,abs_lt.mp w])⟩

abbrev InverseTranslate := @exercise_3_5_12
abbrev TranslateInverse := @exercise_3_5_13
abbrev FirstCubicRoot := @example_3_5_10
abbrev FirstCubicDecimals := @p097_l53
abbrev CubicInitialBound := @p097_l60
abbrev SixthStepObstruction := @p097_l65_counterexample
abbrev SixthStepCorrection := @p097_l65_corrected
abbrev SharperSixthError := @p097_l67
abbrev SecondCubicRoot := @exercise_3_5_14

end
end Bartle.RealAnalysis.Chapter03
