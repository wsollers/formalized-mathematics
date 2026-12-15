import Bridger.RealAnalysisConstructive.Chapter04.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Bridger.RealAnalysisConstructive.Chapter04
noncomputable section
open Set Chapter01 Chapter02

variable {a b c d e : ℝ}

def cubeImage (I : Q) := box (I.fst^3) (I.snd^3)
  ((show Odd 3 by decide).strictMono_pow.monotone I.fst_le_snd)

theorem p156_l12 (a b : ℝ) : UC (fun x => x^3) (Icc a b) := by
  rw [show (fun x : ℝ => x^3) = (fun x => x^2*x) by funext x; ring]
  exact exercise_4_1_7_closed (squareUC a b) (example_4_1_10_id _)

theorem example_4_1_1 (X : Number) : good (cubeImage '' X.boxes) ∧
    ∀ J ∈ cubeImage '' X.boxes, brackets J (val X ^ 3) := by
  have m : Monotone (fun x : ℝ => x^3) := (show Odd 3 by decide).strictMono_pow.monotone
  have r : ∀ J ∈ cubeImage '' X.boxes, brackets J (val X ^ 3) := by
    rintro _ ⟨I,i,rfl⟩
    obtain ⟨u,v⟩ := inside i
    change ((I.fst^3:ℚ):ℝ) ≤ _ ∧ _ ≤ ((I.snd^3:ℚ):ℝ)
    push_cast; exact ⟨m u,m v⟩
  refine ⟨⟨?_,?_⟩,r⟩
  · intro q h
    obtain ⟨d,p,t⟩ := remark_4_1_5 (p156_l12 (val X-1) (val X+1))
      (show 0 < (q:ℝ) by exact_mod_cast h)
    obtain ⟨I,i,u⟩ := small X (lt_min one_pos p)
    obtain ⟨l,v⟩ := inside i
    obtain ⟨w,z⟩ := lt_min_iff.mp u
    have a : (I.fst:ℝ) ≤ I.snd := l.trans v
    have b := t I.snd ⟨by linarith,by linarith⟩ I.fst ⟨by linarith,by linarith⟩
      (by rwa [abs_of_nonneg (sub_nonneg.mpr a)])
    refine ⟨cubeImage I,⟨I,i,rfl⟩,?_⟩
    change I.snd^3-I.fst^3 < q
    exact_mod_cast (abs_lt.mp b).2
  · intro I i J j
    apply proposition_1_2_2.mpr
    exact ⟨by exact_mod_cast (r I i).1.trans (r J j).2,
      by exact_mod_cast (r J j).1.trans (r I i).2⟩

theorem p156_l11 (X : Number) :
    val (⟨_,(example_4_1_1 X).1⟩ : Number) = val X ^ 3 :=
  represented (example_4_1_1 X).2

theorem example_4_1_2_counterexample :
    intRoot (2^(2:ℤ)) 1 ≠ (intRoot 2 1)^(1:ℤ) := by norm_num [intRoot]

abbrev example_4_1_2_corrected := @lemma_2_3_4
abbrev p156_l18 := @p101_l22_witness
abbrev p156_l20_counterexample := @p087_l16_counterexample
abbrev p156_l20_corrected := @p100_l20
abbrev p156_l20_increasing := @p104_l41

theorem p156_l22 (a b : ℝ) :
    Lip (fun x => x^3) (Icc a b) (max |(0:ℝ)| |Chapter02.slope 3 (max |a| |b|)|) := by
  apply p157_l10
  intro x i y j o
  refine ⟨by rw [zero_mul]; exact sub_nonneg.mpr ((show Odd 3 by decide).strictMono_pow.monotone o),
    signedPowerUpper 3 ((abs_nonneg _).trans (le_max_left _ _)) ?_ o ?_⟩
  · linarith [neg_le_abs a,i.1,le_max_left |a| |b|]
  · exact j.2.trans ((le_abs_self _).trans (le_max_right _ _))

theorem exercise_4_1_6_log (p : 0 < c) : Lip Real.log (Ici c) (1/c) := by
  have aux (x : ℝ) (i : c ≤ x) (y : ℝ) (j : c ≤ y) :
      Real.log x-Real.log y ≤ 1/c*|x-y| := by
    have u := p.trans_le i
    have v := p.trans_le j
    rw [← Real.log_div u.ne' v.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos u v)).trans
    rw [show x/y-1 = (x-y)/y by field_simp <;> ring,one_div,inv_mul_eq_div]
    exact (div_le_div_of_nonneg_right (le_abs_self _) v.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) p j)
  intro x i y j
  have v := aux y j x i
  rw [abs_sub_comm] at v
  exact abs_le.mpr ⟨by linarith,aux x i y j⟩

theorem proposition_4_1_8_2_corrected (p : 0 < a) (k : a ≠ 1) (q : 0 < c) :
    UC (Real.logb a) (Ici c) := by
  unfold Real.logb
  simpa only [div_eq_mul_inv,mul_comm] using
    proposition_4_1_11_2 (exercise_4_1_4 (by positivity) (exercise_4_1_6_log q)) (Real.log a)⁻¹

theorem proposition_4_1_8_2_counterexample : ¬ ∃ x : ℝ, (1:ℝ)^x = 2 := by simp
abbrev exercise_4_1_6_exp := @proposition_4_1_8_1
abbrev exercise_4_1_6_base := @proposition_4_1_8_2_corrected

def logSample (k : ℕ) := Real.exp (-(k:ℝ))

theorem p157_l29 (k : ℕ) :
    logSample k = 1/(Real.exp 1)^k ∧
    logSample k-logSample (k+1) = (Real.exp 1-1)/(Real.exp 1)^(k+1) ∧
    Real.log (logSample k)-Real.log (logSample (k+1)) = 1 := by
  have t (n : ℕ) : logSample n = 1/(Real.exp 1)^n := by
    rw [logSample,Real.exp_neg,← Real.exp_nat_mul,mul_one,one_div]
  refine ⟨t k,?_,?_⟩
  · rw [t,t,pow_succ] <;> field_simp <;> ring
  · simp only [logSample,Real.log_exp,Nat.cast_add,Nat.cast_one]; ring

theorem p157_l26 {f : ℝ → ℝ} {S : Set ℝ} (p : 0 < e)
    (w : ∀ d > 0, ∃ x ∈ S, ∃ y ∈ S, |x-y| < d ∧ e ≤ |f x-f y|) : ¬ UC f S := by
  intro h
  obtain ⟨d,q,r⟩ := remark_4_1_5 h p
  obtain ⟨x,i,y,j,u,v⟩ := w d q
  exact v.not_gt (r x i y j u)

theorem p157_l27 {f : ℝ → ℝ} {S : Set ℝ} {u : ℕ → ℝ}
    (i : ∀ n, u n ∈ S) (h : Chapter03.Lim (fun n => |u n-u (n+1)|) 0)
    (v : ¬ Chapter03.Lim (fun n => |f (u n)-f (u (n+1))|) 0) : ¬ UC f S := by
  intro k
  apply v
  apply Metric.tendsto_nhds.mpr
  intro e q
  obtain ⟨d,p,r⟩ := remark_4_1_5 k q
  filter_upwards [Metric.tendsto_nhds.mp h d p] with n m
  rw [Real.dist_eq,sub_zero,abs_abs] at m ⊢
  exact r _ (i n) _ (i (n+1)) m

theorem example_4_1_9 {S : Set ℝ} {m : ℕ} (s : ∀ k ≥ m, logSample k ∈ S) :
    ¬ UC Real.log S := by
  apply p157_l26 one_pos
  intro d q
  obtain ⟨k,h⟩ := exists_nat_gt (1/d)
  have t (n : ℕ) (l : k ≤ n) : logSample n < d := by
    rw [logSample,Real.exp_neg,← one_div,div_lt_iff₀ (Real.exp_pos _),mul_comm]
    exact (div_lt_iff₀ q).mp (h.trans_le (by
      linarith [Real.add_one_le_exp (n:ℝ),show (k:ℝ) ≤ n by exact_mod_cast l]))
  let n := max m k
  have v : k ≤ n := le_max_right _ _
  refine ⟨_,s n (le_max_left _ _),_,s (n+1) (by unfold n; omega),?_,?_⟩
  · apply abs_lt.mpr
    constructor <;> linarith [t n v,t (n+1) (by omega),
      show 0 < logSample n from Real.exp_pos _,show 0 < logSample (n+1) from Real.exp_pos _]
  · rw [(p157_l29 n).2.2,abs_one]

theorem p157_l34 (p : 0 < c) : ¬ UC Real.log (Ioc 0 c) := by
  obtain ⟨m,h⟩ := exists_nat_gt (1/c)
  apply example_4_1_9 (m := m)
  intro k l
  refine ⟨Real.exp_pos _,?_⟩
  rw [logSample,Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact ((div_lt_iff₀ p).mp (h.trans_le (by
    linarith [Real.add_one_le_exp (k:ℝ),show (m:ℝ) ≤ k by exact_mod_cast l]))).le

theorem p160_l52 : UC Real.sin univ ∧ Bdd Real.sin univ ∧ UC (fun x => x) univ ∧
    ¬ UC (fun x => x*Real.sin x) univ := by
  refine ⟨exercise_4_1_4 one_pos (fun x _ y _ => by simpa using Real.abs_sin_sub_sin_le x y),
    ⟨2,fun x _ => by linarith [Real.abs_sin_le_one x]⟩,example_4_1_10_id _,p157_l26 one_pos ?_⟩
  intro d q
  let t := min d Real.pi/2
  have u : 0 < t := half_pos (lt_min q Real.pi_pos)
  have v : t < min d Real.pi := half_lt_self (lt_min q Real.pi_pos)
  have a := Real.sin_pos_of_pos_of_lt_pi u (v.trans_le (min_le_right _ _))
  have b : 0 < 2*Real.pi := by positivity
  obtain ⟨n,h⟩ := exists_nat_gt (1/Real.sin t/(2*Real.pi))
  let x := (n:ℝ)*(2*Real.pi)
  have k : 1/Real.sin t < x := (div_lt_iff₀ b).mp h
  have w : Real.sin x = 0 := by simpa [x] using Real.sin_add_nat_mul_two_pi 0 n
  refine ⟨t+x,trivial,x,trivial,?_,?_⟩
  · rw [add_sub_cancel_right,abs_of_pos u]; exact v.trans_le (min_le_left _ _)
  rw [w,mul_zero,sub_zero,show Real.sin (t+x) = Real.sin t from Real.sin_add_nat_mul_two_pi t n]
  exact ((div_lt_iff₀ a).mp (show 1/Real.sin t < t+x by linarith)).le.trans (le_abs_self _)

abbrev RationalCubeFamily := @example_4_1_1
abbrev CubeValue := @p156_l11
abbrev CubeUniform := @p156_l12
abbrev ExponentTypo := @example_4_1_2_counterexample
abbrev RootPowerIdentity := @example_4_1_2_corrected
abbrev ConstructRationalExponent := @p156_l18
abbrev ReversedExponentialBox := @p156_l20_counterexample
abbrev SortExponentialBoxes := @p156_l20_corrected
abbrev IncreasingExponentialBox := @p156_l20_increasing
abbrev CubeSlopes := @p156_l22
abbrev LogRaySlope := @exercise_4_1_6_log
abbrev LogRayUniform := @proposition_4_1_8_2_corrected
abbrev SuccessiveGaps := @p157_l27
abbrev BaseOneFailure := @proposition_4_1_8_2_counterexample
abbrev ExponentialExercise := @exercise_4_1_6_exp
abbrev BaseChangeExercise := @exercise_4_1_6_base
abbrev ConsecutiveLogSamples := @p157_l29
abbrev SeparatedOutputs := @p157_l26
abbrev LogSampleFailure := @example_4_1_9
abbrev LogNearZero := @p157_l34
abbrev OneBoundedInsufficient := @p160_l52
end
end Bridger.RealAnalysisConstructive.Chapter04
