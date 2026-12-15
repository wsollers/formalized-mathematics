import Bridger.RealAnalysisConstructive.Chapter07.Peaks
import Bridger.RealAnalysisConstructive.Chapter06.Fundamental
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Set Filter Topology Real Chapter03 Chapter04 Chapter05 Chapter06
variable {x a b z : ℝ} {S : Set ℝ}

def saw (n : ℕ) (x : ℝ) := Chapter03.fourier sin x n

theorem exercise_7_1_10 (n : ℕ) : Function.Periodic (sums saw n) (2*π) := by
  intro x
  unfold sums pref
  apply Finset.sum_congr rfl
  intro i _
  unfold saw Chapter03.fourier Chapter03.wave
  dsimp only
  rw [mul_add,← Nat.cast_succ,sin_add_nat_mul_two_pi]

theorem p247_l66 (p : 0 < a) (h : ∀ x ∈ S, a ≤ |sin (x/2)|) : US saw S := by
  apply theorem_7_1_21 (u := fun i x => Chapter03.wave sin x i) (v := fun i _ => harm i) (B := 1/a)
  · intro x i n
    apply ((p143_l36 (abs_pos.mp (p.trans_le (h x i)))).1 n).trans
    rw [abs_div,abs_one]; exact one_div_le_one_div_of_le p (h x i)
  · exact envelope p133_l119.1 (Eventually.of_forall fun n _ _ => by
      rw [sub_zero,abs_of_pos (by unfold harm; positivity)])
  exact fun _ _ _ => harmAnti (Nat.le_succ _)

theorem exercise_7_1_10_a_corrected (o : a ≤ b)
    (h : ∀ k : ℤ, (k:ℝ)*(2*π) ∉ Icc a b) : US saw (Icc a b) := by
  obtain ⟨y,i,w⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr o)
    (show ContinuousOn (fun x => |sin (x/2)|) (Icc a b) by fun_prop)
  refine p247_l66 (a := |sin (y/2)|) (abs_pos.mpr ?_) (fun _ j => w j)
  intro e; obtain ⟨k,r⟩ := sin_eq_zero_iff.mp e
  exact h k (by rwa [show (k:ℝ)*(2*π) = y by linarith])

theorem example_7_1_22 : US saw (Icc (π/2) (3*π/2)) := by
  apply exercise_7_1_10_a_corrected (by linarith [pi_pos])
  intro k i
  have t := sin_pos_of_pos_of_lt_pi (show 0 < (k:ℝ)*(2*π)/2 by linarith [i.1,pi_pos])
    (by linarith [i.2,pi_pos])
  rw [show (k:ℝ)*(2*π)/2 = k*π by ring,sin_int_mul_pi] at t; exact lt_irrefl _ t

theorem exercise_7_1_10_b (i : x ∈ Ioo (0:ℝ) (2*π)) :
    SumTo (Chapter03.fourier sin x) ((π-x)/2) := by
  let v : SeqR := fun n => sin (n*x)/n
  obtain ⟨L,t⟩ := (example_3_3_39 x).1
  have w : SumTo v L := by
    rw [proposition_3_3_11_2 _ 1]
    convert t using 1
    · funext n; simp [tail,v,Chapter03.fourier,harm,Chapter03.wave,div_eq_mul_inv,add_comm,mul_comm]
    · simp [pref,v]
  let u := Complex.exp (x*Complex.I)
  have A : Tendsto (fun r : ℝ => (-(Complex.log (1-u*r))).im) (𝓝[<] 1) (𝓝 L) := by
    apply (Real.tendsto_tsum_powerSeries_nhdsWithin_lt w).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds one_pos)] with r hr pr
    have D := Complex.hasSum_taylorSeries_neg_log (z := u*r) (by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pr]
      simpa [u,Complex.norm_exp] using hr)
    rw [← (Complex.hasSum_im D).tsum_eq]
    apply tsum_congr; intro n
    rw [mul_pow,← Complex.exp_nat_mul]
    rw [← Complex.ofReal_pow, Complex.div_natCast_im]
    simp [v,Complex.exp_im,mul_assoc,-Complex.ofReal_pow] <;> ring
  have Lp : 0 < (1-u).re := by
    simp [u,Complex.exp_re]
    exact lt_of_le_of_ne (cos_le_one _) (fun h =>
      (ne_of_gt i.1) ((cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos,i.1]) i.2).mp h))
  have C : ContinuousAt (fun r : ℝ => (-(Complex.log (1-u*r))).im) 1 := by
    apply Complex.continuous_im.continuousAt.comp
    apply ContinuousAt.neg
    apply (continuousAt_clog ?_).comp
    · fun_prop
    left; simpa using Lp
  have B := tendsto_nhds_unique A C.continuousWithinAt
  simp only [Complex.ofReal_one,mul_one,Complex.neg_im,Complex.log_im] at B
  have E : 1-u = (↑(2*sin (x/2)):ℂ)*(Complex.cos (↑(x/2-π/2):ℂ)+
      Complex.sin (↑(x/2-π/2):ℂ)*Complex.I) := by
    have c : cos x = 2*cos (x/2)^2-1 := by simpa only [show 2*(x/2) = x by ring] using cos_two_mul (x/2)
    have s : sin x = 2*sin (x/2)*cos (x/2) := by simpa only [show 2*(x/2) = x by ring] using sin_two_mul (x/2)
    apply Complex.ext <;> simp [u,Complex.exp_re,Complex.exp_im,← Complex.ofReal_cos,
      ← Complex.ofReal_sin,-Complex.ofReal_sub,-Complex.ofReal_div,cos_sub,sin_sub] <;> nlinarith [sin_sq_add_cos_sq (x/2)]
  rw [E,Complex.arg_mul_cos_add_sin_mul_I (by
    exact mul_pos two_pos (sin_pos_of_pos_of_lt_pi (by linarith [i.1]) (by linarith [i.2])))
    (by constructor <;> linarith [pi_pos,i.1,i.2])] at B
  exact (show L = (π-x)/2 by linarith) ▸ t

def toothLine (x : ℝ) := (π-x)/2

theorem p248_l04 (n : ℕ) (p : 0 < n) :
    area toothLine 0 (2*π) = 0 ∧
    area (fun x => toothLine x*cos (n*x)) 0 (2*π)/π = 0 ∧
    area (fun x => toothLine x*sin (n*x)) 0 (2*π)/π = 1/n := by
  let A := fun x : ℝ => π*x/2-x^2/4
  let B := fun x : ℝ => toothLine x*sin (n*x)/n-cos (n*x)/(2*(n:ℝ)^2)
  let C := fun x : ℝ => -toothLine x*cos (n*x)/n-sin (n*x)/(2*(n:ℝ)^2)
  let I := Icc 0 (2*π)
  have H (x : ℝ) : HasDerivAt toothLine (-1/2) x := by
    change HasDerivAt (fun x : ℝ => (π-x)/2) _ _
    simpa using ((hasDerivAt_id' x).const_sub π).div_const 2
  have D : UD A toothLine I := by
    apply smoothD ordConnected_Icc _ (compactUC (by unfold toothLine; fun_prop))
    intro x _
    apply ((((hasDerivAt_id' x).const_mul π).div_const 2).sub
      (((hasDerivAt_id' x).pow 2).div_const 4)).congr_deriv
    unfold toothLine; ring
  have E : UD B (fun x => toothLine x*cos (n*x)) I := by
    apply smoothD ordConnected_Icc _ (compactUC (by unfold toothLine; fun_prop))
    intro x _
    have d := (hasDerivAt_id' x).const_mul (n:ℝ)
    apply ((((H x).mul d.sin).div_const (n:ℝ)).sub (d.cos.div_const (2*(n:ℝ)^2))).congr_deriv
    field_simp; ring
  have F : UD C (fun x => toothLine x*sin (n*x)) I := by
    apply smoothD ordConnected_Icc _ (compactUC (by unfold toothLine; fun_prop))
    intro x _
    have d := (hasDerivAt_id' x).const_mul (n:ℝ)
    apply ((((H x).neg.mul d.cos).div_const (n:ℝ)).sub (d.sin.div_const (2*(n:ℝ)^2))).congr_deriv
    simp only [Pi.neg_apply]; field_simp; ring
  have i : (0:ℝ) ∈ I := left_mem_Icc.mpr (by positivity)
  have j : 2*π ∈ I := right_mem_Icc.mpr (by positivity)
  rw [corollary_6_3_6 ordConnected_Icc D i j,corollary_6_3_6 ordConnected_Icc E i j,
    corollary_6_3_6 ordConnected_Icc F i j]
  simp [A,B,C,toothLine,show sin (n*(2*π)) = 0 by simpa using sin_add_nat_mul_two_pi 0 n,cos_nat_mul_two_pi] <;> constructor <;> field_simp <;> ring

theorem p248_l14_counterexample : ¬∃ f g, UD f g univ ∧ Function.Periodic f (2*π) ∧
    EqOn f toothLine (Ioo 0 (2*π)) := by
  rintro ⟨f,g,u,h,l⟩
  have E := l.closure (continuousOn_univ.mp (continuousD u)) (by unfold toothLine; fun_prop)
  rw [closure_Ioo (by positivity : (0:ℝ) ≠ 2*π)] at E
  have t := h 0
  rw [zero_add,E (right_mem_Icc.mpr (by positivity)),E (left_mem_Icc.mpr (by positivity))] at t
  unfold toothLine at t; linarith [pi_pos]

theorem p248_l14_corrected : UD toothLine (fun _ => -1/2) (Ioo 0 (2*π)) := by
  apply smoothD ordConnected_Ioo _ (constantUC _ _)
  intro x _
  change HasDerivAt (fun x : ℝ => (π-x)/2) _ _
  simpa using ((hasDerivAt_id' x).const_sub π).div_const 2

def hstep (N : ℕ) := π/N

theorem exercise_7_1_10_c_i_counterexample :
    |sin (π/4)+sin (2*(π/4))| ≠ |sin 0+sin (π/4)| := by
  have p := sin_pos_of_pos_of_lt_pi (by positivity : 0 < π/4) (by linarith [pi_pos])
  rw [show 2*(π/4) = π/2 by ring,sin_pi_div_two,sin_zero,zero_add,abs_of_pos p,abs_of_pos (by positivity)]
  linarith

theorem exercise_7_1_10_c_i_corrected (N : ℕ) (p : 0 < N) (k : ℕ) :
    sin (((N+k:ℕ):ℝ)*hstep N) = -sin (k*hstep N) := by
  rw [Nat.cast_add,add_mul,show (N:ℝ)*hstep N = π by unfold hstep; field_simp,
    add_comm,sin_add_pi]

theorem p248_l25 (N : ℕ) (p : 0 < N) :
    |∑ k ∈ Finset.range (N+1), sin (((N+k:ℕ):ℝ)*hstep N)| =
    |∑ k ∈ Finset.range (N+1), sin (k*hstep N)| := by
  simp only [exercise_7_1_10_c_i_corrected N p,Finset.sum_neg_distrib,abs_neg]

theorem exercise_7_1_10_c_ii {N : ℕ} (p : 2 ≤ N) :
    N/π ≤ pref (Chapter03.wave sin (hstep N)) N := by
  have t : (2:ℝ) ≤ N := by exact_mod_cast p
  have q : 0 < hstep N := by unfold hstep; positivity
  have A : hstep N ≤ π/2 := by unfold hstep; gcongr
  have B := sin_pos_of_pos_of_lt_pi (half_pos q) (by linarith [pi_pos])
  have c : 1/2 ≤ cos (hstep N/2) := by
    rw [← cos_pi_div_three]; exact cos_le_cos_of_nonneg_of_le_pi (half_pos q).le
      (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [p143_l25 B.ne',show (N:ℝ)*hstep N/2 = π/2 by unfold hstep; field_simp,
    show ((N:ℝ)+1)*hstep N/2 = hstep N/2+π/2 by unfold hstep; field_simp; ring,
    sin_pi_div_two,sin_add_pi_div_two,mul_one,one_div,inv_mul_eq_div,le_div_iff₀ B]
  have z := mul_le_mul_of_nonneg_left (sin_le (half_pos q).le) (by positivity : 0 ≤ N/π)
  exact z.trans ((show (N:ℝ)/π*(hstep N/2) = 1/2 by unfold hstep; field_simp).le.trans c)

theorem exercise_7_1_10_c_iii {N : ℕ} (p : 2 ≤ N) :
    1/(2*π) ≤ |sums saw (N+N) (hstep N)-sums saw N (hstep N)| := by
  have t : (2:ℝ) ≤ N := by exact_mod_cast p
  change _ ≤ |pref (Chapter03.fourier sin (hstep N)) (N+N)-pref (Chapter03.fourier sin (hstep N)) N|
  try dsimp only
  rw [p132_l03,add_sub_cancel_left]
  apply le_trans _ (neg_le_abs _)
  rw [show 1/(2*π) = (1/(2*N:ℝ))*(N/π) by field_simp]
  apply (mul_le_mul_of_nonneg_left (exercise_7_1_10_c_ii p) (by positivity : 0 ≤ 1/(2*N:ℝ))).trans
  unfold pref; rw [Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum; intro i j
  have l : (i:ℝ)+1 ≤ N := by exact_mod_cast Finset.mem_range.mp j
  have r : 0 ≤ sin ((i+1:ℝ)*hstep N) := sin_nonneg_of_nonneg_of_le_pi
    (by unfold hstep; positivity) (by unfold hstep; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; nlinarith [pi_pos])
  unfold tail Chapter03.fourier Chapter03.wave harm
  rw [← Nat.cast_succ,← Nat.cast_succ,
    show (N+i).succ = N+(i+1) by omega,exercise_7_1_10_c_i_corrected N (by omega),mul_neg,neg_neg]
  push_cast
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by linarith)) r

theorem p248_l54 {N : ℕ} (p : 2 ≤ N) :
    1/(2*π) ≤ |sums saw (N+N) (hstep N)-sums saw (N-1) (hstep N)| := by
  have z : saw (N-1) (hstep N) = 0 := by
    unfold saw Chapter03.fourier Chapter03.wave
    rw [← Nat.cast_succ,show (N-1).succ = N by omega,
      show (N:ℝ)*hstep N = π by unfold hstep; field_simp [show (N:ℝ) ≠ 0 by exact_mod_cast (by omega : N ≠ 0)],sin_pi,mul_zero]
  have E : sums saw N (hstep N) = sums saw (N-1) (hstep N) :=
    calc
      _ = sums saw (N-1+1) (hstep N) := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := by unfold sums; rw [step,z,add_zero]
  rw [← E]; exact exercise_7_1_10_c_iii p

lemma sawFails (h : ∀ᶠ N in atTop, hstep N ∈ S) : ¬US saw S := by
  rintro ⟨f,l⟩
  obtain ⟨K,r⟩ := proposition_7_1_9 l (1/(2*π)/2) (by positivity)
  obtain ⟨N,i,j,p⟩ := (h.and ((eventually_gt_atTop K).and (eventually_ge_atTop 2))).exists
  exact (half_lt_self (by positivity : 0 < 1/(2*π))).not_ge
    ((exercise_7_1_10_c_iii p).trans (r _ (by omega) _ j _ i))

lemma hstepSmall {b : ℝ} (p : 0 < b) : ∀ᶠ N in atTop, hstep N ∈ Ioo 0 b := by
  have l : Lim hstep 0 := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [l.eventually (gt_mem_nhds p),eventually_gt_atTop 0] with n i j
  exact ⟨by unfold hstep; positivity,i⟩

theorem exercise_7_1_10_a_counterexample :
    (∀ k : ℤ, (k:ℝ)*(2*π) ∉ Ioo 0 (2*π)) ∧ ¬US saw (Ioo 0 (2*π)) := by
  refine ⟨fun k i => ?_,sawFails (hstepSmall (by positivity))⟩
  have p : 0 < k := by exact_mod_cast pos_of_mul_pos_left i.1 (by positivity)
  exact i.2.not_ge (le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ k by omega)))

theorem example_7_1_22_failure : ¬US saw (Icc (-(π/2)) (π/2)) :=
  sawFails ((hstepSmall pi_div_two_pos).mono fun _ i => ⟨by linarith [pi_pos,i.1],i.2.le⟩)

theorem exercise_7_1_10_c_counterexample :
    π ∈ Icc (π/2) (3*π/2) ∧ US saw (Icc (π/2) (3*π/2)) :=
  ⟨by constructor <;> linarith [pi_pos],example_7_1_22⟩

theorem exercise_7_1_10_c_corrected (k : ℤ) (p : 0 < b)
    (s : ∀ y ∈ Ioo 0 b, y+k*(2*π) ∈ S ∨ -y+k*(2*π) ∈ S) : ¬US saw S := by
  rintro ⟨f,l⟩
  obtain ⟨K,r⟩ := proposition_7_1_9 l (1/(2*π)/2) (by positivity)
  obtain ⟨N,i,j,q⟩ := ((hstepSmall p).and ((eventually_gt_atTop K).and (eventually_ge_atTop 2))).exists
  have E (n : ℕ) (y : ℝ) := (exercise_7_1_10 n).zsmul k y
  simp only [zsmul_eq_mul] at E
  have D (n y) : sums saw n (-y) = -sums saw n y := by
    simp [sums,saw,pref,Chapter03.fourier,Chapter03.wave,Finset.sum_neg_distrib]
  have B := exercise_7_1_10_c_iii q
  rcases s _ i with t|t <;>
    have A := r (N+N) (by omega) N j _ t <;>
    simp only [E,D,neg_sub_neg,abs_sub_comm] at A B <;> linarith [show 0 < 1/(2*π) by positivity]

theorem exercise_7_1_22_hint (n : ℕ) (x : ℝ) :
    |Chapter03.fourier cos x n| = ps (3/2) n*|√(n+1:ℝ)*Chapter03.wave cos x n| := by
  have p : 0 < (n+1:ℝ) := by positivity
  unfold Chapter03.fourier harm ps
  rw [show (3/2:ℝ) = 1/2+1 by ring,rpow_add p,rpow_one,← sqrt_eq_rpow,abs_mul,abs_mul,
    abs_of_pos (sqrt_pos.mpr p),abs_of_pos (by positivity : 0 < 1/(n+1:ℝ))]
  have := sqrt_pos.mpr p; field_simp

theorem exercise_7_1_22 (x : ℝ) : ¬∃ B, ∀ n : ℕ, |√(n+1:ℝ)*Chapter03.wave cos x n| ≤ B := by
  rintro ⟨B,h⟩
  obtain ⟨L,t⟩ := (proposition_3_3_18 (3/2)).1.mpr (by norm_num)
  apply (escapesUp (s := fun n => |Chapter03.fourier cos x n|) (fun _ => abs_nonneg _)).mpr (exercise_3_3_17 x)
  refine theorem_3_3_17_1 (Eventually.of_forall fun n => ?_) ⟨_,t.scale B⟩
  rw [abs_abs,exercise_7_1_22_hint,mul_comm B]
  exact mul_le_mul_of_nonneg_left (h n) (by unfold ps; positivity)

theorem p250_l13_counterexample : ¬Conv (Chapter03.fourier cos 0) ∧ ∀ n : ℕ, 0 ≤ √(n+1:ℝ)*Chapter03.wave cos 0 n :=
  ⟨by rw [show Chapter03.fourier cos 0 = harm by funext n; simp [Chapter03.fourier,Chapter03.wave]]; exact p133_l119.2,fun n => by simp [Chapter03.wave] <;> positivity⟩

theorem p250_l13_corrected (p : sin (x/2) ≠ 0) :
    Conv (Chapter03.fourier cos x) ∧ ∀ B : ℝ, (∃ n : ℕ, B < √(n+1:ℝ)*Chapter03.wave cos x n) ∧
      ∃ n : ℕ, √(n+1:ℝ)*Chapter03.wave cos x n < -B := by
  have k := exercise_3_3_15 p
  refine ⟨k,fun B => ?_⟩
  obtain ⟨L,t⟩ := (proposition_3_3_18 (3/2)).1.mpr (by norm_num)
  have aux (c : ℝ) (hc : c = 1 ∨ c = -1)
      (h : ∀ n : ℕ, c*(√(n+1:ℝ)*Chapter03.wave cos x n) ≤ B) : False := by
    apply (escapesUp (s := fun n => |Chapter03.fourier cos x n|) (fun _ => abs_nonneg _)).mpr (exercise_3_3_17 x)
    apply theorem_3_3_17_1 _ (convCombine (show Conv (ps (3/2)) from ⟨_,t⟩) k (2*|B|) (-c))
    refine Eventually.of_forall fun n => ?_
    have H := mul_le_mul_of_nonneg_left ((h n).trans (le_abs_self B))
      (show 0 ≤ ps (3/2) n by unfold ps; positivity)
    have E : ps (3/2) n*(√(n+1:ℝ)*Chapter03.wave cos x n) = Chapter03.fourier cos x n := by
      unfold ps Chapter03.fourier harm
      have w : 0 < (n+1:ℝ) := by positivity
      rw [show (3/2:ℝ) = 1/2+1 by ring,rpow_add w,rpow_one,← sqrt_eq_rpow]
      have := sqrt_pos.mpr w; field_simp
    rw [abs_abs,abs_le]; rcases hc with rfl|rfl <;> constructor <;>
      nlinarith [mul_nonneg (abs_nonneg B) (show 0 ≤ ps (3/2) n by unfold ps; positivity)]
  constructor <;> by_contra! h
  · exact aux 1 (.inl rfl) (by simpa using h)
  exact aux (-1) (.inr rfl) fun n => by linarith [h n]

theorem exercise_7_1_23_hint (l : Lim (fun n => cos (n*x)) z) : cos x = 1 := by
  have A := l.comp (tendsto_atTop_mono (fun n : ℕ => show n ≤ 2*n by omega) tendsto_id)
  have B := (l.pow 2).const_mul 2 |>.sub_const 1
  have E : z = 2*z^2-1 := tendsto_nhds_unique A (B.congr fun n => by
    simp [mul_assoc,cos_two_mul])
  have t := (tendsto_add_atTop_iff_nat 1).mpr l
  have F : z+z = 2*z*cos x := tendsto_nhds_unique (((tendsto_add_atTop_iff_nat 2).mpr l).add l)
    (((t.const_mul 2).mul_const (cos x)).congr fun n => by
      rw [show ((n+2:ℕ):ℝ)*x = ((n+1:ℕ):ℝ)*x+x by push_cast; ring,
        show (n:ℝ)*x = ((n+1:ℕ):ℝ)*x-x by push_cast; ring,cos_add,cos_sub]; ring)
  exact mul_left_cancel₀ (show z ≠ 0 by intro h; rw [h] at E; norm_num at E) (by linarith)

theorem exercise_7_1_23 (p : ¬∃ k : ℤ, k*(2*π) = x) :
    ¬∃ z, Lim (fun n => cos (n*x)) z :=
  fun ⟨_,l⟩ => p ((cos_eq_one_iff x).mp (exercise_7_1_23_hint l))

theorem p250_l30 (l : Lim (fun n => sin (n*x)) z) : sin x = 0 := by
  by_contra h
  have A := (((tendsto_add_atTop_iff_nat 1).mpr l).sub (l.mul_const (cos x))).div_const (sin x)
  apply h; apply sin_eq_zero_iff_cos_eq.mpr; left
  exact exercise_7_1_23_hint (A.congr fun n => by
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,sin_add]; field_simp; ring)

theorem exercise_7_1_10_d_counterexample : Lim (Chapter03.wave cos 0) 1 := by rw [show Chapter03.wave cos 0 = fun _ => 1 by funext n; simp [Chapter03.wave]]; exact tendsto_const_nhds

theorem exercise_7_1_10_d_corrected (x : ℝ) :
    (∀ n, HasDerivAt (saw n) (Chapter03.wave cos x n) x) ∧ ¬Conv (Chapter03.wave cos x) := by
  constructor
  · intro n
    apply (((hasDerivAt_id' x).const_mul (n+1:ℝ)).sin.const_mul (harm n)).congr_deriv
    unfold Chapter03.wave harm; field_simp
  intro h
  have k := (proposition_3_3_13 h).1
  have shift : (fun n : ℕ => cos (((n+1:ℕ):ℝ)*x)) = Chapter03.wave cos x := by
    funext n; simp only [Chapter03.wave,Nat.cast_add,Nat.cast_one]
  have l := (tendsto_add_atTop_iff_nat (f := fun n : ℕ => cos ((n:ℝ)*x)) (l := 𝓝 0) 1).mp (shift.symm ▸ k)
  obtain ⟨m,t⟩ := (cos_eq_one_iff _).mp (exercise_7_1_23_hint l)
  subst x
  have A : Lim (fun n : ℕ => cos (n*((m:ℝ)*(2*π)))) 1 :=
    tendsto_const_nhds.congr fun n => ((cos_eq_one_iff _).mpr
      ⟨(n:ℤ)*m,by push_cast; ring⟩).symm
  exact one_ne_zero (tendsto_nhds_unique A l)

abbrev PeriodicPrefixes := @exercise_7_1_10
abbrev SeparatedArc := @p247_l66
abbrev ClosedSawArc := @exercise_7_1_10_a_corrected
abbrev SafeHalfPeriod := @example_7_1_22
abbrev RadialSineValue := @exercise_7_1_10_b
abbrev SawtoothCoefficients := @p248_l04
abbrev PeriodSeam := @p248_l14_counterexample
abbrev SinglePeriodLine := @p248_l14_corrected
abbrev UnshiftedBlock := @exercise_7_1_10_c_i_counterexample
abbrev OppositeBlock := @exercise_7_1_10_c_i_corrected
abbrev InclusiveHalfTurn := @p248_l25
abbrev HalfTurnBound := @exercise_7_1_10_c_ii
abbrev SineHarmonicBlock := @exercise_7_1_10_c_iii
abbrev InclusiveHarmonicBlock := @p248_l54
abbrev OpenSawArc := @exercise_7_1_10_a_counterexample
abbrev UnsafeHalfPeriod := @example_7_1_22_failure
abbrev RegularOddMultiple := @exercise_7_1_10_c_counterexample
abbrev SingularArc := @exercise_7_1_10_c_corrected
abbrev RootCosineHint := @exercise_7_1_22_hint
abbrev RootCosineUnbounded := @exercise_7_1_22
abbrev HarmonicResonance := @p250_l13_counterexample
abbrev NonresonantOscillation := @p250_l13_corrected
abbrev CosineRigidity := @exercise_7_1_23_hint
abbrev CosineNonlimit := @exercise_7_1_23
abbrev SineRigidity := @p250_l30
abbrev ConstantDerivatives := @exercise_7_1_10_d_counterexample
abbrev DerivativeSeriesFailure := @exercise_7_1_10_d_corrected

end
end Bridger.RealAnalysisConstructive.Chapter07
