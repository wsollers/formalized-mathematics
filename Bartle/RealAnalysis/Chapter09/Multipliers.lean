import Bartle.RealAnalysis.Chapter09.Weights
import Bartle.RealAnalysis.Chapter09.RatioExamples

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
open Chapter03 Filter Topology Finset Real

def forward (n : ℕ) := (n:ℝ)^n/(n+1)^(n+1)
def reversePower (n : ℕ) := ((n:ℝ)+1)^n/(n:ℝ)^n
theorem reverseEuler (n : ℕ) (hn : 1 ≤ n) : reversePower n = eu n := by
  rw [reversePower,eu,show (1:ℝ)+1/n = (n+1)/n by field_simp <;> ring,div_pow]
theorem forwardEuler (n : ℕ) (hn : 1 ≤ n) : forward n = 1/(eu n*(n+1)) := by
  rw [← reverseEuler n hn,forward,reversePower,pow_succ]; field_simp
-- 278:43-44 ForwardEulerDiverges
theorem exercise_9_3_8_b : divergent forward := by
  intro h; apply example_3_7_6_b.2
  apply theorem_3_7_7_a _ (scaleSeries 6 h)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have a : eu n ≤ 3 := (ge_of_tendsto example_3_3_6.2.2.1
    ((eventually_ge_atTop n).mono fun j l => example_3_3_6.1 hn (hn.trans l) l)).trans
    example_3_3_6.2.2.2.2.1.le
  have b : 0 < eu n := by unfold eu; positivity
  have c : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [forwardEuler n hn]
  exact ⟨by positivity,by field_simp; nlinarith⟩
-- 278:43-44 SignedForwardEuler
theorem exercise_9_3_8_a : Conditional (fun n => (-1:ℝ)^n*forward n) := by
  have p (i : ℕ) (hi : 1 ≤ i) : 0 < forward i := by unfold forward; positivity
  have m : definition_3_3_1_b forward := by
    intro i hi j hj h
    rw [forwardEuler i hi,forwardEuler j hj]
    have : 0 < eu i := by unfold eu; positivity
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul (example_3_3_6.1 hi hj h) (by gcongr) (by positivity)
        (by unfold eu; positivity))
  have l : Lim forward 0 := by
    have t := tendsto_one_div_add_atTop_nhds_zero_nat.div example_3_3_6.2.2.1 (exp_pos 1).ne'
    rw [zero_div] at t
    apply t.congr'; filter_upwards [eventually_ge_atTop 1] with i hi
    rw [forwardEuler i hi]; simp only [Pi.div_apply,div_eq_mul_inv,mul_inv_rev]; ring
  constructor
  · convert scaleSeries (-1) (theorem_9_3_2 p m l) using 1; ext; simp [alt,pow_succ]
  · intro h; apply exercise_9_3_8_b; apply (exercise_3_7_2 _).mpr h
    filter_upwards [eventually_ge_atTop 1] with i hi; simp [abs_mul,abs_pow,abs_of_pos (p i hi)]
-- 278:45-47 SignedReverseEuler
theorem exercise_9_3_8_c : divergent (fun n => (-1:ℝ)^n*reversePower n) := by
  intro h
  have e := (theorem_3_7_3 h).abs
  rw [abs_zero] at e
  apply (exp_pos 1).ne' (tendsto_nhds_unique example_3_3_6.2.2.1 (e.congr' ?_))
  filter_upwards [eventually_ge_atTop 1] with i hi
  simp [abs_mul,abs_pow,reverseEuler i hi,abs_of_pos (show 0 < eu i by unfold eu; positivity)]
-- 278:45-47 ReverseEulerOverIndex
theorem exercise_9_3_8_d : divergent (fun n => ((n:ℝ)+1)^n/(n:ℝ)^(n+1)) := by
  apply theorem_3_7_7_b _ example_3_7_6_b.2
  filter_upwards [eventually_ge_atTop 1] with i hi
  rw [pow_succ,← div_div]
  refine ⟨by positivity,div_le_div_of_nonneg_right ?_ (by positivity)⟩
  change 1 ≤ reversePower i
  rw [reverseEuler i hi,eu]; exact one_le_pow₀ (by simp <;> positivity)

variable {a : SeqR}
-- 278:71-71 DivideConvergentByIndex
theorem exercise_9_3_15_a (h : ordered a) : ordered (fun i => a i/i) := by
  convert theorem_9_3_5 (.inr (p081_l22 (by norm_num : (0:ℝ)<1/2) (by norm_num)).1)
    example_3_1_6_a h using 1
  ext; ring
-- 386:77-78 RootCauchyBound
theorem hint_9_3_15_b (p : ∀ i ≥ 1, 0 ≤ a i) (n) :
    ps (fun i => √(a i)/i) n ≤ √(ps a n)*√(ps (fun i => 1/(i:ℝ)^2) n) := by
  have q (i : ℕ) := sq_sqrt (p (i+1) (by omega))
  simpa [ps,definition_3_7_1,q,div_eq_mul_inv] using
    sum_mul_le_sqrt_mul_sqrt (range n) (fun i => √(a (i+1))) (fun i => (↑(i+1):ℝ)⁻¹)
-- 278:71-71 RootOutsideDivision
theorem exercise_9_3_15_b (h : ordered a) (p : ∀ i ≥ 1, 0 ≤ a i) :
    ordered (fun i => √(a i)/i) := by
  obtain ⟨A,_,u⟩ := theorem_3_2_2 h.choose_spec
  obtain ⟨B,_,v⟩ := theorem_3_2_2 example_3_7_6_c.choose_spec
  apply upperConverges (fun _ _ => by positivity) (M := √A*√B)
  intro n hn; apply (hint_9_3_15_b p n).trans
  exact mul_le_mul (sqrt_le_sqrt ((le_abs_self _).trans (u n hn)))
    (sqrt_le_sqrt ((le_abs_self _).trans (v n hn))) (by positivity) (by positivity)
-- 386:79-80 RadicalScopeObstruction
theorem p386_l79_counterexample : √(logSquare 4/4) ≠ 1/(√4*log 4) := by
  have l := log_pos (by norm_num : (1:ℝ)<4)
  intro h
  have e := congrArg (fun x : ℝ => x^2) h
  have b : 0 < logSquare 4 := by norm_num [logSquare]; positivity
  simp only [sq_sqrt (by positivity : 0 ≤ logSquare 4/4),div_pow,mul_pow,
    sq_sqrt (by norm_num : (0:ℝ) ≤ 4)] at e
  norm_num [logSquare] at e; field_simp at e; linarith
-- 386:79-80 RadicalScopeCorrection
theorem p386_l79_corrected (n : ℕ) (hn : 2 ≤ n) : √(logSquare n/n) = 1/(n*log n) := by
  have l := log_pos (show (1:ℝ)<n by exact_mod_cast (show 1 < n by omega))
  rw [logSquare,if_neg (by omega),show 1/((n:ℝ)*log n^2)/n = (1/(n*log n))^2 by ring,
    sqrt_sq (by positivity)]
-- 386:79-80 PrintedRadicalDiverges
theorem p386_l80 : divergent (fun n => 1/(√(n:ℝ)*log n)) := by
  apply theorem_3_7_7_b _ exercise_3_7_14_a
  filter_upwards [eventually_ge_atTop 2] with n hn
  have p : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have l := log_pos p
  have b : √(n:ℝ) ≤ n := by nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  exact ⟨by positivity,one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right b l.le)⟩
-- 278:72-72 RootIncludesDivision
theorem exercise_9_3_15_d : ∃ a : SeqR, ordered a ∧ (∀ n ≥ 1, 0 ≤ a n) ∧
    divergent (fun i => √(a i/i)) :=
  ⟨_,theorem_9_1_2 p273_l32.1,fun n _ => by unfold logSquare; split <;> positivity,
    mt (exercise_3_7_2 ((eventually_ge_atTop 2).mono p386_l79_corrected)).mp exercise_3_7_14_a⟩

-- 278:73-73 IndexRootMultiplier
theorem exercise_9_3_15_e (h : ordered a) : ordered (fun n => (n:ℝ)^(1/(n:ℝ))*a n) := by
  obtain ⟨K,g⟩ := (hint_9_3_7 one_pos one_pos).2
  obtain ⟨N,p⟩ := exists_nat_gt (max K 1)
  apply eventuallyAbel h example_3_1_11_d (K := N)
  have l : AntitoneOn (logWeight 1 1) (Set.Ici K) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun i hi => (g i hi).1.continuousAt.continuousWithinAt
    · exact fun i hi => (g i (interior_subset hi)).1.differentiableAt.differentiableWithinAt
    · intro i hi; rw [(g i (interior_subset hi)).1.deriv]; exact (g _ (interior_subset hi)).2.le
  intro i hi j hj e
  have u : (N:ℝ) ≤ i := by exact_mod_cast (show N ≤ i from hi)
  have v : (i:ℝ) ≤ j := by exact_mod_cast e
  have w := l ((le_max_left _ _).trans (p.le.trans u))
    ((le_max_left _ _).trans (p.le.trans (u.trans v))) v
  have a : (0:ℝ) < i := by linarith [le_max_right K 1]
  dsimp only
  rw [rpow_def_of_pos (a.trans_le v),rpow_def_of_pos a,exp_le_exp]
  simpa [logWeight,div_eq_mul_inv] using w

def triple (n : ℕ) : ℝ := (if n%3 = 0 then -2 else 1) * invRoots ((n+2)/3)
def compress (x : ℝ) := x/(1+|x|)
theorem triplePartial (n : ℕ) :
    ps triple (3*n) = 0 ∧ ps triple (3*n+1) = invRoots (n+1) ∧
    ps triple (3*n+2) = 2*invRoots (n+1) := by
  have step (k : ℕ) : triple (3*k+1) = invRoots (k+1) ∧
      triple (3*k+2) = invRoots (k+1) ∧ triple (3*k+3) = -2*invRoots (k+1) := by
    unfold triple
    simp [show (3*k+1+2)/3=k+1 by omega,show (3*k+2+2)/3=k+1 by omega,
      show (3*k+3+2)/3=k+1 by omega,show (3*k+1)%3≠0 by omega,
      show (3*k+2)%3≠0 by omega,show (3*k+3)%3=0 by omega]
  have e (i) : ps triple (3*i) = 0 := by
    induction i with
    | zero => simp [ps,definition_3_7_1]
    | succ i ih =>
      rw [Nat.mul_succ,(p101_l26 _).2,(p101_l26 _).2,(p101_l26 _).2,ih,
        (step i).1,(step i).2.1,(step i).2.2]; ring
  exact ⟨e n,by rw [(p101_l26 _).2,e,(step n).1,zero_add],by
    rw [(p101_l26 _).2,(p101_l26 _).2,e,(step n).1,(step n).2.1]; ring⟩

-- 278:73-73 NonlinearCompressionFails
theorem exercise_9_3_15_f : sumsTo triple 0 ∧ divergent (fun n => compress (triple n)) := by
  constructor
  · have t : Tendsto (fun n : ℕ => ((n/3+1:ℕ):ℝ)) atTop atTop :=
      natTop.comp (tendsto_atTop.2 fun k => (eventually_ge_atTop (3*k)).mono fun i l => by omega)
    have g := (tendsto_sqrt_atTop.comp t).inv_tendsto_atTop.const_mul 2
    rw [mul_zero] at g
    apply Metric.tendsto_nhds.mpr; intro ε e
    filter_upwards [g.eventually (gt_mem_nhds e)] with i b
    let n := i/3
    change 2*(√(↑(n+1:ℕ):ℝ))⁻¹ < ε at b
    have p : 0 ≤ invRoots (n+1) := by unfold invRoots; positivity
    have l : 2*invRoots (n+1) < ε := by simpa [invRoots,one_div] using b
    rw [Real.dist_eq,sub_zero,abs_lt]
    rcases (show i=3*n ∨ i=3*n+1 ∨ i=3*n+2 by unfold n; omega) with h|h|h <;>
      rw [h] <;> simp only [(triplePartial n).1,(triplePartial n).2.1,(triplePartial n).2.2] <;>
      constructor <;> linarith
  · rintro ⟨s,t⟩
    have l := theorem_9_1_3 t (k := fun i => 3*i) rfl (by intro i j e; change 3*i < 3*j; omega)
    apply example_3_7_6_b.2
    apply theorem_3_7_7_a _ (scaleSeries 3 ⟨s,l⟩)
    filter_upwards [eventually_ge_atTop 1] with i hi
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    let u := invRoots (n+1)
    have p : 0 < u := by unfold u invRoots; positivity
    have q : u ≤ 1 := by
      have l : (1:ℝ) ≤ √(↑(n+1:ℕ):ℝ) := by
        simpa using sqrt_le_sqrt (show (1:ℝ) ≤ ↑(n+1:ℕ) by simp)
      simpa [u,invRoots] using one_div_le_one_div_of_le one_pos l
    have a : u^2 = 1/((n+1:ℕ):ℝ) := by unfold u invRoots; rw [div_pow,sq_sqrt (by positivity),one_pow]
    refine ⟨by positivity,?_⟩
    rw [← a,block,p266_l20,Nat.succ_sub_one,Nat.mul_succ,(p101_l26 _).2,
      (p101_l26 _).2,(p101_l26 _).2]
    have e := triplePartial n
    have f := (triplePartial (n+1)).1
    rw [Nat.mul_succ,(p101_l26 _).2] at f
    have z : triple (3*n+3) = -2*u := by unfold u; linarith [e.2.2]
    have y : triple (3*n+2) = u := by unfold u; linarith [e.2.1,e.2.2,(p101_l26 triple).2 (3*n+1)]
    have w : triple (3*n+1) = u := by unfold u; linarith [e.1,e.2.1,(p101_l26 triple).2 (3*n)]
    simp only [z,y,w,compress,abs_of_pos p,abs_of_neg (by linarith : -2*u < 0)]
    rw [show -(-2*u) = 2*u by ring]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (show (1+u)*(1+2*u) ≤ 6 by nlinarith) (sq_nonneg u)]

abbrev ForwardEulerDiverges := @exercise_9_3_8_b
abbrev SignedForwardEuler := @exercise_9_3_8_a
abbrev SignedReverseEuler := @exercise_9_3_8_c
abbrev ReverseEulerOverIndex := @exercise_9_3_8_d
abbrev DivideConvergentByIndex := @exercise_9_3_15_a
abbrev RootCauchyBound := @hint_9_3_15_b
abbrev RootOutsideDivision := @exercise_9_3_15_b
abbrev RadicalScopeObstruction := @p386_l79_counterexample
abbrev RadicalScopeCorrection := @p386_l79_corrected
abbrev PrintedRadicalDiverges := @p386_l80
abbrev RootIncludesDivision := @exercise_9_3_15_d
abbrev IndexRootMultiplier := @exercise_9_3_15_e
abbrev NonlinearCompressionFails := @exercise_9_3_15_f

end
end Bartle.RealAnalysis.Chapter09
