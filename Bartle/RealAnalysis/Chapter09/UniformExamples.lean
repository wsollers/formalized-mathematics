import Bartle.RealAnalysis.Chapter09.FunctionSeries
import Bartle.RealAnalysis.Chapter09.Abel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
open Chapter03 Chapter08 Filter Topology Set Real
variable {F : Family} {a : SeqR} {D : Set ℝ} {x y z : ℝ}

theorem uniformPoint (h : UniformSeries F D) (u : x ∈ D) : ordered (fun n => F n x) :=
  ⟨_,p242_l08 h.choose_spec _ u⟩
theorem dominated {M : SeqR} (h : ordered M)
    (b : ∀ n ≥ 1, ∀ x ∈ D, |F n x| ≤ M n) :
    definition_9_4_1_b F D ∧ UniformSeries F D :=
  ⟨fun x hx => theorem_3_7_7_a ((eventually_ge_atTop 1).mono fun n hn =>
    ⟨abs_nonneg _,b n hn x hx⟩) h,theorem_9_4_6 b h⟩
theorem endpointObstruction (l : ∀ᶠ n in atTop, ContinuousAt (F n) x)
    (h : x ∈ closure D) (q : 0 < z) (e : ∀ᶠ n in atTop, z ≤ |F n x|) : ¬ UniformSeries F D := by
  intro w
  obtain ⟨n,b,c,r⟩ := ((uniformTerm w (half_pos q)).and (l.and e)).exists
  haveI : NeBot (𝓝[D] x) := mem_closure_iff_nhdsWithin_neBot.mp h
  exact (not_le.mpr (half_lt_self q)) (r.trans
    (le_of_tendsto c.abs.continuousWithinAt (eventually_mem_nhdsWithin.mono fun y hy => (b _ hy).le)))

-- 284:34-34 QuadraticMajorant
theorem exercise_9_4_1_a :
    let F : Family := fun n x => (x^2+(n:ℝ)^2)⁻¹
    definition_9_4_1_b F univ ∧ UniformSeries F univ := by
  intro F
  apply dominated example_3_7_6_c
  intro n hn x _
  unfold F
  rw [abs_of_pos (by positivity),← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

-- 284:34-34 SingularReciprocalSquare
theorem exercise_9_4_1_b :
    let F : Family := fun n x => (((n:ℝ)*x)^2)⁻¹
    definition_9_4_1_b F {x | x ≠ 0} ∧ ¬ UniformSeries F {x | x ≠ 0} ∧
      ∀ z : ℝ, 0 < z → UniformSeries F {x | z ≤ |x|} := by
  intro F
  have g (z : ℝ) (hz : 0 < z) : definition_9_4_1_b F {x | z ≤ |x|} ∧
      UniformSeries F {x | z ≤ |x|} := by
    apply dominated (scaleSeries (1/z^2) example_3_7_6_c)
    intro n hn x hx
    change z ≤ |x| at hx
    simp only [F,abs_inv,abs_pow,abs_mul,Nat.abs_cast,mul_pow,mul_inv_rev,one_div]
    gcongr
  refine ⟨fun x hx => (g _ (abs_pos.mpr hx)).1 x (show |x| ≤ |x| from le_rfl),?_,fun z hz => (g z hz).2⟩
  intro h
  obtain ⟨n,p,l⟩ := ((eventually_ge_atTop 1).and (uniformTerm h one_pos)).exists
  have u := l (1/n) (by change 1/(n:ℝ) ≠ 0; positivity)
  simp [F,show (n:ℝ) ≠ 0 by positivity] at u

-- 284:36-36 SineScaledSquares
theorem exercise_9_4_1_c :
    let F : Family := fun n x => sin (x/(n:ℝ)^2)
    definition_9_4_1_b F univ ∧ ¬ UniformSeries F univ ∧
      ∀ z : ℝ, 0 ≤ z → UniformSeries F {x | |x| ≤ z} := by
  intro F
  have g (z : ℝ) : definition_9_4_1_b F {x | |x| ≤ z} ∧ UniformSeries F {x | |x| ≤ z} := by
    apply dominated (scaleSeries z example_3_7_6_c)
    intro n hn x hx
    apply abs_sin_le_abs.trans
    rw [abs_div,abs_pow,Nat.abs_cast,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right hx (by positivity)
  refine ⟨fun x _ => (g |x|).1 x (show |x| ≤ |x| from le_rfl),?_,fun z _ => (g z).2⟩
  intro h
  obtain ⟨n,p,l⟩ := ((eventually_ge_atTop 1).and (uniformTerm h one_pos)).exists
  have u := l (π/2*n^2) (mem_univ _)
  simp [F,mul_div_cancel_right₀ _ (by positivity : (n:ℝ)^2 ≠ 0)] at u

def reciprocalPlus (n : ℕ) (x : ℝ) := 1/(x^n+1)
theorem away (e : 1 < y) (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : y ≤ |x|) :
    |reciprocalPlus n x| ≤ (y/(y-1))*(y⁻¹)^n := by
  have p : 0 < y := by linarith
  have l := pow_le_pow_left₀ p.le hx n
  have t : y ≤ y^n := le_self_pow₀ e.le (by omega)
  have w : |x|^n ≤ |x^n+1|+1 := by
    simpa [abs_pow] using abs_sub (x^n+1) (1:ℝ)
  have v : 0 < |x^n+1| := by linarith
  rw [reciprocalPlus,abs_div,abs_one,inv_pow]
  have vy : 0 < y-1 := sub_pos.mpr e
  rw [← div_eq_mul_inv,div_le_div_iff₀ v (pow_pos p n), one_mul,div_mul_eq_mul_div,le_div_iff₀ vy]
  nlinarith [mul_le_mul_of_nonneg_right (l.trans w) p.le]

-- 284:36-36 MissingMinusOne
theorem exercise_9_4_1_d_counterexample : (-1:ℝ) ≠ 0 ∧ ∀ j : ℕ, (-1:ℝ)^(2*j+1)+1 = 0 := by
  exact ⟨by norm_num,fun j => by simp [pow_succ,pow_mul]⟩
-- 284:36-36 CorrectedReciprocalPower
theorem exercise_9_4_1_d_corrected :
    (∀ x : ℝ, x ≠ -1 → (ordered (fun n => reciprocalPlus n x) ↔ 1 < |x|)) ∧
    (∀ y : ℝ, 1 < y → UniformSeries reciprocalPlus {x | y ≤ |x|}) ∧
    ¬ UniformSeries reciprocalPlus (Ioi 1) := by
  have u (y : ℝ) (e : 1 < y) : UniformSeries reciprocalPlus {x | y ≤ |x|} :=
    theorem_9_4_6 (away e) (scaleSeries _ (orderedOfSummable
      (summable_geometric_of_lt_one (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ e))))
  refine ⟨fun x _ => ⟨fun h => ?_,fun e => uniformPoint (u _ e) (show |x| ≤ |x| from le_rfl)⟩,u,?_⟩
  · by_contra! l
    have t := theorem_3_7_3 h
    obtain ⟨N,w⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))
    have q := w (2*N) (by omega)
    have b : x^(2*N) ≤ 1 := (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) l)
    have p : 0 ≤ x^(2*N) := by rw [pow_mul]; positivity
    rw [reciprocalPlus,div_lt_iff₀ (by positivity)] at q; linarith
  · refine endpointObstruction (x := 1) (z := 1/2) ?_ (by simp) (by norm_num) ?_
    · exact .of_forall fun i => continuousAt_const.div (by fun_prop) (by norm_num)
    · exact .of_forall fun i => by norm_num [reciprocalPlus]

-- 284:38-38 PowerFraction
theorem exercise_9_4_1_e :
    let F : Family := fun n x => x^n/(x^n+1)
    (∀ x ≥ 0, ordered (fun n => F n x) ↔ x < 1) ∧
    (∀ b : ℝ, 0 ≤ b → b < 1 → UniformSeries F (Icc 0 b)) ∧ ¬ UniformSeries F (Ico 0 1) := by
  intro F
  have g (b : ℝ) (p : 0 ≤ b) (l : b < 1) : UniformSeries F (Icc 0 b) := by
    apply theorem_9_4_6 _ (orderedOfSummable (summable_geometric_of_lt_one p l))
    intro n _ x hx
    obtain ⟨u,v⟩ := hx
    unfold F; rw [abs_of_nonneg (by positivity)]
    exact (div_le_self (by positivity) (by simp; positivity)).trans (pow_le_pow_left₀ u v _)
  refine ⟨fun x p => ⟨fun h => ?_,fun l => uniformPoint (g x p l) ⟨p,le_rfl⟩⟩,g,?_⟩
  · by_contra! l
    obtain ⟨i,u⟩ := ((theorem_3_7_3 h).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).exists
    unfold F at u; rw [div_lt_iff₀ (by positivity)] at u; linarith [one_le_pow₀ l (n := i)]
  · refine endpointObstruction (x := 1) (z := 1/2) ?_ (by simp [closure_Ico zero_ne_one]) (by norm_num) ?_
    · exact .of_forall fun i => ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    · exact .of_forall fun i => by norm_num [F]

-- 284:38-38 AlternatingShiftUniform
theorem exercise_9_4_1_f : UniformSeries (fun n x => (-1:ℝ)^n/(n+x)) (Ici 0) := by
  let w (x : ℝ) (n : ℕ) := 1/((n:ℝ)+x)
  have m (x) (hx : 0 ≤ x) : definition_3_3_1_b (w x) := by
    intro i hi j hj l; unfold w
    exact one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg (by exact_mod_cast (zero_lt_one.trans_le (mem_Ici.mp hi))) hx) (add_le_add_left (show (i:ℝ) ≤ j by exact_mod_cast l) x |> fun h => by simpa [add_comm] using h)
  have t (x) (hx : 0 ≤ x) : ordered (alt (w x)) := by
    apply theorem_9_3_2 (fun n hn => by unfold w; positivity) (m x hx)
    simpa [w,Lim,one_div,Pi.inv_def] using (tendsto_atTop_add_const_right atTop x
      (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
  let f (x : ℝ) := if h : 0 ≤ x then -(t x h).choose else 0
  refine ⟨f,majorize tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun n x hx => ?_)⟩
  have e : pref (fun n x => (-1:ℝ)^n/(n+x)) n x = -ps (alt (w x)) n := by
    simp only [pref,p279_l06,ps,definition_3_7_1,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    unfold alt w; rw [pow_succ]; ring
  change 0 ≤ x at hx
  rw [e,show f x = _ from dif_pos hx,neg_sub_neg]
  apply (exercise_9_3_2_corrected (m x hx) (t x hx).choose_spec n).trans
  unfold w; push_cast; apply one_div_le_one_div_of_le (by positivity); linarith

-- 284:40-41 AbsoluteFourierSineSeries
theorem exercise_9_4_2 (h : Absolute a) :
    let F : Family := fun n x => a n*sin (n*x)
    definition_9_4_1_b F univ ∧ UniformSeries F univ := by
  intro F
  exact dominated h fun _ _ _ _ => by
    unfold F; rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

-- 284:43-44 NecessarySineCoefficientDecay
theorem exercise_9_4_3 (p : ∀ n ≥ 1, 0 < a n) (m : definition_3_3_1_b a)
    (h : UniformSeries (fun n x => a n*sin (n*x)) univ) : Lim (fun n => n*a n) 0 := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,t⟩ := theorem_9_4_5.mp h (ε/4) (by positivity)
  filter_upwards [eventually_ge_atTop (2*N+1)] with n hn
  let k := n/2
  let x := π/2/n
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ap := p n (by omega)
  have e := t k (by unfold k; omega) (n-k) (by unfold k; omega) x (mem_univ _)
  have b : ∑ _i ∈ Finset.range (n-k), a n/2 ≤
      ∑ i ∈ Finset.range (n-k), a (k+i+1)*sin ((k+i+1:ℕ)*x) := by
    apply Finset.sum_le_sum
    intro i hi
    have q := Finset.mem_range.mp hi
    have u : k+i+1 ≤ n := by omega
    have v : (n:ℝ) ≤ 2*↑(k+i+1:ℕ) := by exact_mod_cast (show n ≤ 2*(k+i+1) by unfold k; omega)
    have r : ((k+i+1:ℕ):ℝ)/n ≤ 1 := (div_le_one np).mpr (by exact_mod_cast u)
    have z := le_sin_mul (by positivity) r
    rw [show π/2*(↑(k+i+1:ℕ)/n) = ↑(k+i+1:ℕ)*x by unfold x; ring] at z
    have g : (1:ℝ)/2 ≤ ↑(k+i+1:ℕ)/n := by rw [le_div_iff₀ np]; linarith
    rw [div_eq_mul_one_div]
    exact mul_le_mul (m (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) u) (g.trans z) (by norm_num) (p _ (by omega)).le
  have l := b.trans_lt ((le_abs_self _).trans_lt e)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at l
  have w : (n:ℝ) ≤ 2*↑(n-k:ℕ) := by exact_mod_cast (show n ≤ 2*(n-k) by unfold k; omega)
  rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]; nlinarith

abbrev QuadraticMajorant := @exercise_9_4_1_a
abbrev SingularReciprocalSquare := @exercise_9_4_1_b
abbrev SineScaledSquares := @exercise_9_4_1_c
abbrev MissingMinusOne := @exercise_9_4_1_d_counterexample
abbrev CorrectedReciprocalPower := @exercise_9_4_1_d_corrected
abbrev PowerFraction := @exercise_9_4_1_e
abbrev AlternatingShiftUniform := @exercise_9_4_1_f
abbrev AbsoluteFourierSineSeries := @exercise_9_4_2
abbrev NecessarySineCoefficientDecay := @exercise_9_4_3

end
end Bartle.RealAnalysis.Chapter09
