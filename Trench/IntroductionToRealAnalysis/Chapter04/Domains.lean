import Trench.IntroductionToRealAnalysis.Chapter04.Magnitudes
import Trench.IntroductionToRealAnalysis.Chapter04.Averages

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real Lebl.BasicAnalysis1.Chapter02 Lebl.BasicAnalysis1.Chapter06
open scoped Topology
variable {S : Set ℝ} {a r x : ℝ}

lemma gapAt (s : IsClosed S) (h : a ∉ S) : ∃ d : ℝ, 0 < d ∧ ∀ x ∈ S, d ≤ |x-a| := by
  obtain ⟨d,p,k⟩ := Metric.isOpen_iff.mp s.isOpen_compl a h
  exact ⟨d,p,fun x hx => le_of_not_gt fun e => k (show x ∈ Metric.ball a d by
    rwa [Metric.mem_ball,Real.dist_eq]) hx⟩

lemma nearEnds (s : IsClosed S) (h : 1 ∉ S) (k : -1 ∉ S) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ x ∈ S, |x| ≤ 1-d ∨ 1+d ≤ |x| := by
  obtain ⟨u,p,b⟩ := gapAt s h
  obtain ⟨v,q,c⟩ := gapAt s k
  refine ⟨min 1 (min u v),by positivity,min_le_left _ _,fun x hx => ?_⟩
  have i := (min_le_right (1:ℝ) (min u v)).trans ((min_le_left _ _).trans (b x hx))
  have j := (min_le_right (1:ℝ) (min u v)).trans ((min_le_right _ _).trans (c x hx))
  rcases le_total 0 x with e|e
  · rw [abs_of_nonneg e]; rcases le_abs.mp i with t|t
    · right; linarith
    · left; linarith
  rw [abs_of_nonpos e]; rcases le_abs.mp j with t|t
  · left; linarith
  · right; linarith

lemma boundarySmall {F : ℕ → ℝ → ℝ} {l : Filter ℝ} [l.NeBot] (h : S ∈ l)
    (u : UC F (fun _ => a) S) {b : ℕ → ℝ} (t : ∀ n, Tendsto (F n) l (𝓝 (b n))) :
    Lim b a := by
  obtain ⟨w,k,z⟩ := exercise_4_4_13_b h u t
  exact tendsto_nhds_unique z tendsto_const_nhds ▸ k

-- @264:29-34 OscillatoryPowersOnClosedSubsets
theorem exercise_4_4_5_a :
    let F := fun (n : ℕ) (x : ℝ) => x^n*sin (n*x)
    (∀ S : Set ℝ, IsClosed S → S ⊆ Ioo (-1) 1 → UC F (fun _ => 0) S) ∧
    ¬UC F (fun _ => 0) (Ioo (-1) 1) := by
  intro F
  constructor
  · intro S s h
    obtain ⟨d,p,q,k⟩ := nearEnds s (fun e => lt_irrefl _ (h e).2) (fun e => lt_irrefl _ (h e).1)
    apply smallOn ((example_4_1_8 (1-d)).1 (by rw [abs_of_nonneg (sub_nonneg.mpr q)]; linarith))
    filter_upwards with n x hx
    have e := (k x hx).resolve_right (by linarith [abs_lt.mpr (h hx)])
    rw [sub_zero,abs_mul,abs_pow]
    exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans
      (pow_le_pow_left₀ (abs_nonneg _) e _)
  intro u
  have t : Lim (fun n : ℕ => sin n) 0 := boundarySmall (Ioo_mem_nhdsLT (by norm_num)) u
    (fun n => by simpa [F] using ((show Continuous (F n) by unfold F; fun_prop).continuousWithinAt (s := Iio 1) (x := 1)).tendsto)
  have z : Lim (fun n : ℕ => sin (n+1:ℝ)) 0 := by
    simpa [Function.comp_def] using t.comp (tendsto_add_atTop_nat 1)
  have h := (z.abs.add t.abs)
  have d : sin 1 ≤ |(0:ℝ)|+|0| := ge_of_tendsto h (by
    filter_upwards with n
    have e : sin 1 = sin (n+1:ℝ)*cos n - cos (n+1:ℝ)*sin n := by rw [← sin_sub]; ring_nf
    rw [e]
    refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
      (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)))
  simp only [abs_zero,add_zero] at d
  linarith [sin_pos_of_pos_of_lt_pi one_pos (by linarith [pi_gt_three])]

-- @264:35-39 ReciprocalPowerStepOnClosedSubsets
theorem exercise_4_4_5_b :
    let F := fun (n : ℕ) (x : ℝ) => 1/(1+x^(2*n))
    let f := fun x : ℝ => if |x| < 1 then (1:ℝ) else 0
    (∀ S : Set ℝ, IsClosed S → S ⊆ {x | x ≠ 1 ∧ x ≠ -1} → UC F f S) ∧
    ¬UC F f {x | x ≠ 1 ∧ x ≠ -1} := by
  intro F f
  have e (x : ℝ) (n : ℕ) : x^(2*n) = (|x|^2)^n := by rw [sq_abs,pow_mul]
  constructor
  · intro S s h
    obtain ⟨d,p,q,k⟩ := nearEnds s (fun z => (h z).1 rfl) (fun z => (h z).2 rfl)
    have v := sub_nonneg.mpr q
    have l := (example_4_1_8 ((1-d)^2)).1 (by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith)
    have m := invPower (x := (1+d)^2) (by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith)
    apply smallOn (by simpa using l.add m : Lim (fun n => ((1-d)^2)^n+(((1+d)^2)^n)⁻¹) 0)
    filter_upwards with n x hx
    unfold F f
    rw [e]
    rcases k x hx with b|b
    · rw [if_pos (show |x| < 1 by linarith),abs_of_nonpos (sub_nonpos.mpr
        (div_le_self zero_le_one (le_add_of_nonneg_right (by positivity))))]
      have w : (|x|^2)^n ≤ ((1-d)^2)^n := by gcongr
      refine le_add_of_le_of_nonneg (le_trans ?_ w) (by positivity)
      have z := sq_nonneg ((|x|^2)^n)
      field_simp; linarith
    rw [if_neg (show ¬|x| < 1 by linarith),sub_zero,abs_of_pos (by positivity),← one_div]
    refine le_add_of_nonneg_of_le (by positivity) (one_div_le_one_div_of_le (by positivity)
      (le_add_of_nonneg_of_le zero_le_one ?_))
    gcongr
  intro u
  have k : UC F (fun _ => 1) (Ioo (0:ℝ) 1) := by
    refine p229_l35.mpr fun ε he => ?_
    obtain ⟨N,t⟩ := p229_l35.mp u ε he
    exact ⟨N,fun n hn x hx => by simpa [f,abs_of_pos hx.1,hx.2] using t n hn x ⟨hx.2.ne,by linarith [hx.1]⟩⟩
  have l : Lim (fun _ => (1:ℝ)/2) 1 := boundarySmall (Ioo_mem_nhdsLT zero_lt_one) k
    (fun n => by
      have d : ContinuousAt (F n) 1 := continuousAt_const.div
        (continuousAt_const.add (continuousAt_id.pow _)) (by simp)
      simpa [F,one_add_one_eq_two] using d.continuousWithinAt (s := Iio 1) |>.tendsto)
  have := tendsto_nhds_unique l tendsto_const_nhds; norm_num at this

-- @264:40-43 SineQuotientOnClosedPositiveSets
theorem exercise_4_4_5_c :
    let F := fun (n : ℕ) (x : ℝ) => n^2*sin x/(1+n^2*x)
    (∀ S : Set ℝ, IsClosed S → S ⊆ Ioi 0 → UC F sinc S) ∧ ¬UC F sinc (Ioi 0) := by
  intro F
  constructor
  · intro S s h
    obtain ⟨d,p,q⟩ := gapAt s (a := 0) (fun z => lt_irrefl _ (mem_Ioi.mp (h z)))
    have z : Lim (fun n => 1/((n:ℝ)^2*d)) 0 := by
      simpa [div_mul_eq_div_div,div_pow] using (invN.pow 2).div_const d
    apply smallOn z
    filter_upwards [eventually_gt_atTop 0] with n hn x hx
    have v : 0 < x := h hx
    have b : d ≤ x := by simpa [abs_of_pos v] using q x hx
    rw [sinc_of_ne_zero v.ne',show F n x-sin x/x = -sin x/(x*(1+n^2*x)) by
      unfold F; field_simp; ring,abs_div,abs_neg,abs_of_pos (by positivity : 0 < x*(1+n^2*x))]
    have d' : |sin x| ≤ x := by simpa [abs_of_pos v] using (abs_sin_le_abs (x := x))
    calc
      _ ≤ x/(x*(1+n^2*x)) := by gcongr
      _ = 1/(1+n^2*x) := by field_simp
      _ ≤ _ := one_div_le_one_div_of_le (by positivity)
        (le_add_of_nonneg_of_le zero_le_one (by gcongr))
  intro u
  have t (n) : Tendsto (F n) (𝓝[>] 0) (𝓝 0) := by
    have d : ContinuousAt (F n) 0 := by unfold F; fun_prop (disch := simp)
    simpa [F] using d.continuousWithinAt (s := Ioi 0) |>.tendsto
  obtain ⟨s,l,k⟩ := exercise_4_4_13_b self_mem_nhdsWithin u t
  have b := tendsto_nhds_unique k (continuous_sinc.continuousWithinAt.tendsto)
  rw [sinc_zero] at b
  exact zero_ne_one ((tendsto_nhds_unique tendsto_const_nhds l).trans b)

-- @566:18-19 WeightedPowersOnSeparatedDomains
theorem answer_4_4_7_b (p : 0 < r) (q : r < 1)
    (h : ∀ x ∈ S, |x| ≤ r ∨ |x| = 1) :
    UC (fun n x => (n:ℝ)*x^n*(1-x^2)) (fun _ => 0) S := by
  apply smallOn (scaledPower (x := r) (by rwa [abs_of_pos p]))
  filter_upwards with n x hx
  rcases h x hx with b|e
  · have k : x^2 ≤ 1 := by nlinarith [sq_abs x,abs_nonneg x]
    rw [sub_zero,abs_mul,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (sub_nonneg.mpr k)]
    exact (mul_le_of_le_one_right (by positivity) (sub_le_self _ (sq_nonneg _))).trans (by gcongr)
  simp [unitSq e]; positivity

-- @566:18-19 PowerDifferenceOnSeparatedDomains
theorem answer_4_4_7_c (p : 0 < r) (q : r < 1)
    (h : ∀ x ∈ S, |x| ≤ r ∨ x = 1) :
    UC (fun n x => x^n*(1-x^n)) (fun _ => 0) S := by
  have t := (example_4_1_8 r).1 (by rwa [abs_of_pos p])
  apply smallOn (by simpa using t.mul_const 2 : Lim (fun n => r^n*2) 0)
  filter_upwards with n x hx
  rcases h x hx with b|e
  · rw [sub_zero,abs_mul,abs_pow]
    apply mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) b n) _ (abs_nonneg _) (by positivity)
    have d := pow_le_one₀ (abs_nonneg _) (b.trans q.le) (n := n)
    have v := abs_sub 1 (x^n); rw [abs_one,abs_pow] at v; linarith
  simp [e]; positivity

lemma sineErr (x : ℝ) : |sin x-x| ≤ |x|^3/6 := by
  rw [abs_sub_comm]
  exact abs_sub_sin_le x

-- @264:56-59 ScaledSineUniformExactlyOnBoundedSets
theorem exercise_4_4_7_f :
    UC (fun n x => (n:ℝ)*sin (x/n)) id S ↔ ∃ r : ℝ, ∀ x ∈ S, |x| ≤ r := by
  constructor
  · intro u
    obtain ⟨N,t⟩ := p229_l35.mp u 1 one_pos
    refine ⟨N+1,fun x hx => ?_⟩
    have v := t N le_rfl x hx
    rw [id_eq,abs_sub_comm] at v
    have k := abs_sub (x-N*sin (x/N)) (-(N*sin (x/N)))
    rw [sub_neg_eq_add,sub_add_cancel,abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] at k
    linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) N) (abs_sin_le_one (x/N))]
  rintro ⟨r,h⟩
  have l : Lim (fun n => |r|^3/6*(1/(n:ℝ))^2) 0 := by
    simpa using (invN.pow 2).const_mul (|r|^3/6)
  apply smallOn l
  filter_upwards [eventually_gt_atTop 0] with n hn x hx
  rw [id_eq,show n*sin (x/n)-x = n*(sin (x/n)-x/n) by field_simp <;> ring,
    abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ))]
  apply (mul_le_mul_of_nonneg_left (sineErr _) (by positivity : 0 ≤ (n:ℝ))).trans
  rw [abs_div,abs_of_pos (by positivity : 0 < (n:ℝ))]
  have b := (h x hx).trans (le_abs_self _)
  calc
    _ ≤ n*((|r|/n)^3/6) := by gcongr
    _ = _ := by field_simp <;> ring

-- @566:23-23 ScaledCosineOnBoundedSets
theorem answer_4_4_7_g (h : ∃ r : ℝ, ∀ x ∈ S, |x| ≤ r) :
    UC (fun n x => (n:ℝ)^2*(1-cos (x/n))) (fun x => x^2/2) S := by
  obtain ⟨r,b⟩ := h
  have k := (exercise_4_4_7_f (S := (fun x : ℝ => x/2) '' S)).mpr
    ⟨r/2,by rintro _ ⟨x,hx,rfl⟩; rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; gcongr; exact b x hx⟩
  refine p229_l35.mpr fun ε he => ?_
  obtain ⟨N,t⟩ := p229_l35.mp k (ε/(2*(|r|+1))) (by positivity)
  refine ⟨N,fun n hn x hx => ?_⟩
  have v := t n hn _ (mem_image_of_mem (fun x : ℝ => x/2) hx)
  simp only [id_eq] at v
  have d : |n*sin (x/2/n)| ≤ |x/2| := by
    by_cases w : n = 0
    · simp [w]
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul_of_nonneg_left abs_sin_le_abs (by positivity)).trans ?_
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]; field_simp <;> exact le_rfl
  have y : |n*sin (x/2/n)+x/2| ≤ |r|+1 := by
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at d ⊢
    linarith [b x hx,le_abs_self r]
  rw [show x/n = 2*(x/2/n) by ring,cos_two_mul_eq_one_sub,
    show (n:ℝ)^2*(1-(1-2*sin (x/2/n)^2))-x^2/2 =
      (n*sin (x/2/n)-x/2)*(2*(n*sin (x/2/n)+x/2)) by ring,
    abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left y (by norm_num))
    (abs_nonneg _)).trans_lt ((lt_div_iff₀ (by positivity)).mp v)

-- @566:24-24 GaussianOnPuncturedExteriorAndOrigin
theorem answer_4_4_7_h (p : 0 < r) (h : ∀ x ∈ S, x = 0 ∨ r ≤ |x|) :
    UC (fun n x => n*x*exp (-(n:ℝ)*x^2)) (fun _ => 0) S := by
  have t := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ (sq_pos_of_pos p)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply smallOn (by simpa [Function.comp_def,mul_comm,Lim] using t.mul_const r :
    Lim (fun n => (n:ℝ)*exp (-(n:ℝ)*r^2)*r) 0)
  have k := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/r^2))
  filter_upwards [k] with n hn x hx
  rcases h x hx with e|e
  · simp [e]; positivity
  have w : 1 ≤ (n:ℝ)*r^2 := (div_le_iff₀ (by positivity)).mp hn
  have d : |x| ≤ r*exp ((n:ℝ)*(x^2-r^2)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) p.le)
    have y := mul_le_mul_of_nonneg_right w (sub_nonneg.mpr e)
    have z := mul_nonneg (show 0 ≤ r*(n:ℝ) by positivity)
      (show 0 ≤ x^2-r^2-r*(|x|-r) by nlinarith [sq_abs x,sq_nonneg (|x|-r)])
    linarith
  rw [sub_zero,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos (exp_pos _)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d (by positivity))
    (exp_pos _).le).trans_eq
  rw [mul_assoc,mul_assoc,← exp_add,show n*(x^2-r^2)+-(n:ℝ)*x^2 = -n*r^2 by ring]; ring

abbrev OscillatoryPowersOnClosedSubsets := @exercise_4_4_5_a -- 264:29-34
abbrev ReciprocalPowerStepOnClosedSubsets := @exercise_4_4_5_b -- 264:35-39
abbrev SineQuotientOnClosedPositiveSets := @exercise_4_4_5_c -- 264:40-43
abbrev WeightedPowersOnSeparatedDomains := @answer_4_4_7_b -- 566:18-19
abbrev PowerDifferenceOnSeparatedDomains := @answer_4_4_7_c -- 566:18-19
abbrev ScaledSineUniformExactlyOnBoundedSets := @exercise_4_4_7_f -- 264:56-59
abbrev ScaledCosineOnBoundedSets := @answer_4_4_7_g -- 566:23-23
abbrev GaussianOnPuncturedExteriorAndOrigin := @answer_4_4_7_h -- 566:24-24

end Trench.IntroductionToRealAnalysis.Chapter04
