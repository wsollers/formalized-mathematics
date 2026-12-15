import Zorich.MathematicalAnalysis1.Chapter06.ErrorFunction
import Zorich.MathematicalAnalysis1.Chapter06.Bonnet

namespace Zorich.MathematicalAnalysis1.Midterms
noncomputable section
open Chapter06 Set Filter Topology Real MeasureTheory intervalIntegral

-- 568:17-18 Finite Hölder on cell-width-scaled samples, then the tagged limit.
abbrev midterm_3_1_holder := @exercise_6_2_4_b
abbrev MidtermIntegralHolder := @midterm_3_1_holder

-- 568:17-18 Finite Minkowski with the same partition on both sides, including exponent one.
abbrev midterm_3_1_minkowski := @exercise_6_2_4_c
abbrev MidtermIntegralMinkowski := @midterm_3_1_minkowski

-- 568:17-18 Apply finite Jensen with normalized widths before taking the limit.
theorem midterm_3_1_jensen {a b : ℝ} (f g : ℝ → ℝ) (h : Proper g a b)
    (j : ConvexOn ℝ univ f) (c : Continuous f) :
    f ((∫ t in a..b, g t)/(b-a)) ≤ (∫ t in a..b, f (g t))/(b-a) := by
  haveI := fine_ne h.1
  have p := sub_pos.mpr h.1
  have q : Proper (f ∘ g) a b := by
    obtain ⟨⟨C,k⟩,r⟩ := (theorem_6_1 h.1).mp h
    obtain ⟨B,u⟩ := (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn c.continuousOn
    refine (theorem_6_1 h.1).mpr ⟨⟨B,fun t ht => ?_⟩,?_⟩
    · simpa using u (g t) (abs_le.mp (k t ht))
    exact r.mono fun t ht hmem => c.continuousAt.comp_continuousWithinAt (ht hmem)
  refine le_of_tendsto_of_tendsto'
    ((c.tendsto _).comp ((p354_l23.mp (bridge h).2).div_const (b-a)))
    ((p354_l23.mp (bridge q).2).div_const (b-a)) ?_
  intro v
  have t := j.map_sum_le (t := Finset.range v.p.n)
    (w := fun i => dx v.p i/(b-a)) (p := fun i => g (v.t i))
    (fun i hi => div_nonneg (width_pos _ (Finset.mem_range.mp hi)).le p.le)
    (by rw [← Finset.sum_div,widths,div_self p.ne']) (fun _ _ => mem_univ _)
  simpa [definition_6_1_3,Finset.sum_div,Finset.mul_sum,Finset.sum_mul,div_eq_mul_inv,smul_eq_mul,mul_assoc,mul_comm,
    mul_left_comm] using t
abbrev TaggedIntegralJensen := @midterm_3_1_jensen

private lemma bellBand (t : ℝ) : 1-t^2 ≤ bell t ∧ bell t ≤ 1-t^2+t^4/2 := by
  have m : MonotoneOn (fun x => 1-x+x^2/2-exp (-x)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (by fun_prop) (by fun_prop)
    intro x _
    have d := hasDerivAt_id' x
    have eq := (((d.const_sub 1).add ((d.pow 2).div_const 2)).sub d.neg.exp).deriv
    simp only [Pi.add_def,Pi.sub_def,Pi.pow_apply,Pi.neg_apply] at eq
    rw [eq]
    norm_num; linarith [add_one_le_exp (-x)]
  have b := m left_mem_Ici (mem_Ici.mpr (sq_nonneg t)) (sq_nonneg t)
  unfold bell; norm_num at b
  constructor <;> nlinarith [add_one_le_exp (-(t^2))]

-- 568:19-21 Integrating the two polynomial envelopes certifies 0.72 within ten percent.
theorem midterm_3_2 : let I := ∫ t in (0:ℝ)..1, bell t
    0 < I ∧ |I-0.72|/I < 0.1 := by
  intro I
  have c : Continuous bell := by unfold bell; fun_prop
  have e := integral_mono_on (μ := volume) zero_le_one
    ((show Continuous (fun t : ℝ => 1-t^2) by fun_prop).intervalIntegrable (μ := volume) 0 1)
    (c.intervalIntegrable (μ := volume) 0 1) (fun t _ => (bellBand t).1)
  have u := integral_mono_on (μ := volume) zero_le_one (c.intervalIntegrable (μ := volume) 0 1)
    ((show Continuous (fun t : ℝ => 1-t^2+t^4/2) by fun_prop).intervalIntegrable (μ := volume) 0 1)
    (fun t _ => (bellBand t).2)
  have k (n : ℕ) := (show Continuous (fun t : ℝ => t^n) by fun_prop).intervalIntegrable (μ := volume) 0 1
  rw [integral_add (intervalIntegrable_const.sub (k 2)) ((k 4).div_const 2),intervalIntegral.integral_div] at u
  rw [intervalIntegral.integral_sub intervalIntegrable_const (k 2)] at e u
  norm_num [integral_pow] at e u
  unfold I
  have h : 0 < ∫ t in (0:ℝ)..1, bell t := by linarith
  exact ⟨h,(div_lt_iff₀ h).mpr (abs_lt.mpr ⟨by linarith,by linarith⟩)⟩
abbrev CertifiedGaussianArea := @midterm_3_2

-- 568:22-27 The odd increasing sigmoid has asymptotes ±1 and derivative 2 exp(−x²)/√π.
theorem midterm_3_3 :
    Function.Odd erf ∧ StrictMono erf ∧ Tendsto erf atTop (𝓝 1) ∧ Tendsto erf atBot (𝓝 (-1)) ∧
    ∀ x, HasDerivAt erf (2/√π*bell x) x := by
  obtain ⟨_,o,_,t⟩ := exercise_6_5_5_a_corrected
  have d (x) : HasDerivAt erf (2/√π*bell x) x := by
    have c : Continuous bell := by unfold bell; fun_prop
    rw [show erf = fun t => 2/√π*p380_l77 bell 0 t from funext exercise_6_5_5_b_half]
    exact (integral_hasDerivAt_right (c.intervalIntegrable 0 x)
      ⟨univ,univ_mem,c.aestronglyMeasurable⟩ c.continuousAt).const_mul _
  exact ⟨o,strictMono_of_deriv_pos fun x => by rw [(d x).deriv]; unfold bell; positivity,
    t,(t.comp tendsto_neg_atBot_atTop).neg.congr (fun x => by simp [o x]),d⟩
abbrev ErrorIntegralGraph := @midterm_3_3

-- 568:28-45 The four-term truncation with residual little-oh of the full Gaussian scale.
abbrev midterm_3_3_four := @exercise_6_5_5_b
abbrev FourGaussianCorrections := @midterm_3_3_four

def coeff : ℕ → ℝ
  | 0 => 1/2
  | n+1 => -((2*n:ℝ)+1)*coeff n/2

def tailError (n : ℕ) (x : ℝ) :=
  1-erf x-2/√π*bell x*∑ j ∈ Finset.range n, coeff j/x^(2*j+1)

private lemma tailD (n : ℕ) {x : ℝ} (h : 0 < x) :
    HasDerivAt (tailError n) (-(4/√π)*coeff n*bell x/x^(2*n)) x := by
  induction n with
  | zero =>
    convert! (midterm_3_3.2.2.2.2 x).const_sub 1 using 1
    · funext t; simp [tailError]
    · norm_num [coeff] <;> ring <;> simp
  | succ n ih =>
    have e : tailError (n+1) = fun t => tailError n t-2/√π*bell t*(coeff n/t^(2*n+1)) := by
      funext t; rw [tailError,Finset.sum_range_succ,tailError]; ring
    rw [e]
    convert! ih.sub (((bell_derivative x).const_mul (2/√π)).mul
      ((hasDerivAt_const x (coeff n)).div ((hasDerivAt_id' x).pow (2*n+1)) (show x^(2*n+1) ≠ 0 from pow_ne_zero _ h.ne'))) using 1
    simp only [Pi.div_apply,Pi.pow_apply,Pi.mul_apply,coeff,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
      Nat.mul_add,pow_add,pow_one]
    field_simp <;> ring

-- 568:46-47 The recurrence gives an asymptotic expansion to every finite order.
theorem midterm_3_3_series (n : ℕ) :
    Tendsto (fun t => tailError (n+1) t/(bell t/t^(2*n+1))) atTop (𝓝 0) := by
  have b : Tendsto bell atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  have s : Tendsto (fun x : ℝ => ∑ j ∈ Finset.range (n+1), coeff j/x^(2*j+1)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (n+1)) (fun j _ =>
      (tendsto_const_nhds (x := coeff j)).div_atTop
        (tendsto_pow_atTop (show 2*j+1 ≠ 0 by omega)))
  let m := 2*n+1
  have d (t : ℝ) (h : 0 < t) :
      HasDerivAt (fun x => bell x/x^m) (-(bell t*(2*t^2+m))/t^(m+1)) t := by
    convert! (bell_derivative t).div ((hasDerivAt_id' t).pow m) (show t^m ≠ 0 from pow_ne_zero _ h.ne') using 1
    simp only [Pi.pow_apply]; unfold m; rw [Nat.add_sub_cancel,pow_succ,pow_succ]; field_simp <;> ring
  apply HasDerivAt.lhopital_zero_atTop
    (f' := fun t => -(4/√π)*coeff (n+1)*bell t/t^(2*(n+1)))
    (g' := fun t => -(bell t*(2*t^2+m))/t^(m+1))
    ((eventually_gt_atTop (0:ℝ)).mono fun _ ht => tailD _ ht)
    ((eventually_gt_atTop (0:ℝ)).mono fun _ ht => d _ ht)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    unfold bell; exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)
  · unfold tailError
    simpa only [tailError,sub_self,mul_zero,zero_mul,sub_zero] using (midterm_3_3.2.2.1.const_sub 1).sub ((b.const_mul (2/√π)).mul s)
  · exact b.div_atTop (tendsto_pow_atTop (by omega))
  have t : Tendsto (fun x : ℝ => 2*x^2+m) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop
      (by norm_num : (0:ℝ) < 2))
  apply ((tendsto_const_nhds (x := 4/√π*coeff (n+1))).div_atTop t).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have : 0 < bell x := exp_pos _
  rw [show 2*(n+1) = m+1 by unfold m; omega]; field_simp <;> ring
abbrev AllGaussianCorrections := @midterm_3_3_series

-- 568:46-47 Zero is outside the domain; at every other real argument the terms fail to vanish.
theorem midterm_3_3_diverges (x : ℝ) (h : x ≠ 0) :
    ¬ Tendsto (fun n => coeff n/x^(2*n+1)) atTop (𝓝 0) := by
  let u := fun n => |coeff n/x^(2*n+1)|
  have k (n) : coeff n ≠ 0 := by
    induction n with
    | zero => norm_num [coeff]
    | succ n ih => exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity)) ih) (by norm_num)
  obtain ⟨N,l⟩ := exists_nat_gt (x^2)
  have b (n) (hn : N ≤ n) : u N ≤ u n := by
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      apply ih.trans
      have p : x^2 < n := l.trans_le (by exact_mod_cast hn)
      unfold u
      rw [coeff,show 2*(n+1)+1 = (2*n+1)+2 by omega,pow_add x (2*n+1) 2,abs_div,abs_div,abs_div,
        abs_mul,abs_neg,abs_mul,abs_of_pos (sq_pos_of_ne_zero h),
        abs_of_pos (show (0:ℝ) < 2*n+1 by positivity)]
      norm_num; field_simp; rw [le_div_iff₀ (sq_pos_of_ne_zero h)]; nlinarith [mul_le_mul_of_nonneg_left p.le (abs_nonneg (coeff n))]
  intro t
  have j : 0 < u N := abs_pos.mpr (div_ne_zero (k N) (by positivity))
  have a := ge_of_tendsto t.abs ((eventually_ge_atTop N).mono b)
  simpa using j.not_ge (by simpa using a)
abbrev DivergentGaussianSeries := @midterm_3_3_diverges

end
end Zorich.MathematicalAnalysis1.Midterms
