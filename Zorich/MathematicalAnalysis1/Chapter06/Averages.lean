import Zorich.MathematicalAnalysis1.Chapter06.Substitution
import Zorich.MathematicalAnalysis1.Chapter05.TaylorProblems

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology Real MeasureTheory intervalIntegral
variable {a b x δ T : ℝ} {f : ℝ → ℝ}

-- 388:24-53 example HalfDisk | The library proof substitutes sine on the increasing branch and integrates cosine squared.
theorem example_6_3_1 : (∫ t in (-1:ℝ)..1, √(1-t^2)) = π/2 := integral_sqrt_one_sub_sq

-- 388:54-64 claim HalfDiskPrimitive | The alternative primitive, differentiated in the interior where the square root is positive.
theorem p388_l54 (h : |x| < 1) :
    HasDerivAt (fun t => (t*√(1-t^2)+arcsin t)/2) (√(1-x^2)) x := by
  have u : 0 < 1-x^2 := by nlinarith [(abs_lt.mp h).1,(abs_lt.mp h).2]
  have v := (((hasDerivAt_id' x).pow 2).const_sub 1).sqrt u.ne'
  convert! (((hasDerivAt_id' x).mul v).add (Chapter05.p330_l30 h).1).div_const 2 using 1
  have := sqrt_pos.mpr u
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one]
  field_simp
  nlinarith [sq_sqrt u.le]

-- 388:65-389:30 example MixedHarmonics | Odd symmetry includes the equal-frequency case without division by zero.
theorem example_6_3_2_a (m n : ℕ) : (∫ t in -π..π, sin (m*t)*cos (n*t)) = 0 := by
  have h := integral_comp_neg (a := -π) (b := π) (fun t => sin (m*t)*cos (n*t))
  simp only [mul_neg,sin_neg,cos_neg,neg_mul,intervalIntegral.integral_neg,neg_neg] at h
  linarith

-- 388:70-389:47 example SineEnergy | Natural harmonic m starts at one.
theorem example_6_3_2_b (m : ℕ) (h : 0 < m) : (∫ t in -π..π, sin (m*t)^2) = π := by
  have z : (m:ℝ) ≠ 0 := by positivity
  rw [integral_comp_mul_left (fun t => sin t^2) z,integral_sin_sq,smul_eq_mul]
  simp only [mul_neg,sin_neg,sin_nat_mul_pi,neg_zero,zero_mul]
  field_simp <;> ring

-- 388:74-389:64 example CosineEnergy | The zero mode would instead have energy 2π.
theorem example_6_3_2_c (n : ℕ) (h : 0 < n) : (∫ t in -π..π, cos (n*t)^2) = π := by
  have z : (n:ℝ) ≠ 0 := by positivity
  rw [integral_comp_mul_left (fun t => cos t^2) z,integral_cos_sq,smul_eq_mul]
  simp only [mul_neg,sin_neg,sin_nat_mul_pi,neg_zero,mul_zero]
  field_simp <;> ring

-- 389:65-121 example ParityIntegral | Restrict the parity relation to the segment of integration.
theorem example_6_3_3 (h : Proper f (-a) a) :
    ((∀ t ∈ Icc (-a) a, f (-t) = f t) → (∫ t in -a..a, f t) = 2*∫ t in (0:ℝ)..a, f t) ∧
    ((∀ t ∈ Icc (-a) a, f (-t) = -f t) → (∫ t in -a..a, f t) = 0) := by
  have p : 0 < a := by linarith [h.1]
  have s := (lemma_6_2_1 (neg_lt_zero.mpr p) p h).2.2
  have e := integral_comp_neg (a := 0) (b := a) f
  rw [neg_zero] at e
  have sub : uIcc 0 a ⊆ Icc (-a) a := by rw [uIcc_of_le p.le]; exact Icc_subset_Icc_left (by linarith)
  rw [s,← e]
  constructor
  · intro u; rw [integral_congr (show EqOn (fun t => f (-t)) f (uIcc 0 a) from fun t ht => u t (sub ht))]; ring
  · intro u; rw [integral_congr (show EqOn (fun t => f (-t)) (fun t => -f t) (uIcc 0 a)
      from fun t ht => u t (sub ht)),intervalIntegral.integral_neg]; ring

def OnCompacts (f : ℝ → ℝ) := ∀ a b, p370_l48 f a b

-- 389:122-390:43 example PeriodIntegral | Translate only the excess piece of a full period.
theorem example_6_3_4 (h : OnCompacts f) (k : Function.Periodic f T) (a : ℝ) :
    (∫ t in a..a+T, f t) = ∫ t in (0:ℝ)..T, f t := by
  have s := integral_comp_add_right (a := 0) (b := a) f T
  simp only [k _,zero_add] at s
  linarith [integral_add_adjacent_intervals (ordinary (h 0 a)) (ordinary (h a (a+T))),
    integral_add_adjacent_intervals (ordinary (h 0 T)) (ordinary (h T (a+T)))]

-- 390:48-52 open p390_l48 | Non-elementarity needs a differential field model and an obstruction to a Liouville representation for the sine-square-phase primitive.
-- 390:85-87 open p390_l85 | Integrating a constant over a unit interval gives equality, not strict decrease.
-- 390:85-87 counterexample ConstantTolerance | The final comparison must be non-strict.
theorem p390_l85_obstruction : (∫ _ in (0:ℝ)..1, (1/1000:ℝ)) = 1/1000 := by simp

-- 390:94-108 open p390_l94 | Cubing x² gives degree six. The printed cubic cannot yield the following seventh-degree primitive term.
-- 390:94-108 counterexample FresnelDegree | At one half the two integrated polynomials have different integrands.
theorem p390_l94_obstruction :
    let x := (1/2:ℝ)
    x^2-(x^2)^3/6+(x^2)^5/120 ≠ x^2-x^3/6+x^10/120 := by norm_num

def approx (x : ℝ) := x^2-x^6/6+x^10/120
-- 390:94-125 correction FresnelPolynomial | The derivative of the displayed primitive is the corrected polynomial.
theorem p390_l94_corrected :
    (∫ t in (0:ℝ)..1, approx t) = 1/3-1/42+1/1320 := by
  have D (t : ℝ) : HasDerivAt (fun x => x^3/3-x^7/42+x^11/1320) (approx t) t := by
    have h := hasDerivAt_id' t
    convert! (((h.pow 3).div_const 3).sub ((h.pow 7).div_const 42)).add
      ((h.pow 11).div_const 1320) using 1
    unfold approx; ring
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => D t) (by apply Continuous.intervalIntegrable; unfold approx; fun_prop)]
  norm_num

-- 390:44-391:10 example FresnelTolerance | Use the sixth Maclaurin polynomial at x², then add the independent decimal rounding error.
theorem example_6_3_5 :
    |(∫ x in (0:ℝ)..1, sin (x^2))-0.310| < 2/1000 ∧
    |(∫ x in (0:ℝ)..1, sin (x^2))-0.31| < 1/100 := by
  have B (x : ℝ) (hx : x ∈ uIoc 0 1) : ‖sin (x^2)-approx x‖ ≤ 1/1000 := by
    rw [uIoc_of_le zero_le_one] at hx
    have p : 0 < x^2 := pow_pos hx.1 _
    have e := Chapter05.example_5_3_11 (x := x^2)
      (by rw [abs_of_pos p]; nlinarith [hx.1,hx.2])
    have E : taylorWithinEval sin 6 (uIcc 0 (x^2)) 0 (x^2) = approx x := by
      rw [uIcc_of_le p.le,taylor_within_apply]
      norm_num [Finset.sum_range_succ,Real.iteratedDerivWithin_sin_Icc _ p
        (left_mem_Icc.mpr p.le),Nat.factorial,smul_eq_mul,approx,
        Real.iteratedDeriv_even_sin,Real.iteratedDeriv_odd_sin]
      <;> ring
    rw [Real.norm_eq_abs,← E]; exact e.le
  have L := norm_integral_le_of_norm_le_const (f := fun t => sin (t^2)-approx t) B
  rw [intervalIntegral.integral_sub (f := fun t => sin (t^2)) (g := approx) (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; unfold approx; fun_prop),p390_l94_corrected,
    Real.norm_eq_abs,sub_zero,abs_one,mul_one,abs_le] at L
  constructor <;> rw [abs_lt] <;> constructor <;> linarith [L.1,L.2]

-- 391:11-16 definition IntervalAverage | For distinct endpoints use the oriented integral divided by the signed length.
abbrev p391_l11 := @interval_average_eq_div
-- 391:17-25 definition MovingAverage | Symmetric window of positive radius δ.
def example_6_3_6 (f : ℝ → ℝ) (δ x : ℝ) := (∫ t in x-δ..x+δ, f t)/(2*δ)

lemma moving (h : OnCompacts f) (δ : ℝ) :
    example_6_3_6 f δ = fun x => (p380_l77 f 0 (x+δ)-p380_l77 f 0 (x-δ))/(2*δ) := by
  ext x
  unfold example_6_3_6 p380_l77
  rw [← integral_add_adjacent_intervals (ordinary (h 0 (x-δ))) (ordinary (h (x-δ) (x+δ))),
    add_sub_cancel_left]

-- 391:26-49 claim ContinuousAverage | Local integrability suffices; subtract two continuous primitives.
theorem p391_l26 (h : OnCompacts f) (δ : ℝ) : Continuous (example_6_3_6 f δ) := by
  rw [moving h]
  have c : Continuous (p380_l77 f 0) := continuous_primitive (fun a b => ordinary (h a b)) 0
  fun_prop

-- 391:29-49 estimate WindowBound | Two edge strips of width |h| stay in the window of doubled radius.
theorem p391_l29 {C h : ℝ} (d : 0 < δ) (v : |h| < δ) (u : OnCompacts f)
    (B : ∀ t, |t-x| < 2*δ → |f t| ≤ C) :
    |example_6_3_6 f δ (x+h)-example_6_3_6 f δ x| ≤ C/δ*|h| := by
  have K (y : ℝ) (hy : |y-x| ≤ δ) :
      |p380_l77 f 0 (y+h)-p380_l77 f 0 y| ≤ C*|h| := by
    unfold p380_l77
    rw [← integral_add_adjacent_intervals (ordinary (u 0 y)) (ordinary (u y (y+h))),add_sub_cancel_left]
    have S (t : ℝ) (ht : t ∈ uIoc y (y+h)) : ‖f t‖ ≤ C := by
      rw [Real.norm_eq_abs]; apply B
      rcases le_total y (y+h) with p|p
      · rw [uIoc_of_le p] at ht; exact abs_lt.mpr ⟨by linarith [(abs_le.mp hy).1,ht.1],
          by linarith [(abs_le.mp hy).2,ht.2,(abs_lt.mp v).2]⟩
      · rw [uIoc_of_ge p] at ht; exact abs_lt.mpr ⟨by linarith [(abs_le.mp hy).1,ht.1,(abs_lt.mp v).1],
          by linarith [(abs_le.mp hy).2,ht.2]⟩
    simpa using norm_integral_le_of_norm_le_const S
  rw [moving u]
  dsimp
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*δ),div_le_iff₀ (by positivity),
    show x+h+δ = x+δ+h by ring,show x+h-δ = x-δ+h by ring]
  have L := abs_le.mp (K (x+δ) (by simp [abs_of_pos d]))
  have R := abs_le.mp (K (x-δ) (by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos d]))
  rw [show C/δ*|h| * (2*δ) = 2*(C*|h|) by field_simp <;> ring]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma continuousLocal (h : Continuous f) : OnCompacts f := by
  intro a b
  by_cases e : a = b
  · exact .inl e
  exact .inr (corollary_6_1_1 (min_lt_max.mpr e) h.continuousOn)

-- 391:50-79 claim AverageDerivative | The central difference quotient is a continuous derivative; the chain factors are both one.
theorem p391_l50 (h : Continuous f) (δ : ℝ) :
    (∀ x, HasDerivAt (example_6_3_6 f δ) ((f (x+δ)-f (x-δ))/(2*δ)) x) ∧
    Continuous (fun x => (f (x+δ)-f (x-δ))/(2*δ)) := by
  have D (t) : HasDerivAt (p380_l77 f 0) (f t) t := integral_hasDerivAt_right
    (h.intervalIntegrable _ _) ⟨univ,univ_mem,h.aestronglyMeasurable⟩ h.continuousAt
  refine ⟨fun x => ?_,by fun_prop⟩
  rw [moving (continuousLocal h)]
  simpa [Function.comp_def] using (((D (x+δ)).comp x ((hasDerivAt_id' x).add_const δ)).sub
    ((D (x-δ)).comp x ((hasDerivAt_id' x).sub_const δ))).div_const (2*δ)

-- 391:80-86 claim RecenterWindow | Translate to a fixed integration interval.
theorem p391_l80 : example_6_3_6 f δ x = (∫ u in -δ..δ, f (x+u))/(2*δ) := by
  rw [example_6_3_6,integral_comp_add_left,sub_eq_add_neg]

-- 392:4-7 claim WindowWitness | Some shift in the closed window realizes the average.
theorem p392_l04 (h : Continuous f) (d : 0 < δ) (x : ℝ) :
    ∃ t, |t-x| ≤ δ ∧ example_6_3_6 f δ x = f t := by
  obtain ⟨t,ht,e⟩ := corollary_6_2_3 (a := x-δ) (b := x+δ) h.continuousOn
  rw [uIcc_of_le (by linarith)] at ht
  refine ⟨t,abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
  rw [example_6_3_6,e,div_eq_iff (by positivity)]; ring

-- 392:7-10 claim ShrinkingAverage | Right-hand limit in the radius.
theorem p392_l07 (h : Continuous f) (x : ℝ) :
    Tendsto (fun δ => example_6_3_6 f δ x) (𝓝[>] 0) (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨η,hη,k⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x := x)) ε he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hη)] with δ hd hδ
  obtain ⟨t,ht,e⟩ := p392_l04 h hd x
  rw [e]; exact k (by rw [Real.dist_eq]; exact ht.trans_lt hδ)

abbrev HalfDisk := @example_6_3_1
abbrev HalfDiskPrimitive := @p388_l54
abbrev MixedHarmonics := @example_6_3_2_a
abbrev SineEnergy := @example_6_3_2_b
abbrev CosineEnergy := @example_6_3_2_c
abbrev ParityIntegral := @example_6_3_3
abbrev PeriodIntegral := @example_6_3_4
abbrev ConstantTolerance := @p390_l85_obstruction
abbrev FresnelDegree := @p390_l94_obstruction
abbrev FresnelPolynomial := @p390_l94_corrected
abbrev FresnelTolerance := @example_6_3_5
abbrev IntervalAverage := @p391_l11
abbrev MovingAverage := @example_6_3_6
abbrev ContinuousAverage := @p391_l26
abbrev WindowBound := @p391_l29
abbrev AverageDerivative := @p391_l50
abbrev RecenterWindow := @p391_l80
abbrev WindowWitness := @p392_l04
abbrev ShrinkingAverage := @p392_l07
end
end Zorich.MathematicalAnalysis1.Chapter06
