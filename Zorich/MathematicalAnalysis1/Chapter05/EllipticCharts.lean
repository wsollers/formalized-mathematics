import Zorich.MathematicalAnalysis1.Chapter05.ReductionProblems

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real Set Polynomial

namespace EllipticCharts

-- PDF 348:47–65. Include 0 among the two coefficients and sort.
-- One of the three factors is 1. This lets the same calculation
-- cover the linear, square-root and reciprocal substitutions.
def product (p q r t : ℝ) := (1+p*t^2)*(1+q*t^2)*(1+r*t^2)

lemma ordered {m n : ℝ} (larger : |n| < |m|) (smaller : 0 < |n|) :
    ∃ p q r, 0 ≤ p ∧ r < q ∧ q < p ∧
      ∀ t, product p q r t = (1+m*t^2)*(1+n*t^2) := by
  rcases lt_or_gt_of_ne (abs_pos.mp (smaller.trans larger)) with negative | positive
  · rw [abs_of_neg negative] at larger
    rcases lt_or_gt_of_ne (abs_pos.mp smaller) with below | above
    · rw [abs_of_neg below] at larger
      exact ⟨0,n,m,le_rfl,by linarith,below,fun t => by unfold product; ring⟩
    · exact ⟨n,0,m,above.le,negative,above,fun t => by unfold product; ring⟩
  · rw [abs_of_pos positive] at larger
    rcases lt_or_gt_of_ne (abs_pos.mp smaller) with below | above
    · exact ⟨m,0,n,positive.le,below,positive,fun t => by unfold product; ring⟩
    · rw [abs_of_pos above] at larger
      exact ⟨m,n,0,positive.le,above,larger,fun t => by unfold product; ring⟩

-- Record the inverse only in squared coordinates, since the
-- transformed rational function uses x². The derivative is positive
-- everywhere on the indicated real branches.
structure Chart (H : ℝ → ℝ) where
  k : ℝ
  scale : ℝ
  x : ℝ → ℝ
  numerator : ℝ[X]
  denominator : ℝ[X]
  modulus : k ∈ Ioo 0 1
  positive : 0 < scale
  valid : ∀ t, 0 < H t →
    0 < ellipticPoly k (x t) ∧ denominator.eval (x t ^ 2) ≠ 0 ∧
    numerator.eval (x t ^ 2) / denominator.eval (x t ^ 2) = t^2 ∧
    HasDerivAt x (scale * p345_l05 k (x t) / √(H t)) t

variable {p q r : ℝ}

private lemma modulusRatio {a b : ℝ} (first : 0 < a) (second : a < b) :
    √(a/b) ∈ Ioo 0 1 := by
  have positive := first.trans second
  exact ⟨sqrt_pos.mpr (div_pos first positive),
    (sqrt_lt (div_pos first positive).le zero_le_one).mpr
      (by rw [one_pow]; exact (div_lt_one positive).mpr second)⟩

private lemma positiveRate (M p t : ℝ) (positive : 0 < 1+p*t^2) :
    HasDerivAt (fun u => √M*u / √(1+p*u^2))
      (√M / √(1+p*t^2)^3) t := by
  have root := sqrt_pos.mpr positive
  have bottom := (((hasDerivAt_pow 2 t).const_mul p).const_add 1).sqrt positive.ne'
  convert! ((hasDerivAt_id' t).const_mul (√M)).div bottom root.ne' using 1
  norm_num
  field_simp
  ring_nf
  rw [sq_sqrt positive.le]
  ring

-- For A = 1, write M = p-r. Then x² = M t²/(1+p t²).
-- The two Legendre factors are (1+r t²)/(1+p t²) and
-- (1+q t²)/(1+p t²). This also works at t = 0.
def positiveChart (nonnegative : 0 ≤ p) (first : r < q) (second : q < p) :
    Chart (product p q r) where
  k := √((p-q)/(p-r))
  scale := √(p-r)
  x t := √(p-r)*t / √(1+p*t^2)
  numerator := X
  denominator := C (p-r) - C p * X
  modulus := modulusRatio (by linarith) (by linarith)
  positive := sqrt_pos.mpr (by linarith)
  valid := by
    intro t branch
    let x := √(p-r)*t / √(1+p*t^2)
    let k := √((p-q)/(p-r))
    let D := 1+p*t^2
    have gap : 0 < p-r := by linarith
    have larger : 0 < p-q := sub_pos.mpr second
    have safe : 0 < D := by unfold D; positivity
    have square : x^2 = (p-r)*t^2/D := by
      unfold x
      rw [div_pow,mul_pow,sq_sqrt gap.le,sq_sqrt safe.le]
    have ratio : k^2 = (p-q)/(p-r) := sq_sqrt (div_pos larger gap).le
    have transformed : ellipticPoly k x = product p q r t / D^3 := by
      rw [ellipticPoly,square,ratio]
      have left : 1 - (p-r)*t^2/D = (1+r*t^2)/D := by
        field_simp
        unfold D
        ring
      have right : 1 - (p-q)/(p-r)*((p-r)*t^2/D) = (1+q*t^2)/D := by
        field_simp
        unfold D
        ring
      rw [left,right]
      change _ = D*(1+q*t^2)*(1+r*t^2)/D^3
      field_simp
    have inverse : p-r-p*x^2 = (p-r)/D := by
      rw [square]
      field_simp
      unfold D
      ring
    have radical : p345_l05 k x = √(product p q r t) / √D^3 := by
      change √(ellipticPoly k x) = _
      rw [transformed, sqrt_div branch.le]
      congr 1
      exact (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
        (by rw [← pow_mul, Nat.mul_comm, pow_mul, sq_sqrt safe.le])
    refine ⟨transformed.symm ▸ div_pos branch (pow_pos safe 3), ?_, ?_, ?_⟩
    · change (C (p-r) - C p * X).eval (x^2) ≠ 0
      rw [eval_sub,eval_C,eval_mul,eval_C,eval_X,inverse]
      exact (div_pos gap safe).ne'
    · change X.eval (x^2) / (C (p-r) - C p * X).eval (x^2) = _
      rw [eval_X,eval_sub,eval_C,eval_mul,eval_C,eval_X,inverse,square]
      field_simp
    · have numeratorPositive := sqrt_pos.mpr branch
      convert! positiveRate (p-r) p t safe using 1
      change √(p-r) * p345_l05 k x / √(product p q r t) = √(p-r) / √D^3
      rw [radical]
      field_simp

private lemma negativeRate (L r t : ℝ) (positive : 0 < L) (away : t ≠ 0)
    (realRoot : 0 < -(1+r*t^2)/L) :
    HasDerivAt (fun u => √(-(1+r*u^2)/L)/u)
      (1 / (L*t^2*√(-(1+r*t^2)/L))) t := by
  have root := sqrt_pos.mpr realRoot
  have top := ((((hasDerivAt_pow 2 t).const_mul r).const_add 1).neg.div_const L).sqrt realRoot.ne'
  convert! top.div (hasDerivAt_id' t) away using 1
  norm_num only [Pi.neg_apply, Nat.cast_ofNat, pow_one]
  have identity := sq_sqrt realRoot.le
  generalize √(-(1+r*t^2)/L) = y at root identity ⊢
  field_simp at identity ⊢
  linarith

-- For A = −1, only the lowest factor can be negative. The signed
-- reciprocal x = √(−(1+r t²)/(q-r))/t keeps the derivative positive
-- on each side of zero, which is outside the real domain.
def negativeChart (nonnegative : 0 ≤ p) (first : r < q) (second : q < p) :
    Chart (fun t => -product p q r t) where
  k := √((q-r)/(p-r))
  scale := √(p-r)
  x t := √(-(1+r*t^2)/(q-r))/t
  numerator := -1
  denominator := C (q-r) * X + C r
  modulus := modulusRatio (by linarith) (by linarith)
  positive := sqrt_pos.mpr (by linarith)
  valid := by
    intro t branch
    let M := p-r
    let L := q-r
    let D := -(1+r*t^2)/L
    let x := √D/t
    let k := √(L/M)
    have gap : 0 < M := sub_pos.mpr (first.trans second)
    have smaller : 0 < L := sub_pos.mpr first
    have away : t ≠ 0 := by
      rintro rfl
      norm_num [product] at branch
    have largest : 0 < 1+p*t^2 := by positivity
    have negative : 1+r*t^2 < 0 := by
      by_contra! against
      have middle : 0 ≤ 1+q*t^2 := by nlinarith [mul_nonneg (sub_pos.mpr first).le (sq_nonneg t)]
      exact branch.not_ge (neg_nonpos.mpr (mul_nonneg (mul_nonneg largest.le middle) against))
    have realRoot : 0 < D := div_pos (neg_pos.mpr negative) smaller
    have root := sqrt_pos.mpr realRoot
    have square : x^2 = D/t^2 := by rw [show x = √D/t from rfl, div_pow, sq_sqrt realRoot.le]
    have ratio : k^2 = L/M := sq_sqrt (div_pos smaller gap).le
    have left : 1-x^2 = (1+q*t^2)/(L*t^2) := by
      rw [square]
      unfold D
      field_simp
      unfold L
      ring
    have right : 1-k^2*x^2 = (1+p*t^2)/(M*t^2) := by
      rw [square,ratio]
      unfold D
      field_simp
      unfold M
      ring
    let divisor := L*t^2*√D
    have safe : 0 < divisor := mul_pos (mul_pos smaller (sq_pos_of_ne_zero away)) root
    have transformed : -product p q r t = M * ellipticPoly k x * divisor^2 := by
      rw [ellipticPoly,left,right]
      unfold divisor
      rw [mul_pow, sq_sqrt realRoot.le]
      unfold product D
      field_simp
    have kernel : 0 < ellipticPoly k x := by
      by_contra! against
      rw [transformed] at branch
      exact branch.not_ge (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        gap.le against) (sq_nonneg _))
    have inverse : L*x^2+r = -1/t^2 := by
      rw [square]
      unfold D
      field_simp
      ring
    have radical : √(-product p q r t) = √M * p345_l05 k x * divisor := by
      rw [transformed, sqrt_mul (mul_pos gap kernel).le, sqrt_mul gap.le,
        sqrt_sq safe.le]
      rfl
    refine ⟨kernel, ?_, ?_, ?_⟩
    · change (C L * X + C r).eval (x^2) ≠ 0
      rw [eval_add,eval_mul,eval_C,eval_X,eval_C,inverse]
      exact div_ne_zero (by norm_num) (pow_ne_zero 2 away)
    · change (-1 : ℝ[X]).eval (x^2) / (C L * X + C r).eval (x^2) = _
      rw [eval_neg,eval_one,eval_add,eval_mul,eval_C,eval_X,eval_C,inverse]
      field_simp
    · have kernelPositive : 0 < p345_l05 k x := sqrt_pos.mpr kernel
      have factor := sqrt_pos.mpr gap
      convert! negativeRate L r t smaller away realRoot using 1
      change √M * p345_l05 k x / √(-product p q r t) = 1/divisor
      rw [radical]
      field_simp

-- Substituting a rational function in a polynomial introduces no
-- new denominator zeros on the chart. Keep this property at each step.
private lemma substitutePolynomial (P A B : ℝ[X]) :
    ∃ N D : ℝ[X], ∀ u, B.eval u ≠ 0 →
      D.eval u ≠ 0 ∧ N.eval u / D.eval u = P.eval (A.eval u / B.eval u) := by
  induction P using Polynomial.induction_on' with
  | monomial n a =>
    refine ⟨C a * A^n, B^n, ?_⟩
    intro u defined
    rw [eval_pow,eval_mul,eval_C,eval_pow,eval_monomial,div_pow,mul_div_assoc]
    exact ⟨pow_ne_zero n defined,rfl⟩
  | add P Q first second =>
    obtain ⟨N,D,left⟩ := first
    obtain ⟨M,E,right⟩ := second
    refine ⟨N*E+M*D, D*E, ?_⟩
    intro u defined
    obtain ⟨safe,value⟩ := left u defined
    obtain ⟨safe',value'⟩ := right u defined
    simp only [eval_mul,eval_add,← value,← value']
    exact ⟨mul_ne_zero safe safe', by field_simp⟩

-- The transformed numerator is the original rational function of
-- t² divided by the (constant) scale. Track the original poles
-- both ways and pull a primitive back by the chain rule.
lemma Chart.transfer {H : ℝ → ℝ} (chart : Chart H) (P Q : ℝ[X]) :
    ∃ N D : ℝ[X], ∀ t, 0 < H t →
      0 < ellipticPoly chart.k (chart.x t) ∧
      (D.eval (chart.x t ^ 2) ≠ 0 ↔ Q.eval (t^2) ≠ 0) ∧
      (Q.eval (t^2) ≠ 0 → ∀ F : ℝ → ℝ,
        HasDerivAt F ((N.eval (chart.x t ^ 2) / D.eval (chart.x t ^ 2)) /
          p345_l05 chart.k (chart.x t)) (chart.x t) →
        HasDerivAt (F ∘ chart.x) ((P.eval (t^2) / Q.eval (t^2)) / √(H t)) t) := by
  obtain ⟨N,D,top⟩ := substitutePolynomial P chart.numerator chart.denominator
  obtain ⟨M,E,bottom⟩ := substitutePolynomial Q chart.numerator chart.denominator
  refine ⟨N*E, D*M*C chart.scale, ?_⟩
  intro t branch
  obtain ⟨realBranch, safe, inverse, rate⟩ := chart.valid t branch
  obtain ⟨left,value⟩ := top _ safe
  obtain ⟨right,value'⟩ := bottom _ safe
  rw [inverse] at value value'
  have nonzero := chart.positive.ne'
  have radical : p345_l05 chart.k (chart.x t) ≠ 0 := (sqrt_pos.mpr realBranch).ne'
  refine ⟨realBranch, ?_, ?_⟩
  · rw [eval_mul,eval_mul,eval_C,← value']
    simp [left,right,nonzero]
  intro away F primitive
  convert! primitive.comp t rate using 1
  rw [eval_mul,eval_mul,eval_mul,eval_C,← value,← value']
  have pole : M.eval (chart.x t ^ 2) ≠ 0 := by
    intro zero
    rw [zero, zero_div] at value'
    exact away value'.symm
  field_simp

end EllipticCharts

open EllipticCharts

-- 348:47-65 correction RealLegendreReduction | Sort the two coefficients with zero and choose the real chart for the sign of A. The substitution carries every square-rational numerator to another one.
theorem exercise_5_7_5_j_corrected {m n A : ℝ} (larger : |n| < |m|) (smaller : 0 < |n|)
    (sign : A = 1 ∨ A = -1) :
    let H := fun t : ℝ => A*((1+m*t^2)*(1+n*t^2))
    ∃ k : ℝ, ∃ x : ℝ → ℝ, k ∈ Ioo 0 1 ∧ (∀ t, 0 < H t → 0 < deriv x t) ∧
      ∀ P Q : ℝ[X], ∃ N D : ℝ[X], ∀ t, 0 < H t →
        0 < ellipticPoly k (x t) ∧ (D.eval (x t ^ 2) ≠ 0 ↔ Q.eval (t^2) ≠ 0) ∧
        (Q.eval (t^2) ≠ 0 → ∀ F : ℝ → ℝ,
          HasDerivAt F ((N.eval (x t ^ 2) / D.eval (x t ^ 2)) / p345_l05 k (x t)) (x t) →
          HasDerivAt (F ∘ x) ((P.eval (t^2) / Q.eval (t^2)) / √(H t)) t) := by
  intro H
  obtain ⟨p,q,r,nonnegative,first,second,identity⟩ := ordered larger smaller
  have existsChart : Nonempty (Chart H) := by
    rcases sign with plus | minus
    · have same : H = product p q r := by
        ext t
        rw [identity]
        simp [H,plus]
      rw [same]
      exact ⟨positiveChart nonnegative first second⟩
    · have same : H = (fun t => -product p q r t) := by
        ext t
        simp [H,minus,identity]
      rw [same]
      exact ⟨negativeChart nonnegative first second⟩
  obtain ⟨chart⟩ := existsChart
  refine ⟨chart.k, chart.x, chart.modulus, ?_, chart.transfer⟩
  intro t branch
  obtain ⟨transformed, _, _, rate⟩ := chart.valid t branch
  have kernel : 0 < p345_l05 chart.k (chart.x t) := sqrt_pos.mpr transformed
  rw [rate.deriv]
  exact div_pos (mul_pos chart.positive kernel) (sqrt_pos.mpr branch)

abbrev RealLegendreReduction := @exercise_5_7_5_j_corrected

end
end Zorich.MathematicalAnalysis1.Chapter05
