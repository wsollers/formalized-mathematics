import Zorich.MathematicalAnalysis1.Chapter05.Rules
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Complex Set Filter Topology
open Real (pi)
open scoped Real ComplexConjugate
variable {z w : ℂ}

-- 284:24-37 claim NewSquareRoot | −1 has no real square root; the new unit squares to −1.
theorem p284_l24 : (¬ ∃ x : ℝ, x^2 = -1) ∧ I^2 = -1 :=
  ⟨by rintro ⟨x,h⟩; nlinarith [sq_nonneg x], I_sq⟩

-- 284:38-285:7 definition CartesianComplex | The algebraic form x+iy.
def p284_l38 (x y : ℝ) : ℂ := x+I*y

-- 285:8-16 claim CartesianArithmetic | (5.99–100) Sum, product and coordinate equality.
theorem p285_l08 (x y u v : ℝ) :
    p284_l38 x y+p284_l38 u v = p284_l38 (x+u) (y+v) ∧
    p284_l38 x y*p284_l38 u v = p284_l38 (x*u-y*v) (x*v+u*y) ∧
    (p284_l38 x y = p284_l38 u v ↔ x = u ∧ y = v) := by
  simp [p284_l38,Complex.ext_iff,mul_comm]

-- 285:15-23 claim ComplexEmbedding | The real subfield and coordinate recovery.
theorem p285_l15 (x : ℝ) (z : ℂ) :
    p284_l38 x 0 = x ∧ p284_l38 0 1 = I ∧ p284_l38 z.re z.im = z ∧
    Function.Injective (Complex.ofReal : ℝ → ℂ) := by
  simp [p284_l38,mul_comm I,Complex.ofReal_injective]

-- 285:24-34 claim ComplexReciprocal | Conjugate, positive denominator and inverse for nonzero input.
theorem p285_l24 (h : z ≠ 0) :
    conj z = p284_l38 z.re (-z.im) ∧ z*conj z = (normSq z : ℂ) ∧
    0 < normSq z ∧ z⁻¹ = p284_l38 (z.re/normSq z) (-z.im/normSq z) ∧ z*z⁻¹ = 1 := by
  refine ⟨by simp [Complex.ext_iff, p284_l38],mul_conj z,normSq_pos.mpr h,?_,mul_inv_cancel₀ h⟩
  simp [Complex.ext_iff,p284_l38,inv_re,inv_im]

-- 285:35-286:11 claim ComplexPlaneMetric | (5.101–102) Euclidean metric of the coordinate pair.
theorem p285_l35 (z w : ℂ) :
    ‖z‖ = √(z.re^2+z.im^2) ∧ dist z w = √((z.re-w.re)^2+(z.im-w.im)^2) := by
  simp [dist_eq_norm,Complex.norm_def,normSq_apply,pow_two]

-- 286:12-25 claim AlgebraicToPolar | (5.103–105) Cartesian projections and trigonometric reconstruction.
theorem p286_l12 (z : ℂ) :
    ‖z‖*Real.cos z.arg = z.re ∧ ‖z‖*Real.sin z.arg = z.im ∧
    (‖z‖ : ℂ)*(cos z.arg+sin z.arg*I) = z :=
  ⟨norm_mul_cos_arg z,norm_mul_sin_arg z,norm_mul_cos_add_sin_mul_I z⟩

-- 286:26-35 definition AllArguments | Undefined at zero, otherwise all preimages of the normalized point on the unit circle.
def p286_l26 (z : ℂ) := {θ : ℝ | z ≠ 0 ∧ (‖z‖ : ℂ)*exp (θ*I) = z}

-- 286:26-35 claim ArgumentLifts | The principal value in (−π,π] generates exactly the lifts.
theorem p286_l27 (hz : z ≠ 0) (θ : ℝ) :
    z.arg ∈ Ioc (-π) π ∧ (θ ∈ p286_l26 z ↔ ∃ k : ℤ, θ = z.arg+2*π*k) := by
  refine ⟨arg_mem_Ioc z,?_⟩
  have k : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  change (z ≠ 0 ∧ (‖z‖ : ℂ)*exp (θ*I) = z) ↔ _
  have e : (‖z‖ : ℂ)*exp (θ*I) = z ↔ exp (θ*I) = exp (z.arg*I) := by
    conv_lhs => rhs; rw [← norm_mul_exp_arg_mul_I z]
    exact mul_right_inj' k
  rw [and_iff_right hz,e,exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n,e⟩; refine ⟨n,?_⟩
    have r := congrArg im e; simp at r; linarith
  rintro ⟨n,rfl⟩; exact ⟨n,by push_cast; ring⟩

-- 286:36-287:10 open claim p287_l10 | In (5.106) cosine uses the second angle twice, inconsistent with the sine and the preceding expansion.
-- 287:4-10 counterexample ImaginaryTimesOne | The first angle π/2, second zero, would give real part one instead of zero.
theorem p287_l10_obstruction : (I*1).re ≠ Real.cos (0+0) := by simp

-- 286:36-287:12 correction PolarMultiplication | Multiply radii and add the two different angles in both trigonometric coordinates.
theorem p287_l10_corrected (r s θ φ : ℝ) :
    (r*exp (θ*I))*(s*exp (φ*I)) = (r*s:ℂ)*(cos (θ+φ : ℂ)+sin (θ+φ : ℂ)*I) := by
  rw [← exp_mul_I,add_mul,exp_add]; ring

-- 287:13-23 claim ArgumentSetProduct | (5.107) The entire multivalued argument is the sum of the two sets.
theorem p287_l13 (hz : z ≠ 0) (hw : w ≠ 0) (t : ℝ) :
    t ∈ p286_l26 (z*w) ↔ ∃ a ∈ p286_l26 z, ∃ b ∈ p286_l26 w, t = a+b := by
  have aux (a b : ℝ) : (‖z*w‖ : ℂ)*exp (↑(a+b)*I) =
      (‖z‖*exp (a*I))*(‖w‖*exp (b*I)) := by
    rw [norm_mul,ofReal_mul,ofReal_add,add_mul,exp_add]; ring
  constructor
  · intro h
    refine ⟨t-w.arg,⟨hz,?_⟩,w.arg,⟨hw,norm_mul_exp_arg_mul_I w⟩,by ring⟩
    apply mul_right_cancel₀ hw
    have l := aux (t-w.arg) w.arg
    rw [sub_add_cancel,norm_mul_exp_arg_mul_I,h.2] at l; exact l.symm
  rintro ⟨a,ha,b,hb,rfl⟩
  exact ⟨mul_ne_zero hz hw, by rw [aux,ha.2,hb.2]⟩

-- 287:20-23 claim PolarEquality | Modulus and a principal argument determine the point.
abbrev p287_l20 := @Complex.ext_norm_arg_iff

-- 287:24-28 claim DeMoivre | (5.108) Integral nonnegative powers.
theorem p287_l24 (r θ : ℝ) (n : ℕ) :
    ((r:ℂ)*(cos θ+sin θ*I))^n = (r:ℂ)^n*(cos (n*θ : ℂ)+sin (n*θ : ℂ)*I) := by
  rw [mul_pow,cos_add_sin_mul_I_pow]

-- 287:29-77 claim RootConstruction | Every displayed exponential branch solves the nth-root equation.
theorem p287_l29 (n : ℕ) (hn : 0 < n) (hz : z ≠ 0) (k : ℤ) :
    exp ((log z+k*(2*π*I))/n)^n = z := by
  have e : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← exp_nat_mul,mul_div_cancel₀ _ e,exp_add,exp_log hz,exp_int_mul_two_pi_mul_I,mul_one]

def nthBranch (n : ℕ) (z : ℂ) (k : ℤ) := exp ((log z+k*(2*π*I))/n)

-- 287:40-60 claim DistinctRootBranches | Each root of a nonzero number has a unique branch in the half-open range of n indices; zero has just one root.
theorem p287_l49 (n : ℕ) (hn : 0 < n) (hz : z ≠ 0) (w : ℂ) :
    (w^n = z ↔ ∃! k : ℤ, k ∈ Ico (0:ℤ) n ∧ nthBranch n z k = w) ∧
    (w^n = 0 ↔ w = 0) := by
  have p : (0:ℤ) < n := by exact_mod_cast hn
  have e : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have per : (2*π*I:ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  refine ⟨⟨fun h => ?_,?_⟩,pow_eq_zero_iff hn.ne'⟩
  · have u : w ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at h; exact hz h.symm
    obtain ⟨j,hj⟩ := exp_eq_exp_iff_exists_int.mp
      (show exp (n*log w) = exp (log z) by rw [exp_nat_mul,exp_log u,h,exp_log hz])
    let k := j % (n:ℤ)
    have b : k ∈ Ico (0:ℤ) n := ⟨Int.emod_nonneg _ p.ne',Int.emod_lt_of_pos _ p⟩
    have m : (k:ℂ)+n*↑(j/(n:ℤ)) = j := by exact_mod_cast Int.emod_add_mul_ediv j (n:ℤ)
    have l : nthBranch n z k = w := by
      apply Eq.trans _ (exp_log u)
      apply exp_eq_exp_iff_exists_int.mpr
      refine ⟨-(j/(n:ℤ)),?_⟩
      rw [Int.cast_neg,div_eq_iff e]
      linear_combination -hj + (2*π*I)*m
    refine ⟨k,⟨b,l⟩,?_⟩
    rintro i ⟨hi,f⟩
    obtain ⟨d,hd⟩ := exp_eq_exp_iff_exists_int.mp (f.trans l.symm)
    have a : (i:ℂ) = k+n*(d:ℂ) := by
      apply mul_right_cancel₀ per
      field_simp [e] at hd
      linear_combination hd
    have c : i = k+(n:ℤ)*d := by exact_mod_cast a
    calc
      i = i % (n:ℤ) := (Int.emod_eq_of_lt hi.1 hi.2).symm
      _ = k := by rw [c,Int.add_mul_emod_self_left,Int.emod_eq_of_lt b.1 b.2]
  · rintro ⟨k,⟨_,rfl⟩,_⟩
    exact p287_l29 n hn hz k

-- 287:61-77 claim RegularRootPolygon | Consecutive branches of one differ by rotation through 2π/n, including the closing step.
theorem p287_l61 (n : ℕ) (hn : 0 < n) (k : ℤ) :
    ‖nthBranch n 1 k‖ = 1 ∧
    nthBranch n 1 (k+1) = nthBranch n 1 k * exp ((2*π/n:ℝ)*I) ∧
    nthBranch n 1 n = nthBranch n 1 0 := by
  have e : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have a := congrArg (fun z : ℂ => ‖z‖) (p287_l29 n hn (one_ne_zero : (1:ℂ) ≠ 0) k)
  rw [norm_pow,norm_one] at a
  refine ⟨?_,?_,?_⟩
  · apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp
    rwa [one_pow]
  · unfold nthBranch; rw [← exp_add]; congr 1; push_cast; ring
  · unfold nthBranch; simp only [log_one,zero_add,Int.cast_natCast,Int.cast_zero,zero_mul,
      zero_div,exp_zero,mul_div_cancel_left₀ _ e,exp_two_pi_mul_I]

-- 288:4-12 claim PlaneSimilarities | Translation preserves displacements, multiplication scales distances; argument rotation is (5.107).
theorem p288_l04 (a b z w : ℂ) :
    (z+b)-(w+b) = z-w ∧ dist (a*z) (a*w) = ‖a‖*dist z w := by
  simp [dist_eq_norm,← mul_sub,norm_mul]

-- 288:14-17 definition ComplexDisk | Open epsilon disk, boundary excluded.
abbrev p288_l14 (z : ℂ) (ε : ℝ) := Metric.ball z ε

-- 288:18-19 claim ComplexLimit | Distance convergence agrees with the neighborhood limit.
theorem p288_l18 (u : ℕ → ℂ) (z : ℂ) :
    Tendsto u atTop (𝓝 z) ↔ Tendsto (fun n => ‖u n-z‖) atTop (𝓝 0) := by
  simpa [dist_eq_norm] using (tendsto_iff_dist_tendsto_zero (f := u) (a := z) (x := atTop))

-- 288:20-26 claim CoordinateBounds | (5.109) Supremum and sum bounds.
theorem p288_l20 (z w : ℂ) :
    max |z.re-w.re| |z.im-w.im| ≤ ‖z-w‖ ∧ ‖z-w‖ ≤ |z.re-w.re|+|z.im-w.im| :=
  by simpa using And.intro (max_le (abs_re_le_norm (z-w)) (abs_im_le_norm (z-w))) (norm_le_abs_re_add_abs_im (z-w))

-- 288:27-28 claim CoordinateLimit | Coordinatewise convergence is equivalent to complex convergence.
theorem p288_l27 (u : ℕ → ℂ) (z : ℂ) :
    Tendsto u atTop (𝓝 z) ↔
    Tendsto (fun n => (u n).re) atTop (𝓝 z.re) ∧ Tendsto (fun n => (u n).im) atTop (𝓝 z.im) := by
  refine ⟨fun h => ⟨(continuous_re.tendsto _).comp h,(continuous_im.tendsto _).comp h⟩,?_⟩
  rintro ⟨h,k⟩
  simpa using (h.ofReal.add (k.ofReal.mul_const I))

-- 288:29-38 proposition ComplexCauchy | Completeness, with the metric Cauchy condition, is equivalent to having a limit.
theorem proposition_5_5_1 (u : ℕ → ℂ) :
    (∃ z, Tendsto u atTop (𝓝 z)) ↔ CauchySeq u :=
  ⟨fun ⟨_,h⟩ => h.cauchySeq,cauchySeq_tendsto_of_complete⟩

-- 288:32-36 claim CoordinateCauchy | Cauchy equivalence in the real and imaginary coordinates.
theorem p288_l32 (u : ℕ → ℂ) :
    CauchySeq u ↔ CauchySeq (fun n => (u n).re) ∧ CauchySeq (fun n => (u n).im) := by
  rw [← proposition_5_5_1]
  constructor
  · rintro ⟨z,h⟩
    exact ⟨((p288_l27 u z).mp h).1.cauchySeq,((p288_l27 u z).mp h).2.cauchySeq⟩
  rintro ⟨h,k⟩
  obtain ⟨x,r⟩ := cauchySeq_tendsto_of_complete h
  obtain ⟨y,s⟩ := cauchySeq_tendsto_of_complete k
  exact ⟨⟨x,y⟩,(p288_l27 _ _).mpr ⟨r,s⟩⟩

abbrev NewSquareRoot := @p284_l24
abbrev CartesianComplex := @p284_l38
abbrev CartesianArithmetic := @p285_l08
abbrev ComplexEmbedding := @p285_l15
abbrev ComplexReciprocal := @p285_l24
abbrev ComplexPlaneMetric := @p285_l35
abbrev AlgebraicToPolar := @p286_l12
abbrev AllArguments := @p286_l26
abbrev ArgumentLifts := @p286_l27
abbrev ImaginaryTimesOne := @p287_l10_obstruction
abbrev PolarMultiplication := @p287_l10_corrected
abbrev ArgumentSetProduct := @p287_l13
abbrev PolarEquality := @p287_l20
abbrev DeMoivre := @p287_l24
abbrev RootConstruction := @p287_l29
abbrev DistinctRootBranches := @p287_l49
abbrev RegularRootPolygon := @p287_l61
abbrev PlaneSimilarities := @p288_l04
abbrev ComplexDisk := @p288_l14
abbrev ComplexLimit := @p288_l18
abbrev CoordinateBounds := @p288_l20
abbrev CoordinateLimit := @p288_l27
abbrev ComplexCauchy := @proposition_5_5_1
abbrev CoordinateCauchy := @p288_l32

end
end Zorich.MathematicalAnalysis1.Chapter05
