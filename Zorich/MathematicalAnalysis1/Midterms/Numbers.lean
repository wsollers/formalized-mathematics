import Zorich.MathematicalAnalysis1.Chapter02.Completeness
import Zorich.MathematicalAnalysis1.Chapter02.Archimedes
import Zorich.MathematicalAnalysis1.Chapter02.Models
import Zorich.MathematicalAnalysis1.Chapter03.Means
import Zorich.MathematicalAnalysis1.Chapter03.Equivalence
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace Zorich.MathematicalAnalysis1.Midterms
noncomputable section
open Real Filter Topology Asymptotics Chapter02

-- 564:4-8 Concentric circles: clearance in metres, fractional change and passage for an ant under 15 cm.
theorem midterm_1_1 (r R a : ℝ) (hr : 0 < r) (h : 2*π*R = 2*π*r+1)
    (ha : a ≤ 0.15) :
    R-r = 1/(2*π) ∧ a < R-r ∧ (R-r)/r = 1/(2*π*r) ∧
    (r = 6400000 → (R-r)/r ∈ Set.Ioo 0.000000024 0.000000025) := by
  have d : R-r = 1/(2*π) := (eq_div_iff (by positivity)).mpr (by linarith)
  rw [d,div_div]
  refine ⟨rfl, (lt_div_iff₀ (by positivity)).mpr ?_, by ring, ?_⟩
  · nlinarith [pi_pos,pi_lt_d2]
  · rintro rfl
    constructor
    · field_simp; linarith [pi_lt_d2]
    · field_simp; linarith [pi_gt_d2]
abbrev EquatorialClearance := @midterm_1_1

-- 564:9-12 Separation entails unbounded natural casts, equivalently Archimedes; rationals approximate from above.
theorem midterm_1_2 (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (definition_2_1_1 K → Archimedean K) ∧
    (Archimedean K ↔ ∀ x : K, ∃ n : ℕ, x < n) ∧
    (¬ definition_2_1_1 ℚ ∧ Archimedean ℚ) ∧
    ∀ x ε : ℝ, 0 < ε → ∃ q : ℚ, x < q ∧ (q : ℝ)-x < ε := by
  refine ⟨fun h => ((exercise_2_3_4_c K).mp h).2, archimedean_iff_nat_lt,
    ⟨fun h => exercise_2_3_3.1 ((exercise_2_3_4_c ℚ).mp h).1, inferInstance⟩, ?_⟩
  intro x ε h
  obtain ⟨q,p,r⟩ := arch_2_2_9 (show x < x+ε by linarith)
  exact ⟨q,p,by linarith⟩
abbrev CompletenessAndApproximation := @midterm_1_2

-- 564:12-14 In the leading-sign order a bound for every natural has a positive infinitesimal reciprocal.
theorem midterm_1_2_fraction :
    ∃ t : RatFunc ℚ, (∀ n : ℕ, positiveFraction (t-(n : RatFunc ℚ))) ∧ positiveFraction t⁻¹ ∧
      ∀ n : ℕ, positiveFraction (1-(n : RatFunc ℚ)*t⁻¹) := by
  obtain ⟨c,_,t,h⟩ := exercise_2_2_21_d ℚ
  have p : positiveFraction t := by simpa using h 0
  have ht : t ≠ 0 := fun e => c.1 (e ▸ p)
  have q : positiveFraction t⁻¹ := by
    obtain ⟨u,v,a,b,e⟩ := p
    exact ⟨v,u,b,a,by rw [e,inv_div]⟩
  refine ⟨t,h,q,fun n => ?_⟩
  simpa [sub_mul,ht] using c.2.2.2 _ _ (h n) q
abbrev InfinitesimalReciprocal := @midterm_1_2_fraction

-- In complex coordinates the centre is zero; the next bug is a quarter-turn ahead.
def pursuit (z : ℂ) (t : ℝ) : ℂ :=
  z * (1-(t : ℂ)) * Complex.exp (-(log (1-t) : ℂ) * Complex.I)

private lemma pursuitNorm (z : ℂ) {t : ℝ} (ht : t ≤ 1) :
    ‖pursuit z t‖ = ‖z‖*(1-t) := by
  simp [pursuit,norm_mul,Complex.norm_exp,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,abs_of_nonneg (sub_nonneg.mpr ht)]

-- 564:15-16 The vertices start at (±1/2,±1/2); rotating four times closes the chase.
theorem midterm_1_3_start : let z := (1+Complex.I)/2
    ‖Complex.I*z-z‖ = 1 ∧ Complex.I^4*z = z ∧
    ∀ k : ℕ, ‖Complex.I*(Complex.I^k*z)-Complex.I^k*z‖ = 1 := by
  intro z
  have e : Complex.I*z-z = -1 := by
    unfold z; linear_combination Complex.I_sq / 2
  refine ⟨by simp [e],by rw [show 4 = 2*2 by rfl,pow_mul,Complex.I_sq]; ring,fun k => ?_⟩
  rw [show Complex.I*(Complex.I^k*z)-Complex.I^k*z = Complex.I^k*(Complex.I*z-z) by ring,e]
  simp
abbrev PursuitInitialSquare := @midterm_1_3_start

-- 564:15-18 Four quarter-turn copies of a logarithmic spiral meet at time one; separation is 1−t.
theorem midterm_1_3 (z : ℂ) (hz : ‖Complex.I*z-z‖ = 1) :
    pursuit z 0 = z ∧ pursuit z 1 = 0 ∧
    ∀ t ∈ Set.Ico (0 : ℝ) 1, let d := pursuit (Complex.I*z) t-pursuit z t
      ‖d‖ = 1-t ∧ HasDerivAt (pursuit z) (d / (‖d‖ : ℂ)) t ∧ ‖d / (‖d‖ : ℂ)‖ = 1 := by
  refine ⟨by simp [pursuit],by simp [pursuit],?_⟩
  intro t ht d
  have h := sub_pos.mpr ht.2
  have e : d = pursuit (Complex.I*z-z) t := by unfold d pursuit; ring
  have hd : ‖d‖ = 1-t := by rw [e,pursuitNorm _ ht.2.le,hz,one_mul]
  refine ⟨hd,?_,by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,hd,div_self h.ne']⟩
  have a := (hasDerivAt_id' t).const_sub (1:ℝ)
  have b := (((a.log h.ne').ofReal_comp.neg).mul_const Complex.I).cexp
  rw [hd,e]
  have hn : (1:ℂ)-t ≠ 0 := by exact_mod_cast h.ne'
  unfold pursuit
  convert! (a.ofReal_comp.const_mul z).mul b using 1 <;> (try funext y) <;> simp only [Pi.mul_apply, Pi.neg_apply, Function.comp_apply] <;> push_cast <;> (try field_simp) <;> ring
abbrev SquarePursuit := @midterm_1_3

-- 564:17-17 Unit speed up to the collision gives unit length, independent of starting corner.
theorem midterm_1_3_length (z : ℂ) (hz : ‖Complex.I*z-z‖ = 1) :
    (∫ t in (0:ℝ)..1, ‖deriv (pursuit z) t‖) = 1 := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have h : Set.EqOn (fun t => ‖deriv (pursuit z) t‖) (fun _ => (1:ℝ)) (Set.Ioo 0 1) := by
    intro t ht
    obtain ⟨_,p,q⟩ := (midterm_1_3 z hz).2.2 t ⟨ht.1.le,ht.2⟩
    exact (congrArg norm p.deriv).trans q
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo,MeasureTheory.setIntegral_congr_fun
    measurableSet_Ioo h]
  simp
abbrev UnitPursuitLength := @midterm_1_3_length

-- 564:19-27 Initialize at one, repeat the averaging update and stop when the residual is below ε².
theorem midterm_1_4 (a ε : ℝ) (ha : 0 < a) (he : 0 < ε) :
    let x := fun n : ℕ => (fun y : ℝ => (y+a/y)/2)^[n] 1
    (∃ n, |x n ^ 2-a| < ε^2) ∧ ∀ n, |x n ^ 2-a| < ε^2 → |x n-√a| < ε := by
  intro x
  have r (n) : x (n+1) = (x n+a/x n)/2 := Function.iterate_succ_apply' _ n _
  have p (n) : 0 < x n := by
    induction n with
    | zero => exact one_pos
    | succ n ih => rw [r]; positivity
  have l := (Chapter03.exercise_3_1_7 ha x (p 0) r).1
  have t := ((l.pow 2).sub_const a).abs
  rw [sq_sqrt ha.le,sub_self,abs_zero] at t
  refine ⟨(t.eventually (gt_mem_nhds (by positivity : 0 < ε^2))).exists,?_⟩
  intro n h
  have hn := p n
  have k : |x n-√a| ≤ |x n+√a| := by
    rw [abs_of_pos (by positivity : 0 < x n+√a)]
    exact abs_le.mpr ⟨by linarith [p n],by linarith [sqrt_nonneg a]⟩
  rw [show x n ^ 2-a = (x n-√a)*(x n+√a) by nlinarith [sq_sqrt ha.le],abs_mul] at h
  nlinarith [mul_le_mul_of_nonneg_left k (abs_nonneg (x n-√a))]
abbrev ResidualRootLoop := @midterm_1_4

-- 564:28-29 Residual subtraction gives fixed points; an explicit positive nth root uses log and exp.
theorem midterm_1_4_root (f : ℝ → ℝ) (x a : ℝ) (n : ℕ) (ha : 0 < a) (hn : 0 < n) :
    (f x = 0 ↔ Function.IsFixedPt (fun y => y-f y) x) ∧
    0 < exp (log a/n) ∧ exp (log a/n)^n = a := by
  refine ⟨by simp [Function.IsFixedPt],exp_pos _,?_⟩
  rw [← exp_nat_mul, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0), exp_log ha]
abbrev FixedPointsAndRoots := @midterm_1_4_root

-- 564:30-31 Symmetry is valid even at accumulating zeros.
theorem midterm_1_5 {f g : ℝ → ℝ} (h : (g-f) =o[Chapter03.infinityBase] f) :
    (f-g) =o[Chapter03.infinityBase] g :=
  (show g ~[Chapter03.infinityBase] f from h).symm.isLittleO
abbrev ReverseSmallRemainder := @midterm_1_5

end
end Zorich.MathematicalAnalysis1.Midterms
