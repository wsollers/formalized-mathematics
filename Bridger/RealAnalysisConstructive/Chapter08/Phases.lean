import Bridger.RealAnalysisConstructive.Chapter08.ComplexSeries
import Bridger.RealAnalysisConstructive.Chapter08.Moments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

namespace Bridger.RealAnalysisConstructive.Chapter08
noncomputable section
open Complex Set Filter Topology Chapter04 Chapter05 Chapter06
open scoped ComplexConjugate Real

abbrev CF := ℝ → ℂ
def CUC (f : CF) (J : Set ℝ) :=
  ∀ e > 0, ∃ d > 0, ∀ x ∈ J, ∀ y ∈ J, |x-y| < d → ‖f x-f y‖ ≤ e
def CUD (f g : CF) (J : Set ℝ) :=
  ∀ e > 0, ∃ d > 0, ∀ x ∈ J, ∀ y ∈ J, y ≠ x → |y-x| < d →
    ‖(f y-f x)/↑(y-x)-g x‖ ≤ e

variable {f g : CF} {J : Set ℝ}
theorem proposition_8_2_1 : CUC f J ↔ UC (re ∘ f) J ∧ UC (im ∘ f) J := by
  constructor
  · intro h
    constructor <;> intro e p <;> obtain ⟨d,q,w⟩ := h e p <;>
      refine ⟨d,q,fun x i y j k => ?_⟩
    · exact (abs_re_le_norm _).trans (w x i y j k)
    exact (abs_im_le_norm _).trans (w x i y j k)
  rintro ⟨a,b⟩ e p
  obtain ⟨d,q,u⟩ := a _ (half_pos p)
  obtain ⟨r,s,v⟩ := b _ (half_pos p)
  refine ⟨_,lt_min q s,fun x i y j k => ?_⟩
  apply (norm_le_abs_re_add_abs_im _).trans
  exact (add_le_add (u x i y j (lt_min_iff.mp k).1) (v x i y j (lt_min_iff.mp k).2)).trans_eq
    (add_halves _)

theorem proposition_8_2_2 : CUD f g J ↔ UD (re ∘ f) (re ∘ g) J ∧ UD (im ∘ f) (im ∘ g) J := by
  constructor
  · intro h
    constructor <;> intro e p <;> obtain ⟨d,q,w⟩ := h e p <;>
      refine ⟨d,q,fun x i y j n k => ?_⟩
    · simpa only [dq,definition_6_1_1, Function.comp_apply, sub_re, sub_im, div_ofReal_re, div_ofReal_im] using (abs_re_le_norm _).trans (w x i y j n k)
    simpa only [dq,definition_6_1_1, Function.comp_apply, sub_re, sub_im, div_ofReal_re, div_ofReal_im] using (abs_im_le_norm _).trans (w x i y j n k)
  rintro ⟨a,b⟩ e p
  obtain ⟨d,q,u⟩ := a _ (half_pos p)
  obtain ⟨r,s,v⟩ := b _ (half_pos p)
  refine ⟨_,lt_min q s,fun x i y j n k => ?_⟩
  apply (norm_le_abs_re_add_abs_im _).trans
  simpa only [dq,definition_6_1_1, Function.comp_apply, sub_re, sub_im, div_ofReal_re, div_ofReal_im] using (add_le_add (u x i y j n (lt_min_iff.mp k).1)
    (v x i y j n (lt_min_iff.mp k).2)).trans_eq (add_halves _)

theorem p295_l43 (s : OrdConnected J) (d : CUD f g J) (z : ∀ t ∈ J, g t = 0)
    {x y} (i : x ∈ J) (j : y ∈ J) : f x = f y := by
  obtain ⟨a,b⟩ := proposition_8_2_2.mp d
  exact Complex.ext (corollary_6_3_3 s a (by intro t l; simp [z t l]) i j)
    (corollary_6_3_3 s b (by intro t l; simp [z t l]) i j)

def cis (x : ℝ) := exp (x*I)
def E (k : ℤ) (x : ℝ) := cis (k*x)
def polar (z : ℂ) (t : ℝ) := (Real.exp (z.re*t):ℂ)*
  ((Real.cos (z.im*t):ℂ)+Real.sin (z.im*t)*I)

theorem p295_l48 (z : ℂ) (t : ℝ) :
    HasSum (fun k : ℕ => (t:ℂ)^k*z^k/k.factorial) (exp (t*z)) := by
  change HasSum (fun k : ℕ => _) _
  simpa only [show expTerm (↑t*z) = (fun k : ℕ => (↑t*z)^k/k.factorial) from rfl,mul_pow] using (theorem_8_1_5_abs (t*z)).1

theorem proposition_8_2_3 (z : ℂ) (t : ℝ) : exp (t*z) = polar z t := by
  apply Complex.ext <;> simp [polar,exp_re,exp_im,mul_comm,← ofReal_mul,← ofReal_cos,← ofReal_sin]
theorem p296_l03 (z : ℂ) (t : ℝ) :
    HasDerivAt (fun y : ℝ => exp (y*z)) (z*exp (t*z)) t ∧
    HasDerivAt (polar z) (z*polar z t) t := by
  have d : HasDerivAt (fun y : ℝ => exp (y*z)) (z*exp (t*z)) t := by
    simpa [mul_comm] using (((hasDerivAt_id' t).ofReal_comp).mul_const z).cexp
  exact ⟨d,by simpa only [proposition_8_2_3] using d⟩
theorem p296_l09 (z : ℂ) (t : ℝ) : polar z t ≠ 0 ∧ exp (t*z)/polar z t = 1 ∧
    HasDerivAt (fun y : ℝ => exp (y*z)/polar z y) 0 t ∧ polar z 0 = 1 := by
  have n : polar z t ≠ 0 := by rw [← proposition_8_2_3]; exact exp_ne_zero _
  exact ⟨n,by rw [proposition_8_2_3,div_self n],
    by apply ((p296_l03 z t).1.div (p296_l03 z t).2 n).congr_deriv; rw [proposition_8_2_3]; ring,
    by simp [polar]⟩

theorem corollary_8_2_4 (x : ℝ) : cis x = (Real.cos x : ℂ)+Real.sin x*I := by
  apply Complex.ext <;> simp [cis,exp_re,exp_im,← ofReal_cos,← ofReal_sin]
abbrev corollary_8_2_5 := Complex.exp_add
theorem corollary_8_2_6 (x : ℝ) (n : ℤ) :
    cis x ^ n = E n x ∧ E n x = (Real.cos (n*x):ℂ)+Real.sin (n*x)*I := by
  exact ⟨by simp [E,cis,← exp_int_mul,mul_assoc],corollary_8_2_4 _⟩
@[simp] lemma cis_norm (x : ℝ) : ‖cis x‖ = 1 := by simp [cis,norm_exp]
@[simp] lemma cis_neg (x : ℝ) : cis (-x) = conj (cis x) := by
  simp [cis,← exp_conj]
lemma cis_add (x y : ℝ) : cis (x+y) = cis x*cis y := by simp [cis,add_mul,exp_add]
lemma cis_sub (x y : ℝ) : cis (x-y) = cis x*conj (cis y) := by rw [sub_eq_add_neg,cis_add,cis_neg]
@[simp] lemma E_norm (k : ℤ) (x : ℝ) : ‖E k x‖ = 1 := cis_norm _
@[simp] lemma E_neg (k : ℤ) (x : ℝ) : E (-k) x = conj (E k x) := by simp [E,neg_mul]
theorem p296_l19 (x : ℝ) (n : ℤ) : cis x ^ (-n) = (cis (-x))^n := by
  simp [cis,neg_mul,exp_neg]
theorem p296_l22 {x : ℝ} (p : -π < x) (q : x ≤ π) (z : ℂ) :
    (cis x)^z = exp (x*I*z) := by
  rw [cis,cpow_def_of_ne_zero (exp_ne_zero _),log_exp (by simpa using p) (by simpa using q)]
theorem corollary_8_2_7_1 (r x : ℝ) (k : ℤ) :
    ((r:ℂ)*cis x)^k = (r:ℂ)^k*E k x := by rw [mul_zpow,(corollary_8_2_6 x k).1]
theorem corollary_8_2_7_2 (r x : ℝ) (k : ℤ) :
    (conj ((r:ℂ)*cis x))^k = (r:ℂ)^k*E (-k) x := by
  rw [← map_zpow₀,corollary_8_2_7_1]; simp

theorem exercise_8_2_4 (x : ℝ) : cis x = (Real.cos x:ℂ)+Real.sin x*I := by
  have h := (theorem_8_1_5_abs ((x:ℂ)*I)).1.tendsto_sum_nat.comp
    (show Tendsto (fun n : ℕ => 2*n) atTop atTop from
      tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id)
  have g := ((Complex.hasSum_ofReal.mpr (Real.hasSum_cos x)).add
    ((Complex.hasSum_ofReal.mpr (Real.hasSum_sin x)).mul_right I)).tendsto_sum_nat
  apply tendsto_nhds_unique h
  apply g.congr'
  filter_upwards with n
  simp only [Function.comp_apply,id_eq]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih]
    simp only [expTerm,mul_pow,pow_succ,pow_mul,I_sq,show I^(2*n) = (-1 : ℂ)^n by rw [pow_mul,I_sq]]
    push_cast; ring_nf <;> simp [pow_mul,I_sq,show (I^n)^2 = (-1:ℂ)^n by rw [← pow_mul,mul_comm,pow_mul,I_sq]] <;> ring

theorem exercise_8_2_5 (z w : ℂ) : exp (z+w) = exp z * exp w := by
  have h (x : ℂ) : exp x = polar x 1 := by simpa using proposition_8_2_3 x 1
  rw [h,h,h]; apply Complex.ext <;> simp [polar,Real.exp_add,Real.sin_add,Real.cos_add] <;> ring

abbrev ComplexUniformContinuity := @CUC
abbrev ComplexUniformDerivative := @CUD
abbrev CoordinateContinuity := @proposition_8_2_1
abbrev CoordinateDerivative := @proposition_8_2_2
abbrev ComplexRigidity := @p295_l43
abbrev RaySeries := @p295_l48
abbrev RayPolarExpression := @polar
abbrev ExponentialOnLine := @proposition_8_2_3
abbrev RayDerivatives := @p296_l03
abbrev RayQuotient := @p296_l09
abbrev EulerPhase := @corollary_8_2_4
abbrev ComplexExponentialAddition := @corollary_8_2_5
abbrev IntegerPhasePowers := @corollary_8_2_6
abbrev NegativePhasePowers := @p296_l19
abbrev PolarPowers := @corollary_8_2_7_1
abbrev ConjugatePowers := @corollary_8_2_7_2
abbrev EulerByCollecting := @exercise_8_2_4
abbrev AdditionViaPolar := @exercise_8_2_5

abbrev PrincipalDeMoivre := @p296_l22

end
end Bridger.RealAnalysisConstructive.Chapter08
