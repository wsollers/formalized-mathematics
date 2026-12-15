import Bridger.RealAnalysisConstructive.Chapter08.Decay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.AbelLimit

namespace Bridger.RealAnalysisConstructive.Chapter08
noncomputable section
open Real MeasureTheory Filter Topology Set
open scoped ComplexConjugate
variable {r : ℝ} {f g : ℝ → ℝ}

def radial (f : CF) (r x : ℝ) := ∑' n, mode f x n*(r:ℂ)^n
def p303_l23 (f : CF) (x : ℝ) (L : ℂ) :=
  Tendsto (fun r => radial f r x) (𝓝[<] 1) (𝓝 L)

def averageNorm (f : CF) := (∫ t in -π..π, ‖f t‖)/(2*π)
theorem p303_l28 (f : CF) (k : ℤ) (x : ℝ) :
    ‖coeff f k*E k x‖ = ‖coeff f k‖ ∧ ‖coeff f k‖ ≤ averageNorm f := by
  refine ⟨by simp,?_⟩
  unfold coeff averageNorm
  rw [norm_div,show ‖(2*π:ℂ)‖ = 2*π by simp [norm_mul,abs_of_pos pi_pos]]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [norm_mul,E_norm,mul_one] using
    intervalIntegral.norm_integral_le_integral_norm (f := fun t => f t*E (-k) t) orderPi

theorem p303_l67 (f : CF) (p : 0 ≤ r) (n : ℕ) (x : ℝ) :
    ‖mode f x n*(r:ℂ)^n‖ ≤ 2*averageNorm f*r^n := by
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg p _)
  refine (modeBound _ _ _).trans ?_
  cases n with
  | zero => exact le_trans (p303_l28 f 0 x).2 (by linarith [(p303_l28 f 0 x).2,norm_nonneg (coeff f 0)])
  | succ m => rw [size,two_mul]; exact add_le_add (p303_l28 f _ x).2 (p303_l28 f _ x).2

theorem lemma_8_3_2 (f : CF) (p : 0 ≤ r) (q : r < 1) :
    (∀ x, Summable fun n => ‖mode f x n*(r:ℂ)^n‖) ∧
    TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, mode f x n*(r:ℂ)^n)
      (radial f r) atTop univ := by
  have m := (summable_geometric_of_lt_one p q).mul_left (2*averageNorm f)
  exact ⟨fun x => Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => p303_l67 f p n x) m,
    tendstoUniformlyOn_tsum_nat m (fun n x _ => p303_l67 f p n x)⟩

def den (r x : ℝ) := 1-2*r*cos x+r^2
def raw (r x : ℝ) := (1-r^2)/den r x
def P (r x : ℝ) := raw r x/(2*π)
def kernelTerm (r x : ℝ) : ℕ → ℂ
  | 0 => 1
  | n+1 => (E (n+1) x+E (-(n+1)) x)*(r:ℂ)^(n+1)
def definition_8_3_3 (r x : ℝ) := (∑' n, kernelTerm r x n)/(2*π:ℂ)

lemma den_pos (p : 0 ≤ r) (q : r < 1) (x : ℝ) : 0 < den r x := by
  unfold den; nlinarith [mul_nonneg p (sub_nonneg.mpr (cos_le_one x)),sq_pos_of_pos (sub_pos.mpr q)]

theorem proposition_8_3_4_hint (p : 0 ≤ r) (q : r < 1) (x : ℝ) :
    HasSum (kernelTerm r x) (1/(1-r*cis x)+1/(1-r*cis (-x))-1) := by
  have t (a : ℝ) := p295_l16 1 (r*cis a) (by simpa [norm_mul,abs_of_nonneg p] using q)
  apply (((t x).add (t (-x))).sub (hasSum_ite_eq (0:ℕ) (1:ℂ))).congr_fun
  intro n; cases n with
  | zero => simp [kernelTerm]
  | succ n =>
    have k (a : ℝ) : cis a^(n+1) = E (n+1) a := by
      rw [← zpow_natCast]
      exact (corollary_8_2_6 a ((n+1:ℕ):ℤ)).1
    have en : E (n+1) (-x) = E (-(n+1)) x := by
      unfold E; congr 1; push_cast; ring
    simp only [kernelTerm,one_mul,mul_pow,k,en,Pi.add_apply,Pi.sub_apply,ite_false,Nat.succ_ne_zero,sub_zero]
    ring

theorem proposition_8_3_4_corrected (p : 0 ≤ r) (q : r < 1) (x : ℝ) :
    HasSum (kernelTerm r x) ↑(raw r x) ∧ definition_8_3_3 r x = ↑(P r x) := by
  have d : (den r x:ℂ) ≠ 0 := by exact_mod_cast (den_pos p q x).ne'
  have a : cis x+cis (-x) = 2*(cos x:ℂ) := by
    rw [corollary_8_2_4,corollary_8_2_4,cos_neg,sin_neg,Complex.ofReal_neg]; ring
  have b : cis x*cis (-x) = 1 := by rw [← cis_add]; simp [cis]
  have c : (1-r*cis x)*(1-r*cis (-x)) = (den r x:ℂ) := by
    calc
      _ = 1-r*(cis x+cis (-x))+(r:ℂ)^2*(cis x*cis (-x)) := by ring
      _ = _ := by rw [a,b]; unfold den; push_cast; ring
  have z := mul_ne_zero_iff.mp (c.symm ▸ d : (1-r*cis x)*(1-r*cis (-x)) ≠ 0)
  have t : HasSum (kernelTerm r x) ↑(raw r x) := by
    convert proposition_8_3_4_hint p q x using 1
    rw [raw,Complex.ofReal_div,← c,div_eq_iff (mul_ne_zero z.1 z.2)]
    push_cast
    have recip (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
        (1/u+1/v-1)*(u*v) = v+u-u*v := by field_simp
    rw [recip _ _ z.1 z.2]
    linear_combination (r:ℂ)^2*b
  exact ⟨t,by rw [definition_8_3_3,t.tsum_eq,P]; push_cast; rfl⟩

theorem proposition_8_3_4_counterexample : definition_8_3_3 0 0 ≠ ↑(raw 0 0) := by
  rw [(proposition_8_3_4_corrected le_rfl zero_lt_one 0).2,Ne,Complex.ofReal_inj]
  simp [P,raw,den]; field_simp; linarith [pi_gt_three]

def definition_8_3_5 (f g : ℝ → ℝ) (x : ℝ) := ∫ t in -π..π, f (x-t)*g t
abbrev conv := definition_8_3_5

theorem exercise_8_3_1_hint (p : Function.Periodic f (2*π)) (q : Function.Periodic g (2*π))
    (x : ℝ) : (∫ t in x-π..x+π, g (x-t)*f t) = conv g f x := by
  have h : Function.Periodic (fun t => g (x-t)*f t) (2*π) := by
    intro t; dsimp only; rw [show x-(t+2*π) = x-t+-(2*π) by ring,q.neg,p]
  simpa [conv,definition_8_3_5,show x-π+2*π = x+π by ring,show -π+2*π = π by ring]
    using h.intervalIntegral_add_eq (x-π) (-π)
theorem proposition_8_3_6 (p : Function.Periodic f (2*π)) (q : Function.Periodic g (2*π)) :
    conv f g = conv g f := by
  funext x; rw [← exercise_8_3_1_hint p q,← sub_neg_eq_add x π,
    ← intervalIntegral.integral_comp_sub_left]
  simp [conv,definition_8_3_5,mul_comm]
abbrev exercise_8_3_1 := @proposition_8_3_6

lemma kernelPeriodic (r : ℝ) : Function.Periodic (P r) (2*π) := fun x => by simp [P,raw,den]
lemma kernelCont (p : 0 ≤ r) (q : r < 1) : Continuous (P r) := by
  have t : Continuous (den r) := by unfold den; fun_prop
  exact (continuous_const.div t (fun x => (den_pos p q x).ne')).div_const _

lemma integrateMode (h : Regular f) (r x : ℝ) (n : ℕ) :
    (∫ t in -π..π, kernelTerm r (x-t) n*(f t:ℂ)/(2*π:ℂ)) =
      mode (liftR f) x n*(r:ℂ)^n := by
  have m (j : ℤ) : IntervalIntegrable (fun t => E j x*(liftR f t*E (-j) t)) volume (-π) π :=
    ((castIntegral h).mul_continuousOn (contE (-j)).continuousOn).const_mul _
  cases n with
  | zero => simp [kernelTerm,mode,coeff,E,cis,liftR,intervalIntegral.integral_div]
  | succ n =>
    let j : ℤ := n+1
    have e (t : ℝ) : kernelTerm r (x-t) (n+1)*(f t:ℂ)/(2*π:ℂ) =
        (E j x*(liftR f t*E (-j) t) + E (-j) x*(liftR f t*E (-(-j)) t))*
          (r:ℂ)^(n+1)/(2*π:ℂ) := by
      have d (i : ℤ) : E i (x-t) = E i x*E (-i) t := by simp [E,mul_sub,cis_sub]
      rw [kernelTerm,d,d]; dsimp [j,liftR]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_mul_const,
      intervalIntegral.integral_add (m j) (m (-j)),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    unfold mode coeff; dsimp [j]; ring

theorem p303_l77 (h : Regular f) (p : 0 ≤ r) (q : r < 1) (x : ℝ) :
    radial (liftR f) r x = ↑(conv (P r) f x) := by
  let F (n : ℕ) (t : ℝ) := kernelTerm r (x-t) n*(f t:ℂ)/(2*π:ℂ)
  let b (n : ℕ) := 2*r^n/(2*π)
  have w : Summable b := ((summable_geometric_of_lt_one p q).mul_left 2).div_const _
  have v : HasSum (fun n => ∫ t in -π..π, F n t) (∫ t in -π..π, ↑(P r (x-t)*f t) : ℂ) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n t => b n*|f t|)
    · intro n
      have c : Continuous (fun t => kernelTerm r (x-t) n) := by
        cases n <;> simp only [kernelTerm] <;> fun_prop
      exact (((castIntegral h).continuousOn_mul c.continuousOn).div_const
        (2*π:ℂ)).aestronglyMeasurable_restrict_uIoc
    · intro n; filter_upwards with t _
      have a : ‖kernelTerm r (x-t) n‖ ≤ 2*r^n := by
        cases n with
        | zero => norm_num [kernelTerm]
        | succ n =>
          rw [kernelTerm,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]
          gcongr; exact (norm_add_le ..).trans (by simp; norm_num)
      simp only [F,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,b,
        abs_of_pos pi_pos,Complex.norm_ofNat]
      rw [div_mul_eq_mul_div]; gcongr
    · exact ae_of_all _ (fun t _ => w.mul_right _)
    · simp_rw [tsum_mul_right]; exact h.abs.const_mul _
    exact ae_of_all _ fun t _ => by
      have T := (((proposition_8_3_4_corrected p q (x-t)).1.mul_right (f t:ℂ)).div_const (2*π:ℂ))
      have e : ((raw r (x-t):ℂ)*(f t:ℂ))/(2*π:ℂ) = ↑(P r (x-t)*f t) := by unfold P; push_cast; ring
      rwa [← e]
  simp only [F,integrateMode h,intervalIntegral.integral_ofReal] at v
  exact v.tsum_eq

theorem corollary_8_3_7 (h : Regular f) (a : Function.Periodic f (2*π))
    (p : 0 ≤ r) (q : r < 1) (x : ℝ) : radial (liftR f) r x = ↑(conv f (P r) x) := by
  rw [proposition_8_3_6 a (kernelPeriodic _),p303_l77 h p q]

abbrev RadialSeries := @radial
abbrev AbelSummability := @p303_l23
abbrev CoefficientEnvelope := @p303_l28
abbrev RadialMajorant := @p303_l67
abbrev RadialAbsoluteUniform := @lemma_8_3_2
abbrev PoissonSeries := @definition_8_3_3
abbrev BothGeometricHalves := @proposition_8_3_4_hint
abbrev KernelNormalization := @proposition_8_3_4_corrected
abbrev MissingKernelFactor := @proposition_8_3_4_counterexample
abbrev CircularConvolution := @definition_8_3_5
abbrev ShiftPeriodHint := @exercise_8_3_1_hint
abbrev ConvolutionCommutes := @proposition_8_3_6
abbrev ConvolutionExercise := @exercise_8_3_1
abbrev IntegrateKernelSeries := @p303_l77
abbrev PoissonConvolution := @corollary_8_3_7

end
end Bridger.RealAnalysisConstructive.Chapter08
