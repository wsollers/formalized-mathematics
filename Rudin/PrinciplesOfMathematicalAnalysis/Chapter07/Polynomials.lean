import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Uniform
import Mathlib.Topology.ContinuousMap.Weierstrass

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

open Polynomial

theorem theorem_7_26_real {f : ℝ → ℝ} (C : ContinuousOn f (Icc a b)) :
    ∃ p : ℕ → Polynomial ℝ, TendstoUniformlyOn (fun n x => (p n).eval x) f atTop (Icc a b) := by
  choose p H using fun n : ℕ => exists_polynomial_near_of_continuousOn a b f C
    (1/((n:ℝ)+1)) (by positivity)
  refine ⟨p,Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_⟩
  have T : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => (lt_add_one _).le)
      tendsto_natCast_atTop_atTop)
  filter_upwards [T.eventually (gt_mem_nhds he)] with n hn x hx
  rw [dist_comm,Real.dist_eq]
  exact (H n x hx).trans hn
noncomputable abbrev RealPolynomialApproximation := @theorem_7_26_real

theorem theorem_7_26 {f : ℝ → ℂ} (C : ContinuousOn f (Icc a b)) :
    ∃ p : ℕ → Polynomial ℂ, TendstoUniformlyOn (fun n (x : ℝ) => (p n).eval (x:ℂ)) f atTop (Icc a b) := by
  obtain ⟨p,P⟩ := theorem_7_26_real (Complex.continuous_re.comp_continuousOn C)
  obtain ⟨q,Q⟩ := theorem_7_26_real (Complex.continuous_im.comp_continuousOn C)
  refine ⟨fun n => (p n).map Complex.ofRealHom + (q n).map Complex.ofRealHom * Polynomial.C Complex.I,
    Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp P _ (half_pos he),
    Metric.tendstoUniformlyOn_iff.mp Q _ (half_pos he)] with n hn kn x hx
  rw [dist_eq_norm,eval_add,eval_mul,eval_C]
  have E (r : Polynomial ℝ) : (r.map Complex.ofRealHom).eval (x:ℂ) = ↑(r.eval x : ℝ) :=
    eval_map_apply (p := r) Complex.ofRealHom x
  rw [E,E]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  have R := hn x hx
  have S := kn x hx
  simp only [Function.comp_apply,Real.dist_eq] at R S
  simpa using (add_lt_add R S).trans_eq (add_halves ε)
noncomputable abbrev PolynomialApproximation := @theorem_7_26

theorem theorem_7_27 (h : 0 ≤ a) :
    ∃ p : ℕ → Polynomial ℝ, (∀ n, (p n).eval 0 = 0) ∧
      TendstoUniformlyOn (fun n x => (p n).eval x) (fun x => |x|) atTop (Icc (-a) a) := by
  obtain ⟨p,P⟩ := theorem_7_26_real (a := -a) (b := a) continuous_abs.continuousOn
  refine ⟨fun n => p n - C ((p n).eval 0),fun n => by simp,
    Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp P _ (half_pos he)] with n hn x hx
  have A := hn 0 ⟨neg_nonpos.mpr h,h⟩
  have B := hn x hx
  simp only [Real.dist_eq,abs_zero,zero_sub,abs_neg,eval_sub,eval_C] at A B ⊢
  rw [sub_sub_eq_add_sub,add_sub_right_comm]
  exact (abs_add_le _ _).trans_lt ((add_lt_add B A).trans_eq (add_halves ε))
noncomputable abbrev ApproximateAbsoluteValue := @theorem_7_27

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
