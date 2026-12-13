import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Uniform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

open Real MeasureTheory

theorem example_7_20_integral {n m : ℕ} (p : 0 < n) (h : n < m) :
    (∫ x in (0:ℝ)..2*π, (sin (n*x)-sin (m*x))^2) = 2*π := by
  let F := fun (r x : ℝ) => sin (r*x)/r
  have D (r x : ℝ) (hr : r ≠ 0) : HasDerivAt (F r) (cos (r*x)) x := by
    convert! (((hasDerivAt_id' x).const_mul r).sin.div_const r) using 1
    field_simp
  have Z (r : ℝ) (hr : ∃ k : ℤ, (k:ℝ) = r) : F r (2*π) = 0 := by
    obtain ⟨k,rfl⟩ := hr
    unfold F
    rw [show (k:ℝ)*(2*π) = ↑(k*2)*π by push_cast; ring,sin_int_mul_pi,zero_div]
  let G := fun x : ℝ => x - (F (2*n) x + F (2*m) x)/2 -
    F (m-n) x + F (m+n) x
  have P : (n:ℝ) < m := by exact_mod_cast h
  have Q : 0 < m := p.trans h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G) (by
    intro x _
    convert! (((hasDerivAt_id' x).sub (((D (2*n) x (by positivity)).add
      (D (2*m) x (by positivity))).div_const 2)).sub
        (D (m-n) x (sub_pos.mpr P).ne')).add (D (m+n) x (by positivity)) using 1
    rw [mul_assoc,mul_assoc,cos_two_mul',cos_two_mul',sub_mul,add_mul,cos_sub,cos_add]
    nlinarith [sin_sq_add_cos_sq (n*x),sin_sq_add_cos_sq (m*x)]) ((show Continuous (fun x : ℝ => (sin (n*x)-sin (m*x))^2) by fun_prop).intervalIntegrable _ _)]
  unfold G
  rw [Z _ ⟨2*n,by push_cast; rfl⟩,Z _ ⟨2*m,by push_cast; rfl⟩,
    Z _ ⟨m-n,by push_cast; rfl⟩,Z _ ⟨m+n,by push_cast; rfl⟩]
  simp [F]
noncomputable abbrev SineSquaredSeparation := @example_7_20_integral

theorem example_7_20 (k : ℕ → ℕ) (H : StrictMono k) :
    ¬∃ f, PointwiseLimit (fun n (x : ℝ) => sin (k n*x)) f (Icc 0 (2*π)) := by
  rintro ⟨f,T⟩
  let u := fun n (x : ℝ) => (sin (k n*x)-sin (k (n+1)*x))^2
  have C (n) : Continuous (u n) := by unfold u; fun_prop
  have D := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Ioc 0 (2*π))) (F := u) (f := fun _ => (0:ℝ)) (fun _ => 4)
    (fun n => (C n).aestronglyMeasurable) (integrable_const _) (fun n =>
      Eventually.of_forall fun t => by
        unfold u; rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        have R := (abs_sub (sin (k n*t)) (sin (k (n+1)*t))).trans
          (add_le_add (abs_sin_le_one _) (abs_sin_le_one _))
        nlinarith [sq_abs (sin (k n*t)-sin (k (n+1)*t)),abs_nonneg (sin (k n*t)-sin (k (n+1)*t))])
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have L := T t (Ioc_subset_Icc_self ht)
      simpa [Function.comp_def,u] using (L.sub (L.comp (tendsto_add_atTop_nat 1))).pow 2)
  rw [integral_zero] at D
  have R : Tendsto (fun n => ∫ t in Ioc 0 (2*π), u n t) atTop (𝓝 (2*π)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have E := example_7_20_integral (hn.trans_le (H.id_le n)) (H (Nat.lt_succ_self n))
    rw [intervalIntegral.integral_of_le two_pi_pos.le] at E
    exact E.symm
  exact two_pi_pos.ne (tendsto_nhds_unique D R)
noncomputable abbrev NoSineSubsequence := @example_7_20

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
