import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real MeasureTheory Real.BohrMollerup

theorem definition_8_17 {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => exp (-x)*x^(s-1)) (Ioi 0) ∧
    Gamma s = ∫ x in Ioi 0, exp (-x)*x^(s-1) :=
  ⟨GammaIntegral_convergent hs, Gamma_eq_integral hs⟩
noncomputable abbrev GammaIntegral := @definition_8_17

theorem theorem_8_18 :
    (∀ s : ℝ, 0 < s → Gamma (s+1) = s * Gamma s) ∧
    (∀ n : ℕ, Gamma (n+1) = n.factorial) ∧ ConvexOn ℝ (Ioi 0) (log ∘ Gamma) ∧
    ∀ s t a b : ℝ, 0 < s → 0 < t → 0 < a → 0 < b → a+b = 1 →
      Gamma (a*s+b*t) ≤ Gamma s ^ a * Gamma t ^ b := by
  exact ⟨fun _ hs => Gamma_add_one hs.ne', Gamma_nat_eq_factorial, convexOn_log_Gamma,
    fun _ _ _ _ => Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma⟩
noncomputable abbrev GammaProperties := @theorem_8_18

theorem theorem_8_19 {f : ℝ → ℝ} (C : ConvexOn ℝ (Ioi 0) (log ∘ f))
    (R : ∀ {x : ℝ}, 0 < x → f (x+1) = x*f x) (P : ∀ {x : ℝ}, 0 < x → 0 < f x)
    (N : f 1 = 1) : EqOn f Gamma (Ioi 0) := by
  exact eq_Gamma_of_log_convex C (@R) (@P) N
noncomputable abbrev BohrMollerup := @theorem_8_19

theorem gamma_log_bounds {g : ℝ → ℝ} (C : ConvexOn ℝ (Ioi 0) g)
    (R : ∀ {y : ℝ}, 0 < y → g (y+1) = g y + log y) {x : ℝ} (hx : 0 < x) (h : x ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) :
    g n + x*log (n-1) ≤ g (n+x) ∧ g (n+x) ≤ g n + x*log n ∧
    g 1 + logGammaSeq x n ≤ g x ∧
    g x ≤ g 1 + x*log (n+1) - x*log n + logGammaSeq x n := by
  exact ⟨f_add_nat_ge C (@R) hn hx, f_add_nat_le C (@R) (by omega) hx h,
    ge_logGammaSeq C (@R) hx (by omega), le_logGammaSeq C (@R) hx h n⟩
noncomputable abbrev GammaLogBounds := @gamma_log_bounds

theorem gamma_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => (n:ℝ)^x * n.factorial /
      ∏ k ∈ Finset.range (n+1), (x+k)) atTop (𝓝 (Gamma x)) := by
  have T := (tendsto_log_gamma hx).rexp
  rw [exp_log (Gamma_pos_of_pos hx)] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [logGammaSeq,exp_sub,exp_add,exp_log (by positivity : (0:ℝ) < n.factorial),
    exp_sum,rpow_def_of_pos (by positivity : (0:ℝ) < n),mul_comm x]
  congr 1
  exact Finset.prod_congr rfl fun i _ => exp_log (by positivity)
noncomputable abbrev EulerGammaLimit := @gamma_limit

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
