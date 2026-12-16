import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Powers

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {c : ℕ → E} {r s x : ℝ}

def helper_iter (c : ℕ → E) (k n : ℕ) :=
  (((n+k).descFactorial k : ℕ) : ℝ) • c (n+k)
noncomputable abbrev HigherCoefficients := @helper_iter

theorem helper_succ (c : ℕ → E) (k : ℕ) :
    HigherCoefficients c (k+1) = DerivedCoefficients (HigherCoefficients c k) := by
  funext n
  simp only [HigherCoefficients,helper_iter,DerivedCoefficients,helper_diff,
    Nat.descFactorial_succ,Nat.add_sub_cancel,Nat.cast_mul,smul_smul]
  rw [show n+(k+1) = n+1+k by omega,show n+1+k-k=n+1 by omega,Nat.cast_add,Nat.cast_one]
noncomputable abbrev HigherCoefficientStep := @helper_succ

theorem helper_interior (h : Summable fun n => r^n • c n) (hx : |x| < r) (k : ℕ) :
    Summable (fun n => x^n • HigherCoefficients c k n) := by
  induction k generalizing x with
  | zero =>
    apply Summable.of_norm
    simpa [HigherCoefficients,helper_iter,norm_smul,Real.norm_eq_abs,abs_pow] using
      (helper_majorants h (abs_nonneg x) hx).1
  | succ k ih =>
    obtain ⟨s,l,u⟩ := exists_between hx
    have A := ih (x := s) (by rwa [abs_of_pos ((abs_nonneg _).trans_lt l)])
    rw [helper_succ]
    apply Summable.of_norm
    simpa [norm_smul,Real.norm_eq_abs,abs_pow] using (helper_majorants A (abs_nonneg x) l).2
noncomputable abbrev HigherSeriesSummable := @helper_interior

theorem theorem_8_1_higher (h : Summable fun n => r^n • c n) (hx : |x| < r) (k : ℕ) :
    HasSum (fun n => x^n • HigherCoefficients c k n) (iteratedDeriv k (PowerValue c) x) ∧
    HasDerivAt (iteratedDeriv k (PowerValue c)) (PowerValue (HigherCoefficients c (k+1)) x) x := by
  have A (j) : HasDerivAt (PowerValue (HigherCoefficients c j))
      (PowerValue (HigherCoefficients c (j+1)) x) x := by
    obtain ⟨s,l,u⟩ := exists_between hx
    rw [helper_succ]
    exact theorem_8_1 (helper_interior h
      (x := s) (by rwa [abs_of_pos ((abs_nonneg _).trans_lt l)]) j) l
  have Q (j : ℕ) (z : ℝ) (hz : |z| < r) :
      iteratedDeriv j (PowerValue c) z = PowerValue (HigherCoefficients c j) z := by
    induction j generalizing z with
    | zero => simp [PowerValue,helper_sum,HigherCoefficients,helper_iter]
    | succ j ih =>
      obtain ⟨s,l,u⟩ := exists_between hz
      have W := theorem_8_1 (helper_interior h
        (x := s) (by rwa [abs_of_pos ((abs_nonneg _).trans_lt l)]) j) l
      have E : iteratedDeriv j (PowerValue c) =ᶠ[𝓝 z] PowerValue (HigherCoefficients c j) :=
        (continuous_abs.continuousAt.eventually (gt_mem_nhds hz)).mono (fun y hy => ih y hy)
      rw [iteratedDeriv_succ,E.deriv_eq,helper_succ,W.deriv]
  refine ⟨by rw [Q k x hx]; exact (helper_interior h hx k).hasSum, (A k).congr_of_eventuallyEq ?_⟩
  exact (continuous_abs.continuousAt.eventually (gt_mem_nhds hx)).mono (fun y hy => Q k y hy)
noncomputable abbrev PowerSeriesHigherDerivatives := @theorem_8_1_higher

theorem theorem_8_1_center (h : Summable fun n => r^n • c n) (p : 0 < r) (k : ℕ) :
    iteratedDeriv k (PowerValue c) 0 = (k.factorial : ℝ) • c k := by
  have A := (theorem_8_1_higher h (x := 0) (by simpa) k).1
  rw [← A.tsum_eq,A.summable.tsum_eq_zero_add]
  simp [HigherCoefficients,helper_iter,Nat.descFactorial_self]
noncomputable abbrev DerivativesAtCenter := @theorem_8_1_center
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
