import Zorich.MathematicalAnalysis1.Chapter04.Approximation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

namespace Zorich.MathematicalAnalysis1.Chapter04
noncomputable section
open Polynomial Polynomial.Chebyshev Real Set

-- 190:40-42 exercise CosinePolynomial | The arccosine formula on the unit segment extends to a polynomial of exact degree n.
theorem exercise_4_2_12_a (n : ℕ) : (T ℝ n).degree = n ∧
    ∀ x ∈ Icc (-1:ℝ) 1, (T ℝ n).eval x = cos (n*arccos x) := by
  refine ⟨by simp,fun x i => ?_⟩
  simpa [cos_arccos i.1 i.2] using T_real_cos (arccos x) (n:ℤ)

-- 190:43-44 exercise FourChebyshevPolynomials | The first four positive indices by the two-step recurrence.
theorem exercise_4_2_12_b :
    T ℝ 1 = X ∧ T ℝ 2 = 2*X^2-1 ∧ T ℝ 3 = 4*X^3-3*X ∧ T ℝ 4 = 8*X^4-8*X^2+1 := by
  have e : T ℝ 3 = 4*X^3-3*X := by
    change T ℝ (1+2) = _
    rw [T_add_two,show (1:ℤ)+1 = 2 by norm_num,T_two,T_one]; ring
  refine ⟨T_one _,T_two _,e,?_⟩
  change T ℝ (2+2) = _
  rw [T_add_two,show (2:ℤ)+1 = 3 by norm_num,e,T_two]; ring

def segmentGraph (g : ℝ → ℝ) := {z : ℝ × ℝ | z.1 ∈ Icc (-1:ℝ) 1 ∧ z.2 = g z.1}

-- 190:43-44 figure FourChebyshevGraphs | Exact Cartesian plots clipped to the defining segment.
theorem exercise_4_2_12_b_graphs :
    segmentGraph (T ℝ 1).eval = segmentGraph id ∧
    segmentGraph (T ℝ 2).eval = segmentGraph (fun x => 2*x^2-1) ∧
    segmentGraph (T ℝ 3).eval = segmentGraph (fun x => 4*x^3-3*x) ∧
    segmentGraph (T ℝ 4).eval = segmentGraph (fun x => 8*x^4-8*x^2+1) := by
  obtain ⟨h,i,j,k⟩ := exercise_4_2_12_b
  simp [segmentGraph,h,i,j,k]

-- 190:45-46 exercise ChebyshevRoots | The root multiset consists of the indicated odd half-mesh cosines.
abbrev exercise_4_2_12_c_roots := @Polynomial.Chebyshev.roots_T_real

-- 190:45-46 exercise ChebyshevExtrema | For positive n the absolute maximum one occurs exactly at the cosine nodes.
theorem exercise_4_2_12_c_max {n : ℕ} (h : 0 < n) (x : ℝ) (i : x ∈ Icc (-1:ℝ) 1) :
    |(T ℝ n).eval x| ≤ 1 ∧ (|(T ℝ n).eval x| = 1 ↔ ∃ k ≤ n, x = cos (k*π/n)) :=
  ⟨abs_eval_T_real_le_one _ (abs_le.mpr i),abs_eval_T_real_eq_one_iff h.ne' x⟩

local notation "err" => PolynomialError (-1) 1 (fun _ => 0)

lemma errBound (P : ℝ[X]) {x : ℝ} (i : x ∈ Icc (-1:ℝ) 1) : |P.eval x| ≤ err P := by
  simpa using pointError (f := fun _ => 0) ⟨0,by simp⟩ P i

-- 190:47-49 counterexample MissingNormalization | Already T₂ has leading coefficient two; even the exact-degree infimum is below its error.
theorem exercise_4_2_12_d_obstruction :
    ¬ (T ℝ 2).Monic ∧ BestValue (-1) 1 (fun _ => 0) (exactClass 2) < err (T ℝ 2) ∧
    BestValue (-1) 1 (fun _ => 0) (polyClass 2) = 0 := by
  have p : (-1:ℝ) ≤ 1 := by norm_num
  have h : boundedTarget (-1) 1 (fun _ => 0) := ⟨0,by simp⟩
  have u : 1 ≤ err (T ℝ 2) := by simpa using errBound (T ℝ 2) (right_mem_Icc.mpr p)
  refine ⟨by norm_num [Monic,leadingCoeff_T],?_,?_⟩
  · have i : C (1/2:ℝ)*T ℝ 2 ∈ exactClass 2 := by
      norm_num [exactClass,degree_C_mul (by norm_num : (1/2:ℝ) ≠ 0),degree_T]
    refine (boundBest p h i).trans_lt (lt_of_le_of_lt (errorLe p (M := 1/2) ?_) (by linarith))
    intro x hx
    simpa [abs_mul,abs_div] using mul_le_mul_of_nonneg_left
      (abs_eval_T_real_le_one 2 (abs_le.mpr hx)) (by norm_num : (0:ℝ) ≤ 1/2)
  apply le_antisymm ((boundBest p h (show (0:ℝ[X]) ∈ polyClass 2 by simp [polyClass])).trans
    (errorLe p (by simp)))
  apply le_csInf ((show (polyClass 2).Nonempty from ⟨0,by simp [polyClass]⟩).image _)
  rintro _ ⟨P,_,rfl⟩
  exact (abs_nonneg _).trans (errBound P (left_mem_Icc.mpr p))

-- 190:47-49 correction MonicMinimax | Divide by the leading coefficient and restrict the minimum to monic competitors.
theorem exercise_4_2_12_d_corrected (n : ℕ) :
    let c : ℝ := 2^(n-1)
    let U := C c⁻¹ * T ℝ n
    U.Monic ∧ U.degree = n ∧ err U = c⁻¹ ∧
      ∀ P : ℝ[X], P.Monic → P.degree = n → c⁻¹ ≤ err P ∧ (err P = c⁻¹ ↔ P = U) := by
  intro c U
  have q : 0 < c := by unfold c; positivity
  have t : 0 < c⁻¹ := inv_pos.mpr q
  have p : (-1:ℝ) ≤ 1 := by norm_num
  have u : err U = c⁻¹ := by
    apply le_antisymm (errorLe p ?_)
    · simpa [U,abs_of_pos t] using errBound U (right_mem_Icc.mpr p)
    intro x hx
    simpa [U,abs_mul,abs_of_pos t] using mul_le_mul_of_nonneg_left
      (abs_eval_T_real_le_one (n:ℤ) (abs_le.mpr hx)) t.le
  refine ⟨?_,by simp [U,degree_C_mul t.ne'],u,fun P m d => ?_⟩
  · change (C c⁻¹ * T ℝ n).leadingCoeff = 1
    rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_T,Int.natAbs_natCast]
    exact inv_mul_cancel₀ q.ne'
  have unique (l : err P ≤ c⁻¹) : P = U := by
    have i : (C c * P).degree ≤ n := by rw [degree_C_mul q.ne',d]
    have j (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : |(C c * P).eval x| ≤ 1 := by
      rw [eval_mul,eval_C,abs_mul,abs_of_pos q]
      exact (mul_le_mul_of_nonneg_left ((errBound P hx).trans l) q.le).trans_eq (mul_inv_cancel₀ q.ne')
    have e : C c * P = T ℝ n := by
      apply (coeff_eq_iff_of_forall_abs_le_one i j).mp
      rw [coeff_C_mul,← natDegree_eq_of_degree_eq_some d,← leadingCoeff,m.leadingCoeff,mul_one]
      simp [natDegree_eq_of_degree_eq_some d,c]
    unfold U
    rw [← e,← mul_assoc,← Polynomial.C_mul,inv_mul_cancel₀ q.ne',map_one,one_mul]
  exact ⟨le_of_not_gt fun l => l.ne ((congrArg (fun R => err R) (unique l.le)).trans u),
    fun e => unique e.le,fun e => e.symm ▸ u⟩

abbrev CosinePolynomial := @exercise_4_2_12_a
abbrev FourChebyshevPolynomials := @exercise_4_2_12_b
abbrev FourChebyshevGraphs := @exercise_4_2_12_b_graphs
abbrev ChebyshevRoots := @exercise_4_2_12_c_roots
abbrev ChebyshevExtrema := @exercise_4_2_12_c_max
abbrev MissingNormalization := @exercise_4_2_12_d_obstruction
abbrev MonicMinimax := @exercise_4_2_12_d_corrected

end
end Zorich.MathematicalAnalysis1.Chapter04
