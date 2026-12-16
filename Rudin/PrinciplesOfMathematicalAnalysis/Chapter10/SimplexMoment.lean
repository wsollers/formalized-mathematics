import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.CubeJacobian
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Beta

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Finset MeasureTheory
local notation "R" n:max => Fin n → ℝ
local notation "Q" => example_10_4_simplex
variable {n : ℕ} {u x : R n}

local notation "T" => exercise_10_12
local notation "U" => exercise_10_12_inverse

open Real


theorem helper_beta_factor (a b : ℕ) :
    (∫ t in Set.Icc (0:ℝ) 1, t^a * (1-t)^b) =
      (a.factorial:ℝ) * b.factorial / (a+b+1).factorial := by
  have z := (Chapter08.theorem_8_20 (x := (a:ℝ)+1) (y := (b:ℝ)+1)
    (by positivity) (by positivity)).2
  unfold Chapter08.BetaValue at z
  rw [Chapter08.helper_beta,intervalIntegral.integral_of_le zero_le_one,
    show (a:ℝ)+1+(b+1) = ((a+b+1 : ℕ):ℝ)+1 by push_cast; ring,
    Gamma_nat_eq_factorial,Gamma_nat_eq_factorial,Gamma_nat_eq_factorial] at z
  rw [integral_Icc_eq_integral_Ioc]
  simpa only [add_sub_cancel_right,Real.rpow_natCast] using z
noncomputable abbrev BetaFactorialIntegral := @helper_beta_factor

def helper_suffix_weight (r : Fin n → ℕ) (i : Fin n) :=
  ∑ j ∈ Finset.Ioi i, (r j + 1)
noncomputable abbrev SuffixDegree := @helper_suffix_weight

local notation "W" => helper_suffix_weight

theorem helper_suffix_cancel (r : Fin n → ℕ) (s : Finset (Fin n))
    (l : ∀ i ∈ s, Finset.Ioi i ⊆ s) :
    (∏ i ∈ s, (((W r i).factorial:ℝ) / (r i + W r i + 1).factorial)) =
      (((∑ i ∈ s, (r i + 1)).factorial:ℝ))⁻¹ := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert i s h ih =>
    have a : i ∉ s := fun e => (h i e).false
    have e : Finset.Ioi i = s := by
      ext j
      constructor
      · intro b
        exact (mem_insert.mp (l i (mem_insert_self _ _) b)).resolve_left (mem_Ioi.mp b).ne'
      exact fun b => mem_Ioi.mpr (h j b)
    have b : ∀ j ∈ s, Finset.Ioi j ⊆ s := by
      intro j hj
      rw [← e]
      exact fun k hk => mem_Ioi.mpr ((h j hj).trans (mem_Ioi.mp hk))
    rw [sum_insert a,prod_insert a,ih b,show W r i = ∑ j ∈ s, (r j+1) by rw [helper_suffix_weight,e],
      show r i + 1 + ∑ j ∈ s, (r j+1) = r i + (∑ j ∈ s, (r j+1)) + 1 by ring]
    field_simp
noncomputable abbrev SuffixFactorialCancellation := @helper_suffix_cancel

theorem helper_monomial_transform (r : Fin n → ℕ) (u : R n) :
    (fderiv ℝ T u).det * (∏ i, T u i ^ r i) =
      ∏ i, (u i ^ r i * (1-u i)^(W r i)) := by
  rw [exercise_10_12_det,← prod_mul_distrib]
  simp only [exercise_10_12,mul_pow,← Finset.prod_pow]
  have e (i : Fin n) : (∏ j ∈ Finset.Iio i, (1-u j)) *
      (u i ^ r i * ∏ j ∈ Finset.Iio i, (1-u j)^r i) =
      u i ^ r i * ∏ j ∈ Finset.Iio i, (1-u j)^(r i+1) := by
    simp_rw [pow_succ,prod_mul_distrib]
    ring
  simp_rw [e]
  rw [prod_mul_distrib,prod_mul_distrib,helper_exchange_products (fun i j => (1-u j)^(r i+1))]
  simp [helper_suffix_weight,Finset.prod_pow_eq_pow_sum]
noncomputable abbrev CubeMonomialDensity := @helper_monomial_transform

theorem exercise_10_13 (r : Fin n → ℕ) :
    (∫ x in Q n, ∏ i, x i ^ r i) =
    (∏ i, ((r i).factorial:ℝ)) / (n + ∑ i, r i).factorial := by
  have c : Continuous (fun x : R n => ∏ i, x i ^ r i) := by fun_prop
  have a := c.continuousOn.integrableOn_compact (μ := volume) (example_10_4_compact (n := n))
  rw [← exercise_10_12_image] at a ⊢
  rw [(helper_convex_change _ (convex_Icc _ _) exercise_10_12_diff
    exercise_10_12_injective a).2]
  let f := fun i : Fin n => fun t : ℝ => t ^ r i * (1-t) ^ W r i
  trans ∫ u in Set.Icc (0 : R n) 1, ∏ i, f i (u i)
  · apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    dsimp only
    have p : 0 ≤ (fderiv ℝ T u).det := by
      rw [exercise_10_12_powers]
      exact prod_nonneg fun i _ => pow_nonneg (sub_nonneg.mpr (hu.2 i)) _
    rw [abs_of_nonneg p,smul_eq_mul]
    exact helper_monomial_transform r u
  have e : volume.restrict (Set.Icc (0 : R n) 1) =
      Measure.pi (fun _ : Fin n => volume.restrict (Set.Icc (0:ℝ) 1)) := by
    rw [show Set.Icc (0 : R n) 1 = Set.univ.pi (fun _ => Set.Icc (0:ℝ) 1) by
      ext y; simp; rfl, volume_pi, Measure.restrict_pi_pi]
  rw [e,integral_fintype_prod_eq_prod f]
  unfold f
  simp_rw [helper_beta_factor,mul_div_assoc]
  rw [prod_mul_distrib,helper_suffix_cancel r _ (fun _ _ => subset_univ _),sum_add_distrib]
  simp [div_eq_mul_inv,add_comm]
noncomputable abbrev SimplexMonomialIntegral := @exercise_10_13

theorem exercise_10_13_volume (n : ℕ) : volume.real (Q n) = (n.factorial : ℝ)⁻¹ := by
  simpa [setIntegral_const] using exercise_10_13 (fun _ : Fin n => 0)
noncomputable abbrev SimplexFactorialVolume := @exercise_10_13_volume

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
