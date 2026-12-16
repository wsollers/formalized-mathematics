import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.CubeSimplex
import Mathlib.LinearAlgebra.Matrix.Block

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Finset MeasureTheory
local notation "R" n:max => Fin n → ℝ
local notation "Q" => example_10_4_simplex
variable {n : ℕ} {u x : R n}

local notation "T" => exercise_10_12
local notation "U" => exercise_10_12_inverse

local notation "v" j:max => (Pi.single j (1:ℝ))

theorem helper_triangular_scaling {F : (R n) → R n} {b : R n} (h : DifferentiableAt ℝ F u)
    (e : ∀ i j : Fin n, i ≤ j → ∀ t : ℝ, F (u + t • v j) i = (u i + t * (v j : R n) i) * b i) :
    (fderiv ℝ F u).det = ∏ i, b i := by
  let M := LinearMap.toMatrix' (fderiv ℝ F u).toLinearMap
  have a (i j : Fin n) (p : i ≤ j) : M i j = (v j : R n) i * b i := by
    unfold M
    rw [LinearMap.toMatrix'_apply]
    have d := (hasFDerivAt_pi'.mp h.hasFDerivAt i).hasLineDerivAt (v j : R n)
    have f : HasLineDerivAt ℝ (fun x => F x i) ((v j : R n) i * b i) u (v j : R n) := by
      unfold HasLineDerivAt
      simp_rw [e i j p]
      simpa using (((hasDerivAt_id' (0:ℝ)).mul_const ((v j : R n) i)).const_add (u i)).mul_const (b i)
    exact d.unique f
  change LinearMap.det (fderiv ℝ F u).toLinearMap = _
  rw [← LinearMap.det_toMatrix',Matrix.det_of_lowerTriangular]
  · exact prod_congr rfl (fun i _ => by simpa [M] using! a i i le_rfl)
  intro i j p
  change i < j at p
  simpa [M,p.ne] using! a i j p.le
noncomputable abbrev TriangularScalingJacobian := @helper_triangular_scaling

theorem exercise_10_12_diff : Differentiable ℝ (T : (R n) → R n) := by
  apply differentiable_pi.mpr
  intro i
  unfold exercise_10_12
  fun_prop
noncomputable abbrev CubeMapDifferentiable := @exercise_10_12_diff

theorem exercise_10_12_det (u : R n) :
    (fderiv ℝ T u).det = ∏ i : Fin n, ∏ j ∈ Finset.Iio i, (1-u j) := by
  apply helper_triangular_scaling (exercise_10_12_diff u)
  intro i j h t
  simp only [exercise_10_12,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  congr 1
  refine prod_congr rfl fun k hk => ?_
  simp [ne_of_lt ((mem_Iio.mp hk).trans_le h)]
noncomputable abbrev CubeJacobianProduct := @exercise_10_12_det

theorem helper_exchange_products {M : Type*} [CommMonoid M] (f : Fin n → Fin n → M) :
    (∏ i, ∏ j ∈ Finset.Iio i, f i j) = ∏ j, ∏ i ∈ Finset.Ioi j, f i j := by
  have a (i : Fin n) : Finset.Iio i = univ.filter (· < i) := by ext; simp
  have b (i : Fin n) : Finset.Ioi i = univ.filter (i < ·) := by ext; simp
  simp_rw [a,b,prod_filter]
  rw [Finset.prod_comm]
noncomputable abbrev ExchangeTriangularProducts := @helper_exchange_products

theorem exercise_10_12_powers (u : R n) :
    (fderiv ℝ T u).det = ∏ i, (1-u i)^(n-1-i.val) := by
  rw [exercise_10_12_det,helper_exchange_products (fun _ j => 1-u j)]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_const,Fin.card_Ioi]
noncomputable abbrev CubeJacobianPowers := @exercise_10_12_powers

theorem exercise_10_12_inverse_det (h : x ∈ interior (Q n)) :
    (fderiv ℝ U x).det = (∏ i : Fin n, (1 - ∑ j ∈ Finset.Iio i, x j))⁻¹ := by
  have a (i : Fin n) : 0 < 1 - ∑ j ∈ Finset.Iio i, x j := by
    have b : Function.eval i '' interior (Q n) ⊆ Set.Ici (0:ℝ) := by
      rintro _ ⟨y,hy,rfl⟩
      exact (interior_subset hy).1 i
    have e := interior_maximal b (isOpenMap_eval i _ isOpen_interior)
      (Set.mem_image_of_mem _ h)
    rw [interior_Ici] at e
    exact lt_of_lt_of_le (show 0 < x i from e) (helper_mass_bound (interior_subset h) i)
  rw [← prod_inv_distrib]
  refine helper_triangular_scaling ?_ ?_
  · apply differentiableAt_pi.mpr
    intro i
    unfold exercise_10_12_inverse
    fun_prop (disch := exact (a i).ne')
  intro i j p t
  simp only [exercise_10_12_inverse,Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
  have b : ∑ k ∈ Finset.Iio i, (x k + t * (v j : R n) k) = ∑ k ∈ Finset.Iio i, x k := by
    refine sum_congr rfl fun k hk => ?_
    simp [ne_of_lt ((mem_Iio.mp hk).trans_le p)]
  rw [b]
noncomputable abbrev SimplexInverseJacobian := @exercise_10_12_inverse_det

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
