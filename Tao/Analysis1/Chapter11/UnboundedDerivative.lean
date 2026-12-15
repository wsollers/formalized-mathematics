import Tao.Analysis1.Chapter11.Fundamental
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
namespace Tao.Analysis1.Chapter11
open Set Chapter09 Chapter10 Real

def rapid (x : ℝ) := x^2 * sin (1/x^3)
def rapidD (x : ℝ) := 2*x*sin (1/x^3) - 3*cos (1/x^3)/x^2

theorem p316_l33 (x : ℝ) : HasSlope univ rapid x (rapidD x) := by
  by_cases h : x = 0
  · subst x
    apply (proposition_10_1_7 (mem_univ _) (punctureAdheres _)).mpr
    intro ε e
    refine ⟨ε,e,fun y _ k => ?_⟩
    rw [sub_zero] at k
    have a := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (1/y^3)) (sq_nonneg |y|)
    simp only [rapid,rapidD,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,mul_zero,div_zero,
      sub_zero,add_zero,abs_mul,abs_pow]
    exact (a.trans_eq (mul_one _)).trans (by rw [sq]; exact mul_le_mul_of_nonneg_right k (abs_nonneg _))
  apply wholeD.mpr
  have A : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
    simpa using hasDerivAt_pow 2 x
  have B : HasDerivAt (fun t : ℝ => t^3) (3*x^2) x := by
    simpa using hasDerivAt_pow 3 x
  have C := (B.inv (pow_ne_zero 3 h)).sin
  unfold rapid rapidD
  simp only [one_div]
  convert A.mul C using 1 <;> first | rfl | (simp only [Pi.inv_apply] <;> field_simp <;> ring)
abbrev RapidOscillationDerivative := p316_l33

theorem p316_l35 : ¬ Bound (Icc (-1) 1) rapidD := by
  intro b
  obtain ⟨M,h,k⟩ := b.pos
  obtain ⟨n,u⟩ := exists_nat_gt ((M+1)^3 / (2*π))
  have v := (div_lt_iff₀ (by positivity : 0 < 2*π)).mp u
  let z := ((n:ℝ)*(2*π)) ^ ((3:ℝ)⁻¹)
  have e : z^3 = (n:ℝ)*(2*π) :=
    Real.rpow_inv_natCast_pow (by positivity) (by decide : (3:ℕ) ≠ 0)
  have l : M+1 < z := by
    by_contra! j
    have t : 0 ≤ z := by unfold z; positivity
    exact v.not_ge (e.symm.trans_le (pow_le_pow_left₀ t j 3))
  have p : 0 < z := by linarith
  have m : z⁻¹ ∈ Icc (-1:ℝ) 1 :=
    ⟨by linarith [inv_pos.mpr p],inv_le_one_of_one_le₀ (by linarith)⟩
  have s : sin ((n:ℝ)*(2*π)) = 0 := by simpa using Real.sin_nat_mul_two_pi_sub 0 n
  have r : rapidD z⁻¹ = -3*z^2 := by
    have a : 1/(z⁻¹)^3 = (n:ℝ)*(2*π) := by simp [one_div, ← e]
    unfold rapidD
    rw [a,s,Real.cos_nat_mul_two_pi]
    simp [div_eq_mul_inv]
    <;> ring
  have d := (abs_le.mp (k _ m)).1
  rw [r] at d
  nlinarith [sq_nonneg (z-1)]
abbrev UnboundedAtReciprocalCubeRoots := p316_l35

theorem p316_l31 :
    rapid 0 = 0 ∧ Antiderivative (Icc (-1) 1) rapidD rapid ∧
    ¬ RiemannIntegrable (Icc (-1) 1) rapidD :=
  ⟨by simp [rapid],fun x m => exercise_10_1_1 (p316_l33 x) (subset_univ _) m
    (closedCluster (by norm_num) m),remark_11_3_6 p316_l35⟩
abbrev PrimitiveWithoutIntegrability := p316_l31

end Tao.Analysis1.Chapter11
