import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.AngularIndex
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.AreaElement

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Real MeasureTheory Function
open scoped Matrix
local notation "R" n:max => Fin n → ℝ
variable {δ : ℝ}

def helper_band_radius (θ t : ℝ) := 1-t*sin θ
noncomputable abbrev BandRadius := @helper_band_radius
local notation "r" => helper_band_radius

def exercise_10_32_map (θ t : ℝ) : R 3 :=
  ![r θ t * cos (2*θ), r θ t * sin (2*θ),t*cos θ]
noncomputable abbrev MobiusBand := @exercise_10_32_map
local notation "M" => exercise_10_32_map

theorem helper_band_positive (θ : ℝ) {t : ℝ} (h : |t| < 1) : 0 < r θ t := by
  have a : t*sin θ ≤ |t| := calc
    _ ≤ |t*sin θ| := le_abs_self _
    _ = |t| * |sin θ| := abs_mul _ _
    _ ≤ |t| := mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one θ)
  exact sub_pos.mpr (a.trans_lt h)
noncomputable abbrev BandRadiusPositive := @helper_band_positive

theorem helper_band_angle {θ φ : ℝ} (a : θ ∈ Ico (0:ℝ) π) (b : φ ∈ Ico (0:ℝ) π)
    (u : cos (2*θ) = cos (2*φ)) (w : sin (2*θ) = sin (2*φ)) : θ = φ := by
  have c : cos (2*(θ-φ)) = 1 := by
    rw [mul_sub,cos_sub,u,w];nlinarith [sin_sq_add_cos_sq (2*φ)]
  rw [cos_two_mul'] at c
  have j : sin (θ-φ) = 0 := by nlinarith [sin_sq_add_cos_sq (θ-φ)]
  exact sub_eq_zero.mp ((sin_eq_zero_iff_of_lt_of_lt (by linarith [a.1,b.2] : -π < θ-φ)
    (by linarith [a.2,b.1])).mp j)
noncomputable abbrev BandPolarAngle := @helper_band_angle

theorem exercise_10_32 (h : δ < 1) :
    (∀ t, M π t = M 0 (-t)) ∧
    InjOn (fun u : ℝ × ℝ => M u.1 u.2) (Ico 0 π ×ˢ Icc (-δ) δ) := by
  constructor
  · intro t;simp [exercise_10_32_map,helper_band_radius]
  rintro ⟨θ,t⟩ ⟨a,p⟩ ⟨φ,s⟩ ⟨b,q⟩ e
  have k (z y : ℝ) : (M z y 0)^2 + (M z y 1)^2 = r z y ^ 2 := by
    simp only [exercise_10_32_map,Matrix.cons_val_zero,Matrix.cons_val_one]
    nlinarith [congrArg (r z y ^ 2 * ·) (sin_sq_add_cos_sq (2*z))]
  have i := helper_band_positive θ (t := t) (abs_lt.mpr ⟨by linarith [p.1],by linarith [p.2]⟩)
  have j := helper_band_positive φ (t := s) (abs_lt.mpr ⟨by linarith [q.1],by linarith [q.2]⟩)
  change M θ t = M φ s at e
  have l : r θ t = r φ s := by
    have u := k θ t
    rw [e,k] at u
    nlinarith
  have f := congrFun e 0
  have g := congrFun e 1
  simp only [exercise_10_32_map,Matrix.cons_val_zero,Matrix.cons_val_one,l] at f g
  have u := helper_band_angle a b (mul_left_cancel₀ j.ne' f) (mul_left_cancel₀ j.ne' g)
  change θ = φ at u
  subst φ
  have z : t*cos θ = s*cos θ := congrFun e 2
  have y : t*sin θ = s*sin θ := by unfold helper_band_radius at l;linarith
  have d : t = s := by
    calc
      _ = t*cos θ*cos θ+t*sin θ*sin θ := by nlinarith [congrArg (t * ·) (sin_sq_add_cos_sq θ)]
      _ = s := by rw [z,y]; nlinarith [congrArg (s * ·) (sin_sq_add_cos_sq θ)]
  rw [d]
noncomputable abbrev MobiusParametrization := @exercise_10_32

theorem helper_band_frame (θ : ℝ) :
    HasDerivAt (fun u => M u 0) ![-2*sin (2*θ),2*cos (2*θ),0] θ ∧
    HasDerivAt (M θ) ![-sin θ*cos (2*θ),-sin θ*sin (2*θ),cos θ] 0 := by
  have a := ((hasDerivAt_id' θ).const_mul 2)
  have b := ((hasDerivAt_id' (0:ℝ)).mul_const (sin θ)).const_sub 1
  constructor
  · apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [exercise_10_32_map,helper_band_radius,mul_comm] using a.cos
    · simpa [exercise_10_32_map,helper_band_radius,mul_comm] using a.sin
    simp [exercise_10_32_map,hasDerivAt_const]
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [exercise_10_32_map,helper_band_radius] using b.mul_const (cos (2*θ))
  · simpa [exercise_10_32_map,helper_band_radius] using b.mul_const (sin (2*θ))
  simpa [exercise_10_32_map] using (hasDerivAt_id' (0:ℝ)).mul_const (cos θ)
noncomputable abbrev MobiusCenterTangents := @helper_band_frame

set_option maxHeartbeats 1000000 in
theorem exercise_10_32_orientation (V : (R 3) → R 3)
    (h : ContinuousOn (fun θ => V (M θ 0)) (Icc 0 π)) :
    ∃ θ ∈ Icc 0 π, V (M θ 0) ⬝ᵥ
      (deriv (fun u => M u 0) θ ⨯₃ deriv (M θ) 0) = 0 := by
  let f := fun θ => V (M θ 0) ⬝ᵥ
    (![-2*sin (2*θ),2*cos (2*θ),0] ⨯₃ ![-sin θ*cos (2*θ),-sin θ*sin (2*θ),cos θ])
  have a : ContinuousOn f (Icc 0 π) := by
    unfold f dotProduct
    apply continuousOn_finsetSum
    intro i _
    apply (continuousOn_pi.mp h i).mul
    fin_cases i <;> simp [cross_apply] <;> fun_prop
  have b : f π = -f 0 := by
    simp [f,exercise_10_32_map,helper_band_radius,dotProduct,Fin.sum_univ_three,cross_apply]
  have u : 0 ∈ f '' Icc 0 π := by
    rcases le_total (f 0) 0 with h₀|h₀
    · exact intermediate_value_Icc pi_pos.le a ⟨h₀,by linarith⟩
    exact intermediate_value_Icc' pi_pos.le a ⟨by linarith,h₀⟩
  obtain ⟨θ,m,e⟩ := u
  exact ⟨θ,m,by rw [(helper_band_frame θ).1.deriv,(helper_band_frame θ).2.deriv]; exact e⟩
noncomputable abbrev NoContinuousTransverseField := @exercise_10_32_orientation

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
