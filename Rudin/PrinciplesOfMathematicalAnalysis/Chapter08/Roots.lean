import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Trigonometry
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Polynomial Real Chapter06

theorem simple_circle :
    CirclePoint 0 = CirclePoint (2*π) ∧ InjOn CirclePoint (Ico 0 (2*π)) ∧
    CirclePoint '' Icc 0 (2*π) = Metric.sphere 0 1 ∧ CurveLength CirclePoint 0 (2*π) = 2*π := by
  refine ⟨by rw [quarter_turns.2.2]; simp [CirclePoint,helper_circle],
    fun x hx y hy h => Circle.exp_injOn_Ico (by simp) hx hy (Subtype.ext h),
    ?_,(circle_arc two_pi_pos.le).2⟩
  ext z
  rw [mem_image,Metric.mem_sphere,dist_zero_right]
  constructor
  · rintro ⟨t,_,rfl⟩
    exact (trig_definitions t).2.2.2
  intro hz
  obtain ⟨t,⟨ht,e⟩,_⟩ := theorem_8_7.2.2.2.2 z hz
  exact ⟨t,⟨ht.1,ht.2.le⟩,e⟩
noncomputable abbrev SimpleClosedUnitCircle := @simple_circle

theorem theorem_8_8 (P : Polynomial ℂ) (h : 0 < P.natDegree) :
    ∃ z : ℂ, P.eval z = 0 :=
  IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.mp h).ne'
noncomputable abbrev FundamentalTheoremOfAlgebra := @theorem_8_8

theorem polynomial_minimum (P : Polynomial ℂ) (h : 0 < P.natDegree) :
    ∃ z : ℂ, ‖P.eval z‖ = 0 ∧ IsMinOn (fun w => ‖P.eval w‖) univ z := by
  obtain ⟨z,e⟩ := theorem_8_8 P h
  exact ⟨z,by simp [e],fun w _ => by simp [e]⟩
noncomputable abbrev PolynomialMinimumModulus := @polynomial_minimum

theorem opposing_phase {b : ℂ} (hb : b ≠ 0) {k : ℕ} (p : 0 < k) :
    ∃ θ : ℝ, CirclePoint (k*θ) * b = -(‖b‖:ℂ) := by
  have N : ‖-(‖b‖:ℂ)/b‖ = 1 := by
    rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self (norm_ne_zero_iff.mpr hb)]
  obtain ⟨t,⟨_,e⟩,_⟩ := theorem_8_7.2.2.2.2 _ N
  exact ⟨t/k,by rw [mul_div_cancel₀ _ (by positivity),e,div_mul_cancel₀ _ hb]⟩
noncomputable abbrev NegativeLeadingDirection := @opposing_phase
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
