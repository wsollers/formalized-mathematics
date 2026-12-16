import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Cubic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

local notation "B" => ℝ × ℝ

def exercise_9_24_map (p : B) :=
  ((p.1^2-p.2^2)/(p.1^2+p.2^2), p.1*p.2/(p.1^2+p.2^2))
noncomputable abbrev ScaledDoubleAngle := @exercise_9_24_map
local notation "F" => exercise_9_24_map

theorem exercise_9_24_range :
    F '' {0}ᶜ = {p : B | p.1^2+4*p.2^2 = 1} := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨p,h,e⟩
    rw [← e]
    have H := (helper_radius_positive h).ne'
    simp only [mem_setOf, exercise_9_24_map]
    field_simp
    <;> ring
  intro h
  change x^2+4*y^2 = 1 at h
  by_cases k : 1+x = 0
  · have e : x = -1 := by linarith
    rw [e] at h
    have z : y = 0 := by nlinarith
    exact ⟨(0,1),by simp, by norm_num [exercise_9_24_map,e,z]⟩
  have e : (1+x)^2+(2*y)^2 ≠ 0 := by positivity
  refine ⟨(1+x,2*y),by simp [k],?_⟩
  ext <;> simp only [exercise_9_24_map,div_eq_iff e]
  · linear_combination -(x+1)*h
  linear_combination -y*h
noncomputable abbrev DoubleAngleEllipse := @exercise_9_24_range

theorem exercise_9_24_differential {p : B} (hp : p ≠ 0) (v : B) :
    fderiv ℝ F p v =
      ((p.1*v.2-p.2*v.1)/(p.1^2+p.2^2)^2) • ((-4*p.1*p.2,p.1^2-p.2^2) : B) := by
  have H := (helper_radius_positive hp).ne'
  have D : DifferentiableAt ℝ F p := by unfold exercise_9_24_map; fun_prop
  have L (x y : ℝ) : HasDerivAt (fun t : ℝ => x + t*y) y 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const y).const_add x
  have A := L p.1 v.1
  have B' := L p.2 v.2
  have R := (A.pow 2).add (B'.pow 2)
  have E : (p.1+0*v.1)^2+(p.2+0*v.2)^2 ≠ 0 := by simpa
  have K := (((A.pow 2).sub (B'.pow 2)).div R E).prodMk ((A.mul B').div R E)
  have J := D.hasFDerivAt.hasLineDerivAt v
  rw [HasLineDerivAt] at J
  simp only [exercise_9_24_map,Prod.fst_add,Prod.snd_add, Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul] at J
  simp only [Pi.div_apply,Pi.sub_apply,Pi.pow_apply,Pi.add_apply,Pi.mul_apply] at K
  rw [J.unique K]
  ext <;> simp <;> field_simp <;> ring
noncomputable abbrev AngularDifferential := @exercise_9_24_differential

open Module Submodule
theorem exercise_9_24 {p : B} (hp : p ≠ 0) :
    finrank ℝ (LinearMap.range (fderiv ℝ F p).toLinearMap) = 1 := by
  let w : B := (-4*p.1*p.2,p.1^2-p.2^2)
  let r := p.1^2+p.2^2
  have h : r ≠ 0 := (helper_radius_positive hp).ne'
  have hw : w ≠ 0 := by
    simp [w,Prod.ext_iff]
    intro e
    rcases e with e|e <;> simp [e] at h ⊢ <;> grind
  suffices H : LinearMap.range (fderiv ℝ F p).toLinearMap = ℝ ∙ w by
    rw [H,finrank_span_singleton hw]
  ext v
  rw [mem_span_singleton]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,(exercise_9_24_differential hp u).symm⟩
  rintro ⟨c,rfl⟩
  refine ⟨(-p.2*(c*r),p.1*(c*r)),?_⟩
  change fderiv ℝ F p _ = _
  rw [exercise_9_24_differential hp]
  change ((p.1*(p.1*(c*r))-p.2*(-p.2*(c*r)))/r^2) • w = c • w
  congr 1
  field_simp
  unfold r
  ring
noncomputable abbrev DoubleAngleRank := @exercise_9_24

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
